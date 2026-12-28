import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2139864 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (lf 11879686315) (lf 1646665) (lf 16175177901)) (node (node (lf 1319057) (lf 16644087928) (lf 1319057) (lf 1319057)) (lf 93091568025198314593222676) (lf 1080978823360118928) (lf 8389566517)) (node (node (lf 102815008776339) (lf 12214255640) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648939) (lf 52233044189211) (lf 70927023808609)) (node (node (lf 12013887651) (lf 119859653066816) (lf 12013887651) (lf 12013887651)) (lf 140200686117051) (lf 140202699579551) (lf 3408159))) (node (node (node (lf 1220741) (lf 3539313) (lf 1220741) (lf 1220741)) (lf 4228243495) (lf 120410416455883) (lf 132507192090831)) (node (node (lf 14161207443) (lf 13422878792) (lf 14161207443) (lf 14161207443)) (lf 93696104730989123407855638) (lf 14430134419) (lf 8389615723)) (node (node (lf 12684861595) (lf 109962437656616) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 999920078253867162) (lf 141304359002305)) (node (node (lf 10846892702916925472774) (lf 117661971955796) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9371810785588483047582) (lf 1933476) (lf 3244331))) (node (node (node (lf 630801) (lf 3441021) (lf 630801) (lf 630801)) (lf 62126769446957) (lf 13758980293) (lf 111225898279995991999184976)) (node (node (lf 954848892909928580) (lf 196625) (lf 954848892909928580) (lf 954848892909928580)) (lf 31339772813353) (lf 990909030104334484) (lf 114852565098911132447113276)) (node (node (lf 10805829787) (lf 119858847760436) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 68725718556701) (lf 3260675)) (node (node (lf 89464347826477860678582280) (lf 128657491050586) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570650179) (lf 109412288176133265261609034) (lf 3391803))) (node (node (node (lf 9961593105864873607174) (lf 12080021509) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282405043) (lf 100949364644900102929465414) (lf 958563)) (node (node (lf 2214797335) (lf 14362484822) (lf 2214797335) (lf 2214797335)) (lf 136901614297269) (lf 8120885321) (lf 115457138711701987074490430)) (node (node (lf 87046200935750735069642768) (lf 136351656640566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244527) (lf 69825498701915) (lf 3260687)) (node (node (lf 10994736874783114616866) (lf 139654083887216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14295802051) (lf 68726792478797) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 936859236700815496) (lf 16980484269)) (node (node (lf 1543675923) (lf 1187975) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 5704933443) (lf 8121147447)) (node (node (lf 837756402579759250) (lf 14227767320) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276699) (lf 52232909840411) (lf 70926889590897)) (node (node (lf 29140078338083) (lf 136352327729216) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117039) (lf 1144036915530023070) (lf 3178789))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 12819243183) (lf 129207314784459) (lf 140203907735759)) (node (node (lf 29138736029715) (lf 14362402902) (lf 29138736029715) (lf 29138736029715)) (lf 101717107957927) (lf 1744981) (lf 8523833435)) (node (node (lf 14832345237) (lf 11275075624) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 1810525) (lf 141304224751857)) (node (node (lf 100617059377319) (lf 131955623329876) (lf 100617059377319) (lf 100617059377319)) (lf 96718788228421268288176160) (lf 16040648871) (lf 3211569))) (node (node (node (lf 1286289) (lf 3359103) (lf 1286289) (lf 1286289)) (lf 132503030849705) (lf 14832771277) (lf 111225898279995991730552880)) (node (node (lf 30238650343447) (lf 12080021521) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558553) (lf 122060220809414) (lf 141304224522429)) (node (node (lf 12819095707) (lf 136351522422836) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 121510733455517) (lf 3482023)) (node (node (lf 101716705222823) (lf 139652607492186) (lf 101716705222823) (lf 101716705222823)) (lf 14161584323) (lf 131407546245323) (lf 3350935))) (node (node (node (lf 1302663) (lf 13422362629) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 13893198023) (lf 974947)) (node (node (lf 1269787) (lf 15704342545) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 8120967253) (lf 140203773386943)) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (lf 35738356211743) (lf 69825498701855) (lf 3178773)) (node (lf 129205167038635) (lf 7822338331541218279556) (lf 13429734148749316948012) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 114362699776136) (lf 62129856929871)) (node (node (lf 1812127763) (lf 11275395112) (lf 1812127763) (lf 1812127763)) (lf 846777897163571348) (lf 6107586579) (lf 2039929)) (node (node (lf 1946378261) (lf 15704342552) (lf 1946378261) (lf 1946378261)) (lf 855787295844221082) (lf 104576584825607806998102042) (lf 70926889525313)) (node (node (lf 11611185315) (lf 117661166649416) (lf 11611185315) (lf 11611185315)) (lf 140200551866551) (lf 6510338129) (lf 3211559))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 129207314768067) (lf 16040943791)) (node (node (lf 46732801155093) (lf 15704342535) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 102762974726246480931749908) (lf 8255135803)) (node (node (lf 2214846491) (lf 138549740404776) (lf 2214846491) (lf 2214846491)) (lf 68723839311917) (lf 53332555816989) (lf 1157564759124345024)) (node (node (lf 12282290339) (lf 119861129461846) (lf 12282290339) (lf 12282290339)) (lf 141300197744825) (lf 1622182) (lf 3424565))) (node (node (node (lf 1679517) (lf 3473791) (lf 1679517) (lf 1679517)) (lf 8855234388183685070992) (lf 15906611405) (lf 141303419347153)) (node (node (lf 100615985488019) (lf 12482723857) (lf 100615985488019) (lf 100615985488019)) (lf 35737953542185) (lf 999917328870719638) (lf 140754468700348)) (node (node (lf 14966841503) (lf 105565330604086) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 139103053717661) (lf 3195149)) (node (node (lf 792726454291169416) (lf 16912449632) (lf 792726454291169416) (lf 792726454291169416)) (lf 945866985711370435) (lf 130857723322570) (lf 3473729))) (node (node (node (lf 1695903) (lf 14362001413) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 16040714439) (lf 679987)) (node (node (lf 50031738707987) (lf 16643981329) (lf 50031738707987) (lf 50031738707987)) (lf 1116998273120780468) (lf 8120868889) (lf 1153061708313116862)) (node (node (lf 2886000675) (lf 12483035194) (lf 2886000675) (lf 2886000675)) (lf 34638576148511) (lf 69825364451359) (lf 3162391)) (node (lf 837765199746654370) (lf 13490512067) (lf 132507057873069) (lf 3440987)))) (node (node (node (node (lf 172037) (lf 3408241) (lf 172037) (lf 172037)) (lf 7449485359) (lf 58829979639883) (lf 69826438324303)) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 14295916739) (lf 17181909176)) (node (node (lf 6241394717) (lf 17046683672) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 121510733439131) (lf 70926620958785)) (node (node (lf 12148121765) (lf 131954818023496) (lf 12148121765) (lf 12148121765)) (lf 140200551833759) (lf 7181459491) (lf 3424553))) (node (node (node (lf 900799099506311300) (lf 3219847) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737416622121) (lf 5167996997) (lf 17114718383)) (node (node (lf 117108525670547) (lf 16912449543) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552431766) (lf 121510330671253) (lf 114852675792889672658419804)) (node (node (lf 4228112411) (lf 105565196386356) (lf 4228112411) (lf 4228112411)) (lf 106115557187765) (lf 68725987057749) (lf 3187075)) (node (node (lf 26940786663461) (lf 136353804124246) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 66527500509225) (lf 3408183))) (node (node (node (lf 385041) (lf 196613) (lf 385041) (lf 385041)) (lf 3959857203) (lf 6376005711) (lf 1153054011731607728)) (node (node (lf 819742003734659206) (lf 13422960712) (lf 819742003734659206) (lf 819742003734659206)) (lf 66524279119913) (lf 5839167513) (lf 115457138711704186634747998)) (node (node (lf 35736342732825) (lf 119858981978166) (lf 35736342732825) (lf 35736342732825)) (lf 7084401006900703232156) (lf 1135028616763637916) (lf 3326221)) (node (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 1941613) (lf 3195211))) (node (node (node (lf 270353) (lf 1089632) (lf 270353) (lf 270353)) (lf 93091568025198314593337380) (lf 62128917192781) (lf 8389599349)) (node (node (lf 120407194837147) (lf 17046683665) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665754) (lf 8120770585) (lf 70927023841393)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (lf 69823216672799) (lf 122610245099679) (lf 3162395)) (node (lf 7315234859) (lf 13893165251) (lf 139104127639757) (lf 3318163))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 11611234469) (lf 110514274869385) (lf 139104396091597)) (node (node (lf 1450129) (lf 16912449541) (lf 1450129) (lf 1450129)) (lf 101716973740197) (lf 1728595) (lf 7852433461)) (node (node (lf 120407194820755) (lf 12482723864) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648923) (lf 51133398278171) (lf 70927023743073)) (node (node (lf 801734203301724323) (lf 12885688384) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115691372719) (lf 1144036915530088654) (lf 3178785))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (lf 7449600047) (lf 129206509478091) (lf 17114734831)) (node (node (lf 12013756563) (lf 14227767303) (lf 12013756563) (lf 12013756563)) (lf 93696104703966975552176150) (lf 14698569923) (lf 8389615707)) (node (node (lf 14832345243) (lf 116559507521576) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 999920078253801626) (lf 141304358969585)) (node (node (lf 10846928735012479320070) (lf 119860995244116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1581121) (lf 15839297700) (lf 3260715))) (node (node (node (lf 368669) (lf 3473789) (lf 368669) (lf 368669)) (lf 62126769446953) (lf 14832738507) (lf 111225898279995991999184944)) (node (node (lf 1237015) (lf 1187864) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 120960574849172) (lf 114852675792886373586534460)) (node (node (lf 12819112095) (lf 12080382004) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3326211)) (node (node (lf 89464347826477860678565896) (lf 131956025983066) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644392003) (lf 109412288176133265261609002) (lf 3440955))) (node (node (node (lf 1302673) (lf 12214255621) (lf 1302673) (lf 1302673)) (lf 12550840499) (lf 14027448519) (lf 958547)) (node (node (lf 2214797333) (lf 14630469649) (lf 2214797333) (lf 2214797333)) (lf 106115288719529) (lf 5839069209) (lf 141304358887647)) (node (node (lf 88521290514576) (lf 138550679928886) (lf 88521290514576) (lf 88521290514576)) (lf 35738356244511) (lf 53332690034719) (lf 3293455)) (node (node (lf 102816082665643) (lf 138555109113976) (lf 102816082665643) (lf 102816082665643)) (lf 13758963909) (lf 68726792478765) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 936859236700815496) (lf 9298240007368015970476)) (node (node (lf 1812111379) (lf 196615) (lf 1812111379) (lf 1812111379)) (lf 101716973625493) (lf 5704933395) (lf 8523800663)) (node (node (lf 981871590655615122) (lf 14362001432) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 104576584825608357357961290) (lf 70926889590881)) (node (node (lf 29140078370853) (lf 138551351017536) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117023) (lf 1144036915261587614) (lf 3227941))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (lf 16040468655) (lf 120410416439491) (lf 140203907735727)) (node (node (lf 29139004465171) (lf 14630469639) (lf 29139004465171) (lf 29139004465171)) (lf 101717107859607) (lf 5704933397) (lf 8523833403)) (node (node (lf 14832607389) (lf 128654135607336) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 53332555817045) (lf 141304224751809)) (node (node (lf 11745435815) (lf 136353669906516) (lf 11745435815) (lf 11745435815)) (lf 96718788228421268019740704) (lf 1949894) (lf 3309873))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (lf 132504104607919) (lf 15906513101) (lf 111225898279994892218925104)) (node (node (lf 47830836387863) (lf 12080783412) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023607) (lf 122060220809366) (lf 139104127525053)) (node (node (lf 14966579355) (lf 138550545711156) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 139103053766861) (lf 3547567)) (node (node (lf 101716168335497) (lf 15704342624) (lf 101716168335497) (lf 101716168335497)) (lf 13624729795) (lf 131407546245291) (lf 3375425))) (node (node (node (lf 1433735) (lf 13422862408) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 14966972619) (lf 974899)) (node (node (lf 50029725442067) (lf 15704662122) (lf 50029725442067) (lf 50029725442067)) (lf 136901614280873) (lf 6510256153) (lf 140754603065566)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (lf 69823350956087) (lf 52232909938767) (lf 3195157)) (node (lf 102816082649251) (lf 47834057990211) (lf 16175177963) (lf 3277145)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 1663051) (lf 62129856929839)) (node (node (lf 5570256915) (lf 12080021511) (lf 5570256915) (lf 5570256915)) (lf 828761849185206420) (lf 102157552558725185994768402) (lf 113643749955258445950943288)) (node (node (lf 6241361947) (lf 16107044888) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 122610379350219) (lf 70926889394241)) (node (node (lf 12148056227) (lf 119860189937736) (lf 12148056227) (lf 12148056227)) (lf 140200551866543) (lf 53332689952801) (lf 3227943))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 981897982156300482) (lf 140203773485263)) (node (node (lf 46732801187861) (lf 16107044871) (lf 46732801187861) (lf 46732801187861)) (lf 855785096552530086) (lf 121510330785989) (lf 2072701)) (node (node (lf 4228128799) (lf 139649252048936) (lf 4228128799) (lf 4228128799)) (lf 68723839311901) (lf 68725718605909) (lf 1157564758855909568)) (node (node (lf 12282355879) (lf 14362083414) (lf 12282355879) (lf 12282355879)) (lf 106115557171377) (lf 15973531814) (lf 3473717))) (node (node (node (lf 1679533) (lf 3506559) (lf 1679533) (lf 1679533)) (lf 8855301943827497320592) (lf 8707854109071898132676) (lf 1153054011731837136)) (node (node (lf 118208171532435) (lf 12885426193) (lf 118208171532435) (lf 118208171532435)) (lf 35737953542169) (lf 6510272597) (lf 139104060407996)) (node (node (lf 8191210140627843104918) (lf 109963377180726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 1135028616763703500) (lf 3244301)) (node (node (lf 828755251310133384) (lf 17046683744) (lf 828755251310133384) (lf 828755251310133384)) (lf 1613893) (lf 130857723322538) (lf 3522881))) (node (node (node (lf 1695919) (lf 14362386518) (lf 1695919) (lf 1695919)) (lf 6863008549520194945170) (lf 16040845519) (lf 111830139851395718072385586)) (node (node (lf 10404224882845128286226) (lf 16644186232) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116994424628740264) (lf 8120967241) (lf 140203706269886)) (node (node (lf 6644097059) (lf 128655343566906) (lf 6644097059) (lf 6644097059)) (lf 69823216705591) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 1053937981860438178) (lf 13893181639) (lf 16980484331) (lf 3178845)))) (node (node (node (node (lf 303109) (lf 3441009) (lf 303109) (lf 303109)) (lf 3154468903) (lf 58829979607107) (lf 69826438324271)) (node (node (lf 12013707411) (lf 12885426183) (lf 12013707411) (lf 12013707411)) (lf 34638307581975) (lf 14295916691) (lf 2039992)) (node (node (lf 6241361941) (lf 98967321215016) (lf 6241361941) (lf 6241361941)) (lf 35738222026805) (lf 121510733373595) (lf 70926084087873)) (node (node (lf 6641602578041397330052) (lf 136352864600136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084410014100092207262) (lf 1594332548849745954) (lf 3457321))) (node (node (node (lf 7379454313395251101828) (lf 3375485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695688745) (lf 7315529805) (lf 9372026984762365821102)) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (lf 855784546461073558) (lf 120960574963908) (lf 114852675792889672658419772)) (node (node (lf 6375596059) (lf 109963242962996) (lf 6375596059) (lf 6375596059)) (lf 106115557187757) (lf 68725987057741) (lf 3195139)) (node (node (lf 57727649128485) (lf 138552827412566) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595480224) (lf 59930565173291) (lf 3424567))) (node (node (node (lf 647185) (lf 1089560) (lf 647185) (lf 647185)) (lf 3557187619) (lf 7449747535) (lf 1153054011597390000)) (node (node (lf 963857191810515078) (lf 14227767313) (lf 963857191810515078) (lf 963857191810515078)) (lf 66524279119897) (lf 6510272585) (lf 115457138711704186634747966)) (node (node (lf 53330676293661) (lf 12214599734) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808193998979228) (lf 1135028616360984732) (lf 3162383)) (node (node (lf 58827831877675) (lf 139653681234026) (lf 58827831877675) (lf 58827831877675)) (lf 13490495683) (lf 68727060930667) (lf 3342667))) (node (node (node (lf 401425) (lf 15704342533) (lf 401425) (lf 401425)) (lf 93091568025198314593337364) (lf 62128917192777) (lf 8121131093)) (node (node (lf 102814874558611) (lf 17046839422) (lf 102814874558611) (lf 102814874558611)) (lf 94905178115550791936065562) (lf 12691900401952093700120) (lf 70927023841377)) (node (node (lf 12013838499) (lf 109964048269376) (lf 12013838499) (lf 12013838499)) (lf 106115691405495) (lf 140202699612367) (lf 3195163)) (node (lf 7315267629) (lf 14430036163) (lf 139104127639725) (lf 3342687))))) (node (node (node (node (node (lf 548883) (lf 3260771) (lf 548883) (lf 548883)) (lf 12684992683) (lf 114912455614601) (lf 139104396091565)) (node (node (lf 1712273) (lf 16912523388) (lf 1712273) (lf 1712273)) (lf 101716973740181) (lf 5839167571) (lf 8523817079)) (node (node (lf 120409073901723) (lf 12885426200) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 51133398212635) (lf 70927023743041)) (node (node (lf 1351717) (lf 128655746220096) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 1004422578034032798) (lf 3211553))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (lf 11879702699) (lf 120410282221763) (lf 16175194319)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93696104730989123407757334) (lf 14698569875) (lf 8389615675)) (node (node (lf 14832378013) (lf 117659019165736) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 990912328639266970) (lf 141304358969537)) (node (node (lf 96218610196643) (lf 14227865684) (lf 96218610196643) (lf 96218610196643)) (lf 96718788228421268288241712) (lf 1605796) (lf 3309867))) (node (node (node (lf 630813) (lf 3506557) (lf 630813) (lf 630813)) (lf 91880723694654925561987088) (lf 15906480331) (lf 111225344864161882050265136)) (node (node (lf 17044108140563) (lf 11274616849) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136309) (lf 1761367) (lf 141304224653533)) (node (node (lf 14966595743) (lf 128654940913716) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 121510733455565) (lf 3350935)) (node (node (lf 97318121824421) (lf 136354072559706) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 109411845445267746617638954) (lf 3473723))) (node (node (node (lf 1433745) (lf 12214902838) (lf 1433745) (lf 1433745)) (lf 12148170915) (lf 14966989007) (lf 958515)) (node (node (lf 3825410069) (lf 786449) (lf 3825410069) (lf 3825410069)) (lf 136902151184567) (lf 8120885273) (lf 141304358887615)) (node (node (lf 105563922088080) (lf 139650191573046) (lf 105563922088080) (lf 105563922088080)) (lf 69823350956091) (lf 69825498701911) (lf 3326223)) (node (node (lf 102815948431523) (lf 139654620758136) (lf 102815948431523) (lf 102815948431523)) (lf 14295834821) (lf 68727060930637) (lf 3227987)))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 110514207752328) (lf 1957999)) (node (node (lf 3422724115) (lf 1105944) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 6107619411) (lf 8523800631)) (node (node (lf 1286173) (lf 14630469656) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 104576584825608357357961242) (lf 70926889590849)) (node (node (lf 10773096719422698307588) (lf 139650862661696) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 105015911309487) (lf 6510338141) (lf 3309861))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 129206509461699) (lf 17114718443)) (node (node (lf 46732801122323) (lf 786439) (lf 46732801122323) (lf 46732801122323)) (lf 105015642841239) (lf 51132995624981) (lf 8255266907)) (node (node (lf 8117414157133615939732) (lf 131952670539816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 53332555817037) (lf 141304224686273)) (node (node (lf 12282306727) (lf 138552693194836) (lf 12282306727) (lf 12282306727)) (lf 96718788228420168508112928) (lf 1949862) (lf 3375413))) (node (node (node (lf 1679505) (lf 3408255) (lf 1679505) (lf 1679505)) (lf 132504104607913) (lf 14832738501) (lf 141303419363565)) (node (node (lf 47832447000599) (lf 12214255633) (lf 47832447000599) (lf 47832447000599)) (lf 31339772715033) (lf 118211594469526) (lf 140754468831452)) (node (node (lf 12819095703) (lf 139650057355316) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 139103053766813) (lf 3383707)) (node (node (lf 101716168319113) (lf 16107044960) (lf 101716168319113) (lf 101716168319113)) (lf 14161600707) (lf 130307900137643) (lf 3408193))) (node (node (node (lf 1695879) (lf 14227767301) (lf 1695879) (lf 1695879)) (lf 12282388627) (lf 16040714443) (lf 1007715)) (node (node (lf 50031738724379) (lf 16107044881) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 8120868937) (lf 140754603065534)) (node (node (lf 2885984291) (lf 117660227125306) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 69825364451415) (lf 3227925)) (node (lf 129205167055019) (lf 113812943986883) (lf 139104396091627) (lf 3359067)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 58829040083011) (lf 69826572574799)) (node (node (lf 82814444134824463330082835) (lf 12214255623) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846776247694688404) (lf 14430150867) (lf 2097401)) (node (node (lf 2214830101) (lf 16643981336) (lf 2214830101) (lf 2214830101)) (lf 846779546229620890) (lf 122610379350171) (lf 70926621089889)) (node (node (lf 11611218085) (lf 13422559304) (lf 11611218085) (lf 11611218085)) (lf 140200551866527) (lf 106390194929471084095471648) (lf 3375401))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 1053955576194228418) (lf 140203773485231)) (node (node (lf 83418980732527781374738436) (lf 16643981319) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855785096552530070) (lf 121510330785941) (lf 68727329235005)) (node (node (lf 6375612447) (lf 100067638165556) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 68725718605901) (lf 1157563659344281792)) (node (node (lf 6715398561535624495238) (lf 128657222615126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171361) (lf 66528037642281) (lf 3522869))) (node (node (node (lf 918828892453732484) (lf 3539327) (lf 918828892453732484) (lf 918828892453732484)) (lf 1466419) (lf 1695823) (lf 1153054011731837104)) (node (node (lf 118209782145171) (lf 12886089792) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023605) (lf 5839167561) (lf 2089087)) (node (node (lf 35736342749209) (lf 116560447045686) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971885) (lf 995415378645057692) (lf 3260685)) (node (node (lf 828759099802173576) (lf 131957099724906) (lf 828759099802173576) (lf 828759099802173576)) (lf 11953832472922519257092) (lf 129758144315562) (lf 3547567))) (node (node (node (lf 927837191354318982) (lf 14630469637) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 53331750412365) (lf 1728691)) (node (node (lf 10404368998033204142098) (lf 16912449553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 6510157849) (lf 2105473)) (node (node (lf 6644129827) (lf 136351925076026) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 122610245099727) (lf 3277079)) (node (lf 1417261) (lf 14430052551) (lf 15906726093) (lf 3277149)))) (node (node (node (node (lf 565253) (lf 3457393) (lf 565253) (lf 565253)) (lf 4228243499) (lf 12175328513094859710530) (lf 16175194347)) (node (node (lf 10403111059) (lf 12886007872) (lf 10403111059) (lf 10403111059)) (lf 93694038668630720082395158) (lf 14698602707) (lf 17181909176)) (node (node (lf 10805813403) (lf 100066832859176) (lf 10805813403) (lf 10805813403)) (lf 35738222026797) (lf 122610245066907) (lf 141304359002361)) (node (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (lf 9371810785588751548590) (lf 15906414757) (lf 3162411))) (node (node (node (lf 237585) (lf 3391869) (lf 237585) (lf 237585)) (lf 62126769446959) (lf 7315628109) (lf 1974385)) (node (node (lf 117110136348821) (lf 17046683655) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 120960574963860) (lf 114852675792889672658288700)) (node (node (lf 6375596055) (lf 116560312827956) (lf 6375596055) (lf 6375596055)) (lf 106115557187741) (lf 68725987057693) (lf 3219847)) (node (node (lf 89462576903014139050622984) (lf 139652339056726) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1597507) (lf 61030076801067) (lf 3473719))) (node (node (node (lf 385055) (lf 11274616837) (lf 385055) (lf 385055)) (lf 3557187603) (lf 7449731147) (lf 974965)) (node (node (lf 963870385950048390) (lf 14228267092) (lf 963870385950048390) (lf 963870385950048390)) (lf 35737953443865) (lf 8120967255) (lf 115457138711704186634616894)) (node (node (lf 53330676293657) (lf 128655075131446) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 1826911) (lf 3211535)) (node (node (lf 58827831894059) (lf 136355548954736) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289283) (lf 62129722712141) (lf 3457357))) (node (node (node (lf 663569) (lf 16107044869) (lf 663569) (lf 663569)) (lf 93091568007182266614972436) (lf 101553901283135817486237712) (lf 8121131061)) (node (node (lf 120407060603027) (lf 11274616856) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559987) (lf 1794139) (lf 70927023841345)) (node (node (lf 11476983971) (lf 116561118134336) (lf 11476983971) (lf 11476983971)) (lf 106115691405487) (lf 140202699612319) (lf 3244315)) (node (lf 7315234853) (lf 14430101703) (lf 16980517101) (lf 3375457))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218155) (lf 114362699792580) (lf 16980484301)) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (lf 99517816152213) (lf 6107603027) (lf 8121147479)) (node (node (lf 120409073868947) (lf 13422362648) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276715) (lf 52232909905995) (lf 70927023611969)) (node (node (lf 29139809902627) (lf 131954281152576) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117047) (lf 1144036915530088606) (lf 3277089))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (lf 11879702695) (lf 129206375243971) (lf 16175194287)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 93696104730988573316399126) (lf 8043744303020015894674) (lf 8523833451)) (node (node (lf 12684861589) (lf 119858042454056) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 999919527894007962) (lf 141304358904001)) (node (node (lf 11342766243) (lf 128657088397396) (lf 11342766243) (lf 11342766243)) (lf 96718788228421268288241696) (lf 15839297700) (lf 3522861))) (node (node (node (lf 9887797121271134814212) (lf 3539325) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 91882494582086001678942224) (lf 14027432133) (lf 111225898279995991998988336)) (node (node (lf 30238247673875) (lf 11275477032) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558569) (lf 122609976533143) (lf 141304224653501)) (node (node (lf 10671579287) (lf 131953475846196) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 139103053766869) (lf 3449251)) (node (node (lf 101716168335525) (lf 138553095848026) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 109412288176133265261412394) (lf 3522875))) (node (node (node (lf 1695889) (lf 12885991488) (lf 1695889) (lf 1695889)) (lf 12148170899) (lf 16040730831) (lf 1007735)) (node (node (lf 84626873552489231146975240) (lf 1187936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614297257) (lf 6510256201) (lf 141304358756543)) (node (node (lf 105563922071696) (lf 105565599039546) (lf 105563922071696) (lf 105563922071696)) (lf 35738356211759) (lf 69825498701903) (lf 3424531)) (node (node (lf 129204227498147) (lf 139654889193596) (lf 129204227498147) (lf 129204227498147)) (lf 14295867589) (lf 68727060930605) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 114362699792520) (lf 69826572574827)) (node (node (lf 5570207763) (lf 11274616839) (lf 5570207763) (lf 5570207763)) (lf 846777897163571364) (lf 6107586627) (lf 7986667575)) (node (node (lf 2214830107) (lf 786456) (lf 2214830107) (lf 2214830107)) (lf 855787295844221098) (lf 104576584825608357357895706) (lf 70926889525345)) (node (node (lf 11342749859) (lf 116561655005256) (lf 11342749859) (lf 11342749859)) (lf 105015911309471) (lf 53332690051153) (lf 3162407))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 129207314800843) (lf 16040943823)) (node (node (lf 29139004497941) (lf 1106016) (lf 29139004497941) (lf 29139004497941)) (lf 100617327796375) (lf 6241820693) (lf 8255266875)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 68725987057755) (lf 141303956250817)) (node (node (lf 11745419427) (lf 139652204838996) (lf 11745419427) (lf 11745419427)) (lf 106115691389105) (lf 15973531814) (lf 3391797))) (node (node (node (lf 1417373) (lf 3441023) (lf 1417373) (lf 1417373)) (lf 7084346957107568115856) (lf 15906480325) (lf 132507192107217)) (node (node (lf 84023517438318590189256710) (lf 12215001142) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136297) (lf 122060220711062) (lf 140754468831420)) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 139103053717709) (lf 3178765)) (node (node (lf 6789194545579406164104) (lf 16643981408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161633475) (lf 131407411765419) (lf 3440961))) (node (node (node (lf 1433759) (lf 14228168788) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 14966972615) (lf 811059)) (node (node (lf 50031738740763) (lf 16107315312) (lf 50031738740763) (lf 50031738740763)) (lf 864792845495992488) (lf 5704851481) (lf 140754602934462)) (node (node (lf 6644080675) (lf 119859250413626) (lf 6644080675) (lf 6644080675)) (lf 34638576148527) (lf 52232909938719) (lf 3277077)) (node (lf 129205167022243) (lf 118210990497987) (lf 132507057873101) (lf 3391835)))) (node (node (node (node (lf 873787397950718084) (lf 3375473) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 58829979623499) (lf 69826572574767)) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 14698586323) (lf 17181909176)) (node (node (lf 4093911069) (lf 16912449560) (lf 4093911069) (lf 4093911069)) (lf 855786745484361882) (lf 121510733439179) (lf 70926621089857)) (node (node (lf 12148088997) (lf 128656283091016) (lf 12148088997) (lf 12148088997)) (lf 140200551833775) (lf 7181459523) (lf 3408169))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040583343) (lf 5436448843) (lf 17114718415)) (node (node (lf 99516339626131) (lf 16644104312) (lf 99516339626131) (lf 99516339626131)) (lf 828762948696850582) (lf 117112149942421) (lf 68726792364093)) (node (node (lf 2080595991) (lf 102266661453876) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 68725718605853) (lf 3162371)) (node (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 141300197728441) (lf 62129453998121) (lf 3359031))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 3691421747) (lf 5436465227) (lf 1085498367919390896)) (node (node (lf 118209782210711) (lf 13422362641) (lf 118209782210711) (lf 118209782210711)) (lf 31339638497305) (lf 8120885333) (lf 69826438225983)) (node (node (lf 53330676293663) (lf 117659958689846) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971869) (lf 1135028616763703452) (lf 3293453)) (node (node (lf 828759099802157192) (lf 136355146301546) (lf 828759099802157192) (lf 828759099802157192)) (lf 11953868501719538221060) (lf 130857655943338) (lf 3342661))) (node (node (node (lf 139273) (lf 786437) (lf 139273) (lf 139273)) (lf 93089501971846011145191444) (lf 62128917192783) (lf 1720498)) (node (node (lf 102815008792731) (lf 16912621692) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665770) (lf 8120967193) (lf 70927023841401)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 140202699612375) (lf 3424537)) (node (lf 3020251173) (lf 118211393151171) (lf 15906726061) (lf 3342685)))) (node (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (lf 7449468971) (lf 113813212455107) (lf 140203907735787)) (node (node (lf 12013723795) (lf 13422362631) (lf 12013723795) (lf 12013723795)) (lf 93696104730989123407855654) (lf 14430134467) (lf 8523849851)) (node (node (lf 10537361557) (lf 105564391079976) (lf 10537361557) (lf 10537361557)) (lf 68723839311931) (lf 999920078253867210) (lf 141304359002353)) (node (node (lf 30239724216359) (lf 139651399532616) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548574) (lf 1933508) (lf 3195179))) (node (node (node (lf 368657) (lf 3416479) (lf 368657) (lf 368657)) (lf 62125695672361) (lf 100344827939109294114947140) (lf 62129856913457)) (node (node (lf 810733704834072708) (lf 17046757502) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737953558581) (lf 117112082825364) (lf 114852675792889672121417788)) (node (node (lf 86441664369572614550798358) (lf 117659824472116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472891) (lf 68725718556749) (lf 3227907)) (node (node (lf 89464347790445215167578120) (lf 14630518874) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5033730115) (lf 58830516477995) (lf 3359035))) (node (node (node (lf 647215) (lf 11275378728) (lf 647215) (lf 647215)) (lf 3959873587) (lf 7449862223) (lf 1007733)) (node (node (lf 18143619768341) (lf 14362001425) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023593) (lf 6510272537) (lf 115457138711704186097745982)) (node (node (lf 87045020344130017658339344) (lf 131953610063926) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244535) (lf 53332690034775) (lf 3244303)) (node (node (lf 58827831861283) (lf 138554572243056) (lf 58827831861283) (lf 58827831861283)) (lf 13758931139) (lf 62129722712109) (lf 3440975))) (node (node (node (lf 1187977) (lf 16643981317) (lf 1187977) (lf 1187977)) (lf 93091568025196665124454420) (lf 941365585509941392) (lf 8389566549)) (node (node (lf 120409073885339) (lf 12080021528) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 52233044189259) (lf 70927023808625)) (node (node (lf 12013854883) (lf 117660629778496) (lf 12013854883) (lf 12013854883)) (lf 106115691405471) (lf 140202699579599) (lf 3277083)) (node (lf 90673421238059478307651620) (lf 7896134315035445444742) (lf 16175177933) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p2139864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1484516c49d144907962e781e503c60c144e586a713a61a844e886ad137e239c457887906920d1c02a8a2d0a46108451a86f2945b0c144e585cf03ca1a9c4e982ff0de5288651086d28b9f0c144e586a113a21a9c4e988e70d5a26fc0f288af14960e4c376871d0aee173c4d941e5860a272c35389d303ca22bc47386ad137e18e452541e583c60c144e586a713a61a844e886ad137e239c45781e50dca28d4236852305fe1b420f2c30513961a9c4e9863703c927c622286cc83cb0c144e586a713a61a844e886ef0e3a078c35689bf03ca148424b8515893a27aa0f2c30513961a9c4e986ad145a26fa0f1c30513961a9c4e986a113a21ab44df88e7115e21e42a5854d00aa0d1c4f88a3503c61bbc0f286f283c7292c28a81e3062528d61ca839300e9079618289cb0d5a26fc35089d103ca1a9c4e986750d8a09c4457887904de005c2a588e70a9a01541a386e50dc628d4189852704060f1c2d34a35860a272c35689bf0d4e274c4f88a2d915e239c082863900e927c60f28271115e21e413780170cea0c144e586ad137e1a844e885470d4e274c2bd842b0a4e0c2437986ef08e21c7452041e5860a272c35089d10d5a26fc2a588e710f2153402a834703ca28b418841e593e20c144e586a113a21ab44df854b11ce21e42a68055068e1a9c4e988af0726292c0f28315145b146433b4a278c6e1baa506c90f0162250a501ca0d000d07960f2830b146a149a4f8c30513961ab44df85170ced173e4f889ce884706142d34305946e274c47388af145a07b42118075072a0c142e78a3d149e27445018a270dd9108e52789d1147a28dc4e98a2d060a280c2e681e911ce21e421180550692289c3674a038b9e07b40f788e7115e21e45018a5300ea11a4216846b09a2005c52ac09f0ced294e1ca85810de528f652789d1060a28b40f488e710f228f4221855100a928f652789d1145a0c142e681ef115e21e43698a3d0602005c528c49b0ced28de52789d1060a28b40f681ef03d2239c45788790d5228dc4df8431085e10a451a801700ea015408382710a9a2942527c305145a07b40f781e911ce22bc43c869f0d46274c4df8431085e10a451a801700ea0154527810704e20e54095831094a30c440a88520949f0c1451681ed03de239c45788790d3e1a8c4e989bf0862292c00b8a49820e1482522c37f06210c1651681ef115e21e41828a35137e1a8c4e88a451491293606682a0948b21e44578a2d03de0c1451a8a44860b28b4182830d0ced0c161828527137e1a8c4e885f30ba20c142938a45937e1aa431689d2948313244f54305860a28b40f681ef03d229044df86a90d46274c4e88a45149317cc2e84a458b961b8c3674a4191ce22bc43c85251496274c34f89d11482153402a4305945a07b40f788e7115e21e41828a4513a629244e886a3137e28d42938a4b8afa15ec03a4a49948a274c4738879147e291e31685d0948b28b418281ef03d2239c45788790d3e1aa44e889bf06920154520c54b0a4a28d625284a3002d28ce2a58054945b28b447388af10f228d44e98a451466175c5238315062609bc1388a41002d291e45788e7146a274c5228a330bae174c5168879147e28f44e886a3137e10bc03a839314760c5a522ca3513a628b447388af10f20e5418983170cea09bc1388017147a175451f89d10d4626fc2be8526947f0d2450e4a3d91ce21e42188427137e1a8c4e88349068e015251aca2d11ce22bc43c869f0d5227444df8a35086228dc18a8a3b84de09c400b4a378d3e27441a48a36946b175450e83490a9a0c5433a8524945b239c4578879146a04845168105147228cc4e9869f146e274450e85d49473174c2eb8213088a0152516ca350242239c43c89bf14761a8c5164a3591ce21e451a810704e203ec4df830f0d4628f44e88a1d0ba528d647388af10f228e408280ff146a005c137830f147a174c2eb8a1d085e274403a869f147d28e651c810b024626fc35189d1148717cc3694a39937e1a8c4e886a913a621e447380f7143a28e251ac8e7115e21e408280ff145610c450e85d713a21a7c51a4a4191ce22bc218842d137e01d43548a3f8726274a51ec14911ce22bc43c823700ea18cc23689d30baa1a7c35489d1137e03fc50e4a3b937e1aa44e98a398c5a174a51bc8e710f21a7c35489d1137e0d1c2148054946b274c519c6350c6601d2518c75d145f011c39ec73d0ea128b650e89d08e6f1cdc0034a2b88621752514c007008e1cdc41b874e9447212c3db47e18fc21d6a510c0ff11ce21e451086a713a6288c28f85770da2289e38e89ea94471a9c4e984970da21c744e78a230a3e15dc512c9f113651f8641b87e09447239c07f88791443111450fc60900a928762fd85f900a9286e217857b0a3d286613183390621285e33e8278942b1a341b986da94270cbc35d4a1187ea13221f6c3ed141f10ac1e84a0d80c21cec41c875c94171cf4504c75d00c1281e3a38840940b0f1c2e84a03893e128400b4a0193fa26924ffc1a70b6127f6278890e93f706b42d849f98326099c143801713ef0f8425f49f58b4a27ce1f2899493e3139448749ef85aa25424f6c9ed136613cc4c849ed89ba13844ca42cb858a0b2c49c49eb93d627b44d084dd134927b627484d7136527ae4d589b909a6273a4f4c0210132047c084806300a9) (ReplayFast.packedGroup 6 0xe3c2e74b7b8aa2153c02a41cd839a1042573c05100a60d6251acae714692de6225847e96ef1c4c2594b7584be2dce1af829e904b20943394b718e461a52555c03115552dbe31583930dd92db60108025097d2dae12c8257129d2da624a84bc9477004c00a8a3a879f148429183cf08691d6e41b875a96cf0f1c21a4b65804200942604b238de61bac1c087349617096413c4a678e3a1baa47bc2571499237634f8b0a80971a7c35c404991ce012c591804911ee151c46e404991ce2c8c024804d0d66156c53384db11b11fa641787e891bb134c46e4777905e1dda5afc36b16bd2d8e397869496c3127433b4b5f84ae12cc15f8b5e96472c8c4704b5f90821eec1504b5d8d4e1b6a5adc0a302112d6600983fb01b213425abc62d0dd528ee139867680970124026804b0ab127e6131867691130af434d48578db620760ce8a8089670cbc34086bc8097012c5ab88f280cb207c40e404b80ca012c02488571112013434d86950d8a15542cf84b30b5a168433b81c702fe27e40cd406580ca012c02488571112019c0268b5916ae23cc5ae8b5f0b3e16845ad855507c212cc21986770baa28ec0f84b5f80ca019c595863a96bb1b1434a4b57810a01fc024804d11ce15545ab84f3082223625adc067009a00540bc84330ba92d662fe808501060124026859f0cb61ca447988e70aaa2d5e1f284f311b12d5624a84c896a7065c2d24b5186ca1b6a401c011002a129a3afc75f00c120064018800969f126433b4b4d892a28425a5c6a10bb61ae25a4c013020e2c325a3c675086228ac1868526968b0f842cf4b43892e19da5a0cb2311c2239c26f88c2967f17642d04b3d8d4a0c9435e479b8d4a1e6a59dc8470f6a09e259cc641109321244258816966f2b4435e4b3595a21b62599c2690ced2c8e59188d9118613d447347ff907a1ffa598c69b05ca1cc2597c26b0ced299e042807f14cd2cb612b827896571c7434a4b2981760a52593c2610ced2c963948694962b1a9c58a4b23810a01fc3b24b21816209f258fc70506d62b2c58ec29f1637213c3ddc82f0f752c6612181c0962f090c3214b158c1e1b62566c70715992c4e2a3851e96230bac34b4b0f836216c2586c4350a4d2a1e1b28a868fa71c7c367474b8e961f4a585c5650db12c261708261051d2c1e23d8640960b1c6c23d864a8e7720e439d4a3194620182581c25705412c060ab836907552bfe057827a94170c6c1d3475185aa096418d8a168e9f1d3c023473994161d4239bc7390e6d2bf6058827a952b127454a4afb83b6077c286850b01da03c420d841714512be638283650dbd2a3e24b85208c071cb457c8a7d0c062a3a57cc6d10d9e15445534af7813e036253ec35314f92bd622584470b3d2bce3138af1835e16b2577c9f108652b761fe8adc95db11341f44aeb893e0fec51985ab09a2189c31280d700e928ce00a83fb0b5616c431381b486a30d44303860914652ba60118ae7804a1692302c3510c0a180c519c74d00aa201e1a986d086a31b3436783510e9b153451945078d8220ec3a6880710461704283867295cb0fcc2d54ae38c4616aa570c3db0b492b7e3548aca95bb18942d54adb8bb2167a56cc6230b592b5e1b98ab695ab083c02a486990d22162569c6b915a329e441d4acf8b3e1b1425d4acd8aca2b2e346836b0db92b2612181c288b7065c2d0445988b2116a3b2c3f5081d0ce61318339051d1d1603087450ec92b1e19282f8958b0d143694ac3820e0c5a560c5ff00a91e664178798957f0b8434d4ab5940e1af2434cab510d12af61f2859e954f180c5534a07940e1ec215ac37b05692aee0d685ac957309a41c88310956f159434586dc956b137c43b4ab388e21962558c57f144d2a3600d80190cfa2a32557c3f50b552ab636c8a790ff92aae119807495531ebc3e6445b88b61b623d7c83f0f5d2a9e30280548f2b288c3ca4869818621a2552c3e50b4921a6434887095470fd4267486990ee13d427588688f6f1edc42587ca905b067452d47478e8e20b23bcc8370ef12a861f284ba953f1b7422f86da953b098c188475d80c203d43ae877b90721dea54dc4310a490ad613482b495330f9c02a4a9784c20b8415a479b863e1af23a4c7490f352a562ba842f0a4d2a4e17686969523188c3764a8f8a9e1b3241ec83f10792a3612c827c95170ba434b4a8994461eb2543c5610db92a162ae84ca8f271e4c3cd4a838af21342540c60d0b5929fe21885268f6b1d2c3da4a7d86a2015253dc2eb0d3529e6425884894ef20b4417881a94eb15dc2684a738a5e1af23c9c81f10610a06414879284ef09dc332828094e30bdc3dfc74d0f7d29be39086cc94db1cac535c2e50d3121a6436886914d30fd452f4a6787ca1042532c5f30d9d298e1748a618e5e1a5a52fc4950999297613082e1056d296e1fa85b094b31dfc3d1c8150f45295e12c832504f1293e37b8692949717942f3804694830d2c02a49f1888627c251ec495099528de2d285a1089e180402a4a358b4a168422783e88b9f11c42e74a2d8c7211c403a4a2183de175a2e7c23700e90c1639186ea83cb1a0419786fd0d75078e18289cb0d5a1a844df89d103c607942e78a21060a272c35689bf0d42274435389d303c60794368871d145a273a2e7c30513961a844e886a713a6173c0f181e50da21c744e786ad137e)) (q (ReplayFast.packedGroup 6 0x2ffe232846f081d2ff61af831f074928e60f78a3897f711e423b8a3097f302f41a6829097ef24a4279892097eb274c29789c897e70f9c2d34bf1846208d40c14bef835e16ca5f6c96112ea2d244f24beb8bde17425f4c07308d6175c41481f097cf00cc01784cc97cb05742ca4be38d461a844e04be1939614bc4e04bc186ca0dcc4a84b8f8dba2d245c74bab9692257c58a895c9713052c0844b8392ce2b2c4a74009801220dc4524b7f907629e45278a5116922df64ad890116f313d44a94b498d1a0dcc36e4a5192e225a427a8902949f24644e98a2589ea267a2c3c06f0b15160e2c380710b05237603680690b1522fe352869f12f122ee0a780da915f22bc45bc8b709e613e448748b7932a13dc48348af939e245427a899a88130f64204485f90ca217a03fc2650ced00ee03f803a915322a448e82c911f922a616e82c71201229624b83e1086213042e888290a4a17d44f44891921a03344ac486590ca289240ac88d1122205240fc5d108d6207a448c8910d71228644e85590975227625f81290975225e1338a50906f2d042a2883691231aec19289430a5e2502446c6a30d4a25ba437c083041a21ae10085d290cb137427b890a90bf273c4dc84df1229216e4a1893f09ba2522425c273005e00c415c483f806600c42d9481f903e174c2d3882582f2209241cc5d30b42060441248378a2615244148054902b20544b786a30d7120be1af82c7074920a62e882070bad209e0ae82dd07592096101802290471edc1d2481f940a0f9c21985d0902b25c4297896e900b1a2c46e47f9893e2d223f7c679149d005e43980168fdb21bc3fc47e590ce1fba3efc8650fd91f7644287e48fb321e43ef47d591021f723e4c8870fb11f1e43587d480eb216c3e4402d90be1f1a00fc01f005900ee00f803a806f007c01b4039803e00e2007c00f00e9003600680748017002c03a40179152005a3fcc8a5002d1fbe44e80168fdb225c00b47e59176005a3efc8af002d1f7645b80168fb322fc00b47d59142005a3e4c88d002d1f1e448801680d701ac00b406980d2005a019c033002d00c60188016805b00b400b406d80da005a017c02f002d011e3e48046800f1f2400340618ff201822cdc8150b351d5640a87548e8720543a14741902a1d02249c82909251cfe414873e8f1720a43c5476d90521db23e0c8390fb11e7e41c879e8ed720e43b5479d906e1e723c7c8370f1d1dc641b87708ce720bc3394095905e02523d3c83f10491e0641f87ee8ecf20fc3e0475990961d623b1c84b0fd907fe3ea81fe8ec31f543e3443f903e10fa339c8270ce51d6641186728b3720142cd44938fca124a230c7df08c110fe3ee843e83ff1e9c0ff413f8f0204fa04ac767012901863b180608eab1d8403040478eb2011a3a9c753008d1d0e3aa8046800f1d0c00347418e82001a39fc73f000d141e350850695f71abc57d48dd8df6237258fc68d163d2bae0078aea9467003c5194b5980662dfa5a4c00f16b12cf62528b488c0b1cb430240af8d0202ba57cc68117812bde3428b8295db1aac57c4ad78d562b5a527c685149d295e0198b7c945b09ac5c44a158d022cf22e7c68114ad12060198a2c819f00a4067424780f6091a0afc07902bd058603c8160816b006405a43d58d5628520c6c01b0319068601581a0834700ac0d1401d803a0f521ebc01d07ad11f603e847c83cb1a7c0f2447f8e562eaa19cc2e9067102160428b78804b009457643ff805e2bda128c03307fd00ee016803a849f021423f40bf810a1202010c021017d030601080c08107020c12841658106093a040c08102c900de016803682cf02040b34039805a00e21f4c0330b9d036601780d881b700bc06d40dd805e03720dac0310369094e01283e88337020c12940238046066a08ec08102392d9e2208b6697bf057416983a697bb04ac2ad8bdb80a60d6a5ecc3fd0b652f5e23984650cb12f5632a84670cb5203640f880c97a729e436c4bd1934a2ec45e34bcf8b1a1b625e6c5cd0a492f2e13c87b1905e1ec25e4c56d1345202641f8808838b07142d64bc793562f1627b8908978717d42e884410b3d2efe2d583f513d52ef60a583108bdf17bc2f88054949707a418747398d3e185430b8a4b177a1ce45df475b8eb60182525c69f177a292c5e0c53d066e1af25dfc6bb0d720cdc19a853b008d2ef61bc8bbb8ad21b72525c739149502be057833704f51d5e02387f90ead2ee63508bb78bb61aea5dac98f09e626925d9c52f13452ec6176869a975f2c545688b4a8e7b1cf448447a98d3e1aea39dc73b000d1cf627b89a4848b0914023873d0f51085e3068aae842b085c10a829e975b029c13d4bab867e1b3a5d4c17f02fa0c3a46ec8dd1092190a5d3c6a3174b14bc35c4ba3819a24225d0c3f10b552e7e30685aa8fc311f43f0806082c707bc18741418aee1bca08ec141023a058a5cec48d13452e6e32186bb173320f440c4b9787c6167a51cc317061e048451c4b958bb2192a560c60115812e4e0d682b29723285436d8b8f86ca25425c6cb8d0d1a1a3c4de4b8d92ae1a2c4b24b8b8d0e1a244ab4b8983620aea5c3c4970a8e1b445478b858a3e084c09089f100a90e7e0a6815114790e761cf806f07392ce659c8a1497071bfc3494b81925227344e9897104860d941d24b7f87fe118c238865696fb) (ReplayFast.packedGroup 6 0x285442087b104b20c9413d80b1123112ae02682f5117e1e0c255892918c2305c12c832518f21b74427884d0f6220f413d84af142931e612c832502760be43e18c638f6231e2630c92909fa318c60b88e510ee09641928cad18c21b6a656c259064a087c17b87c30ec21ec44238b0b0d76323e0c28b3e98c724a44728877115a13f460b8c6298db0964420883b0f6219cc3df82f905ee05d42de81e10086062c07a80ad04fd318e12c832518ba2a7c630c84f109a1ec441e8767170e324c50a82f90a7e27f43bc874e98bb096419287550eb61dfc62e8a150d7614fc2a0874f14e3324c0fc8a710f59317612c884110761ec43df89fd05f112ae12c83250a72285441d87bf14f20be417b86db0dba2adc2ae8569178a139c27584ab124a24843fdc49d142112ae42084fd064a12ac16082d10ff512ae10f87b104b22c2c649827b13fa061c255877f0ce61e8c2de81e0816702cc13f4bc589d2318a4fec259170e09ec05680f48f0701341b983650f0627f45e2895a982f0b5c4874bc594d6260a4fecc5d11960b5c1b283730ff5232e29c8a1510821ec41b2837304b20c9413d80b10ff7305c48047838f063184494478393fa328429c8a1510821ec412c832504f602c464e404d978a0134465894b0f06320449e47839862250a2b9c6d1191e1b3a026cbc5009a27444738573190226922b9c9d312522394456825909fa31b44c1831b05a231e422fc2d106360d9435582590f5a1ebc3df8a790f9a0be417b86db0dba0e9c09d821f08be043c3ad87450f061fec0b084d90ae531e663c827a93fb27f44e74c6d91ce21e41a84605939a183c4e5404d809a181463644898912122c39d4cab8b560fec51a4ca982fa07c2542c7b9109a0a8436e80c3150918160268bc50c0a319a653c2d71231322e18d8c8a994b26341af89648c0b1a54630860519471a54650c2d9193f0b5c48a4c9b83620ff44f446058d2a181464d41c380ee01ec0e1460589d222043024c9b8d2a326c34a825906ca0c6c6458c9d89d2245264dc4e9131132363be877f0e7e1e8c64681e094b303d452c81e0993326143078986992f0b944804c9589d62412649c32103162c2a648c6410376191a11dc6430c8208ec5fd4c8f8c121d32646c4890b2e19ca645c0b117be2aa413d4c7f8636055c1d34c1385a623f25c3c259064602cc13d4b858f160632026cbc5009a1aac35789e7135e276c2a385f30d9901365e28695009a221a4f4c00f001600c247dc27b02220be2475c0350381231e1fd8c1a910f019c4f143598ef61e7c0f082fb011603d21a9c5eb0b41019e27b8916809b0bd4026888711f626bc24b85470da21b345c2821306a217cc63f8358809b2f1c24b854716ca0d4c02682d905a2231a026c5470da21b34109849716ca0bd460988eb0aba2e1c547851f009a019c4f484c111df17cc5b348eb8a8e1b3424b8b6505ea322c1a885f30bfa23ac58a88ee9917151c36886cd0426125c1ac81270979304e2a386d10632125c12c8b899912213a463c9890c0b23cc1a843538a8e1b4418c86cd092e2d9412c82f5118e24bc5c28605109e322416a835314fa27c4227852517121302302c547092e2d944638b850aba1b741b2891f003a1814609892a99131ec4643c27b014e12f2613c8550e9621343b3884f0f6209641b2831b184d321610f875c970b1b443668b850a4130960458c24990728743674c818a8e1b443668213092e2d945c385f30c0e015463fc121024e14942608c7d88d62d9a5c4c099171131ee4a1893d186313ac47f4bc598622f1434a8a019402273a63cc0b1121d31de30e85aa98eb183c1ea4c738ec22152638c9af18cf13ac48c4bc598622f146334a1785b2096450b4bc589d22f12637c9ad18db13ac48b4c6b934631a6275890c98cf1a54632c9ab18c713ac48a4c6189d224ba62fc92318bb13ac47e4c5b86361b7442a874b17be23f262cc55d018628f2248c4910e7d315e23d860f0c81209e413891898ab2d3445747518b421d444c14c5389e6264a628c597091e1e9a624c31b04f51d460c2875098631a546248c30989f13dc47f4c4d89e624ea625c1850b4131264578c47969a29a45578473029e1622622c5a50b3e08440114c4395ea093a620c1450b11285e190818b142d30fe121882695df17cc5778b7b0d9930f64bd82e512a52bbe30486cf041e08142d385d30baa0f842368aee84fb006400d827c987726b44e884d3137530e634a89ea986f274c4de84d3135d30d62f986cd0d9e167c2268775825615523a0c7410ee930ce0da801502ee28d226acc33134a13544ca4c3389a6136c4c74c318d2a217a617c74b10a930b649f8c2b89be23fa614c24305a20e92613c27b05f22f7c1d3810f011604c4612c0f5016a1db43be4c2386e60a82610c47104a1307e26e89bc983b0f944cf4c1b89320f841e84c1986ee0dd45184c178d320b944824a2981e228a2609cb151259007660985510a9e287453e86ce800f007400387d6982b26bc34589a098271b343688353143930463d3884c981f25042af893e981b26944d1855f1341302e3c2815e85ab302c16f82d51235302e48f82d91271302635586a912dd301e3558b82980b301460389bf0ada26ca603c5610aca26c2602c9d3137a157c4e44b8f84be0a7a5c1cb8f1705300e4e7852f138930062bf8581001d))) (q (q (ReplayFast.packedGroup 6 0x18e24b854716ca12ec25e8a8f0a3e029c08f809902120f1c220827b00e2018c18c8435143a1b4a661cc9d1401330621e8a2e997f1e7c0f04c9d993a13ac27b89aa95ff09641918afe991709646454cbd83b2174a64ecc9d121132ee48b89050e5a244a026c695009932e619386bb03f20bda65ac37706ea2822657c4df127d308e12f8c22989f0d943c1404d809a307e4a48bb3989e250a3c1c31f0b7b05741d344ab971e24d2026c04d095624cc65389330f06274c2de869513c916f64d785bd092a307a3c1c78313a512ae25582bd176632e2650c83d14292ece25582bd0d323284255453d8a722eca255c4ab009a0bd445f853d1252249c465837306ca247448f8caf18c71f5c494453d8956013429e8c630d2a26fc12c832505ea22fc4e78cbb142a32d43d687bf197932ee420883b0e8e29e43f786db0dba16e43068cbb180932f653c82f90a021b7265dcaaf1329318e1b9836512b6260c53589f5937e0bd44e78c6313ea1ed44238835102a1fbc2ec85b9157a26524fac325139e26fc6318b0b030a32d442087470fde16e44fa4cb5864a2c2c0c28c8985ea2cfc40a4c6384b20c944d28533142a318c420453d89560bd402688bf0a79321626e84f31362311c4c9453d8d2a14f412c832513e614bc60eca1510821ec413d80a7115e217c538c3e5092a12fa501c475092a2a944f649f3938a13dc486453d84b20c9429e88cb10ea22ac47189a30a72285441d87bf14f20bdc36d86dd153e087c2b48c5c919714bc2b08a1515a21b7229ec37306ca14f44658cb512a914f629e89a3135614bc2b08a15107629e436c84f313d61834557898e8a7b0dd41bb8259064a14e450a84e9108220ec4e2887f116a23c43d8876314f215842438b0b04f61b642858673030e02b422e83c3140512ae29e8933194e12aa3fbc529097912ae255853d135e125c4e98259009a0c943fb88410f6209ec48c80a7135e12fc1f28a248fef26bc24b8a15135e24642948aa114491fd609c8c608b7b26bc12c83250b7a21043d8827b014e13cc60e84be8b7b26bc50a852909e62a844cf453d895613f417a804d117e14f449489a5092e16f460b875d91ca21dc4568259064a1fcc420883b0f621efc53c827b05f21b6c36e8a9f0222022c656813b0eb91fce12c8325142a1aec21e8a710a86044c08d82f90eb309ec3d887c28b7b305c1b2898306e6256c1bb859b14d6273a2a1c5430e861fd22cdc9a504b20c942cd88410f621d1c13d87ef014e16e44f984be8b37269419288e510ee096450a86bb0a5232243e1859b023609ec3da88350fde16e455089948b3710f412c83250a861fcc3fb87f50ef2011c64981f90bc61eb417d80f500060014049859b0eb114f625584fd009a0bd445f853d0b7a321415e8cb998161a644974c8590ba231412c83250926321436e884f109a1ec441e87671616285417b81f702da14ec658cb850ea5328e02e81e0990b124c44788c504b20c942b48567196e210441d87b10f7e29e413d82f905ee1b6c0458c848b7b0bd445f8ca30b792e2613f808b016923ee00687d48b7b124c34a80008b2309641928a150a5232dc5c486dc8927096419288fa800313f412c83250b22210441d87b10f7e29e413e8b0b192609ec17c82f7156e1b6c36e81870116087c2b480f50efa1dfc3b687a3016a07842de86730926000430d84f711e1164612c8325142a1aec294853b14e232c465b86dd109e21343d8876704fa09ec17c8743014e022c3b780b509ee164265bc58d142923ee57c884110761ec43df88fa996b29ac4be481195f2281c057461b8ace15a412c83250c36210441d87b10f7e29e413d82f905ee1b6c0548c848c37159c2b48259064a285435d853b14e228bc3ab8a091022186c36d884f109a1ec43b38c6105f1186e30d86170bd129c612c8a708a7b0dcc1b2853d123a247c3eb8caf94d624ba605c2db11f91f5e27b88fc8a7b12ac17a804d117e14f415e86990fad1f86053827e8faf013417a88bf0956328429e4785831609fa29ec695008911660538b68882b0dd41bb8259064a159c36b875f14121cfc5178359082a17842cb85c087af0b9434d43c18b760782022c04511e202ae27b88c0808b0c9412c8caf10821ec413d80a71616061c0c28c9304fa2114400883b14f21efc421880d0e8e0dd41bb84fd0b221fbc27b83d70b6a011429e80ab022a044417d888b09e60f042ca84590fc10f0627b855d0ace1b5c030875f0f4a1cfc0f085970ce60f042e085d912121e145a688b68f0b27b43a2c3e50b4516464d5849708eb12fc21fc3e5115d0f5e27b888b064a21043d88b0b030e096413d8c9304fa2114400883b14f21efc421837506ee0f5c29d858d18c228bc3a786d905f628243ce861903c10f5e27b836506ea0ddc1eb8a2f0f0a28240af856708b216521ebc4f706ca0dd41bb8259064a0f5c36c843f08ea18642ca8359181510fe3aa8a090ede0d6405a808f011619cc2de82fa87af13cc27b837506ee096419285670b221d543a28a090ede1f5c1ac80b50bc20014047808b07ae19cc17d85bf087d32ce4d58497097932c647888db092e13cc55088d6995f32bc50a852909ee217c45789ab093a2a82657ca150a5224544848497154222da63cc3e10975318612c8c9304f61d0c045877f01e912ae02684ab13a624cc3c1cca70a72) (ReplayFast.packedGroup 6 0x96402283730542030c0668a69137521e62b086ab16920112190c2d715fe324c51742a989520004026872b0e520aa443c884f109a21543d8874b110e0c8446cc365114b0c6c61448878ece1aac12c89c3116621f44c3836506360b441d383a504f62c2c17c82f71926056c11c808b030e221605a87690f3a1cdc62881e090f30aa4355887906ca1b74440c561121921e602680010e560aa448247dd8d56270c543898688eb0d9436e42a9809a0004394872b055221543a5881f11aa00dc42a874b103e1f74225c3e50822167c206844b0647118c05f42a985ae1ca4395832305522f02191c6ab04b21b7436d8a9f0ac215a445588e31302270c18d881f199a185c3e787550f621dfc57f827b015203d2154c72b0d560d944c088670ac21b64306869b00c716b415481b10cee2d3c24d80308093000425484fd0092018c191884f0b061eec4c5891704b20b5c1eb89630542030c06689bb14d21e1a191c9170d562adc4dd86dd0aba2d343c34063809213f400084a90d56013439583230db6213c2c187b1120a096417a82d70a8e125c25e84bb00c6029c66a827b0a4a0c6423588ef0da50c8e02680010e5613f425486ab064611d43c2c583120911d62a384970dba157423a4323809a0004394872b05ea1e14191887385de1a6a3eec4f512f51e162a384fd09521aac2c18ccd0dba03a42ae8a8e86470c8c4c340498002013402482d7122e0b5c1b283218e56241211dc25906421e12024c04d000201244288065109e1ec41b28373047601144c5478789ea267211dc36506ee1cac3948bc1130e241424b85470f0e226c4698c9304b209f417a8aff064608ec2ec86d30632321a3c3c5b7154225ea191c8670a8e125c306860f064501261b283730d560bd4024855d0aca01144c5897f0a8e1d42022c0450d351d465b48cd5151d012624b86d90c1a1d442a280490a92151c442898b12c6015439789df162a276433b882904da09ac21887dc8ea31b64306849716ca1d444c58b830e52261c58a8323930a0c8c33b826d04d61f945f484310a4a052c66a8b690b151d4630684970e5e1cac4ef8963162a276433b826d04d622943ee459b8f0e147a022c2e50e56258a004c9ab178a273a000c045125e002464f800080cf17ac2cf4001939e31944e7892f064a09640008c0318390116004804512520b644fa8a0109520b6435584fd092e1d741bb859a808b011416c8c0a808b002419286ab09d20114427884d0f6220f42e786bb030a176403389230e8a2fda033c4e9178e0024022884d107a285429780011909011663184e9178e0024033856113e6000625486ab008a124c25486ab008a0002033c4a9064a1aac12c86dd008a27cc2978a1510821ec42e7827b030a029c5014009809a002442787b10e8e019c4e88929139e0b6434985b5139a17f43968750906720942ea406780ce32721ecc4a504da19da033c06707b220ca437c5fd0b4120ce479803710be22bc5348b4d029e2ffc2c4481f86ca1f5618d8bde87b3019c4328c47116d019e4438009009a019c1ec89148b071aac1688c2687b301340048067125e213c3dd825905ae217c1ec896106e60a840618a69115d0f6624b854707b222ba033c4f711fa213c3a384f709fa12a435582d9184e1a4c2da8cba8013330c03389d1001215742798c55180913ce24b854708eb148466a84bc80131aac0268b490dba1b644ad835d06ca18344c1872d139a2c544e5887905ea0022033ccc3198a019c23a89e287b319dc25d826d04d60f643ea400584b21ebc3c0827f016a0014078841d0a2111d617a86ab17da1b6402686dd06ca262439689dd162a275c440860d06ba0026004885f092a19dc136826b09e620fa191c4970a8e19dc28f826d04d610c441f40098e5a00242c184950cee09b41358475107d002624b867704da09ac004883e80cf0c8c03347d799aa1492191c3230fad1e1e0a5852489e70fec26882af0b6511d65f483fb0b1216cc0378145055221bc1dc86c7103d0c8e66186ab198a1b7436c804d05b221cc27b8cc70c7a16d430a87330d2620ac41987af10022a3450b84f30b0612544458475064623041b2837506ee32d43aa878719a2243223ac2d904b209ec053847489e70b642da869310561ebc58a8259092e151c5b284f3097612f4053827b06321b4c2278aa111b1331e0268cc509ee334a0afc15f11c31d543c348738d56331436e8cc3009a332427b8cc705b2222c2da8693105620cc3d787811002285c46088af151a1aac36c8615162a183436e836506ea0ddc65a87550f0e13745a688e1136a26c44398cd1021a14c40768a1d0a1e104c2e84cd197f628bc0af852d0b29332627b8cc891b32364668899699ab047c04c802099a71aac66386dc99930b6435586dd04b20bd466385b50d2620ac3d78062998b330c355804d0aba158466289e3138a220447984970a8e147c54780e919921b6c48a8ccd13121cb44ee860f13ae10a4668ca7d1485333e08f84c0999b096418d8bdf05f2332e3b387cc999315742b089c50a8e2a3c24b856513720dcc4b084cb199212f2662c4f71989332606a811f00413316661891709e6158402688fd0aba1aac16c8cc50d2616d46638cc9180a2d344c94cc984b20bd42a38063151e1eb407487bf05f20c6c65d4cc786ca32ea662c55d04b20bd441587af121a)) (q (ReplayFast.packedGroup 6 0x1b6c09d80b2822b2424087c32504b20d6416b86ab119625f408a8c270db9018e35588cb064a0aa403185690ace105429c8a15107629e436d80b39116230412c883b0f7e0bdc10f82f910821ec408780610eaa28243d2877f18da122c24480f5030e02ca20ac2a91211018e19286ab04b21b74427884d10a61ec441e87671002043c50a8af90d760be465c80630a7614e42ec87530eda16840c28b8885531aac465832504b20aa436e811506b314e40548321940e285208ac2d7022a1aac12c8811119621b4451861a85530b5c08a825910220c94427884d0f6220f43b3810f0152173c6498a150d760be417b89a9030e14ec2ed875718c21e946514049864a09641b2804912fa14e450a88410f622414054c2d715f901261b9872f00920d64192825905ae045405488a30a7202c450a823b940e09ea08ac4eb11b502a6355825905ae20442b0832501522854420884310761ec440687bf021e173c13d8c93022902a6355825905ae204436b85670a7614e42c7886d064226a2024c37300920d62031c8db0a7220e2024c373064a096416b804910821ec413d80b107ae2552024c6ab04b20b5c4088375064a285435d853b0a7214bc43688db114626a42ed85e718321d5c30a87a50db2213c42687b10ece173c3fa87dc8087011419286b300021aac12c804d0952010c39880490aba15842b4856500c6057c054823b09261644420883b0f621efc13d8c2505f108ee168890481531aac16b80a90b21057e24a8497180902a6355825905ae20442b083251082211c3d8874b021e1e0c469889b0c35018e1b2886711aa26044bf89050ea20b5c2948549142a21043d885cf030a28da024c4a90d56012415488cb0f0a1b72024c4a90d560b5c02488cb0dba21342c1883d1302125c2c8404984b20b5c1928365009226042978a1510821ec413d80a709be13d44bf8a7112f5012616b869b092e0d9446a8867064a0964024827b0b9e029c0c284bd0a9228da024c6ab0f5a2f4c306836510ce018c5e040438002011402680490ac2010c486856111c622ac43a86ab04b20b5c408861b06e60f5c4ac40438e5e02a40af89130ace15a42b083250d560964460888b0b1a2854420883b0f621efc53c82f905ee1b6c30b860f00c21d543d2877f047603d4021811103c2061c13f423b8006022c11d81e082bf0dcc1ac410f8032006c13f40a98ad2158439783250d56096416b8811021e057c65b884110761ec43df827b0b9e324c17c82f70152061c07a877f0f4629e436d86170c1e07820afc15f0d350c8665a8c19064208fc2f387b300ca191a0afc3730d56096416b8811092e15942b0855d064a0b945b6889510c6233446789570ea214a42a28549142a01544208843107607d43d8880d0f7e09ec2e781158152061c20a410f8d56096416b88110ac222cc43e88ed0c360dcc1eb895e809301140008049022a043c426883d102a2852087c001008a012408a888b0fee1aac36c86150dba0dd41bb8b15000201140248115074612a4192869104b21fec420883b108a1ec43df87631002205448688390eaa32d43f5879f0f821074087815e883b165423d847909f61234339850b0786107241cc07d00f2165240ac52f12191fee35582f5142a2be440a853b0a5e179c43a88e318311fde0268001008a012408a872f1225045616b81150d3513ce2978a14822b0e8c17a82e5022a213c42687b1107a173c6478814822b1aac5a489590a5e285442087b10b9e13d40c28aa5187901260008045092e0124279884d107a045434d47e580fa2fea08ac6ab057a325c1b98590821f010c12c8115021e09fc3eec2fb030e0782279c6ab16920d6664b869a8093125c022832504b20b5c024884f109a1ec441e827b142a029c3fb404980020114026872f09be1aac36c860d1692125c19282f507ae2eac4ab8aaf0cee20e42ec8b7f0d750116000804d008a24c4395891f06ca012449188fd04730b4c6454049808a24c4024855d0ac213cc4934049808a013400089310e56247c1b286ab18b50116000804d008a31bc35582590e561ca402482390fba0d9418d82d104860e943e787cd0f961ec43b38a7904f62c2c64982f90dba1b6c54f8111030e04ec2b086170c1e22ac471835914111f7664a897c84731aac12c89a9138622cc43e88ed130e1f742b084870a560d9418d884d0ece1e0417b8afb0a1607644ea84130be61752024c4fd00921f94427884d10aa1d9c3a5823911b2241211cc7b10d5609644d488b310fa261c1b2831b05a231fc1d2827b16160be417b8c930472022c0c38c8d13f91f9627e86ab04b2244c3f28569120a0d9418d82d104861b6c1d286170c1e1f3c3e687b10ece324c13d8b0b05f20bdc0458111030e29623f2c6ab0dba0aa61b289048093012442a874b0ff5012616b86ab00921f9455b86db0c1a21e43d882a90636322c58589a1030a32aa43cc7cf0ff7207c15447e586ca0aa6275897c80930b5c35580490dba2adc36d855d0552322c10b89a080931aac1b28bc1009215742b282a98ff625fa024c6d90c1a16b42d581b107e20f643f240458d5609642548049055222e444189c70ac201144c5836506360b4436e884f109a21543d887670e962c2c13d8c9305ee0be440f83a5030e03b407882391109011602482a9138e0004026891710f2213c3c387bb05ae) (ReplayFast.packedGroup 6 0xcbc36143218642173a3fdc6310ff527d631686ec93e7051c06d49d58ada2c52496c0d7057523ce354856d0db923be3958696826b147c23985d0826704cc09a86dc91cf1a04121832f1735238635d88d5907a1f32443c6a50d7522161a2829490fb19fc29986a30d7921e6121847b0c9121d63e6883d0965219e11b83a090c707b41c9831690bb0cbc1b58257057e213c42a87b10f761d2c13c829f037306e442dc32f0dfa0e9241cc2bf06be282a417c60f16b90de6340823b0d750cd60da85b2827b1a341bc82a1027a1b72154c3350551209e24b84c0902b1cac34a481186c631fa08bc3ab022e0e923ffc30103e11fee0f685d28fef0dac14f47f58d562d423f9c61d155d1fae34f84b28fc305440a583128fbb16ac2d8862703691f6e121882e8fb31a3c52647c1881a0c8c20847b587021c9437747b388d614923d1c5f70bea01523cfc68114251e161aa835700a91d7636786cd0b4204ac56a4759841e04841ad47558622081418b4159866605641d64369854208841b4875a8e73078c35889708daf1a9430dc1e312e1185e473800d00161f6230ac2e1056508861508221054516f63978a6a8b2312f425f812b153116365fc8a408b070034007802e8ad313b448345678c3a16b22a1c4f909c626e229dc3e70b3d140610785a089f713e44ce44ab82da07dc0f0449382de0632245c761108d12262ea85d30c5e10ca22fc2c311f910761698afc882b01f403d86488783181c50f416985b20b444c44131892a2a82097c497154101362da869280870134021894d1236250c097813102d21cbc49c84150aba15842b28941127e10743cd83c1108d107629485390ea224f220ac72f12720d94355894312361b7442a83c18e9623fc140c2dd189d05a6021894d12860a040b4435989b624fa0b4c043129a250c0978131009a1acc398817502d10c9e19382a98bce1aea0b4c6ab127605a436e884f0f760f5c49a825f0d360af415482a111fe06740668a5b127d0aa615e82e5095505a61b983d7126904be021894d128601344a5812f0e561ca44a38169050315742b08565128224fc24e8a11043f24ec0bac4f511fd05a648d893904860d9435589430dba21543a588ff02c30b740ae83aa825f010c4a58943129204bc274893c825f010c4a48943009a04bc626413b99aa1302097c12f0d8a2af2098c043183d04be1f2806310b5043e1b285bc808700044998043194e043a08ac7ff0b29043e4e9810f0f6a211c50a852917ea14e44d784971542038c4cf410f92660c9412c810f0b9e06145528a4e81c713d448c4043800201344f3804301c6274a087c115135d038e499872b131a1ca44f082430636043c07189af12661cac4c6831b04b20456054891881c724cc395898d0e522784121831b01c6043e3d787cd104d038e499872b131a0b4418d825904f6029c07186c505a20c6c6258b0a81c72da426189bd07ca136c4cf4005800a2462031c4950975012604480ce8087000448c8001000b00144f2402d892e151c25e400589ee274a000c259009a1aac000802d115a21dc47289290086274419280050e5e260c1b282d10092269403186dd153e1b6c656810f01c6210441d88470f621efc3a58b8705f20e9c09d88e102c1038e35588e505a20c944568a150d7614cc2ec845f0167312c2e7406385a20c9412c884f109a21543d8883d0ece1d2c5c38a1505f20e9c299853f02623182024c2d106ca0c943558259095201243ae84fd180a018c50a8841108e1ec43a5827b074e038c487404989520b441b288e510ee1aac36e884f109a1ec441e85cf0fe6061427e8c88800b00b402680010086274449488e510ee22b43558731139a012400289a501661b7454f86db0c2e243c087c32504b20b5c05487ad0f6a1efc42382f9142a04ec2998c5c8167269419288e510ee0964427884d0f6220f43b38a150d760be417b8cb90a6614fc2a085d90e861d5c3bf87a50b42061413f80ad095a03d4339805d008b05d41e04005982e00140af84a9064a1aac12c875d09fa30140318a15107a2a14022406384b214a42808b6905f2029c3ac405f8f6209ea002c4a9064a239443b86ab04b21b74427884d0f6220f43b38a150d7632e417c82f70bb217942ed81130a861d4c3ab80470a061db43d287db0ce605d40f0805f0b4206142e782d700090126000804d005a010c3988373008b0f5c4ad40439252239445686ab04b20bd43958729130627341b2831b05a22e043e787cd0f961ec43b38a7919262c2c17c82f70dba2a7c36d81870276087c504860f197d00b60218c5f0086011400086ab009a01244658927005a24b4397891f00c61b7455b855d124a23f416987830ea21f342948ca080c71cbc48f84a90d56304c613402d8d56232c4938497111e2174462825900c61b7455b8a9f0db615742b489250c2e2d5451e875f07f6030c1408677013e00b40b4826b034224741538739107a1ee2031c927092e2174462832504b2213c42687b1107a1d9c50a8af90d760be417b8cb90a5214ec2ec85db01d207643a987430eae24ac3c5877f0f4a174c547852508da018c07a80030116063413f4063825e01742c581e116d205b43f04049808600041b2891f06e60f5c48e4043808a0c9400086ab04b2013402180491196018c397810f022a14e450a883b0f7e29e417c86dd153e)))) (q (q (q (ReplayFast.packedGroup 6 0x34761a38a869a371a4424a885e96830dec1594a7389fa22345394491968212425b9cb4116e52e065a08b8096cb2d045b24b7f96822dfa2c6cb410b191e165a0878487832d041e047a396821e8a56acb4115a900765a0801c8ebb2d043ae4591968216422b9cb410ae532065a08c8095832d045604aa796822a9a51ccb4114712a665a08a98801b2d04006400b9682002a007cb41001d30065a08c00950f2d045434a7d968229f252bcb4114ad17be5a085ee95d72d045754a71968229c2301cb410c050d465a0835094b32d0452c474d96821d32240cb41090128de5a08a36806f2d0401b4039968200e21f4cb4107d101565a08054943b2d0450e4a3f968228fa500c315061e05245004d198c4a0fcc2d74d178c462b642d583f3155534565a085490a8a015247dcb41001e23ea689c6ed19560aea688cb41150e182a5bdcb41032e116c2d2844f16f5343e332865d06d60a82686c6810001342e25080d886832d041a04d09968228742e942ff96820d241a382ff00aa1d3421485228f2319fc37d8790995b2d0415b85b1195a16b25cccb990c81341e236849d0a4e29d428f8d0582463322681cd030e121c2c4e64d03939e1c3c4ee4d01812e03625dec151177933fe2d885ab046a06d267ec36b0dc133ee67d89e70d46272267dc69f0d52271a67cc5d50ba208c40f84cf781ba054a67ac4eb12051dce3b5877299e708bc0f84cf1968217f45cb875c99df2d041f28aa10b3e169444e845104220152676c2ed14c133ae23483cb086533a606a82ba97e3063c5f84ce78c721bca664c147199133962ed894499c703fc18a4ce1829a132a3c7c78f0f11337e19882410749337631486ea99b7034c0344b35829a0292153c37304be0a9a025c69f00961a3459a4cd9836616b266bcad108e9334e49b825f126933462218434999b05341cd4ccb809e156a664c09d0211331e49c893511fe24dc164835f0f05160e5a0800b0b05331629e89a50a6626fa65fc123089a156a65dc12706b532e60a78caa996f15fc31986ea996b18d43764cad829a0fa2655c23513d32d044f44ca996821604600800d00161f7c018802f0575329e0db8ca6883f1bec20f400184ea0002526c2c914992176346885c91ef0b0c47b45579682047c02a45538aa601442ab4ca78daa010a473c71111cd232e3528cb8883f1a9446540018daa00021e8c41f07a129363458a4c85031c1c140410f8e0e043a3c1c7130f0508e6341823899472abc6554c0785ea301a5c8c6ab172131863888c6096431a0c59044758d5611d23fbc68d0fed23de34788f685531a0415446c38d021b0a650c5ff0a750c9e3528326903f1c1c40f40a98d0602a2628c6ad18a1316e3528c5a993f189c5a848f38d1623ca3f5c6fd0fd52d263558b48808b07e40224c9d845a32a23ffc1810ffd282e0bc8a0a95cb2b9464b4c9b968218dc2408aab0b6127ce04e89f2992f2d04005800f001a20fa646c1ad125d2aae5a08aaa93d300344f4433f867e1b42645c373171d3226340832f165b0afc5964c87879212541294c8584de19da42ec68110b9320e3928a8a98ff125433b4c6d8022008262bc5b718ad3196352832506f1318e05882c304f5318618f87da98bf0f842604c5d831e05fc0e84c5b8d020c9435d4c5586d60a7a627c17f036931360f785d294eb127453a4c4787021bb2614c2570545309e00980208f2314e402541a38f22068a30ac2610c292b7e383856115bd30962508676983b1a0460e4c1f8326168260ec32f04ae09ea60cc5410d792ba611e8ae8982f29741d04c13816209da171c2e3172529262528a4897fb064c14a4ac98b6e00d416e8ac897f71a9418f86ba97ef030414a4a4d86d629325f6c4310a3d2fae1e4867697d3041c18a4be791aa0e9a5e9c1070a4929565d481b48143028452a43d18bea0f7c2e8847107a12f1e1268654978b0b9c34b4bab8e222ff25c4cccb05ed2e1e0f785d496f70a4c147812716f52e06131828f06830d041a1805496ff0994149828f0b421694093844f16f7084c02a45e58d721af42f283290e9d2dce1758036892311440958054891f123c2484b6d868e1b3a5b2c6d10d9a0d245384b51835616b257ec38b0ddd2be631c83890dd9233e3928a928fbf233c006800b001e1f7a577cb4d14d2053c06c47618ec2203a099c6db153e04cc10c8a089187262c4bb8b7312c5204e21385d48bd316b42d583f1036200ca023c047102617a23d9c4970f662a3a03ac8c3001a003c0058074853f095c15f829e95d30904518458d95d216323c2cae90f09160e574858287832ba41e047a395d21e8a56acae919050076574801c8ebb2ba43ae459195d216422b9cae90ae52b065748c9a93d32ba44f44aa795d22bba51ccae9147101ae574806a91bb2ba446e4a9995d22faa41bcae9106d01a65748068805f2ba4017484b95d2212a036cae900d900c65748030951b2ba45f3403395d200ca543cae916f529f65748ac08bdf2ba42f74a7195d22a9a301cae90c050d46574835094b32ba453e474d95d21d3251bcae9146d01565748054943b2ba450e4a3f95d228fa520c12b02460c4a50fc6a90ada1b624fecae913f9285e22084328fff08143ff4a1395d200c401985b0907f2ba441f4a0b840607c2501cae9006200cc035806d0c7616ca500c123021527f633a8be68d87) (ReplayFast.packedGroup 6 0x29246c5851e97a712945e94d7592ea275c4f189dd1aea2522594c267165136666cc89ad0d06252a6ccc6810cfe24f26c7c97913ce25346c78c5a9b2f10246b889e49a7f18ec64b46ff9a7e279c4f186ff13bd36564bb89e70002252a6c9c441078e094a0fdc1fb052936464ba894904b20be26c7c9db0bb627826c6c25906360be21cdc0730735362e5b383c700d936264b282c5129935ce6b984749b0f0f141284d4f9a9e261c38989cc93df139c4d942cb8596258415f898885970b2c4f74d858a3e360e25184a500d936066c086ab0d4e25ca6c0c9790d5e276a6bfc4091afe279269fcd3f13ca1be44ee4d6d813235b26bfc68b137135f64ef898b0e3627426bdc4a3094a01aa6adcd5b13ce277c38189d09a7f1bdc69f4d779aee35e633c8681129135de4f1867d129535d62ed8c5a9ae730bc1404d7188121a344b0418383d6060a6b1c393072a00326acc6f91ab1355e6ab8d629adf22fc35589769ac7358c4f34d6d823e04226b5c9ed133626e426d89ce9acb35844f28d6513cd35a64a186fb12992b1e12c8ac6844b0e1c1124d67893a13226b2c70b13a5358e34f86a713b135866b18d6113c5358e37b870113a1358637d89ce9abf279c4dd856513a135764f089b70aca27326adcd5b13c21bec4e64d5b8df21c3c4e94d5993c21bf44c34d578d3e1a844ed4d55937215944e74d4f8e221c3c4c14c019802353c48484df1349353e2698ce389b2243a600c9b313422fb6275890a9717340c4ef89e30e2a274254cc8f7137127f607f81270629221602a842915311f7e1a08ce2854f1a34153437189462fb21b7c36f06e228223d9c24d03a91a2613188848d0b125c3d98b670a491026204868918022e2c34289650fbe353c4aa8b4d13f9354e31686f28fbf15fc2c087de9aa319dc13282670065353e27889009a8f063c51a4c018d1210245c5868512ca18e46004233846616b2514c0ed145134ee1fa85ae995316046544d13969a29a42c0857f0b0532a62bf89e898032abc4fec95309f22402496c46f0b55216e136826b1425102620488648dd3052c1348317177a08140f9440988121a2410dc21b0b0215fc37486e70dc6325c15dc5810afe216c0d982bb04d6350c2d942bb83660aec49684c717dd216e136800b036633a2374c21b0afe160437480d504da002c1cb8d128dd3086c2bf85810dd21bb41cb8c968dd3086c2bf85810c721ba46008ca910b627f210dcd3b0436353a69dc0111a76351c1cb83991559351e69d826d0de616a4674421b9a8e1bcc673834d145a350c268821b0cea00c415d4d47872e0e64372885b155a325c0368d47056216ca6a7c6ef0dd60e641a683e9099d353613580689a9712fc44e80209a930fc44fd4d47801e0fdc10d4d45835a296a6a1c3fb00650d3606b834c925b1a1c15d8ce9069a3514017456989e215a2343c399125910263428687137a102424a8d409a730cbc1d34d35995616c2699c3fd070a0e0c69c44098d0a1a1c4de8d4308120354534899f09f22462204c6850d0e26f469a84cd1a6a1a1434389bd1a86246406b8d470f9216c40d981ad13d200dc2048d329a8f2c3c69ac6850d0e26f469a89189a8b0fec2d94d438d0a35064d784f112310dee1bd83109a7f1c244f04409969a11942044d3d88e6054411b800c9a77035425084d09a7300345564d378c6218bc2c14d3587ea34ce27c899e8ca71964329820d02c91e2e3c587529a63160406b839900de28b42d4821b09a212840344cc18c461c9c3784bd9886233e2556c3fb07fa002c019485b8362003431b8bd8802f003c005800d002d1e3e0d98ac109a117b618f87830f9a20f453941d383aa074c104819a8777118c128434d8c6e18e42c142258e6a1baa10dcc01093e13420b5c3910de504ce0b5821b03ee04ca08ecaad0b29020e228872b01060eec0928055040e0474189408388a2083402a812314820c44112826f010617b40f9434b835a0ada0fdc34d069601520d0c497151e147c07f842900a904ce0d0878f0319046619786fd0d3e1f3c420884f10b60e9c0f284b303f604cc08c8cc09a5f175c4148c9c9a5b2aa413c4d2b85ce00da525c3471495349e173869a89e71c4c2794d258e3634922c6c18f0b49107e24a8d1b1372126c24c80170cea107c1ae836506e625fc4ab82e503620aca00ec72b0039107e24a84970906107c4bf858d13760c7c6934d298bea16ac2d68ceb02fa175a693c6d513621ac417a88df114e21c44d98c050a5e1b74426883d0ece1e0453986bf0a1619942ec841305ee076457d85d5136916362c684951a361a6c4dc4d25848605822c6c495083e25fc68d89b9092e26c42c6893f05c20bac4858957124a26cc56f88550e9605845928243136d163624a841f12fe125c18d82bd0daa26c435889b3180a1b7442a874b021e242a20fc4951366125424b89b10d62346c4dc849b0932005c33a85610dba213441e8d271376107c49f82e91a4a125468d89b905d219d42c64d27892a346c40a89b8984316b461085b08b1b0c642c68495092e26c4358849b0932005c29786bf0bb20f9c0c985a69a4b064c1474bf38c721bb225ac4b506aa0d5c5f944b58cea0a5469184b507821b4a691c675017a0a520c8c1910b410cee19e833b00a90d261a4834700a9348636886cd06920f0268fc41714612fce02a83c117e5)) (q (ReplayFast.packedGroup 6 0x373e12c8dce9b4336841b84ac78d4a2b1a688c4511a21308e3468c22958306cc560469388121a4a5e0c2f51781384e1d18e7e9bd3151c72147198e32384a165c2750595356636a8d5886070c0c6f44d6f8daa35ba50bc3c7142d124610984909d2b01e403d83ac9d2717cc2d041e181160782748c99512f624ec40f89069cf717cc2cf8e7b0b413a3e2f985410b413a362518a349d1725fc38389b2847308e449f4ba397462682744c9a50df626ba70dc49d099617ac33b85a1013e05ec70d4e8798ce274a742c4450b3d2dfe0c98b7e9d0711342cf4e819b2620ca73fce73059223fa320c5d90c8139f60c98a349cf7364c73ccdd9141617520a1c39b0de502060a180809cef24141af89009ceb376c4aa897d12120b244d289a112fa255448487830f6e397612f82c91cb939ce15f82c3120939c64be8ddb1ce2255202fc05f0231030604c811f018139c61648782847325b44d089b312fe242c38d82389cdf26bc4d2870712f90b0616082d71201208e411829e9cdb145c15c4e6b92ee26b44f389d1122e262c4a58dcb047139a60918b5a97332e6435c4e67934a1c3c4d44e6582ee00c238cc7170e322732709ce131305398e303854b0d9934164b1870b12b5145e28f8d050a4d079e3a685170bf6079a730c7c31b1923ee1c4838b11f5397e23684348857272c0ae8910873701c41cd410980e2004c21581090a4d39761af87d89cb7256c4aa8e5989d62402683c4711a0d391e1018a2a9c6b10c41b88e3517b138ee21788289c670e540348dc9894a38ea6b6c4430a4d2a3e3528e32904f2a3c6b68826997b10bc72346218bde18825fdc31f0d4a20f43b38bfb05ee176465e4b0d9b92003c5864da7872628e403548879b4e221a09ac4310269395e2bb86ea9cab052c4134e53943a1534728ca3f0da1393e25e8e4319aa1a1227bc4f709e22692726c1e917d1392e083806c9c9310c40354bcd81fe2f343ef4e4790520682722c26f062908be11783108c2f003c30b4e43892e12ea720c97104b2250a71fc9910aca26525ecc01517b1389e2188828966b09c47138b35001538f63ef84290ba91f8e07f85268fbf098c3ef8054821f0b74087447d8fc611f251cc26f147138ee1388e268b2b0df41bf88fa88fb282423e81570b29068668a81a09c7301e403d83aa98331e14369461b8d56186a19bc337183138de05d88268a8315040cc874d1485150610785f303261e142148cf88a7f150429f874e9c6b149c09187a288471ebc41e8c5b0b9e1764211413b9c62345409d4e33864a096417b437b84d20dea718cd15151d38be2bd8cdc9c5b0c242158526868f0d1c3a64be984e22fa2715cac503321d32569cad30db538a625185210a3e03fc21280549c4f041c52487550622149c68a812b0886156a1f6c3ed00d923ee00588fa9c4b128c25280688c4310bc31085d0999710ac0074bb580a6332a2b4c5691769388e6d68bf69c432a7418a822f03e5387e251800f020a149a5e0cbc11949146633a85190ea938764d2847b131d386e019802f099d338e67189b29c33269470bcdb1131d385619d83129c271c544c34e11845a08c42d94e0f85d20a3a2bac5750af2003a706c4730c7536966d289e713a61c4c4c641358946166c09a8dd9001d382e3918b6e82c709bc0b14e0384de380a16ac2d50d2538264ae836b1309381e08283169c0b0d1c3694a0384de280a5dbc32f176d069633a81a49c0707bc18b41a5801a06940c14e018a3a0c5a0c1c1830019161e03985869bff257c48e88a512a137f624b814b0d0a2d9c0388d6c9bf71a040214d7d9a9e35f24f7c4d5132227bc4d04cd78cea14942cd8b5a8f37335c3cd4df98f362b443fa4937917e1af46d38979126e1fac4b34df78d7a369c4b8893716ee259a6f1cda71bc624da6fac85b0ced37ce4f48583057137c62ed8642813b02740174ce599ca251a652cca512f12a0e24e8a829bdf25dc4b8853912d537b61b589669aab35544f24deb828e134209ac42f026937a60908b5a9bcf0bdc178c13901e9073e01c82f1039d37964848923187e25f20f0c2fb05f208740f04dcf8d4a373a6f1c32f12cd3786066890e9bb7376c4aa4ddf992e2fbc41f4ddd812e00ba6edc35f12f937662e882310ba9040e08180689a9b09b46a64dd798b6250a6eac46d16cd374e4b3836b129d37466b2804298e731cc17b4dcf864a0bea669c4cd012e2a320f3c1e70ba9052e28f814b0a492dae5b58cd292e726d44e58973156d052e0a58d6c9b9b25dc1b989629b9725dc1b2898a92e725cc1b289849b93002c0844dc792ee27444c5894b0faa245a6e2ccc71285370624b8b551b8213326cfcd9f0a4d370e0f485d49b8315d42c14da382a2368a6dfc67704e209bc5464dbb9b7627444f18719131536f64dd894b12c623dc48b4dbb9b76262438989ce9b771c2c38689829b7315dc6b34d9d84c636726dbc14d0b0536d64ae85db12bd36862518013086236821a8c72b06a127864f08db3139a1c144c14db38e061c1c4c349e193a6278438d898c9b6313d44844c7198e2274a6d7c96b135e000449e4dad825204ac14a4dab939e277438d89889b5326a44d2871b12f9369e192831f127136966d289d10e0e262a6d2c6fd0df6260a6d0cda10a4d368e038814916ce149a6d0c123029204226cfc3090ced36761a082949b37) (ReplayFast.packedGroup 6 0x321403640858c5e2882036c083010a360c0b286771c5a01b21dacd6d16790216041808504960dfc1f643b393f23a6a1adc4a305ff129450941e7820a385403484a503cd092e28c8aab07d216b20f3c9f90a42149c5ee84430862156c509812904e206961178b34810b020c042826f0cee069412585ad155604140f3424b846e18ea0f3c083010a09bc33b81a502fa0c541a4854b1d99069613782ff03ce07bc369831501fe2872042c08502cb12941388676810b284c25186770bde0c242a685270a360f2c74040838106059424e8add190a021469a416581060d1c6e481a500e201cc3128a0315ca16ac1fc846300da09bc0d3817d17520c5c07f81650e5e19641d9869682cb059453e8b58834b0d1c6e4835b0e5e02141378af3001a04141888a6b0d2e0ed467b40858e5e0d1c6e481a51426128c2f78bb50492146400783f10496189c042435b868e372469a826f15e63614006861d020a1d54188831702fa0d6c028812b079d0d6e1ad86158c2a03740b381529a6b0d1c6e481a51426128c2f780310796387c293862701fe16b42ad822708a2112432b45ef8a3e14840828519079600ca0d2cdc91d7634d430e85ef192e20fc07f8d7b14fd00c61a38bb50b6216ac01886271956128c0f9810513f22f741894083834a300424e80831b923b1a507c3f9141d020e0418ecf8e562a4a19fc72b067d3b26007800d005d3b1e33b826f1a861322755ce131b1534d66e48ebb0ff6003c00680331a693a062d885ab046a18ea6efc1ab0b6134d669a8dde9c9b0fc46324e078c1e269a302c60513a5362e1b58b1c9b0b16b40d7817d1c0e325a6b3c54b06921d342a68a1d03d2393228dca1d168d14662d88cab0b55101e12889ff1d8d06960d2849d190a19dc1388d431acd06960d283ed8e621a520d2c1a500e201cc5018e530a360fcc57284671b0a14642038a4907c60fb41a48ba89b0b3aa40d38d848a3701cc28d85191b15394e23684690b5514662a5874d069214645998a549b17292428f84a31cca3a32501c5ad08e216c228dce431d52360c52485210a3e03fc2178d8b1d7d069674081a5140638ac28d4a039ca61d34108851907b6280c33b4e539d9a03fc1e0859f1d561b4a28dce530be63a4c76486c9104a146c2ea41a59d523b24766810501fe34fc1e081a50b3e32146cd4ec98be6290c2cf8eab87c60d22740cec91d9e3aac7158e809d9f152c3a68519166608441298d8718c93aae5248ecd01fe0f042d0859f1d56361c73285b09d9b148c1e78ecb88823a12740c5f31d263a042cf4ec99c863aa45248ec71c5218247554ec784a200c42d84e979c263a5a762c22f17d209bc03541a580de01cc6bd818f0349304612b8c109d4725fc26c890495873a7c75143ed87da0f6c03649f384e22b0a105c69f0dba2b443d4420193e60c5a0b2c1650402082c1874ec3819a24125afc6fd16bd3b0600a8c449d7f08442cf844500a92b4e34f8ad298c7095c63142118b4a08442cf4ebd84ae0afc67e4ebb9c2a04146e48e0300d1385603780711b4d2d961c086ee90f721ec45888e914612c86228860a805f00cc01784d094e30b0c590424980e201bc08280691c3e07cc2218e1481071cac041833e83ab09240d481d4845f08bc18a43478e520d1c5b2854d14e136c606b8582888f111c4c784eb120d111e2738db0881f103c2068447017d3ae61508c231bd910764b889a51306243c4a1831b08393ade4be89090592255275ac97d160624f2759c9e903a53ac60f9831299a3149c668852096070afc5814eaf832a168a756c4690a4d3aae2cf86d307be0d22754c54d0e9a0f04753c1950b413a9611581d49d47084c1ad4e539ca60d1a726c51b1b852c7658e86da99fb08ec35e4c17885e360c2924bcd9b4a1b6434f8bcc81a30e3c0688a96979b36944c58cfd12c5292e1318345179a3934525803100d601a40178c16979b1d3456285f9179938ce2be8e329d4317fc5cb4e9f80a2013c3054e9d809e066451b4b7b85d62dea3efc5f50fbd38ae2f98e2b0b41146e28d83129cc71d540f94d5f86ce08f41d54cfd93ce357c67e4cbb8afa0e54377458f865e1c6c1d687cd0fa220f403286c30b1e191a2b9c71d0ae6398c1a443478d9a0d1c3674863997609c408388629b4f10c470f4cbb8c6a07b46d384310bad02961388bbd0eaa32ec05247e38dba1b641ae860d1471188621787e30c413a6e03781050a42149c2218bdd176a156c18a8129166a3a6c21a801503e53a6e21881ef00d13a6635286ab13cd021632c80850ca932d61c48cb49d17002c0078e8a8c571c8c31586ec8f8f002c007800d0f8d3a5e16989009d1700343f64e7f9d1626f2710c97d0e262692631c68318c5179619385e48bdb0bd42f64a0384e2280a5dbc711176d0aee1cb82ba8d9705443654083810611fa46cc70511b133a61368ce8950b1a3454245e58d4a17925e6cbcd00a92cd60838b348bdb1c4c2f64823857e208a6b9c6fb1ae52ce63558b3885ab102416a4bb78d422eda6fcc2631c4137466bb8dd08f371bf46fc46e98dfa1e6a15dc63905751b2e03786e881071b2c0414c578e06315a653c275194d1076341841c87db360c1f643378d020cda6fec4b91bf9060e13781829c8700546a34cdf8e22337a632c01519fd30d612c8c64809b10240264aa7954e30d26d3c6351b4d))) (q (q (ReplayFast.packedGroup 6 0x8459185470f69171633685c48f6b125c2bb85210a3e1a74524810519961ed2586c62d0dd6354c0108d150a8e38ec59a87350716325a373ce5316ce167c74f8ebe866b01c4373422580422cd424b86f3044a0cd46278b0d16b63ab42d94ba193be24c458b898a96a300540bd8e5f088a169a59bc4970a3e01cc0378b67104d0cd6038814907323344293801507960cd259ac63919ce1bac1c4873492a725ec4a987db1241283e4ad8b75130520fe6eb8970906f283c00747b58cee15ce1378a12880f00846b5439387c20ae6642813b0ced0ab624b8c850b3e084433b8d111c5204ee1388a1281b3125c2a384c08043008424b8cee8043125c0108577147a2d541fe83fb0276052c33b8d53013e0e7c15680d88297145c21a8cd100a2332209dc57716aa0fec1fe8497190a101c0418a8c80431ed409d80210c5a101c15c857b0296361c2d542b98c5a354c0a18da10571052e0108407092e19dc316857b0afa20dc1c98c970982052c04d8e48880f125c33b862d190a218c1388b35107e2cdc6d3402182761ed424b869b0cee00842b983e1167a050c6688d870c2a028c2d8806f080e313a59ec57b0afa18522b9c4970422169468a828302f6130404d82728043125c33b8c850ae627e41388a1307c208442d2859f188a34540e384c115b23a7c0104b27835616ba45dc15b074d1b9e379814919a2149c182c3cb0b550ae612885aa828718dc0a1426d8e461a5a11dc6230609083612b832f047506a668a83e11ca904ee24b8b2f02760b841ec8a6b142504ee24b8b2f00722c9c1ec8a130d2e0f8462281a90275075e16888fc827704ec0ca81d7041a168a09dc497027506a62bd857d0dce37cc0d482b9056609b445d4b378af615f400746c3865e3af211dc23b0d852cd62bd863319792bf67598cab1d492bce24b814b097928665b58841108e1ec43a58a191b891ede15087b71a7129ae1f08d4a94330cbc13c47b58e4a1ed44f9c57b144d1ed63928af90f6a01d430b800b001a003c0198dc109be005a46ec68119f922161f08c448f6b1c942be8afc8eab099c33b46cb8c622d4230ac2510a31147651a8c450046014c1294463835a0b9c6568b928843394c1e58518879f3a8c4be43478c62175a1a1c069068e01c42be8395020a32ec3da8d530e3a3724210826f0cee0c4418b849d079e05f41a18614884304141ca857d00de01c47198aab0946098c29083cf176a3ac21d9c0170c2e134c7454393802a0034128863917dd0d1e03483470af610841d9800b07261472210c26f001a358c31c8d84876701a41a3857b14260d6c28c89f9001e12041e283b30b5901ae31c8ba100d50d1e034869d068e01a434e8011094a041c524800b0a4e18dc217842114ce118a34ec39319cd0d1e1a38069001a18dc5018e530de62b940bb8e8d1b3d146e4d28de513510d1e0348a13038a092c673800e838b18dc1fc85aa82cb0e4c6b1800f0ea905163dd8b02810b2bcc006406980622d8c0368069020a05440428e031c4a01b401880691666054408280851c0628640a285790cee09c446e84310b3605941e285a50b3e31143d1849105da29041dc85cb038905965d88c64814b1a7c59b86d8810b01b4034815117d201bc038863b04de3612034c06d00d2029425184a5093a2374042858a814b01b42f785190b160fec6df406980da17bc69f824b046201a433a8e0080d3321403685ef049634fc11889f3166900c6036855d00d20d1c2f78031002a09bc579800d0af204140a8814f177a0c5c7018d85145a0c640bc817d0c1a16c412880a51d420d02052cd99186e2e346ab8da5179a213441e8c3b167e1aea018c06d00d217bc1a3835b13f200c430e8c77076a221407f81650af202945ed8a1282cb092c5358c96806301a41ad89f9068e01b40b2806f020a029450980310796166c5da8bdd03e61f82018c06d00d20594037810502a21b2c1a3835b13f202942f785ab0b6200c40da852518fa146a0b2c35b13f217bc12581651426002c28ec23113e505962f78519001e0f1464f8c4480d301b434e806904de19dc28e8b3d00de0544701863b1b0901a60b2806d00d2128c24e88dc80d30fb40b2869d00da2ea4082815100d22fa46b38a9a97d301b434e8ba90af205940348e8117b70fc44f74ba980da059459a4b598c7616b259ec00d03d6092c18b4b358b16350c28c40a5829e05440524aab9cc60c5a535c63103da175c4f9843100651d560058a12845708ac11385ac846308b411885ac8d3b01b42f7c4731259156e70389a8876b07a42f885d2876706ac62241e79332183c4cb4083820e0ed4524406d80da020c0f3801515e60ecc038862515ba280c57285ab03620eec1d0872f0cb20ebc34e43b38bde01b40f3826f002a0d1c041824b06fe04141d9849d0eaa29ac1288ea11d9a064c2ad81291b3929ae13785b102ee05f418a8343146d1d560f3808300da0d1c137824b06fe04142f783cf062a05e40be85ad0b42193434a43cf97ba0f3c310c05117b517be0f3806d0c3a07bc2f585d283cf01b41ad81e70c4a394c2d5852707f2392a0f3c06d068e020c125837f071e04140f383b31b46149c1388069079616ac63285b10a3716942cf81c70c9a1a5a0f3c34703ce360c31041e784960dfc0f34463976a156c0f9812b17d101b6036849d18010216217808480db) (ReplayFast.packedGroup 6 0x19944ac89b111223ae23a8cabf126e1d441fd8937166a2c844f747518b561d443ee4b51890a2e7259ac3db07e22d4c3ee4b21926e3a7465083e109322c4644e805496072f045c7410f922e24c44c5810f12ed24de5098897126e3002577c5ab0c4a146249bca1309421d52431c31f0d7d0a9e3468b21109e1eec15282a71bd91d46588864d08b50516565836b028a213a069c69f16d6218c2ae8a3d01862bbc49b852916d21d4405380d31646259e4ad856112b1034e0698a8912cd2bbe4208b03108d218e34f8495166a029c25e85291bee218c423868d0e962bba59ec9e713a2245c4b1894b131625dc591881e966f053c2644b3596d635bc59a87cf16461ec449a89511892253a59acd6f15de1a345c1884f0f62259c6e58dc692cf2dac6e2827b065e0c944b34b238f9629e43e787bb0d1a2e0c62c8eb896071eec3a580d396061a3457740978d2a1c7434d82e7012e00e453d872b164a125459183e707c22cdc5b48b35147a133423780d3032a063c02a80b91519034e1f084951d26168463e83c10c12034c05c86770b122a3462e806f03352cde54386c51d4d2cd66ee8d01031e15a40d3806f1d262d62591c69500c62a1c3628eae95df2bbc4ad4b0396d62c0a590cb911ba61b6a581c7d71d722bbe49a890112a2207c4a747d79286260c4ad836b16051c4635386a91381072e61787d481a700b42a387d6812f2bbc5348b4d012e034c016858917fe11cc0e58d3a841b0afc388820c961b05dc610457384e215ca57cc3e50986029c2d2818504ed2bc666289c713a214ac4d64add888e2654277890e80bf0cbc02f4aad9ca610d253acabb13f60e141f4440b87e20f6c2054a5380aa0f045cb45858b0a00842c54485890e12144d847c9949e0f94552889d0326126424d87c894370f8444e49f385d22fe2443c34f0e561b3a43ac6f50d2921ae59289e090c72e0c5688936904f19d463c41b9865e090c388887507490466197868106d61fac08c88470f621eec3a5827903721fda39ac68b05a60dac526862b8f760462300c94f18b624d22f8c17f0cea280c2d686310b92166c00645839c8e2f622bbccef127513de677899e87df00846a042ad8be221ac32a41418332168207cce9f0b41020e0ca8a3680d70e44377402f8c721baa010c02f0dea00844fa862d14a61baa010c02f0dea0084300849d0aee1bac37782370282020c6838e2f06860e04156402f804201ac1f7802f068603e46a9862d0dd61c942d584f70c563334300849d099513de1f9858281f301ac0178021047613dc1a186e70c02127433b851f0a4e03e47344601804230022f2c9ad12d625544d48923063e318446a86be8b0700840e28a030b0628d41ec8e6481f3008427b86e700d6147c2938bb5164203e474180548b0700841a189f302871c940a1457d9bfe24d229fc35f057e0a7227bcb2b005d12063b38d8c805f0084017800888d3180432b402f9436127403584c9005e0ff450d431d9d6a2552124c4f7121213a44874117822e282210dcddb0d5d00be03583ef143600bc24e808319c2354a0a5c2990435050624e814d029211a453a402f943601ac017814a8107002c764402f943612741f7806b010600bc18e8a1b00d60fbc24e8083005e0504010857d090204146688521002a2ed4124402f872a358c007802e863b01ac1f78a1b0282120408286ef093a148436285271baa334418e86c90626080c2d344818b06120453a4327864e14fc2f2471982fa06d2357c9a512fa24f43ea89088c57354c3168399192d171e07a82fa8afb1bcc37786230e6915ee0c9835a83670c6c12c86af06c207745c488a4822f045c0d9423f8bbe08fc3214569834e280a1f7c63900d608cc67343b392e2256c1af89828297127401085691b72132c1f7814a863b1d3471441b39c722ba4517831d074901ae01085770af615f41d98577004206cc43186350b8e294c31589f50e4a1c74365871915ba27bc4138c3b00d619fc11884a50ba61d542ec8887108e1d2c55684d312fe255c4db8c6112492ab64c18aad13992b7631a8cd8955b256c494825f06be31845fd87cc8e3306cc31a8cd90042171c0d98a5313ea1c94431871d0aee1c62529c57d0af6092a0d9c1b30b8e1c9457c406b8c722bc403541b383662dc42e34a1b804227aa38cc96b1cea26b20d9c5c70c721c642d681b3035621ca413c97109a625b238cc0210c720d0c2be857b0aee1c642d5824b167a361c5f984a30842167c108871d0cee3a7c5908cd68f6b283c4b847198b5a06bc28c8d7b07e23542336ce1d135117ee03780730496354a234c4690a4d089604d8a128043008411285fb169a217a234c469079633422fdc0210b8f15dc42f45c58b8a171a2a2c5470bf63812178c2f105f5145e4438407991e173a19ac3c100aa140436942ad8e3236aa112c4070aee08946a982ad1b42386c20382250aee2c346a98497143614840a4824a855b18b42bb869d197a294c64b4225880e15dc24b82250c46050456e8335049508962038577092e089415685450a8e1b9c28b84ca8a8b125c33b851f0a4237545a880a3104e350c6f542ad892e19dc2bb8c8504e200bc1f082ac844b125c33b84070aee00840a08e570cda1ed42a485450a8e089459a87350b5a069c1c58aad0b551ed60a084970aee147c2908b370292394c64b466d8aee)) (q (ReplayFast.packedGroup 6 0x23541d6482d8b3e168473c88250ffb285c23685d28fcf167c39c8a17170d1eb6642839318891d1e50185b11842361c76045e9802a004473285a088e3004458785e908e218ea101c07104051d0642087470d251ce62e9846d0ba911162e985d7088a10ca394cc1115951286250849f142511de37586ed16de054400543bf865e304a138c3fd0bde2d5210bc91913a6137c4de40c98e3a26942b089ae818f09c461240078686154c05d8c7b18020d0c2a986950e3a2fd406484771306274c003890f05a6085c063884f0f762b74693896704ae20b43fb42178d1a349c4ad40c7819211dc1a1855317ea1a5437a871d1802001c487898309de274c4df8739132a349c4b3836b042e1b6a003c0c9068611dc4df84870aa61a5438e89d30e52273439c8bf5130621dc45686830dea14a448780b11a4e256c12b868d028a2b2c51180c7109e21343f387ad0ce61e042588a7102de142c27783bf000d11de06483430aa61a543948c3b08ee11e6275891288ef0d0c294855317ea1a5460080c90e3a319c23b86f509d6241424384eb111621643548683098a1a6c69382bd1cb611e412b868d028a213c4268b1f0ce61e040b9850b0a1a0f0c09b80910e82033a23ccacb1cb111de2b08c68819326941a189a30aa61a5438e89af0e5226a45fa897d0dea14a43fe890905a626940ae85610d5221b446d88a317ca11e423b8d2712aa1a341b58adf028a2154064874b17be2ffc1d547fd8686268c4be87fd14f22b7c693895487430c541878149074131be269897e989309bc4018676987731a44df4ab195622fcc0b2c39502c92fce55886ef17e630de2c0800a97ff0cb45744bfb91fe250c5fcc4f51275288e382836b0d1a29e451186db103a0a7a5fac3431d9e154a025c6fb0ac2012a5f8c4bd18f22fbe05c8a1294e3095c5384a4986e229245094beb87c2169253fc4a314fd2bf60f78e4483a7074c0378afc93db126c24c8a1307ca1632263c4cd098e132244bccc313da245444b849b09321254509854303262a944cd489793da24546618cef1336225c2a14be9892a225a4f6ccc317d233bc44b89ec966f16842cf819907ce015244bc677112e2cda5f4c49b0932125450989ed03262a925eec9190c1e24425e6c5ef0a312cde59b8bcc8b93111467585c897b715844d2437f86fe0c3a5ecc37f00152f4e2d68a030c752f3633a82651a8613325cecc090db12e6630789dc8b9317242d54b4d835a159a59ec9ab0a662712312c6270c4a002a594c9b71226137c4e64a8d8afe16041fa8b270015292e0ce8b1c940305dc0da49fb8d561ac41f4c98d0042260215bcc9d0bad09ae55d826b035a27ec1f4814d056e0fec6a649e99a2a39523f6c029005630a444a42238db2088c36e47c788f61c3c2978b988e6b17cc370c6cd0b3e1b7e226875c87330e64005468987361bb423986ee8ccf113c25d420380e60e8205dc20304c6309405d44d985c20a4205dcc0104060d1424d80bb1652066454384bc894f137c48c40758406004c00880750e3a1cac0348497087229245e98e37149631f2240c4df1221080e26c8203158a18242f9834504c612041a180c1062a37e400a819302fa28d433b8a5b094d136613184810d12064c5098677093e3002240c203158a0f0405e86890b3a130a101c0750e3a098c1a286c5087228042408a8704062e742d144819c4605e45098beb0b3d10e62a3806882ab1b8433386de827f0fd45a680cb97fe103a03ac263068a1b3c3688a65078218240918dad032637e2019cc21079a16c200fc56108e9005e35880ef02aa0d8c2b780cb090204fa007c2570e69001e21c8006801b1a041b582bf04ae017a005c01f0f8e1364007800d001600cc00b84e300e900ce24a8a8c803f1364006800f001600cc00f83e508191366006800f00161fb44f4801709b201d24f4c9e90f8e13bc03a49e993d2296a535c04f03d2342204dc09b18de274204dc09b07da29a65ec869a813729ec34a87310d360bbc15e891712c633b4175898b12962f0424a869501362dc44e886f5097a279c59e8bcd0f0e1a345348b4d018615740a2409b97b20bac67682bd16e22cf424a86771b7e026c5354b3d93ce36944b1894b04ae35bc59e4bc1978227425ecc10f16c60bba5e6ccfb1aae345430e83b4978326ec5dac4df122d145e3d88517126f043c1f645179b3237bc6d28e6b0a7224dc75b893d0f9a20f428b48c3918625dc12f8962898f131c0a78518966f098413283ff1a862cda5d4c037082109ae4fd83fb035a280c55d8ce9142609ac5168bf11b612e7622682951b5a12e42aa4b9792da137c4814b9189320f8426084910b4d2e3e471802111f12e262b2855f12ca00844ac4b83892a2da425f83e70ab12d9e2d583fb155e328c0bb81c70a392d6e18c80a496b3077417b442b885626125a9c98312b6243c72e897096a32fd44f34b35936626ec29789b0964329e456f47dd878a1f724f7c4eb135924de29c8e711211224618a830f0292219a3e4c35d061e1d42242cb51090a26823a8cca51782374a0afc95906d62602087c6950ea2064c2d085ff0bd617f42ec8b7f05c20af451b82651b5a298c37a87230c9a355c2d6819d021e328c05e8b68821f36b45bd8b8d180202f43e484bd052a367424b815f06322e0c427884d10aa1eec41e874b0f6a043c35f87a90a5e) (ReplayFast.packedGroup 6 0x51203ac0750a8e25b221cc6ad0042355c6c0843901760d0c4b6c4971c9d1ab63568b2b12d9120624089b4944f1bbc513802f14d70e54005496d97c625b44ec49db862a08bc0f947119a422a1c3048b6c8d5b1c444ed86ad1391046612b82d10d1a0462532c49514a7111c56e89a4947713ac49e4a118cea118a0ebca11120a075c47f4a1194220b5c169891e942324e416e891a8eb31d6418b496f8afe33724b6c6ad138d221e4be8833992a260a3e3c6a30f8d1fe6319863500150f7e2f980c71d260f7c3da84950d3619dc141817b044a15cc016882c8f6b17cc2cf8e931cf6364c05d883287bf17cc2cf8e9307c20f7c1e38e7b0176221a229c95b1286095c10d841d15121ed210dce131ce624e2063c0970436031c2298a131c86127e0d38a5a88a7086c22d8097000e2c9424f83fb0b561a0c59985b11bbe114c3fc445b8e3a2ac2229c45b0be60f7c57a8e8508a51fe64b6863b00e21fe210dcecf012e086c2d885ab1bbe27fc25086831cf625ba10dca1107fa16b41fa8039164a074c17382bd012e0fec51a8197030a2b74040897d127a36a44b5831b04362aa45854a1187ea025c1fd8a351383071c34d496f964a13244b6cca91c19099e13082671a8633fa4aec4191a3d21e64c6868b12fd072e3a8896d1366242c73f893f12fe255c0e58aca8eeb02044b58e6f00851c164c0836512dd10d6292852108d628ec21a46df8dda0544375465592ba26144e58adf138108d636f86cc844f08d411386548d070fd45088473098d133e34a83f50e621b8c34d84cf069a0bba33dc725188d17e61c5800a8bcb302c48d45df8c1e2ce22eec365003e30bc0b0453d84ca14f208bc35f0f7a1eec03287cf160a2c042ee81168103020466140c5818a245205bcdc314d611b450b4081816e020434188ff016e020434184eb1285154e49f8c0f0aca00844a640b78aa6300405b863d081f1a6c5b984668197032c20784c9099e01c468544678eca0fd45578467081d154e56e80808a2f0f7c02a45019cf2394c50b440b8e0a1fd205bc0b7139a02dc23c8080816f020433f867b081602dc4f144718d9a1dd4367440b964a330a19cc2650513099c50942538cc2197c2ef81db0b850506348889681a318240a04081849226ac04089a9016e26ac0408b251351020606889af135602045958d98810326ac040896b04c62dec06889af0cee18f401b8c0103d7128424f8e7d155e0fd431b840e810303444d7863d135602044d3865f0d2a1c744d685db067103464d58c01134a03444be87050102269c30786650cba197c0f5890909ea263c52d8d4514f60674755895483d726ac1448c01134a094c42a874b10a20194068897d0e0a02044d3860f0cca197432f892303d625541b582c7163a067452d898f079b16dc43c41eb924626944be87050daa18f44848de51a4a0c641ae836512d602ec5998269061e128424f882503d611c451a428984a6213c3dd80d112fa26ac3328d99051226844848a4d157e2552144cd99135602044d389ad0bb6094c4288065109e1eec068897d0e0a183c3328a7b157e248c4aa8eb7162e1fdc2db819d0a2d094e068897d0e0a26ac04089a70c1e19743fa8b1512d60d0c096cbdb134503464d580d1102a3662068c7ff1355032639286948183212458a40818d3603440648d9901020d044b5865f05120d4c2d085d90a0102de0878d98810303246cc810f01923664060808105061a6a040c0c91b320344060819900aa04b44d2865f010225ac2808291016e111c0648d990326284c0cb803701a20f32040c0c91b3203040cb80d1033201540c983430aa602041298a12879b102c1f880bf08ce16aa129c0c91b3219dc1e68abf19fd04b606880c91b3203040cc8055032626b42ec859f0a7a094c1a185530102284c1e489f8810302dc07d8291153a04b4174808084a7066402a81930b3e14f40cb896b0bca094c50980b705220b841748e7507ea33fa2f2c9a507b6111a29ec26304ce33e41e38a1281830d4c59f80c91b32197c4d480c112d60ce6280869a818326940648d9901a2199432e83391702098c6ce897d1212030415e82e105d60c441178afd12aa248c1ae81b51a4a1f3c3dd82a109ea2e8c28bca5b131d140617082e9135a25f418f82f51cce269417585e50a3614f43e780210a2d032606880c90be62994366812b0a020152064c5f901921834219caaf180103262f9872b12fa1c744d786f50cba10cc05d896b0fea21343c080d1183214a405d86630cbe3a4c7478e791346104c064850a886717e4395871d135e1bd4068865d1d26167c1ed843314a625aa219c88706860d242198a4308da001c41285d294a725f41b287f510aa1d2c35748878baa39e44128349000e290a2fcc0d108b739ec74985f301760d242cf86d31b26001c41940d18bf236642fa845b0b3e16841f1844107be064c5098bc31cf23764063862f001630840688a008fff0ba434d45f980a60144332865d0cbe17e45e1859f14a6168439a860d0c6218b422083df089a39ec37a872b135e2e1c2ea88870da625f450987ff104a24f40638463184225540ce82bf1b15221e2fc888712fa02ec4b5805300a2199432e865f19f239e42ea85d1002209945fb81d90c1a18b418c89af1cde0d9463986da82773b14117818102750eee12883bb1565288e00a8c2092cf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3a1b7c25f0e7e1cec3af836f16b1053e0a78d368183176c30785610f8e2c1c32e80c090971c743764837821619da417cac90fbf13d449447dd85322c8a02fc68100bd163615f858c8a3f1a3428f407584ea01d20e5c6d503951ede10d8a18854f0a64153470784ae1eda1e4c10b07911536340854c8bbb1c1c2ee400d8d1a0032193c67f064d1e463468b1c8f1f125c4f441b985a206e2106c68104191d9614c8b028eab00543ee441d9c821072361c6810d85146e28d8b8a877f0b4c1df474d8d16275239ec6a510c5007e383801e8a7f096429f43cd8e360f32394c4a119a51bae1ad8d9a8d5b1a2c50f44a3894620da2fcc681176d17c65a385728bdb126463c449b9a92216a085c499021503ee07d8a128203040450940d581aa284a083c1071425027e04f8a128217126c50940998132284a043c0871425004e009810a8023004408540db8022036a27dc4fb122d17363d187388b17244c48288fd114a240a2bac9ed1541146e37a8a931af914560ba89428a2727b4677426584ca24d21e4c51d07923112276c725196a139c65b8c3689cf1c9465a86eb0dde18cc2fc44a593a2262c0ae891687df2c1c58b897a87b3223406ecde30d7d028605080dc87a3265417fc4df120d0ade1af85ec856322a4482891f059a2542144c95312d109ce04089ad134625ac484897d0bda2692095c56d12ae0dac4bf40b99102243a036c06d00121ffc03680210be617ac1f6406d801201b42fb885f093a01fc2188e3507f615d4708834680ff2d8403f82888013002424b85f700da04ac1178d150f4619dc2f880b904e5092650980b9817212f2117c3d9165e284a004c2490012020401085f30bd6356c03685f70bb20adc17f83ef07a20f64252822f1cd612745b082b105ca2cbc4258d431c6a15e428c44a58bb217ac2f9802100da356c17f84a519ea25aa252c5d9004201b42f985eb1ab60fbc28982ff09ce129442044e798b61e4449e44a58bb2008403685f30bd6356c1f785130102010c345803705fe1294484890b09ce119c48344a58bb2008403685f30bd6356c17f8a3b108e1d2c42180650f6200842f5808107de17cc6ad804308a6176403682ff07a20f6401b832509d6248c60a851b05ae12742338b6105ca0ac42e78b2f0cda212c648860d08d90f460408d5b094a144c276894f07a2010a289c979135e2464499894d05ae02c461a44ed8102356c3468daf09d604ea252c9e71b2a1a344b143ef8be600842f5826687a31a3472d42ff92e2250c4e8890f134a02c44448c34856f10bc31782b7140508be4f38d950d1626ea0f6c6cb0d5906a66e68dbc81fb03f450941a59d3222fc4bb413b91fe3434481412b892e10c40d4406d80da04ac1a1406d8256002409581a5004217cc2f582ff1aee1bfc036855d0f46176420483d10276082c6a0413b81fe0c6457e802103da05441178c170b16002c24e8a9b027508be0a8831907de08bc0058a9513d50fbe2898573060e27ac2eb82370ae90f463d1806d025603fc1ae83d103db0c6418983110ae627ac0f6857487a317ac17f806d0be60694095873d0bb210246bb80210dfe15741f7869f0f5220ec53c86d90c1a13b42748bbf132904ae3d180ff0bee04aa0d2c5f30f4603fc2fb89d113c613a44d6812b892e345429284310b9a15cc18a89fd0b2101b63d180ff004217dc718806d034a2bf409585150a4106963d180ff14fe15cc2fb85f314920f445098491025212940d242ff8f4603fc2fb85f506821d3457e85cd0e52149c53f82fe8e531e8c07f85f506822bf4131822f177a1ca4005474d8fbe38f2394c2631b0619da1e8ca491b0610bc2938123020e01541e88a128d5b002c3178ae48d0713142af8d5d0042270a025c52f009518ae0778a308b1b18ac14f45878da2154456a457b8d521ca22a6cab504f1152e1ef8024806300c41388dbf07f6131a291c01507f633fa267c695155e1c74267451f87ea1a5455785b10dea183452542b19a660e142d88bcd05621e3a23cc1510495114e2298999122613d44e6445388a62ca41fa89ff094233bc21a4453886a2ca401b813e886b26a423c89cc88430fd458784a1017d100e26f89b686a3025c1334305830a2a92133c6950d360bb4398421b8436240449a82d312a1099649c836b129904264ad8b8912ad02fe3418aae814716b40e4865880eb1e7c1978e97167501a61328266804b02fc2a5854d0e9a2c9403a802100d218242cf81911d520d6c01b8677014617bc1828e8108ce0f1401240a386b6008405183c502123a02051c35b155a284c0518526860b161c2f7800b1c1a3a042d683c51a9a06d20e8c82f12e502fe05f84a500ea008403483d90eaa19dc05185250a4210d463e8e84817f0d4403a8305004201a405f83c119ae0cd436985a10cee15ec57340bf964a01d4182802100d202040e88403002a02fc2f78a030a3e148c0ce817f036239944f0849d023e04845c6829500862e5c22940bf964a01d41828403002a074401b8051017e10845b0876502f628d2210c0751801100e509835b0b36147c5e685ef07f616120e8cb2500ea008406381d106b6166c28f85ef0b09074600a8d47031e15a40d389ff0b1a16b4201863b04560742182cb2500423b2c2108305155911b61fd85aa884311b431d8e5f00de108203ac0751bd237f401641458d1a) (ReplayFast.packedGroup 6 0x1a0412c807900f6289446d82c311a613cc37e81e506ca1fac2ec83a90a521f2c53c8a2709c113ce5c784f311c913865b488df156e2392161c4e111e22d8c51288db107a23b447488cd058628ce38788e485871ebc41e8c5b0bb202cc16188c091d31a94192868105ea23943878a7318b61af45dc88e30bb214a44748497146304d46fa4a27814e312c13f46218e1629ca270ca2511b61ebc41e86a5064a1a0412c8a310d8214a451385cf04f60614053862116d2235c27088de946317643d780b3144f0b6c4604a2591ca13ac4604a1f89e22302310c3e5098614a431085a68e831d0435c4549984e12fa002c021143e0012041cd150a92020a50fc021025d28664f282db12311bae1ad86eb18fa1492509c105148927fe33a8bfd094127f653b864a93eb167c108860a8b0f27ac68e858693d7394436649e9802a12224f3c20f024e01524dec5a10b0600b624b80210cee05ec112802d07d903f60c7819500aa03f471840d981fa2fbc34280d882571b6409586da834b33ec1a181a482bf02044d489a7182a2eba095c12b02bd085e0368c1f042d25365e489a086572534600423f847e0cac0c5881b0f6209da4cfce930be620942cf87fd8ffa17524c6cce31349253601b846687c73a4c2f98e790b3e285c1f183db00e6282c244421786b619da097c12f042d24ce25385f3157904be097810f129904be0978b63131904be5278c71164a279c4e9871307ca019c21c893312ca095c09749338d3634ac499499984c2393419c486b90d63692448c2e90e6118862ec86c0871b2ccc1348b4f021607bc244873907190e3e0a48010871b18841824233861e224411983a0860b0c3c1c7838d001504be1828529025e2d42182c32f057e0c1227bc68d0df20dac2fc8ad116b9085e74389af042e293c253c6950d361cc4176892a842f26bc40a89d3042e0d44253421793a6085c48c8037133213dc24c810b0362112c61044f7923213d427b49999332274a10bc9d3042e1a6c4398b731232266609f8a24894f129c4de4979932e0202155c2ab0c1a25e44cbc7df0b591a76039806f0b0a1a724bcc0e3180124ae01b844a9097299c23c884a8fbf33bc1f2810b02ee16923cacbb513a1184e4df84f512190aae07182ab0c232654302c90709be2642155c0e3055626cc271890e8557038c27a84db12150a762ed8ba4849726cc48781e789c626520e3c5a502ee311208bc46f14cd038e3068117155e079c34a8725133e038c3024117822e1a6a0d5c5ab07fa132c379814d0495045e3068117035612842d68177194506ae08b860d03562d9c2d641ab8c1a11b46a885aa822f265c306846d0b5616b408b8a3d0b02101463f8ac103560ce41774117892a18342368dbf115216b40ce8aaf12f235f4229892b0c22184c15e80c30556071c6ee81a7022e20bc14e87df12410a761448b7912b50a26121835f04be0a743dd87cf175634944e84117921e230448288591116241c48088fd1cee097c12185b7022e0a720e3c997092a18342368dbf11522abc2d689791afa0084495845316d212fc294844d0ab23a7c2d08185038e0a2448b8905120223f42ed8794851320bc144878713a10a262ed8288905f26644bd4289863e1cf442088470f321d2c4178288932f0fb44bccb2b0c1a079c48c8605155e2892495c9111396183427a8aaf132d1e5663088d50e79195625985f917c1183e13181eb0ced164637a8a8b1ab1156e19c867683cf114c30781e713950a5e3ca8b1883cf1b545ee81e709d6156a0f3c6d517ba0a5c01b844b03cd0a5e14b8bb119310a5e36a829707460fb214bc60f0daa1834012881519320a5c3028bdd0b222aec30782970daa18145ee80370caa04fc26f89b48cab1b545ee860503cf13d40f345918daa1954704885509be1d2c4da8d2506a224aa14bc55b0daa2f74275860485232604297898a83330a5c0cc8591097e0a441f08338852f0a4c4bc829687d3157c2b283e883c302d400181e093ab2d0c1a149ad988a16942cf81770c9a16b24ccc4f5130507ae24a81ea89b3098426c497997220ce21aaca8706aa154454383c1033225e414a833907c2169a4bcca87033215441e084b90b4d25ce51985728aef23fc439894909ca24fc278893d092a13e42bb4729984e31b43944013823e004a4b8c319064a0c3c454496d846e36da160c2c111fe0b3449a47b38e8e1ecc039806f035e185428c8849878a31123d9cc330e8d122e2458a148e4f2c5c42486ac8caf29ac377457f86da2eea232cbe70d7910162bf8c3686972c8441d42298e46289c232847683ab06b468c849b17260d2c0a6800b0c4a08a40ea8b27080a195a06ac0390f65021606b808501a90e164ff84a087070fec42d422787060e1400541478e4e188c623409d8c46168439385ad044e2802009c013028e0042009c09d028e004a2b8c57106da1b724b5c32f10f9254e5988694929f0b9c135490387ea032c5d88036917f1a6c23382ed006d22a64818971115213ac4b548a9917e22a401b8a5112671a541f28abd0ca21042454c8a9117f25c448184f50a2625a2454c03708962942182c3050a99036e170826103620acc52e814d01b522961e384ba911b05dc0114881893a02fa069cb2514f633b410d80d290c70ce414a44b5896a064c08542e394ea0b8a1cdc9f5073611e45ab448b8916)) (q (ReplayFast.packedGroup 6 0xc94340827f00322c2c02282c30ece20f43528c5b0d7a10f408d808f015a1d0c023877f0ede017420482db0f4e16ec17b82fb0272022c04980f480bb0b0c022883d0d021a9419286bd18b610f43d7825904fe006408d80ad008e023c12682c10ece279402e8d7112c21e9c1b980e480bb096434082c1107a0c9462d87af04fe176402e8b0b057a044c4c4891501620b5c4d5892f191a2af406a4113849a0b044f288b50586011441e86810d4a0c9435e8c5b087a1ebc12c827f0032046c05680470e9e176402e8b0b057a1d9c1b282d1151e2b1c49781df0116323439b81d504d60ef461040e58b762a3a056c7af04b20c94340827f107a1a9435e84af0f5e0964192868104fe1a943b3883d18b607e417d808b119604e435e811b16160bd405682db016a1da43bc80f514e6243a056c2c1122a017441e8c5b0582178c4eb868104b21d9c465824d13ca0dcc4b087af064a2c2c16b8b4d125d023e3d78259064a1a0413f883d0d4a1af408d852918b6029c58582c105861d9c256808f015a07e446582fb0272140c07a877d0eda02d416d8cb3138902b604784ad0906046c294843d014e00643a1876f016a0b6c25e89aa812721f405a405d808a0c9434087af16160b0412789dc808b093416082c30ece1ebc41e86a5064a1a0435982590c7a1bfc62d86bd17720aa421e805d0952011429b8093161609fc00c87430eae1dbc3d280e503c1024e41e82c1049a1acc31e86ff191e316a022c83d0d021a9419282c1049a1acc31e86ff0d7a14a462d85d904ea0bd40568045036e3742022c113008a0bd413a86b3107a0b04126863d0dfe316c2ec86810d4a0c9435e8529015a0aa45dc87670125044e359883d0582093431e86ff18b6176434086a5064a1af4294805d09521ebc12c89c5144e32ca056c6ff081235fc6cb89c51aea1274518405d907a0b04126805d13ca26ac1d489ce80bb0b1441e82c1049a1acc31e86ff0d4a0aa4340832517721af43b38409008a01744d78ca70127024c0898dcf043a05b45c287a08127006c41e82c1049a1acc31e86ff18b61a0435283250d7a10f41548bb905861d9c12c87430eae101c3bf878d0f4a1e9c0c6821d012602b202ec0450036102441e82c1049a1acc31e86ff18b61a0435283250d7a10f41548bb905861d9c3d78259066e0c9c3ab87790f3a1e3410e805d04f60b640c68003015b05b46f3405d907a1a9419b8681064a1af462d876704b212b405687a701ea04e402e4045881220f434086a5064a0b0412686b30c7a1bfc35e852918b610f42ec82a917720b0c3b387af04b209d417a8b0b04fe0af416c82db0032046c2f287430eae1dfc3b787a503c212b405687a700ba0d740228d8f1392362409a885b172501161ba8377008a171a02eca8f158e017402242c5907a1a04352832505820934359863d0dfe1af462d843d05522ee416187670f5e096427e887d0a6e2cf44d7886d11461d0c3ab875308121dbc3d28ca7058a2c2c13f82db03c10b1641e86810d4a0c9435e853718b610f4161876704b21e2c162421d8d4a0c9412c82f91b9e087425542c5880e1e9a127c2db1225093612687af058211e44e785e10b41093623c824d12521ebc16089cf05b2173c0c386811926102443b88ad004205bc21186b31b76340c16187810ece20f4352832504b217642f58a7d0d822f84086853518a21d4c514878b05f2373c3d3835d0b7e33042ae8510849b0b0423c89cf081221dc456802102de108c3598dbb1a061bd416187670f5e20f435283250d020964126824f06ba0e2c1c38389151e2b1c682861701de03c4162845517aa173c2ec85eb02da1b045f08c5106dd093e35982c102de36ec681824d08f21ebc4e785e100421bd441e86a5064a1a0412c827509e609ec05384930bb217fc360852915e2188c378865917ae093c1f289ed0981124e2498a0d134917861928681030a13cc5854479858200840b784230d6636ec68186f5107a1a94192868104ea1c2c29786c10bb211e42f089d70c3e174c5e388248bc320f419286a50d020b04010816f084614bc360870b0d6636ec68186f50bc2178c31488fb152118a6160802102de108c68186f508aa18a4315835d125a1bc2315c2c110fe22d41618767151e2b1c0ee80ed0c55124e12685a317aa196c1f383e5049d11e61928681107a1a94160802102de108c2978b3f0d81108e4e2870b137d05be010883d0d021a9419286bd02de26fc1608c030d662bc423c842307ca314a23cc021092505be01082c1107a1a0435283250d7a300c3598af105ea29cc27983250d020bd441e8a7310ee22b435286bd0a6e10242548c5b087a0b0c3b387af04b2173c13d81fd0eae1d4c3d2876d0f161e9c0b7842307ca265423c84f903c111e63b38c510b7611e23c5c503091e05b46e744f385b6243a249c2db121911e651482fa88bf2fbc260440783fa1e2c24942d38bde11e2160c7af107a1a5434d86f5057a101c62d41e584ea0b0422f891c81670b4c05981e516c6260a270c4e31365079641e86fb03c9017602e80f485a70c9434087af107a1acc36a8d5b05a50ea629c86fb14290796340832518b617643d781e485a7316c2ec81e58b4206141d441d78d3612f415e8bac816720f40f285d90f5e02cc1d1827503ae0b4c15f8d2712010ea64448b0a85871ebc41e86a5064a) (ReplayFast.packedGroup 6 0x1a9c07288f1081201e403e80d71506128452f84cb11c6239446d855d0a561c0408e418382722bbc2d888e511b601bc2698a010842237a0a3c1b70b621f7c19540d5836e035419580d511da0fd446f80b1000a01ec03e83e5157a08442ec8d11028e23c415586950d36265c55086f5057a130c24b810b0c8e0a2c47181791036205c46487b114f22be435688f90e3a1b944b888f4828f2af42ec80d511da0fcc058818500f601f42da81470f32206c0ea864a828f01ec03b81c3037e0af416782df033a233446982270565050637a86f719e223d206ac3f511be035447888e50272134c46d41398d2a265c3268abc81ab0fd407240b1807e016c0208059007a015c002887b028223c405888c905b219f40f888f5027223b451b85a10b4a03542dc88d701ff0f9450f88da81ab00fc02d804100b200f402b800510f6050447880b111920b6433e81f111ea04e4476807b00ee035441886930fde1c3447c88d30c46051c2d688d1033a01143cb81c081ab176401f805b0082016401e8057000a21ec0a088f10162232416c867d03e223d409c88ed00f601dc3a481c1033a035446b83e51a32236c56c88f90dee1fbc41582c311a220f401f805b0082016401e805710f61a8433e87410f3e1aec29488d3063214cc4718a1301fe060c375413980f601f42da85db0e1204e20f8c14111e202c446481e1809a21bc476404d8cfa0b6402681d58e2a23920a0c8e5028223d459288ed03aa1c0c0f041d5828223d459288ed000a0094471803f00b6010402c803d00ae21ec016881714f216942d081d511be1d340f0cb2b11f107563038b25036e07541f2832a83ab321c33b4141800a10e405888c9167e04a446988e516c6001421c88750d0200fc02d804100b200f402b887b00f601f447682ab0c8e206441e82c3053a23444ea88e2826b0b5c46041298d020cbc16880e70e262392073c8e11d2902c6002814111e202c40738293052a0af4174831911a63a543e88065021e00b447640e7828223c405881b7014e230401b87ff000a043c476802d10421d2c40d87990eee01ec03b807911a60b740738e951c720c6458488cd053604d40e040b1821e23b451988f50162234c089c71b11c902c61a78e0e805b18f4155807b00fa2cfc3234005800a00b43ff80b111e1041e06a88d681cb039446f40ab81562392058c141000900b60168005020e23d4469811311e219e416f804d11da17ac2d08185023616e446b87f3157a02c208dc1290d25013603d807d0b6a03440268185106216840328b94822700140db811b0226235a08dc10f11ca230401b811a829f265c3168932826b239431e85b711ae046e23384df11bd041e47a810711a6353c386810f11e1041e37a8a8b11e2040638588e4800b04d4002802d11ea2324340807b00f2040418c811b0b42041c10285d900da1e8c2d68c9d11c60cf435188d31a9e1aec1688966827327f402641018202046e09a88ed000a00b447a88c90d0201ec03e811b0b42183431685d900da23e447186f90c8e206441e8ba711c9046e00285a100da17242eb4101826a23b4464802d11ea06dc03d8079020e16b408088d31a9e0cbc16883ad023616dc46b89970655041e00285cb0b4104061188005036e05f40da813903d20dec083862f0b9632ac2d1810101ee145a083c5ab020e1e8c07d80f707f2002a083c5a30ba20f14220810719d504e60be81f10bee168209ac353000b06dc4128185005a23d4464868100f601dc03c800511a60cbc168806711da353c09c83ad11e21f3c3e687990f620b040de8c8904f223440ce88cd04aa16b450185b1060a295c3ac40678bd604d2002c1b7104a2324002814f00ce23b20a7c8c9036e20940028185005a23d4340807b00fa04e44788c450b3e071c0bd85d90b5a280c306862d0c6204bc00586f90c8e206441e82c10f52234418c837e800b00b447a859d026a23b4519802d11ea04d40db87fd000a28ac2ea814f092e0cac6c9414f845e0ae446688d10d1a343209cc68105b21c2406841358c3a174a068c5b502520132016ce930e6a061401688d30e561cb439088f111da23e42da80d111920b6433e8af702531e4c0e140d191ca0d3c521835509d2236a016c5f30b3e3a4c0db83a3005a23c409a80d10a7a04e40a78345158a0d5422688db0aaa135c09488df13fe19da0a7ce93027203442f9859f1cf20f8c2208d93150e306209cce2b0a8104d60db802d0e6a17cc749899f104a00842e9861d0e6500b62f98e93164a04d44cf8825145600b419587b4826b17cc2cf8e9301763a3c280411b80f601dc3e787d10f3201940e0881d0829044e47284f5118103d61fd85b30992053c26640e589ca230206ac4f9118102c646d84d711bd02b64248c64812719e402282d910561a4a047c52508620ae203ac6810d660e4c2cf80670b4a17646ab818500e901766fa864d078a167a022c24d008e011416089e504ea1acc2048dd0808b024c0db824d0582011c4f2804500360b0c3b3883d0d4a0c9434086b304b20bd44e98d650c42316c35e81fd087a1d0c3bf808f00ba000c0b682f08127093402387af0d02024c57f89188127093402382c11431023e0228767151e05b402ec045107a316c0fe86810d4a0c9435e843d0586006c6584047907a0b043598d6118b6323c022c24d05821acc6b287af04b2))) (q (q (ReplayFast.packedGroup 6 0xf5408486d8801f003c31680791576233c37a8d7d07361a5c02cc2290145003e31680790d9616b40d3805900fa01ec03e862d0b5a1b2c0d380590042003c4df807789be26c2007c07d0c5a2aec2d686cb034e0164007895b0083137c4ab400f80fa18b436588cf0b5a069c02c800f1306137c4bf400f80fa18b42d6819d0d96069c02c8079004201dc164809313660334347804114f620dc4a1800f185222a40b787b8812701f431685ad0d96069c02c8079004201dc29784df02ba0b242d681a70b5613d46008a7b132220dc49f897907e20cbc232857306be22a203ec62d0b5a1b2c0d380591216243c26d8c010a26241a03bc077121a1a8c48b407780ee01ee4dd84df13a101e62d58117109501de35186d71362016e26f890c80b318b42508405035501064d288cf130629ec595894313a22bc450686c2801f1b2c0f1867504aa098c2b98943001e04bc467862d038a260c2d5846d1096002c15f83c507e20f2c4d989d1072a291c19786ed0bb21bd41bc80a7097e1352007c5730cea1b5400789b308da02fc30e835114a5003e5d88983001e1b5443589830c360a64565884f0f7637843458a7b0fad003e00284c50daa21dc456855d180a0d0c4ea81a104c609a448785451286256c00789d0805b260c67689cc800b00b402c86d5000a231405588f111ca21ac37d82ed11de23d2016c005118a02ac478802d14f62322016c005118a02ac478802d1a4e2332016c005118a02ac478804100b200b446f868b00b623d403c836b00ee0334460402d805a239203bc2bf0e0d00b605588f1000a231401680419762234a016c05900b623d434f8005118a02ac47880791a4e29ec46688c904ae0dac15f8681005a0cbc3e7804108ca1ec447185290a7212740eb88da80b702ac478869b00b2001446280ab11e201ec03c82bd05d60bb417388c91182234c466836b04ae1a341d587cf0f76293414f88df033a025c52d844711c9016605588f111f2016459588f480b3016c46988f900b223945c786a30a5e01dc05588f1000a231415e82eb119200b446a8b7680ef02ac34d88f080b723e405588f1000a233c4624059815623c44728005118a016446788d280b302ac47881130e2602ca02bc3e513da2272029c35509820f9c1f0878510c501360cb828f15c20ce2020c69f00f201f42b0852f022a1af201fc49b05c500f61348b40805b0cbc74a4005800a02c412a80d501ae232402688d300ee23c421c802d164a23d43408875065e04a474a8b3f0f9e06145e5402d800a01dc4788439009a234c06b80b1036e01e403e88ed0556044c016817b188a008c2ce8053009e00f447a8025066a024c47185290aaa23e447283e10ac2216c08e868d119900f6002807711e210e402688d301ae232401f805b0082016401e805710f6176c09440938e3a08d2016c07711e20014476804d11a6035c46480d5016219d40db802d10421d2c74a831b11a2321459980ad0ae501de02688d301ae232406a80b10cea06dc03d807700fa19f404988ed0b6a1c5c16a80d1106220d40c280650e921d2c325864903823a542ec860d033a0c6c2d385b311a20f1415c409381ae232433e804d11a6035401f805b0082016401e8057000a21ec04981e10b4223d42ec86a1065e1c34073409381ae232433e804d11a603540588255030a024c47a832f0e1a34b474a409381ae06dc058817b0046083c622859d119219f42048675046a1f4c37a88e50086137446888df166625ca026c04d11da035c46480e511e219f420480b1036e024c2dc88d701fe05ec622859d07b615cc42d88d1013a23e40a0800081ff03fc2d24093809a23b406b88c901ca23c433e80d5016219d40db81070bfa23d40808093023623440c28b330ae61d542d2410781ae232407288f10cfa035405881b70b4206140bd80230236014c37a81010eba23d2026c0d71192039402688f081cb02c433a803f00b6010402c803d00ae001443d88c101ca2d8c47682ab020e237c05f88e509ea235a083c07b0d2a1c9439588f911ea23942ed880481cb2d8c0db803711da16dc46b844b0655035e00280b104c6234413088cd1182035c07288f5112e01ec012872b0e3a238c46988f911ca1a342ee40e581ae1bd40588261119a098c468803f00b6010402c803d00ae001443d807b00fa041c08788ed0556176c323881701ca29e446983d50e4a23e2083c1071181035e06b8896820f02c40db899900d2150c46b40d781ae043c47640d7816200fc02d804100b200f402b800510f606dc03d807d0c7a0aac54588d301ae039432285b71332235a072c0b104c6234413088cd06be2304410874b1a4a239206bc5d90bb61b8447a40d5816204d44648261119a0b3446040b391ea2c9447640b18162061400280d511ae035c47880b311da0aac2db80e51112070a072c07b00fa1e6440d88750c9102ce06b88f1020e02c40c28b71021e232405980e4820f043c46482bd05a21a6439788d281cb23945b888f910ea001421c807b00ee06f40ce85ad0c1a043c4648b2511ea1a045b188d3065e3a543e787cd0f961ec441e8a7904f21fac3358bce8167239447c8b2511ea1e5c41e80b311a227545b188e311a614bc3f540d7820e03560db8005016203540a3818311e200fc02d804100b200f402b887b0b5616c430686250c46189c0bb88f91402) (ReplayFast.packedGroup 6 0x85405ec355017a075a10ac06301020854123869513da2a8436280a2848f0a6c454808100c60854767824f10d604bc12380970826197432f828f180a11d442788550f761d2c7488d270396136c132429b80c6020410a80970d2a030c0408c8505160f043628bf085170a2c040429382160ae2147c081092e151c012859b0a4a19dc1818a4285170e4c2cf4265921e26cc4ad80cd0fad093e5958062805f1614017800a848f3b3c4178904842b018c40a8063042a1a6a10cc8a906ca207c2c54215964a020401b844b05de02b40408695159e08161f08df4839b093c48f414f939e15742b08b13138902b60858495036200ca031c14f00c602b2061c22f021502b644b8d7880c702b453d814f015a2ec4031806181021a0447f893912860574389863d10c206dc332865d0cbe1a6c6938b71057a24d4132812f09be24fc03087bb1a1e030c51e855d1596214c42a88010e960eac1d3821506620ccc35a811b97ca10dc22b84f501aa046a030c7130cba197c3e7884f07560e9c2bf86db153e086419880610f56091a031c0ad029e1a0447f8943195e1a04040869b051624ec1f2806300ae0734102428b8d02145213fc2550b6e184212ac4031225093e4bd85b7130d02b60a786810102093c05683e104fe095419c828905160a3c1e88c7f13210a3e2db84f511f90a2e040891309be2fa44db4289932a24a42db89cc84ff053c1278681021e2fea135cadf16361fda056c69b0d2a09ac4d6808103e62274056426b8102169412a81f3051612fa12ac91b127616dc4a3424f810204e44954205894e00842ac41cd87ca114422481cd0e89053e0f189e3040a053c693824d976205c404dcb71013505c60f189e312962ec434a86f50d360af4398898b03c6278c69389630102008400789c7094a276420d84170f2a26ec24a8271098e0fec6df8977063605c441c422f834e288a0a7c22f029d09160278469041228da11ac0810d2a26b41f081391942193431386250b4208d461081771402042c6fa4235810212545b482350046336c0278a3d0af2156211ac17b0ced08be0408139044f26744e8821d89ea245a0a7c931040a02044ef85b7133a0f9455e8211188a0874261814f1d3e31b210ecabd029e3442102c10f13be29ec49885b703f226720b8c963131625dc1af88830cca197432f87cf0f9a1eec3b388c305ee0be40ed81710231051e1cb8398810f0f9c1f08055010e04340a341e38cf2078c27d81e30d2235dc0fcc08107ca33bc0f9c08103e3042c0c985a4817b02041aa83c106ae02f20f1c8b70102346c33e8aa106aa2eca0dfc0810e4229bc367854f14b102f61e08081096a02f40df41e185ee141405941d7810230641f38081096a0d5425d41d5932613e448641bf837e167426041c39276316c4b441c18c1a174c0d5c2ab035506fe69180bd00a506f63068aba83572e644eb4105820a01bc24b8c8503563454718859b037a130415c8425086201540f981270fc106f624b83928357125c1c98210835318d43198a6a8343273c4dc8d550abe00844e241978a22143c08b853101ad060e253832a82df1f5c269897d06d60c720b0c32d1175051e07f80d0804f033416682a4800b009c002836e82830014013895c826b009c002858c801b009c002800c80bf009c002805e82530014122411d804e0014574411b804e001423e4119804e00145144117804e123a08ac005004e0da2089c0270fc9041e013873a8203009c39f40ff804e1cda073c027000a2822072c027000a1d7a071c005004e1d6a030c027000a018206bc0050ea503560028a2e81a300143a740b3804e001457d40b193060fa44bf40ad94fa2cda055c005004e21c449f892512fe26ec08c895680ff2e1c22189e88057175c2358444804f00ac01388b51a36222c03f84f9113d01fe677802b9146222c01384f1116900a61fa8aaf0c6e16c46988518804f009c45388ad09be222a013c8ad004e222c21080b2804f1a5401388b9115a01fc455889500521bd438e872b117a226c35480ab0ac20514449402780fe22ac44a869b057a02b44498027117a1a343f687b90f7620f43d7884f0d2a1bd401580b1113622fc456888b016713d444f40b18d4612cc4b58c1d0a521164451402b8e5e226c56f88ac804f2dc4456889500fe22ac05688930d0222cc0138725152613b445f888f1162038c44f85db0b6e1f1a013c8ad11661c3c058889500fe22ac35180ad1126095c359869b057a226c259832f0d8621042a680a70f321ec40c285a1004e223c007888b1d3e318c5c188a2804f226c459869b057a00ac01381b71632133c2db889e815b1acc34d82bd005600a408782e916e60bac4598d4f1116226c44780ab117a183c144889881571a6c175888f021e22cc174889b0486222c15e802b00521a341b582a50f761f3c0b088ac80ff225434d82bd005600a40108881117a152c45c869f0156043c17482eb00fe164403489d5054d02ae440854b1172225401088bd0d1a1a6c15e88930fda1ee416088a913aa0d0c2b9826f015602b203fc60d08da127403f40b1804222ac29788ac8157031c45c86810d3e00a434d84951a4e2ec415e88950fda226c12b8b5f0f720cbc29487af03ad028e3a28195150d02764d0852b1365024e2a9894280fb270c59289c480f722a403c884f109a1eec16081a880f3)) (q (ReplayFast.packedGroup 6 0x125446382b8821b00e400b85ad0c1a213c27e865d021a049c311812f0d2a158437a8b9c824f277c3408946821b00e400b85ad0c1a213c27e863d021a047e097856101ad04360db8039002e16b430680630826020406c874707ca1a5456d87250dea18f40db884110362e8458b829107b103660408695092a1a6c33b88c70e4a216c17740d78cba197c0978d5b0db1031634a80970d361cac17740bd8d0626da04ac2b1139a2654507890f130624a401a82968073005c59284130102199432e865f017a0a3c01c83e507c203ec04a86750216125401980c3035e05f459586950d3606740bb899f025e1bd439582bd0b420aac09586c710aa1f241d0874b0f2215f44544095810200e41f283e101f602f400b80950aa22a1c1e086950d361684395819505dd0256040803907ce005c19a80950e56201a04ac08100720f941f080fb017a005c04a809710e50256040803907ca0f841f383350cee30840bf82488073104c00b80bd0102167c2d283c100722274085818f0d362054177403981022c9401c80ad142224aa01cca6d0102084454380bd164a2a846fa8b2f0072306c622809507f20b9c0d681d2802f02040628d7701b2167c1e0889d021a078c0628d7701b2167c2fe89dd0be6275c0408211150e181c1e085a501ae26244a486750216125c24a818f036205e44e289b90b5a24bc3068169002d04360f180c51aee03642cf85fd13ba17cc4eb808104222a1c30383c10b4a035c4c489490596047c33a810b092e12540c7817702f227144dc892f0b5a183400bc4c3021a020454381e310fe018c053855713ce1b4418a89150dea25d400b81b3047e050208fc081018a35dc06c859f113a0f0207dc0ad1be9036621f808081af078c0628d770826020430189dd139e217c24a8cef0cee266c23d88c71bea15cc4b0897501ae0f9c52c80d90a8e154454383c10b4206440df81950412027c26582d301f617bc62040fb85e60ee206cc1e30102180c4ee806314861b4c36889d70bb21bd439085df13c9035e040859f042216941e08a8702f6117a062c0bd03c621fc04086650cc6197432f89e3010e03144c480d70cee042c24b849503e612dc0c98b7f138a0f941f382951b3a0af40568a2301860c644ba8961033a24bc1af8b750f721eec3b387810f9e0be417b8c610a12141405989dd0bd6275a06bc0d70101031604080c501af19d419c83e10b4a0a0c1438198818b020433b810b03e612dc0c983e703f5021e04085a10b3e064c1f0810b0ab5018e0f1808100c6075c10a81e10c1217cc2fe89dd024e021c06283e50b3a266c2db892f034e0054040822f0ad216b424a8df50cee035c31d822b0072317206bc7210c72066c0e740c583c6018c0f085fd03ae0f0404085510b4a2774043818f125e16dc4cd813110bd021e03181e1024e1b1c1e080810aa2078c0eb85f30c12021c4ba80d713b617b42b9408783c6075c0938063018a1c844c481e10dea17f44ee82151292197418d80870c1a18fc2d6819d012a25841af8822812b02040858abb110a37d2043c1e303ae08544a4812700c603143908989063607842f989d70042271420b84190102042c1e085fd13ba04342ec887f010e0d7c1b1836112c204740a0825303b619dc40781ff10b606145f5408783c6075c10a8949024e018c062872113120c6c0f085f313ae176433286610cbe021c2e1876105ed021e0f181d700c607842f989d7018a00844e28417024e1c844c480810782025410a894910fe197c0ed81df010e046473040c583c6075c4f280c503ae018c0f085fd0e66049a062c1e300c607842f985fd0356020408581270d8e1bd40eb89dd13ae0f042a885d9042a252420986610cba197c0a78b15109e21343dd88090b860764062897501ae0dec189831512c20d742ca8573183624541fb8a9881af0204085811f18be03ea062c1e303ae018c0f085f313ae197c2ec86610b8602041e080950bfa27742a8841305ea094c043841715e6271204ac9d70aa20ef420d80d91389021e03181e1078204340f181d710fe035c2f989d703be077417a80810216154430484130cca198c04381010f1e13044e280a7028204640628094824f078403183c1010215440f181d70bfa27742f989d70c12181c2ec8215129221fc6408d21138a25d420d8417041e0f941f0899b0b6e24bc09382470216021c69089750cca198432e865f0da237d418c8a5912c20b2c4c4835f05ee1f0c3e287bb101a2dd440e85c2848f02045b4822e824f02042a88126841f018c04081e1078215441078127824e1b42107c1e100c60f0404085510985078603186e103c6075c12389750102018c10789cf0a8e27143648a87042a25242098abd0b42266c73c819513ae24bc2db89dd0c061f4c4c489e506360782123c08100c6083c543819102160a2a107c0630102083c369853b0691083e0318413041e39e4749420f8102018c0f181d713ae1b4c18c8abd0b42167c4cd83e7066a2964107810d02421a144e289cf082e106420d81e303ae262404083e112ea1bd410a894910fe018c332865f03c2279438f89dd0b6e24bc0c7810b1bea2584165835f010e0bdc3b387cd074a204408e408783b6077c04341e183c6075c4ba821510fe1994331865d0cbe0d9400f8561109a1d9c3c081e11b21085603180bd817a02020ebc0630102) (ReplayFast.packedGroup 6 0x2e34087809305821ee44268c55103a01e20b8c0d91bf6024a000c17102d202c4010812f00ea22a41b286950d661cc406c810f01261a0416082d100021f3434589b30f06242a0b8c0210d2a1acc398805d942206b42d6805d0b6101d61a18497166602c434a86b300421cc41a1849701b20424087809304ae01d2033c567055a32740334169925204d4492414f80da26f20a1c9cb136a04d62b2855f025e008402d41278686125c2f8867681b321d406c40fb81f63302086c4e3013d03ee1c4838b00162b8c68b8a61038a0ebc1dd40d990ca068203ec3ef160e248203bca791599016e02d898117621a5402d89810e5e01dc195807701f6268a03bc69500b62604395872f0e4a129c309899280b71a5402d812f0e46184c4c98077006e112c03e40b98422167c20880b915ea182a05cc59f082210342fa832280ef02e44df8c6b00b604bc03b8439001e243434a805b025e1c8c09389be80ef24344df807700b604bc4df86950e3a271c06c895909d6268c19786810e46270c37a813110821ec45968185154a0432098c495065e1a0435e86550f3e14a42ec84bb16d217b463f83e70912060411240d9937e243406c805b025e243434a8723137e349c093c0370896043208fc68d10ba215c346813480b7243402d86d507461a544df873100fa04e4086c4f5132501f603e890c81f7264c277890c817329ec4a0407d934613ac4df405b80b629ec34a86f50746016c05d8705137e302405c89b1156e21543a5869100fa249c692890c81730e8c02d80bb0e0a22a4592869100fa031c49380fb132602e41ef82aa817326fc1e68817104229e43a58aed1a4a02e207dc0c7164a0cac24a83551541016e02d80fb018e2c94030832a81f7016c06380fb124e25044df869100fa264c53283cd0cee20843a588d911522ccc291857281f72c944cf82aa80b726c402d89be81b313ac4d140d7961a1682051c67706020d244098572813f24342af890e8137242c27a8990810f1a6c448869481072d2462c8c2280f7245c34088fe80e7080454b406f84c607bc41b40639326157c4ca4061812e2c94495405780ae0f0405140398216130200fc06d0b41005e0408017003e29ec0fc8be9010e1764087803900c6104c332865d0cbe1a5434d8abf0dea0af417480610cea042c24b803303e605dc0ce83e7096e367414a88a90426182c697860d0c5a04bc3a8841f0f2225444af891d0e4e2562030c0810cee0ce414289f6803f00e400f804f93a21a044a1401f8072005c2098081003e018401084970cee013c440812f0d2a1a6c463827102622bcc26382bd01b2310c68a8211097201bc2d68073010608d2039c6f504ce01cc10e899c80e719743408bf9027501be09888a901021a5437a88c70cba06740bf85a9013e09144148a3d0556157406b884f109a1eec41e8c8b12c636d43004061938e1a044a0404f8072043200fc039002e104c04080610136013c0b4804f0826005c01c801f00c2026c3dd84fd00c602040ce87df038e0f9c1f0806f01b2313c50081b500e616840be80710bde1a5434d82bd01ba0aac3058e9f0426004418a814311521bd432e865f025e322c03d893481bb18bc2eb40d981f60202039c0810fbe071c1f082510b56183403783e7033a049c09484fd0cba197c67f8c4f02fa17a434a869b0dea0af4039862d025e301439886d9076e0ec442a830f0e9622a403d817b129501ce37a85d90b561834093865d0cbe3a0430587250dca084c1f7830f1032230c41e852f01b901be039806f0c29013e20980170072018404d84fd0102125433b88c71bea03640bf8c4f044a08c45c18347009e3a7c44685a081b3020420988c7092a37d4138867709fa16b406c806f0c7216241ff8a3c81b300e400b85ad0c1a020434a86f5082604c424a8cef00c2026c09384fd00c6197406c812f17a615845ce882d109a21442ec883d00ca2c1c0e1899c8137020404d8695092a1a6c463872f1bea0bba04dc0810272026c4ce84db1375026e04081390d020d6449d40618072005c08f8ced021a253c030809a823f02040b8868111fe32bc24a8cef17f104360bc8bc0803f13f400b84130102206c427810d0fbe007c098811f01860e4c4e085a4823f104c00b8039026202043ef8063038e04a41c9810b015a12dc0bb81af02fa1a542d086f50bb2047c093814f0e4a0fbc3068a210555053e32e865f025e30143f182ab01ad047e04083e10ae62d8c11a8b71146e16ac1d08d870242080c18b401f8072005c086884f0f9e1974454811f0252053c340817b024e2d8c00f893882f702043ef86811276071c1f084fd09b624fc34a84950cee09c46fa8c4f02fe24d4037809f18c228f449c87250b11053e01c810d122e00e404087df0f0d007e00f8b71025d047e0d6824d0d022ec4663410d8072005c086814f023e04a649886811235047e454884f0b5a047c30688411036202c03186610cbe05ec0b8851b024e1a042978861128a339439e86bf082e094c2e18df106520774094417b89fa19746768ad91b4a04bc2b08b9c829f00e400b85ad0c1a213c27e84130102197432f8131029e05ec09c8ced15b2030c6d2812f166604aa0bdc17102f31a04616410d802e104c0db814f0219047e30685670c5a047a0a7c081029e04c40b4c92b0e8d04c60988080829f020409c87470263)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc35984a90a720cac087804709a602aa023c69507ea2abc67f85b10c9a17a201fc00d025e011c676803f00c601dc02d804d1cb101de440810f1859013637d8adf109a20f443e84eb063223fc175804c80c733b464a800c807f003409784a9007e220402d88870a721fac1a58e58807f1acc25481a5025e003429c803e808f1acc01483ec807f31bc5bb84eb1cb220ec03b890a80531acc031400d8d6621dc03c80a9128600a40978a0d007e256c0068063130500fe03c809f095200a419586b3178a00fc398402980f200a44ad8047015e272a014c079095200a460040af813e27342ed8021095233140548943013e273450680c9041a260a054c079013e29ec01b846719c5011e0078046813f01e4671888100f22dc43598b63013e1a6c1708943141a243c6958da513061a5433f84a900b63314243896b10821fa43d884b1077e0f4c0c284110ca2168a04fc09f021e250a04fcb71025e2d8c4c1895b10ee09d4506800c812712a4600406b9306369423a403d8cf61c94172806b007a0ad42398cb880f312a452940738ae2088c073406d84061112009c013044d019e3d185d28027004c34a80630e62274448b813913dd018e5b18bb10305011e010862d0b5a16ac1f983f1088a009e116871880271a5448b82271782004c00fc3f50e462d54689813f0dc62c9c01b401393de2742000c00100261ffc04940138026007c60283431152002403186b30dce04bc05e8143000203642ae8047109a31d408482e5004e06b45088a751cd9009e00f812f01b2004c60283431152011c40c80090286018c05e85db02d23434195868b1c7e315c4d9401f80c602f400980810012050c00080d90aba00843928b65119e331460688a902d22d2c42087b1003e024c19282590152009a031c0130102000406c80630daa30141a1810f11521cbc2de8a93171a010a031c0010e5e157407d812e804f027c485401380261ffc000401f99060002009c00100260324602401380022ec4010849700261eb4454401381261a0400080d900860f5c5c64009800215742738c050012125c036801f024e160c73c8677115237d42148339171a03f40b840098aba00042738c0506860024397861d00cd00262ae800109ce30141a188a9025e1a4406c80130126011c42680090b42167c73c8d93065600fc3658109141607041ea40138aba00042738c050d66004c19c8216802729fc1b8806d197e167a000c00100b6018c29786b3166a02bc40d87cf016201d40b48695180a1c8c05e824301b2157401380730026027c35a81f905ba0e94144835d162e183437940278002016c031852f10ee1acc59a856b0ade331429b8535015e21043e780b100ea05a434a8c050e4602f412186a301b2024c19782d10caa0aa43cf83a501a21764071836706c204241c688a88027000402d80630a5e21dc3598b350ad615bc66285370a6a02bc42080b100ea05a434a8c050e4602f412186a301b200dc04f82dd00e61aec198801301a20424071868f033e0d9c01387bd0e9201e408a407380ea05a405880010d66018c59a8cc5013e0b7402d852f10ee15ac2b785370a6a02bc3e78695180a1c8c05e824301b2176c2f386b7028603441d280e306ba0d9c1b0810911520984037807280c702bc42080b100ea1a540008c050e4602f402d86a301b21574259809300c604d4066829d02b9018e00089b302b20434031415d81fe050a0acc0b101b202bc420800100b61a8c259809303f21ae42ec8abd18010456031828911d502be0008c0500ea157405780ff8c5a354c2fd85ab0b5a2f0c67585d11052175c6948cf302d606d2066c1f9013502be34a8001180a1c8c05780bd817a2732057c1430d2a0004602872305561eec3d8807502d2016c35180b10d66176c0578529198a2cd429784ff0a6a14dc0668093065e0b444738af90511033635980d901621a540008c050e46016c351807502d20aac0a185db01fe21dc01b809f019a01e414440cd80ea05a405882dd0002016c2b5856f0286176c1218695180a1c8c15586a301b22c5c5cd88190662004c40480d102121704071868f019a19bc11040ff8cc2013c2e081f910120a2440c8b16815f050c2ed80b100ea05a412186950002301439182ab00b61a8c06c80af0cc2005c34085c1012620240fc88191be209fc14440af8286176c058807502d2090c34a8001180a1c8c155805b01b22d2c421884700ca1d2c3238df1015e04d42b1859310e203fc049890b05ba30fc0ac83310026044c6af810881ff090c168858e815f01d40008695180a1c8c144800100ea1a5460287230d6600dc600807987ca02e2009c319063e136445483911572004c54b407594f61a540008c051a4e042400781430e460aac0db805b0d4602c406c8b290126176c340832f0caa210442187b10f76203415f8c89183a095c13e807500f217042e281330b2e16640fb82a3031a022407f878880f306140a186950002301439182ab00b602c4359841909fe106c28385990b4a168474f844f00aa07d40c6878901fe022408a40758002301400786950e462ca405880d900b61a8c049865510821ec43408d270212095c15f827d108e1d2c421880d065e050c2ed82ab0cd21a3c2e089b30832105c2b1890b02ba02bc08e83ac80031a5405880d90d660084398812f0d3e01d445480010212) (ReplayFast.packedGroup 6 0x2e0048343000600540f7800b147e28740b18afd024603dc4f5833f0e3a008c036400b80120d0c642880303de02ec02d8003008201fc366847f0e3a04bc354800b0ac2250c4c18a6504ae0dac15f851e801700241a1805b03de01fc366871d025e1aa400180410d1a1bd45c38413190a1ce4626880309061f8c42687810a2203a47018d3d12da2a8c53240098012002c0858e03092e058c090801100e201bc00b87a3170e31b450b84c2802f0024005810b02c6380c09087a30012002c0858163092e01bc01c400b8572002c0048b4f061a005c2ea83c700562904667402b80162d3c18680170baa0f1c1318548802f002c5a7830d001231e452087a28017002c00482b9002e172c189849118f1005e15c8b4f005600b425f83dd002e0152016c2b900562d3c1318c268057286c15c401d8fee0a8c761897e802f15cc1e38dc28017002451c810b001607a400b8573003a00ac50d805480571144333401d8ba228142138b10802f002451c88368017002451c800b002e2d3c04c8316802f005c0048a39021615cc45285d6802f002452080668017002451c810b012500260048309106e002c05e862f190a1254001800b07022e3424b801d19f604bc0098009071e0c244f983a300b6120c074835d008228842098c050a221fc43c087bb109a1f8c37c86fb1ad200b448789b304ae07943ec400b80120c2c642849706122d3c0a4800300461114015808f04050026005801703de1f9c00b8afd03de002405e833d0b99002600b8afd147e176418c8c85092a07bc00a803d0016016c1ae80091ac618cc015808f801e03fa004c01300121a8c001812f171a36943f1820b109a006c027406f83de124403f4017807a000c085806f05262d3c1838017073e008c2eb83c70796227439484be802f0a4c5a782fd0016005c2c38a430d8a2a1c05b859e802f0a4c5a7830700de00f4005805b06ba000c00986a3011e175c2ea860d004617642f583951afa04bc5c6812b109a1e0400b8529104d005e3518ad30cc6005c340850b0ada24fa047c293021600f41e3889d0a9101be08582b9017a2d3c216830701b900f600589f9021601bc57e83410bea01fc01c40238ff2219a005c497190a008c24b80bd182e10bc68a8527001638ea011c497020a00840018867011e125c68a8e270571006e41e87810a5e2e9c33180170a15000e0018abf1a4e02ac05687ac80070d0c001801b017e349c1348677007a043c30e83b500460d4a01ec69b05c20cac1e4401b8842299459940038036004c006834304d2000c01e839115e2388404f80cb011626a2065c0010686121400689a5134e016c3518081053a20ec3b1850d01d21a740658aaa813f003401e8e2112fa26944d38d2712460d0c02d86a30102018c4d482ab053a210c03283cd0842263a001c01b0026000c210800d1c3101ce0068e888007006c693834305ea004c0068c15025e253424289a7124621b402d808115e22694744815f00e6000c087893c80e700342de897c80072ebc35187eb065e0b4441d80a514f21d8c30c80030a1a142c04f807301d6106c0c3810681970d0c62440bf90062cba00dc34304d202ec592867708c60cac5328c490791006600c801b04ed01e603c830e816304bc4f2408d865a09ea029c4c100a60f9c2ce8c1881130234044405b80b6271405880be80730d041f385a703260a3401c4051821601441f384c1184e33541128310801708dc0a88473001502fe4d1805b138a02ac0ea40bd86fa2f6205cc6490c8607f421d80d4816313c448640af85a602bc64d814d016202ac60040b1893e0fd425084d0815f10cc055ccef157a27b41f282110b4a02ac44685ad015e0f943278ba8815f27b41f28abd015e181c01b87c0815f27b41f28037017102ae1f281f081532d8c48140418152256c480804109d62552020c041006e112c5be40a994d20106480895b0082256c48080a912ca01345bc40a992b62404054895f164a258c00689550a262de2054c6d50c7a0d444aa800d018e258a04fc6a90966281c197854d064209dc338866b04b6143428580a50222117404f4005908220ec3df87630a1a142c07780f1002e106c20c86730b320012001c69f00e61dac3bd87eb108a200441d876310821ec436e836d04460cbc340809f0006096c079827b04f2143c05a81890235027e3f5883b0ec61a7c36e836d04460cbc03980e50ef6045c286804711ba0974079409393ee0ae2044c089054101e61c7831480c71c8c5b7896f080a195a006c4a9001a3002026c69507ea0e1426486e315190036006804d07ea0e1405f402992f607340318984801b00a4006803700f21a541fa87230195022e3918a90801b00a4049800d05761012006c4a90052024c006808b155e111a045c6370c720d340a3800b145a34c4250868707061342031c5db0f8d00a60148063001a12a403bc421088d018e006812f00c61a2c5f6406380c600a42de8063021e20cc014800d0a7204bc33f807700b6158437488a904d21bec231808b0c1a02941978c30811700a425485ab0b5a06c40e383c50866147203bc0630052003409786fb0a7219fc2548343021e22a402181bd0f35018e01486b312a50136026800c80530034014804d8952111a023c08b022203ca01fccff0b5616c4137817d0c1a18bc6558b5b06fd00a6014803f001a)) (q (ReplayFast.packedGroup 6 0x102c42788550f761d2c15080e10755006e4c1800b121e24a416e80170082000c454825f0d561a341d9851f0512025200bc0031152260c0058b25002600344d2801716e204bc1b2886b0d36043c4a182ef008a213400d81550aba2bac5aa8a3d07fa021200dcb25002600344d284950c1a11b46fa4017964a004c4d98001002e213c5b88003115204bc345806a802f26cc5928013001a269400188a913061a6c487800b12520b743d887bb16a60b844a185cf030a2a942d280ad0409002e00581b7121e260c00188a90d22031c00986a5001a0c7c4d284950d361a546938a7b057a1bd402083b31c82250c02780450f721f345428839016200845b889cd0262210441d87b70f621efc13d82f701be04cc29f4015808a2132005c00b1656002c5b880130016003c4e589b3000627346be85db1a4e2d4c3dc883d14f620fa005c9b3000622a4097868b0016004c000806b109a011453d8942801726cc097868b000622a44c183650d5621ac59289cd0016074442787bb1a4e2d4a005c9b3025e1a2c00188a913060d94435824b1a4e07b41ce8b5301421eec42788f30fea11d402d860d173e15742d683f1034e040c1ad81530a4204940b34009809e010a003c07b0085000e00480ab002a002c00187ad0216125401981af038e0f9c34a869b000e0cec1d88a54800f002400a800b0f5a02ac24a8033038e1a541f38003004e126408580d70cea006c00b8007003a1c7474f8ac300f1007611983490e61006e00a800b0012125c3d640178016000c53440158ffe02ec00a810f010d005600580090176004c010805b005635f400a801d17d2001c15584390002095400b85db0901005e12a801b1032005c13f807c804725ec27a8904803b02ac004401791fa137c4924015801202ac487899517d21382005ca7b1762002c00b801500121a5424a8731194200c41c988a0802b002400b8695092a00ac6428014802f1a540058009002e008424b81050e620e4c64f89d5094615ca00bc05b0012000c02080ab045e030c00a8723025e005c0ce824b04361814616825704d6136c4bf4017815616b4610864d168900560058009000e1cc415c8393038a167c4fa816508a22b0c028400b8012000c10d8007087201045928025012e0aac00586f50e3a04bc5c6812b109e1eec1328c2d04ae00740ce80ab0b62280c0618d87159d002e3888009801200340098015001200340098b250176002c001832b0f6629942918dbe8017000c020812f0d1a00240068013164a02ec1a18ecf13c2031c6028017004500261a1805b000e10e40018041001225f40058013164a02ec4d28da9127a00b4097812d15be051442880650076031c5d1403b93520aac4be892306560f344c7402d8016004c00ac45b00231c7461c400b801225f400389a70686016c04084390022002c4d28e2100560aac4d485db053a1f1c421898f00ca2c5c491804d002900ae311823b0e46382c23b82290ca609b432c846f039216ba005c6b30012002a008c02d005624f400889230d6600244be834300b6001c21c800300821a444d28af116ee20ec53c8adf0162188c136872300b100b60018041005624f400889230d6600244be8007134e1a4415589a90bf213dc42080b10f6232244d281850b42169474f8ac3089e01541038e17015e0f6c2b9830e8057004453d8922802306dc008893d021e26a42db832b131d0046004897d065e000c0208257058e1acc003886d068610e43488011016226945788e2116ee15344218847030a062c0dd80650e96168458083ad074a17640ad835d06ce022c15589a90226191a008c6fd06d6047a004cb63000600ac008812f0152263c336800880230e043928bf2801326945e88923135216dc00382ab134e0d0c02d843900060104346812d0e06030436c801310a211fc0328640800f001c009800d001200445e889a506862bc402d808100060104016812f1d121a34096803f00721834317861d0096029405e832b0bb20c640b1859f078a361c25082b8807316b45e1802719d6175a016c62d0cf50046008802d00c600e4007862d155e00ec30740398012001c009800d002200b4710897d0686016c3518af10006010449e8257065e0afc01c854c807b25f449e82bf063a05840448bdf016a1dcc0674039830a18b4651402d8012001c009800d0057269400ac9a109be2422008c00700260034004800b9c420d0c578805b0d4625f40018041025e04b4565884d107a12cc49b893c800f00240088003001612842f980070022002c25085f30145001e36980070ff60ae40da80f4802317cc23f80bb00120d0c0018015002214a44f586f50e3a005e097805b0d52010400b8acb109e1eec04e868f04ca016c04e80410d1e04bc35480171596213c3dd816f0a562e8a00bc97d0a56260a008c015001217cc23f80bb164a000c0088017000e27ac38e812f171a008e1a1848500b60204001804105ea10d41e7802318f5005e2f980090686005c38e8a4713e211c200bc017002200540048343090a2c9402d80810006010417a812f171a00ac0118b28805700242f9847f079d008e3548257057e2b2c0a2857b163e213c426886902e61ec43c0850d0a16024409b83c302021df4023808d01e5005e2f9847f0176000c2bb401580120d0c2ae8c0514ce1c740d486ee802300241a186f5154d) (ReplayFast.packedGroup 5 0xc45486b1003a010415f831b06be00445b5800700161a04022852f056e11943dc87cd0d861534245891302ae1f6c66f816d0266063429f87890ee20122016c01f000e00842a587308057007c008893b02ea002a00fc02b005a007c34a402d805600b44be800d006500b6016802b0042016c01880339656004a018c01d0082000c454835f0d62001c008800b001a14bc4d4893d0372248a016c04d00570074008800311520104097821b0d561d445b5851e8047016c01080b0803b00740058077003a052c015800707da00740038d27006e04fc008800b004a00b4155821f001604bc02d8561004621ac09780070016000c4548219185e2bb2016c4950cee37d41fd80f5055e1332012c0070006053c012402b800e114a00ec01d1801009e08c8026803b02ac005809b002b136c17f400796e22c940098003115200444358015003a010c340857700222c94009886b000622a400a801d00861a0449c8129001a1dd4097800b005a00046b98006803b21ac0978b25002600340088003115200ac097868d0082005459280130022002c00188a9003a00b634a8495040a26b200ec68b10f224fc492890b008a1f341404015825e0054346801d00810056435812f164a004c00680031152004400a802b927a25f402283650f9a1aba00ac015003b01745e2401590d604bc00188a9164a004c3528011001601045b5821b002a034c3ee8681198d0056008800b000622a40008c2d002a301a00bc013005a003475b401180220074592800b081e005c2234027832e14b42874011803a005c34880270162004400e4027804e002c01582611216036c41b84eb134100ae013801d14f62494485897f00162c944db871b000622a402082c706ca1b545c68d250f9e1f2c3dd8a790eca20741ea401d804e002c015809b157e29ec08782b107da00840168495003900a64c3800b055600a2016c013001a000c4548ddb04e500ae015810f081d00ae009800d004e02ac4d04027898a3004005801b89be136c0558906802f12d41aa867700a60ce41438bea800b097c358831f0bb614bc00286be8017002c487801b1366005c01b898d0896079a00dc69b0016243c00d82ef0532250c4948983002e273412182dd10ee000c4548027025e21ac355836511b21f3c3e687d10f321ec43b3804500ca10746c6801300c2152c4ca828907be016c01a8ac913960aac0768b19030e02e40d981a2804f1a6c005801b02960bba00dc017001600dc00d802710d5006e00580370d22006c0588017004f07ac00ec0690ced006e00188a90d360b84020825f0766002c4948983002e2734121890f05ba1a3400d819d1502))) (q (q (ReplayFast.packedGroup 4 0x23dc005813506361ec400c8007001a2ca438d8911000a00ca008c00b000e0044006800311520074348801501620084594871b00b6010401182bf06360d7c00b8b6b003e1f0c3e787f110820bdc3ea881102c220e41d28241047a0094009871d0d1200a40178135091a1b7c306800f08562164059814103be044c2968027023a0fac2304029801a242a012c68114e5005600e8041000622a41af80150052003400389b70daa005c008800300ea30140098025047100a600e801100060054006801f0395005600e80410016001c6d98023000622a400b800d15ae213402280131802005402b857480470044006893f1856002a00fc00311521a4435886ab00450036006801780220074439400d802e00340638012801b0074020812f0d1a000c45486ab0ea221ac00f84c500222dac005800d1bc624f44be886d057e011402f87b90f9a213409e803c802f007c00e8021018e005a00fc011000600745b58007001622a401589fb1272007c04b80131afa0d4410d8de30042003c14888dd0a9a029c0c280f91705007e0158007002224e400f801d005a008402d803100261a0401480ff0c5a160401c8bcc80632cac016c01d008200440158939000622a4097886b0d1a343401a402b8056131400e80110d2a1bd4016805b006200d606280128063) (ReplayFast.packedGroup 3 0x1a5437a872b00261c94097800107ae0102000c001000e000c4548b49109a011449f84db1285001e005800714a5002e00280c9000e02040028003115204bc00680410d1a003c1958b2514c6002a007cbb1000900361eb80048017004c0398042800f02ac00280c9000a04bc3ff869b000622a449d80050d2a1cac0098045109a1ee437a800713220e8c15e80831879001e00d80ab13290016005800d000a25fc26f8904800b00140058007001a000c454801d0d2200540588b290e36008c18d804106be242c5ef87cd008a00ca002c691002a02c400b800f000622a400e804106be008c15f80110f761a3c010805b091a)) (q (ReplayFast.packedGroup 1 0xe6618001800a1ffc00080070802294a000c007000a000c45486950dea1cac3978725002604bc000869b06a20b94020868d001213d409d4001800a) (ReplayFast.packedGroup 0 0xc0558001115d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2139864 : (runProg 6 (evenMask 217) (s2139864,get4 s2139864 0) p2139864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h76 h112 h114 h115 h116 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2139864 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u70 Z1086 70),Z1799,(R u114 Z2792 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3934,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1295,(R Z2061 u112 112),(R u57 Z2953 57)⟩,⟨⟨Z618,(R Z4017 u76 76),Z618,Z618⟩,Z1459,Z2280,Z3270⟩,⟨⟨(R u65 Z835 65),Z4093,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1564,Z2427,Z3462⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3832,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1127 7),Z1880,Z2835⟩,⟨⟨(R u65 Z409 65),Z3956,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1345,(R u121 Z2106 121),(R u57 Z3110 57)⟩,⟨⟨(R u70 Z667 70),Z4036,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,(R Z2325 u125 125),Z3294⟩,⟨⟨(R Z921 u51 51),Z4113,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1585,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3521⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3876,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1178,(R u70 Z1938 70),Z2880⟩,⟨⟨(R Z469 u76 76),(R Z3979 u76 76),(R Z469 u76 76),(R Z469 u76 76)⟩,Z1377,(R Z2168 u122 122),Z3183⟩,⟨⟨(R u71 Z714 71),Z4054,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2348,Z3323⟩,⟨⟨Z976,Z4135,Z976,Z976⟩,(R u1 Z1658 1),Z2721,Z3591⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3907,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1246 121),Z1979,(R u57 Z2916 57)⟩,⟨⟨(R u44 Z534 44),Z3996,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1405,(R u44 Z2231 44),Z3236⟩,⟨⟨Z761,Z4074,Z761,Z761⟩,Z1536,Z2385,Z3386⟩,⟨⟨(R Z1027 u5 5),Z4164,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u114 Z1727 114),Z2761,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1095 70),(R Z1847 u108 108),(R u114 Z2797 114)⟩,⟨⟨(R u1 Z370 1),Z3942,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1306,(R u57 Z2072 57),(R u57 Z3003 57)⟩,⟨⟨(R Z627 u69 69),(R Z4021 u76 76),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1466,Z2291,Z3275⟩,⟨⟨Z850,Z4099,Z850,Z850⟩,Z1569,(R Z2432 u112 112),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1144 71),Z1886,Z2840⟩,⟨⟨Z424,Z3960,Z424,Z424⟩,Z1350,Z2117,(R u57 Z3117 57)⟩,⟨⟨(R u70 Z677 70),(R Z4040 u112 112),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,Z2329,Z3301⟩,⟨⟨Z929,Z4119,Z929,Z929⟩,Z1611,(R u115 Z2639 115),Z3546⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3880,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1196,(R u70 Z1946 70),Z2884⟩,⟨⟨Z480,Z3983,Z480,Z480⟩,Z1381,(R (R Z2217 u108 108) u123 123),Z3200⟩,⟨⟨(R u71 Z726 71),Z4060,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,Z2362,Z3335⟩,⟨⟨Z982,Z4139,Z982,Z982⟩,(R u65 Z1675 65),Z2729,Z3613⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3915,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1255 121),(R u71 Z1997 71),(R u57 Z2920 57)⟩,⟨⟨Z580,Z4005,Z580,Z580⟩,Z1414,(R u44 Z2235 44),Z3257⟩,⟨⟨Z792,Z4078,Z792,Z792⟩,Z1540,Z2392,Z3412⟩,⟨Z1039,Z1741,(R Z2776 u50 50),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),(R (R Z1851 u108 108) u116 116),Z2809⟩,⟨⟨(R u1 Z379 1),Z3946,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1318 u122 122),(R u57 Z2083 57),Z3052⟩,⟨⟨(R u6 Z638 6),(R Z4027 u76 76),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1477 u125 125),Z2302,Z3279⟩,⟨⟨(R u114 Z878 114),Z4103,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1573,(R u44 Z2440 44),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),Z1895,(R u115 Z2845 115)⟩,⟨⟨Z437,Z3969,Z437,Z437⟩,Z1365,Z2142,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z688 7),Z4046,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1496,Z2333,(R Z3314 u112 112)⟩,⟨⟨(R u115 Z939 115),Z4123,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1620,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3566⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3884,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1212,(R u70 Z1951 70),Z2899⟩,⟨⟨Z512,Z3987,Z512,Z512⟩,Z1386,(R Z2222 u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4064,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,Z2374,Z3373⟩,⟨⟨(R Z1000 u116 116),(R Z4145 u112 112),(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1687 u113 113),(R (R Z2747 u113 113) u125 125),Z3617⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3919,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1261 121),(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨⟨Z599,Z4009,Z599,Z599⟩,(R Z1424 u76 76),(R u44 Z2239 44),(R Z3262 u123 123)⟩,⟨⟨(R u1 Z804 1),(R Z4082 u112 112),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1546,Z2398,Z3422⟩,⟨(R Z1051 u69 69),(R u115 Z1775 115),Z2783,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3827,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),Z1866,Z2820⟩,⟨⟨(R u65 Z399 65),Z3951,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,(R u121 Z2098 121),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z648 6),(R Z4031 u76 76),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,Z2309,Z3283⟩,⟨⟨(R u114 Z889 114),Z4109,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1579,(R u57 Z2506 57),Z3510⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3868,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1168,(R u6 Z1912 6),(R u115 Z2850 115)⟩,⟨⟨Z454,Z3975,Z454,Z454⟩,(R Z1373 u123 123),Z2161,Z3179⟩,⟨⟨(R u7 Z700 7),Z4050,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1508,Z2341,Z3318⟩,⟨⟨Z952,Z4129,Z952,Z952⟩,Z1634,Z2667,Z3574⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3903 u76 76),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1223 57),(R u7 Z1967 7),(R Z2910 u116 116)⟩,⟨⟨(R Z521 u76 76),Z3992,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1390,(R u44 Z2227 44),Z3232⟩,⟨⟨Z751,Z4068,Z751,Z751⟩,Z1528,(R Z2379 u112 112),Z3380⟩,⟨⟨Z1004,Z4160,Z1004,Z1004⟩,Z1721,Z2753,Z3663⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3924 u112 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1291,Z2025,(R u57 Z2947 57)⟩,⟨⟨Z610,Z4013,Z610,Z610⟩,Z1451,(R u44 Z2243 44),Z3266⟩,⟨⟨(R u65 Z824 65),Z4089,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1553,Z2421,Z3441⟩,⟨(R u6 Z1067 6),(R u115 Z1784 115),Z2787,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),Z1829,Z2793⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3935,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1297,Z2064,(R u57 Z2956 57)⟩,⟨⟨Z619,(R Z4018 u76 76),Z619,Z619⟩,Z1460,Z2283,Z3272⟩,⟨⟨(R Z840 u113 113),(R Z4094 u112 112),(R Z840 u113 113),(R Z840 u113 113)⟩,Z1565,(R Z2429 u112 112),Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3833,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1130 7),Z1881,(R u115 Z2837 115)⟩,⟨⟨(R u65 Z411 65),Z3957,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1346,(R u121 Z2107 121),(R u57 Z3111 57)⟩,⟨⟨(R u70 Z668 70),Z4037,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,(R Z2326 u125 125),Z3295⟩,⟨⟨(R Z924 u51 51),Z4114,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1587,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3522⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3877,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1181,(R u70 Z1940 70),Z2881⟩,⟨⟨Z474,(R Z3980 u76 76),Z474,Z474⟩,Z1378,(R (R Z2169 u108 108) u122 122),Z3184⟩,⟨⟨(R u71 Z720 71),(R Z4055 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2351,Z3327⟩,⟨⟨Z977,Z4136,Z977,Z977⟩,(R u1 Z1659 1),Z2722,Z3593⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3909,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1249 121),(R u71 Z1991 71),(R u57 Z2917 57)⟩,⟨⟨(R u44 Z540 44),Z3997,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1406,(R u44 Z2232 44),Z3245⟩,⟨⟨(R (R Z787 u76 76) u112 112),Z4075,(R (R Z787 u76 76) u112 112),(R (R Z787 u76 76) u112 112)⟩,Z1537,Z2386,Z3388⟩,⟨⟨Z1032,Z4165,Z1032,Z1032⟩,(R u114 Z1731 114),Z2762,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1097 70),(R Z1848 u116 116),Z2803⟩,⟨⟨(R u1 Z373 1),(R Z3943 u76 76),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1309,(R u57 Z2074 57),(R u57 Z3011 57)⟩,⟨⟨(R Z628 u69 69),(R Z4022 u76 76),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2297,Z3276⟩,⟨⟨Z856,Z4100,Z856,Z856⟩,Z1570,(R Z2433 u112 112),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1146 71),Z1889,Z2841⟩,⟨⟨Z427,Z3961,Z427,Z427⟩,Z1356,(R u44 Z2121 44),(R u57 Z3118 57)⟩,⟨⟨(R u70 Z679 70),Z4043,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,Z2330,Z3303⟩,⟨⟨(R u115 Z931 115),Z4120,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1612,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3550⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3881,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1198,(R u70 Z1947 70),Z2885⟩,⟨⟨Z481,Z3984,Z481,Z481⟩,Z1382,(R (R Z2219 u108 108) u123 123),Z3204⟩,⟨⟨(R u71 Z727 71),Z4061,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1518,Z2363,Z3339⟩,⟨⟨Z985,(R Z4142 u112 112),Z985,Z985⟩,(R u65 Z1679 65),Z2730,Z3614⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3916,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1257 121),(R u71 Z1999 71),(R u57 Z2922 57)⟩,⟨⟨Z587,Z4006,Z587,Z587⟩,Z1416,(R u44 Z2236 44),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4079,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1541,Z2393,Z3413⟩,⟨Z1041,Z1757,(R u114 Z2780 114),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),Z1852,Z2810⟩,⟨⟨(R u1 Z386 1),Z3947,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1319 u122 122),Z2086,Z3074⟩,⟨⟨(R u6 Z642 6),(R Z4028 u76 76),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1478 u125 125),Z2304,Z3280⟩,⟨⟨(R u114 Z880 114),Z4104,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1575,Z2444,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),(R Z1900 u69 69),Z2846⟩,⟨⟨Z440,Z3971,Z440,Z440⟩,(R Z1370 u123 123),Z2148,Z3158⟩,⟨⟨(R u7 Z694 7),Z4047,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1497,Z2335,(R Z3315 u112 112)⟩,⟨⟨(R u115 Z942 115),(R Z4124 u112 112),(R u115 Z942 115),(R u115 Z942 115)⟩,Z1624,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3568⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3885,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1213,Z1952,(R Z2906 u116 116)⟩,⟨⟨Z513,Z3989,Z513,Z513⟩,Z1387,(R u44 Z2224 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z735,Z4065,Z735,Z735⟩,Z1523,(R Z2376 u112 112),Z3375⟩,⟨⟨(R Z1001 u116 116),(R Z4146 u112 112),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1693,(R (R Z2748 u113 113) u125 125),Z3619⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3920,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1263,(R u71 Z2004 71),(R u57 Z2929 57)⟩,⟨⟨(R Z601 u5 5),Z4010,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1425 u76 76),(R u44 Z2240 44),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z808 1),Z4085,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1547,Z2404,Z3424⟩,⟨(R Z1053 u69 69),(R u115 Z1778 115),(R u114 Z2784 114),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3828,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1122 7),Z1869,Z2821⟩,⟨⟨(R u65 Z402 65),Z3953,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1339,(R u121 Z2100 121),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4032,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1482,Z2311,Z3284⟩,⟨⟨Z892,Z4110,Z892,Z892⟩,Z1581,(R (R Z2511 u50 50) u51 51),Z3512⟩⟩,⟨⟨⟨Z190,Z3873,Z190,Z190⟩,Z1170,(R u6 Z1921 6),Z2856⟩,⟨⟨Z457,Z3976,Z457,Z457⟩,(R Z1374 u123 123),(R (R Z2164 u108 108) u122 122),Z3180⟩,⟨⟨(R u7 Z701 7),Z4051,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1509,Z2343,Z3319⟩,⟨⟨Z964,Z4130,Z964,Z964⟩,Z1637,Z2707,Z3575⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3904 u76 76),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1225 57),(R u7 Z1968 7),(R Z2911 u116 116)⟩,⟨⟨(R Z522 u76 76),Z3993,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1391,(R u44 Z2228 44),Z3233⟩,⟨⟨Z755,(R Z4069 u112 112),Z755,Z755⟩,Z1533,(R Z2381 u112 112),Z3382⟩,⟨⟨Z1013,Z4161,Z1013,Z1013⟩,(R u114 Z1722 114),Z2755,Z3670⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3929,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1292,Z2028,(R u57 Z2949 57)⟩,⟨⟨Z612,Z4014,Z612,Z612⟩,Z1453,(R u44 Z2247 44),Z3267⟩,⟨⟨(R u65 Z826 65),Z4090,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1561,Z2422,Z3443⟩,⟨(R u6 Z1073 6),(R u115 Z1786 115),Z2788,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3771,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),Z1832,Z2794⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3936,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1298,(R u57 Z2067 57),(R u57 Z3000 57)⟩,⟨⟨Z622,(R Z4019 u76 76),Z622,Z622⟩,Z1462,Z2285,Z3273⟩,⟨⟨Z845,Z4097,Z845,Z845⟩,Z1566,(R Z2430 u112 112),Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3835,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1139 71),Z1883,(R u115 Z2838 115)⟩,⟨⟨Z417,Z3958,Z417,Z417⟩,Z1347,(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨⟨(R u70 Z674 70),Z4038,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,(R Z2327 u125 125),Z3297⟩,⟨⟨Z925,(R Z4115 u112 112),Z925,Z925⟩,Z1609,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3524⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3878,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1184,(R u70 Z1941 70),Z2882⟩,⟨⟨Z475,Z3981,Z475,Z475⟩,Z1379,Z2170,Z3198⟩,⟨⟨(R u71 Z721 71),Z4058,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,Z2360,Z3328⟩,⟨⟨Z978,Z4137,Z978,Z978⟩,(R u65 Z1670 65),Z2723,Z3594⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3910,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1251 121),(R u71 Z1993 71),(R u57 Z2918 57)⟩,⟨⟨(R u44 Z543 44),(R Z3999 u112 112),(R u44 Z543 44),(R u44 Z543 44)⟩,Z1408,(R u44 Z2233 44),Z3246⟩,⟨⟨(R (R Z790 u76 76) u112 112),Z4076,(R (R Z790 u76 76) u112 112),(R (R Z790 u76 76) u112 112)⟩,Z1538,Z2388,Z3390⟩,⟨⟨Z1035,Z4166,Z1035,Z1035⟩,(R u114 Z1733 114),Z2767,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1099 70),(R (R Z1849 u108 108) u116 116),Z2806⟩,⟨⟨(R u1 Z376 1),(R Z3944 u76 76),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1312,(R u57 Z2076 57),(R u57 Z3012 57)⟩,⟨⟨Z633,(R Z4023 u76 76),Z633,Z633⟩,Z1471,Z2299,Z3277⟩,⟨⟨(R Z868 u50 50),Z4101,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1571,(R u44 Z2436 44),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),Z1890,(R u115 Z2843 115)⟩,⟨⟨Z431,(R Z3963 u112 112),Z431,Z431⟩,Z1360,Z2124,(R u57 Z3122 57)⟩,⟨⟨Z682,Z4044,Z682,Z682⟩,Z1493,Z2331,Z3305⟩,⟨⟨(R u115 Z933 115),Z4121,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1613,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3563⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3882,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1207,(R u70 Z1949 70),Z2887⟩,⟨⟨Z484,Z3985,Z484,Z484⟩,Z1383,(R (R Z2220 u108 108) u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4062,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,Z2365,Z3341⟩,⟨⟨Z991,(R Z4143 u112 112),Z991,Z991⟩,(R u65 Z1681 65),Z2736,Z3615⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3917,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1258 121),(R u71 Z2000 71),(R u57 Z2923 57)⟩,⟨⟨Z590,Z4007,Z590,Z590⟩,Z1419,(R u44 Z2237 44),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4080,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1544,Z2394,Z3415⟩,⟨Z1045,Z1773,Z2781,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),Z1858,Z2814⟩,⟨⟨Z391,Z3949,Z391,Z391⟩,(R Z1320 u122 122),(R u121 Z2093 121),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z4029 u76 76),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1479 u125 125),Z2306,Z3281⟩,⟨⟨(R u114 Z884 114),(R Z4105 u112 112),(R u114 Z884 114),(R u114 Z884 114)⟩,Z1576,Z2459,Z3508⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,(R u71 Z1155 71),(R Z1901 u69 69),Z2847⟩,⟨⟨Z443,Z3973,Z443,Z443⟩,(R Z1371 u123 123),Z2150,Z3177⟩,⟨⟨(R u7 Z695 7),Z4048,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2337,(R Z3316 u112 112)⟩,⟨⟨Z945,Z4127,Z945,Z945⟩,Z1625,Z2665,Z3570⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3886,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1216,Z1958,(R Z2907 u116 116)⟩,⟨⟨Z516,Z3990,Z516,Z516⟩,Z1388,(R u44 Z2225 44),Z3211⟩,⟨⟨Z745,Z4066,Z745,Z745⟩,Z1525,(R Z2377 u112 112),Z3376⟩,⟨⟨(R Z1002 u116 116),Z4158,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1716 u50 50),(R (R Z2751 u113 113) u125 125),Z3620⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3921,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,Z2013,(R u121 Z2944 121)⟩,⟨⟨(R Z602 u5 5),Z4011,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,(R u44 Z2241 44),Z3264⟩,⟨⟨(R u1 Z811 1),Z4087,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,Z2419,Z3427⟩,⟨Z1057,(R u115 Z1780 115),(R u114 Z2785 114),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3829,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1124 7),(R Z1875 u5 5),(R u115 Z2833 115)⟩,⟨⟨(R u65 Z405 65),Z3954,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1343,(R u121 Z2102 121),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u70 Z661 70),Z4033,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1483,Z2315,Z3291⟩,⟨⟨Z898,Z4111,Z898,Z898⟩,Z1582,(R u114 Z2586 114),Z3517⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3874,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1172,(R u6 Z1925 6),Z2859⟩,⟨⟨Z466,Z3977,Z466,Z466⟩,Z1375,(R (R Z2166 u108 108) u122 122),Z3181⟩,⟨⟨(R u7 Z704 7),Z4052,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1510,Z2345,Z3320⟩,⟨⟨Z972,Z4131,Z972,Z972⟩,Z1640,Z2713,Z3577⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3905,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1226 57),(R u7 Z1974 7),(R u57 Z2914 57)⟩,⟨⟨(R Z524 u76 76),Z3994,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1392,(R u44 Z2229 44),Z3234⟩,⟨⟨Z758,Z4072,Z758,Z758⟩,Z1534,Z2382,Z3384⟩,⟨⟨Z1019,Z4162,Z1019,Z1019⟩,Z1724,Z2756,Z3675⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3931,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1293,Z2034,(R u57 Z2950 57)⟩,⟨⟨Z613,(R Z4015 u76 76),Z613,Z613⟩,Z1455,Z2276,Z3268⟩,⟨⟨(R u65 Z830 65),Z4091,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1562,Z2424,Z3445⟩,⟨(R u6 Z1076 6),(R u115 Z1789 115),(R u114 Z2790 114),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3801,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1093 70),(R (R Z1846 u108 108) u116 116),(R u114 Z2796 114)⟩,⟨⟨Z368,Z3938,Z368,Z368⟩,Z1303,(R u57 Z2070 57),(R u57 Z3002 57)⟩,⟨⟨Z625,(R Z4020 u76 76),Z625,Z625⟩,Z1465,Z2287,Z3274⟩,⟨⟨Z847,Z4098,Z847,Z847⟩,Z1567,(R Z2431 u112 112),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1142 71),Z1884,(R u115 Z2839 115)⟩,⟨⟨Z421,Z3959,Z421,Z421⟩,Z1348,Z2112,(R u57 Z3116 57)⟩,⟨⟨(R u70 Z676 70),Z4039,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,(R Z2328 u125 125),Z3299⟩,⟨⟨(R u115 Z928 115),Z4118,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1610,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3534⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3879,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1186,(R u70 Z1944 70),Z2883⟩,⟨⟨Z477,Z3982,Z477,Z477⟩,Z1380,Z2214,Z3199⟩,⟨⟨(R u71 Z723 71),Z4059,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,Z2361,Z3333⟩,⟨⟨Z979,Z4138,Z979,Z979⟩,(R u65 Z1673 65),Z2724,Z3596⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3914,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1252 121),(R u71 Z1994 71),(R u57 Z2919 57)⟩,⟨⟨Z548,(R Z4000 u112 112),Z548,Z548⟩,Z1410,(R u44 Z2234 44),Z3247⟩,⟨⟨(R (R Z791 u76 76) u112 112),Z4077,(R (R Z791 u76 76) u112 112),(R (R Z791 u76 76) u112 112)⟩,Z1539,Z2390,Z3405⟩,⟨⟨Z1037,Z4167,Z1037,Z1037⟩,(R u114 Z1736 114),Z2768,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1100 70),(R (R Z1850 u108 108) u116 116),Z2808⟩,⟨⟨(R u1 Z377 1),Z3945,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1317 u122 122),(R u57 Z2081 57),(R u57 Z3015 57)⟩,⟨⟨(R u6 Z635 6),(R (R Z4024 u76 76) u112 112),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1476 u125 125),Z2300,Z3278⟩,⟨⟨(R u114 Z875 114),Z4102,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1572,Z2437,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),Z1892,(R u115 Z2844 115)⟩,⟨⟨Z433,(R Z3964 u112 112),Z433,Z433⟩,Z1362,(R u44 Z2130 44),(R u57 Z3123 57)⟩,⟨⟨Z686,Z4045,Z686,Z686⟩,Z1494,Z2332,Z3308⟩,⟨⟨(R u115 Z937 115),Z4122,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1618,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3564⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3883,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1210,(R u70 Z1950 70),Z2888⟩,⟨⟨Z496,Z3986,Z496,Z496⟩,Z1384,(R (R Z2221 u108 108) u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4063,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1520,Z2372,Z3372⟩,⟨⟨Z998,(R Z4144 u112 112),Z998,Z998⟩,(R u65 Z1684 65),Z2742,Z3616⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3918,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1260 121),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨Z596,Z4008,Z596,Z596⟩,(R Z1422 u76 76),(R u44 Z2238 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4081,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1545,Z2395,Z3417⟩,⟨Z1048,Z1774,Z2782,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3826,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1118 7),Z1860,Z2815⟩,⟨⟨(R u65 Z396 65),Z3950,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),(R u121 Z2096 121),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),(R Z4030 u76 76),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1480 u125 125),Z2307,Z3282⟩,⟨⟨(R u114 Z886 114),Z4108,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1578,(R u57 Z2505 57),Z3509⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3866,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u71 Z1156 71),(R u6 Z1909 6),(R u115 Z2849 115)⟩,⟨⟨Z453,Z3974,Z453,Z453⟩,(R Z1372 u123 123),Z2152,Z3178⟩,⟨⟨(R u7 Z697 7),Z4049,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2339,Z3317⟩,⟨⟨Z951,Z4128,Z951,Z951⟩,Z1626,Z2666,Z3572⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1220 57),(R u7 Z1962 7),(R Z2908 u116 116)⟩,⟨⟨Z519,Z3991,Z519,Z519⟩,Z1389,(R u44 Z2226 44),Z3231⟩,⟨⟨Z749,Z4067,Z749,Z749⟩,Z1526,(R Z2378 u112 112),Z3378⟩,⟨⟨(R Z1003 u116 116),Z4159,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1717 u50 50),(R (R Z2752 u113 113) u125 125),Z3641⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3923 u112 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1290,Z2019,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z609,Z4012,Z609,Z609⟩,Z1450,(R u44 Z2242 44),Z3265⟩,⟨⟨(R u65 Z821 65),Z4088,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,Z2420,Z3434⟩,⟨(R u6 Z1063 6),Z1783,(R u114 Z2786 114),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3830,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1126 7),Z1879,Z2834⟩,⟨⟨(R u65 Z408 65),Z3955,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1344,(R u121 Z2104 121),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z664 70),Z4035,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1485,(R Z2323 u125 125),Z3292⟩,⟨⟨Z903,Z4112,Z903,Z903⟩,Z1583,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3519⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3875,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1176,Z1926,Z2866⟩,⟨⟨(R Z468 u76 76),Z3978,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1376,(R (R Z2167 u108 108) u122 122),Z3182⟩,⟨⟨Z709,Z4053,Z709,Z709⟩,Z1511,Z2346,Z3321⟩,⟨⟨Z974,(R Z4132 u112 112),Z974,Z974⟩,(R u1 Z1647 1),Z2719,Z3589⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3906,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1229 57),(R u7 Z1978 7),(R u57 Z2915 57)⟩,⟨⟨Z528,Z3995,Z528,Z528⟩,Z1393,(R u44 Z2230 44),Z3235⟩,⟨⟨Z760,Z4073,Z760,Z760⟩,Z1535,Z2383,Z3385⟩,⟨⟨Z1022,Z4163,Z1022,Z1022⟩,(R u114 Z1725 114),Z2757,Z3683⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3933,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1294,(R Z2059 u112 112),(R u57 Z2952 57)⟩,⟨⟨Z616,(R Z4016 u76 76),Z616,Z616⟩,Z1457,Z2278,Z3269⟩,⟨⟨(R u65 Z832 65),Z4092,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1563,Z2425,Z3446⟩,⟨Z1079,Z1794,(R u114 Z2791 114),Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2139864 ok2139864)
