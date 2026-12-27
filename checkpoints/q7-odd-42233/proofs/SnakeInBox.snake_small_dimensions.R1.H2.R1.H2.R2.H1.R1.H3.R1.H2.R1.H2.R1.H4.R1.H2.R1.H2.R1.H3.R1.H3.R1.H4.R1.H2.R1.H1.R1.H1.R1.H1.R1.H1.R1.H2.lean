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
private def s2398691 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 131953610063926) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866543) (lf 17114587295)) (node (node (lf 663569) (lf 3457359) (lf 663569) (lf 663569)) (lf 16040583343) (lf 99135754491495030974873608) (lf 62129722712109)) (node (node (lf 1677893641) (lf 11274616837) (lf 1677893641) (lf 1677893641)) (lf 855785096552431766) (lf 16174948559) (lf 132507191877809)) (node (node (lf 1318945) (lf 13422362641) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 52233044189259) (lf 141304358756543))) (node (node (node (lf 565253) (lf 3227941) (lf 565253) (lf 565253)) (node (lf 129204227498147) (lf 117660629778496) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 140752388325584)) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 120410416455883) (lf 16175177901)) (node (node (lf 120407194820755) (lf 15704342533) (lf 120407194820755) (lf 120407194820755)) (lf 31339638497305) (lf 14295916691) (lf 811059)) (node (node (lf 11208532131) (lf 17046683665) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 120410684874907) (lf 70926889525313))) (node (node (node (lf 237585) (lf 3375405) (lf 237585) (lf 237585)) (node (lf 4094009381) (lf 119860995244116) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 1949894)) (node (node (lf 117108525670547) (lf 3424627) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 14832738507) (lf 132507192090831)) (node (node (lf 12684861595) (lf 12214255623) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 120960574963860) (lf 7986667575)) (node (node (lf 12148056227) (lf 98967321215016) (lf 12148056227) (lf 12148056227)) (lf 9298023808194401697948) (lf 14832853197) (lf 17249050817))) (node (node (node (lf 647199) (lf 3506491) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (lf 14295867589) (lf 58830516477995)) (node (node (lf 84022336846697872777953286) (lf 3506557) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 846776247694688404) (lf 14027448523) (lf 62129856946281)) (node (node (lf 6375596059) (lf 16912449543) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 122060220711062) (lf 141304224653501)) (node (node (lf 12282306727) (lf 109963242962996) (lf 12282306727) (lf 12282306727)) (lf 69823216705567) (lf 1826911) (lf 3514795)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828755251310133384) (lf 105565599039546) (lf 828755251310133384) (lf 828755251310133384)) (lf 7084410014100092207262) (lf 140202699612367)) (node (node (lf 1712273) (lf 3359063) (lf 1712273) (lf 1712273)) (lf 62125695672361) (lf 936859236700815496) (lf 68727060930605)) (node (node (lf 50031738724379) (lf 12214255621) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 8855378520966094717072) (lf 1153054011731837104)) (node (node (lf 10805829789) (lf 14362001425) (lf 10805829789) (lf 10805829789)) (lf 68723570860077) (lf 52232909905947) (lf 140754602934462))) (node (node (node (lf 1613957) (lf 3227943) (lf 1613957) (lf 1613957)) (node (lf 129205167055019) (lf 136352327729216) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 140752388227232)) (node (node (lf 12013756563) (lf 3309933) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 120410416439491) (lf 16980484269)) (node (node (lf 981871590655615122) (lf 16643981317) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 14698569923) (lf 1720498)) (node (node (lf 12013854883) (lf 12214255640) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 990912328639266970) (lf 17249067261))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 14161633475) (lf 15973531814)) (node (node (lf 954848892909928580) (lf 3408249) (lf 954848892909928580) (lf 954848892909928580)) (lf 93091568007182266614972436) (lf 15906513101) (lf 16175194287)) (node (node (lf 14832378013) (lf 12886007872) (lf 14832378013) (lf 14832378013)) (lf 1116998273120780456) (lf 1761367) (lf 17181909176)) (node (node (lf 12148121765) (lf 109962437656616) (lf 12148121765) (lf 12148121765)) (lf 1564735) (lf 139103053766869) (lf 17248952513))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 139653681234026) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 13355938164155175485482)) (node (node (lf 118208171532435) (lf 3408255) (lf 118208171532435) (lf 118208171532435)) (lf 93696104730989123407855638) (lf 13893198023) (lf 62129856913457)) (node (node (lf 86441664369572614550798358) (lf 196625) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911211163) (lf 5839167513) (lf 140754468700348)) (node (node (lf 6715398561535624495238) (lf 128654940913716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405495) (lf 69825364451359) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 119859250413626) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588483047582) (lf 9371950412022486253726)) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 1663051) (lf 132507057873069)) (node (node (lf 10404368998033204142098) (lf 12885991488) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558553) (lf 5704933443) (lf 1153054011597390000)) (node (node (lf 1335331) (lf 15704342545) (lf 1335331) (lf 1335331)) (lf 68723839311925) (lf 12765570287955624935450) (lf 70927023841401))) (node (node (node (lf 581639) (lf 3424553) (lf 581639) (lf 581639)) (node (lf 1053944579064430763) (lf 117661166649416) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 1594332548849745954)) (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (lf 12148170915) (lf 981897982156300482) (lf 62129856929871)) (node (node (lf 4093878299) (lf 17046683653) (lf 4093878299) (lf 4093878299)) (lf 101717107974313) (lf 51132995624981) (lf 8389566549)) (node (node (lf 29139809902627) (lf 14227767320) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 68725718605909) (lf 17249067249))) (node (node (node (lf 1679517) (lf 3408183) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 131955757547606) (lf 11879686309) (lf 11879686309)) (lf 117111478853827) (lf 66527500509225)) (node (node (lf 17044108140563) (lf 3539321) (lf 17044108140563) (lf 17044108140563)) (lf 101716973740181) (lf 8707854109071898132676) (lf 16040943823)) (node (node (lf 8117414157133615939732) (lf 14228185172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 52232641470487) (lf 70926889492573)) (node (node (lf 30239724216359) (lf 128654135607336) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 14832804045) (lf 3195139))) (node (node (node (lf 1695879) (lf 3473729) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 138555109113976) (lf 11879702695) (lf 11879702695)) (lf 13893181639) (lf 130857723322570)) (node (node (lf 963857191810515078) (lf 3539327) (lf 963857191810515078) (lf 963857191810515078)) (lf 105015777091763) (lf 16040714439) (lf 111225898279995991999184944)) (node (node (lf 14966595743) (lf 12080021521) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 8120868937) (lf 69826438225983)) (node (node (lf 57727649128485) (lf 139650057355316) (lf 57727649128485) (lf 57727649128485)) (lf 106115691372719) (lf 14967070935) (lf 3326221)))) (node (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 10994736874783114616866) (lf 138550948364346) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96718788228421268288241696) (lf 17248805025)) (node (node (lf 82814444134824463330082835) (lf 3342687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7084346957107568115856) (lf 58829979639883) (lf 139104127639757)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136281) (lf 6107586579) (lf 958515)) (node (node (lf 2886000675) (lf 16643981329) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 121510733439131) (lf 70927023808577))) (node (node (node (lf 1630343) (lf 3162411) (lf 1630343) (lf 1630343)) (node (lf 7315234859) (lf 136352864600136) (lf 7315234859) (lf 7315234859)) (lf 6644359235) (lf 15839297700)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 6241787981) (lf 69826438324303)) (node (node (lf 6241394717) (lf 1105944) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 121510330785941) (lf 8121147479)) (node (node (lf 95119098552483) (lf 16107044888) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 68725718556749) (lf 17249050873))) (node (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (node (lf 15906349229) (lf 128657491050586) (lf 15906349229) (lf 15906349229)) (lf 14295802051) (lf 61030211084331)) (node (node (lf 47832447000599) (lf 3391869) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 6375989323) (lf 17114718415)) (node (node (lf 4228128799) (lf 15704342535) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 122609976533143) (lf 14020102025498824769596)) (node (node (lf 100616656707747) (lf 139649252048936) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956079) (lf 16980353181) (lf 3350935))) (node (node (node (lf 927837191354318982) (lf 3490121) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 14430036163) (lf 130857655943338)) (node (node (lf 2214797335) (lf 1187845) (lf 2214797335) (lf 2214797335)) (lf 105015642742935) (lf 62127843434569) (lf 111225898279994892218925104)) (node (node (lf 12819095703) (lf 12482723857) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 1549304248285167688) (lf 14093889002892771967038)) (node (node (lf 89464347826477860678582280) (lf 116560447045686) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117023) (lf 14967038159) (lf 3260687))))) (node (node (node (node (node (lf 286727) (lf 3195157) (lf 286727) (lf 286727)) (node (lf 6789194545579406164104) (lf 136351656640566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866527) (lf 122610245099727)) (node (node (lf 1187977) (lf 3342673) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 114912455614661) (lf 68726792478797)) (node (node (lf 3825410069) (lf 11275378728) (lf 3825410069) (lf 3825410069)) (lf 855784546461073558) (lf 14027432137) (lf 141303419347153)) (node (node (lf 35736342749209) (lf 13422960712) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504365) (lf 52233044189211) (lf 140203773386943))) (node (node (node (lf 1122437) (lf 3309861) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 119859653066816) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 122060556337312)) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 120410282221763) (lf 139104396091597)) (node (node (lf 120409073901723) (lf 15704563818) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119913) (lf 14698602707) (lf 679987)) (node (node (lf 11476967587) (lf 17046839422) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 999920078253867210) (lf 70926621089857))) (node (node (node (lf 368657) (lf 3522861) (lf 368657) (lf 368657)) (node (lf 7315234853) (lf 128657088397396) (lf 7315234853) (lf 7315234853)) (lf 14161584323) (lf 1949862)) (node (node (lf 117110136283283) (lf 3539315) (lf 117110136283283) (lf 117110136283283)) (lf 93089501971846011145191444) (lf 15906480331) (lf 132507192090799)) (node (node (lf 14832345243) (lf 12214919222) (lf 14832345243) (lf 14832345243)) (lf 864792845495992488) (lf 117112082825364) (lf 2039929)) (node (node (lf 99517413531813) (lf 100066832859176) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 16980353243) (lf 17249018097))) (node (node (node (lf 647215) (lf 3522875) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 131957099724906) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 13355938164705535475786)) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163456660) (lf 14027448519) (lf 70926084202605)) (node (node (lf 4228112407) (lf 16912539772) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 999917328870719638) (lf 141304224522429)) (node (node (lf 11745419427) (lf 116560312827956) (lf 11745419427) (lf 11745419427)) (lf 69823216672815) (lf 69825364451415) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 828759099802173576) (lf 109963645616186) (lf 828759099802173576) (lf 828759099802173576)) (lf 9371810785588751548590) (lf 140202699612319)) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 110514207752328) (lf 13429734148749316948012)) (node (node (lf 50031738740763) (lf 12214902838) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813337) (lf 1728595) (lf 1085498367919390896)) (node (node (lf 12953329823) (lf 14362484822) (lf 12953329823) (lf 12953329823)) (lf 68723570860061) (lf 52232909840411) (lf 1153061708313116862))) (node (node (node (lf 73735) (lf 3309863) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 138551351017536) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 140752254009504)) (node (node (lf 14161240211) (lf 3342701) (lf 14161240211) (lf 14161240211)) (lf 3691405347) (lf 129206509461699) (lf 9298240007368015970476)) (node (node (lf 1286173) (lf 16644087928) (lf 1286173) (lf 1286173)) (lf 66524816023577) (lf 14698569875) (lf 8389599349)) (node (node (lf 12013887651) (lf 12482723864) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 999919527894007962) (lf 141304359002305))) (node (node (node (lf 1417361) (lf 3473717) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (lf 945866985711370435) (lf 66528037642313)) (node (node (lf 954862087049461892) (lf 3424633) (lf 954862087049461892) (lf 954862087049461892)) (lf 93091568025196665124454420) (lf 14832738501) (lf 140203907735759)) (node (node (lf 12684861589) (lf 13422362631) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764072) (lf 6376054867) (lf 17181909176)) (node (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 121510733455517) (lf 9482770506747171700928))) (node (node (node (lf 1695889) (lf 3375425) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 136355548954736) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 131407546245323)) (node (node (lf 118209782145171) (lf 3441023) (lf 118209782145171) (lf 118209782145171)) (lf 93696104703966975552176150) (lf 14966972619) (lf 62129722695761)) (node (node (lf 10805829787) (lf 1187864) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 8120885321) (lf 139104060407996)) (node (node (lf 1384489) (lf 131953475846196) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 69825364418639) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 128655343566906) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 14967087313)) (node (node (lf 5570207763) (lf 3490139) (lf 5570207763) (lf 5570207763)) (lf 106114751766697) (lf 50032947060803) (lf 16980484331)) (node (node (lf 87421711769747) (lf 13422362629) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023607) (lf 5704933395) (lf 974965)) (node (node (lf 2617548835) (lf 15704662122) (lf 2617548835) (lf 2617548835)) (lf 68723839311917) (lf 12765561280206010400794) (lf 70927023841393))) (node (node (node (lf 1122439) (lf 3457321) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 15906414757)) (node (node (lf 46732801122323) (lf 3408241) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 1053955576194228418) (lf 62129856929839)) (node (node (lf 6241361947) (lf 17046741118) (lf 6241361947) (lf 6241361947)) (lf 136901614297269) (lf 6241820693) (lf 8389566517)) (node (node (lf 29140078370853) (lf 14362001432) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472885) (lf 51133398294557) (lf 141304358904001))) (node (node (node (lf 1679533) (lf 3424567) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 136353804124246) (lf 15906250925) (lf 15906250925)) (lf 13490495683) (lf 1925227)) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (lf 99517816152213) (lf 1695823) (lf 16040943791)) (node (node (lf 1302559) (lf 14362001415) (lf 1302559) (lf 1302559)) (lf 11584834534455804051498) (lf 103367511432038389123694614) (lf 70926889492541)) (node (node (lf 10846892702916925472774) (lf 131952670539816) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 35738356211759) (lf 16980353237) (lf 3219847))) (node (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 139654620758136) (lf 12819243183) (lf 12819243183)) (lf 14430052551) (lf 130857723322538)) (node (node (lf 963870386419851398) (lf 57349) (lf 963870386419851398) (lf 963870386419851398)) (lf 101717107957911) (lf 16040845519) (lf 111225344864161882050265136)) (node (node (lf 10671579287) (lf 12080783412) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 5704851481) (lf 14093889002893308969054)) (node (node (lf 89462576903014139050622984) (lf 102266795671606) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691372703) (lf 14967070927) (lf 3162383)))) (node (node (node (node (lf 73733) (lf 3277089) (lf 73733) (lf 73733)) (node (lf 10994736881380318601250) (lf 139650460008506) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 96718788228421268288176160) (lf 17248788689)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 58829979607107) (lf 139104127639725)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542185) (lf 14430150867) (lf 974947)) (node (node (lf 3422871587) (lf 16644186232) (lf 3422871587) (lf 3422871587)) (lf 95507501207548606221221916) (lf 121510733373595) (lf 70927023743041))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703013) (lf 138551887888456) (lf 3288703013) (lf 3288703013)) (lf 6644392003) (lf 1605796)) (node (node (lf 83417800140907063963435012) (lf 3539313) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824099) (lf 7315628109) (lf 69826438324271)) (node (node (lf 6241361941) (lf 11274616839) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 117112149942421) (lf 8121147447)) (node (node (lf 99517145063587) (lf 16643981336) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 68725718556701) (lf 141304224751809))) (node (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 131956025983066) (lf 3288719403) (lf 3288719403)) (lf 117111747322053) (lf 59930565173323)) (node (node (lf 30238650327059) (lf 3416479) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163571364) (lf 7449731147) (lf 17114718383)) (node (node (lf 6375612447) (lf 16107044871) (lf 6375612447) (lf 6375612447)) (lf 105016045559987) (lf 122060220809414) (lf 14020102025498287898684)) (node (node (lf 11342766243) (lf 100067638165556) (lf 11342766243) (lf 11342766243)) (lf 69823350956063) (lf 139103053717709) (lf 3416479))) (node (node (node (lf 139273) (lf 3162443) (lf 139273) (lf 139273)) (lf 16040452267) (lf 14430101703) (lf 1941613)) (node (node (lf 3825410071) (lf 1187973) (lf 3825410071) (lf 3825410071)) (lf 855785096552530086) (lf 62127843418185) (lf 141303419363565)) (node (node (lf 14966579351) (lf 12483436602) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 1549304248285069336) (lf 14093884494345342271550)) (node (node (lf 89464347826477860678565896) (lf 117659958689846) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015911309487) (lf 17114587351) (lf 3293455))))) (node (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 828759099802173604) (lf 138550679928886) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551833775) (lf 140202699612375)) (node (node (lf 1319057) (lf 3375445) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 114912455614601) (lf 68726792478765)) (node (node (lf 84626873552489231146975240) (lf 12080021509) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1515577) (lf 16174948557) (lf 132507057660081)) (node (node (lf 35736342732825) (lf 14227767313) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504349) (lf 51133398278171) (lf 140754603065566))) (node (node (node (lf 1220741) (lf 3162407) (lf 1220741) (lf 1220741)) (node (lf 102816082649251) (lf 128655746220096) (lf 102816082649251) (lf 102816082649251)) (lf 106115557105825) (lf 140752388325536)) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (lf 3557187619) (lf 129206375243971) (lf 139104396091565)) (node (node (lf 120409073868947) (lf 16107044869) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119897) (lf 14430134467) (lf 13651122103079349665842)) (node (node (lf 12013838499) (lf 11274616856) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 999920078253867162) (lf 141304359002361))) (node (node (node (lf 630801) (lf 3375413) (lf 630801) (lf 630801)) (node (lf 7315365933) (lf 131955623329876) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 15973531814)) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025198314593337380) (lf 14027432133) (lf 17114734831)) (node (node (lf 10805813397) (lf 12482723847) (lf 10805813397) (lf 10805813397)) (lf 1116998273120780468) (lf 990909030104334484) (lf 113643749955258445950943288)) (node (node (lf 11611218085) (lf 102265856147496) (lf 11611218085) (lf 11611218085)) (lf 9298010295745849426076) (lf 14832853149) (lf 141303956250817))) (node (node (node (lf 9961593105864873607174) (lf 3277117) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 13355938164705535475754)) (node (node (lf 84023517546408279781031942) (lf 3359103) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 14966989007) (lf 62129856946257)) (node (node (lf 6375596055) (lf 17046683655) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 5839167561) (lf 140754468831452)) (node (node (lf 12282290339) (lf 117659824472116) (lf 12282290339) (lf 12282290339)) (lf 69823216672799) (lf 52232909938719) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 1335431) (lf 1335431)) (node (lf 828759099802157192) (lf 116560715481146) (lf 828759099802157192) (lf 828759099802157192)) (lf 9371810785588751548574) (lf 140202699579599)) (node (node (lf 1543675923) (lf 3178841) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 114362699792520) (lf 16175177963)) (node (node (lf 50031738707987) (lf 12482723845) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 5839167571) (lf 9445818464107209818288)) (node (node (lf 12953329821) (lf 14630469649) (lf 12953329821) (lf 12953329821)) (lf 35738221977645) (lf 12765570287955625001034) (lf 140203706269886))) (node (node (node (lf 188423) (lf 3375401) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 139650862661696) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 7181459523)) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 129207314800843) (lf 1957999)) (node (node (lf 2214830107) (lf 16912449541) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 8043744303020015894674) (lf 8121131093)) (node (node (lf 801734203301724323) (lf 12885426200) (lf 801734203301724323) (lf 801734203301724323)) (lf 139100906021021) (lf 1810525) (lf 17249067257))) (node (node (node (lf 1679505) (lf 3522869) (lf 1679505) (lf 1679505)) (node (lf 12684992683) (lf 119861129461846) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 66528037642281)) (node (node (lf 954862087519248516) (lf 3449251) (lf 954862087519248516) (lf 954862087519248516)) (lf 93091568025198314593222676) (lf 15906480325) (lf 140203907735727)) (node (node (lf 14832345237) (lf 13422878792) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 6376054807) (lf 2039992)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 35738356244527) (lf 139103053766861) (lf 3162371))) (node (node (node (lf 1302663) (lf 3408193) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 138554572243056) (lf 7449600047) (lf 7449600047)) (lf 13490512067) (lf 131407546245291)) (node (node (lf 118209782210711) (lf 3473791) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407757334) (lf 16040714443) (lf 62129722499121)) (node (node (lf 10805829783) (lf 11274616849) (lf 10805829783) (lf 10805829783)) (lf 7010609527555859234970) (lf 5839069209) (lf 1153060608667254972)) (node (node (lf 26940786663461) (lf 136351522422836) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 69825364418591) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 131953878499386) (lf 58827831861283) (lf 58827831861283)) (lf 96716463925156082222497824) (lf 17248805085)) (node (node (lf 1812127763) (lf 3277149) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 58829979623499) (lf 15906726093)) (node (node (lf 102815008792731) (lf 13422862408) (lf 102815008792731) (lf 102815008792731)) (lf 31339772715033) (lf 6107619411) (lf 958563)) (node (node (lf 2885984291) (lf 16107044881) (lf 2885984291) (lf 2885984291)) (lf 68723839311901) (lf 12765570287405265141786) (lf 70927023841345))) (node (node (node (lf 1237127) (lf 3506473) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 128656283091016) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 1933508)) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 1053962173398221003) (lf 69826572574799)) (node (node (lf 2214830101) (lf 1187975) (lf 2214830101) (lf 2214830101)) (lf 106115288719529) (lf 102762974726246480931749908) (lf 7852433461)) (node (node (lf 10773096719422698307588) (lf 14630469656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 139101174472877) (lf 68725718605901) (lf 17249067201))) (node (node (node (lf 918828892453732484) (lf 3473719) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 138552827412566) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 61030211084387)) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447589) (lf 6376005711) (lf 140203773485263)) (node (node (lf 2214846491) (lf 14362402902) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051482) (lf 122609976631495) (lf 14020102025498824900700)) (node (node (lf 10846928735012479320070) (lf 136350717116456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 35738356211743) (lf 14832803997) (lf 3227907))) (node (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 139654889193596) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 1105925) (lf 18143619768341) (lf 18143619768341)) (lf 101717107859607) (lf 8781650092566125297862) (lf 111225898279995991998988336)) (node (node (lf 12819095707) (lf 12214255633) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 8120868889) (lf 14093889002893308969022)) (node (node (lf 89464347826477860678582308) (lf 105565330604086) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117047) (lf 17114587355) (lf 3211535)))) (node (node (node (node (lf 172037) (lf 3293473) (lf 172037) (lf 172037)) (node (lf 129204361732267) (lf 109964048269376) (lf 129204361732267) (lf 129204361732267)) (lf 96718788228421268019740704) (lf 14832771233)) (node (node (lf 10403094675) (lf 3195235) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 12175256455500821782594) (lf 16980517101)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542169) (lf 14698586323) (lf 974899)) (node (node (lf 6644097059) (lf 16912449553) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 122610245066955) (lf 70926889590897))) (node (node (node (lf 756683911430455428) (lf 3244331) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094042157) (lf 139651399532616) (lf 4094042157) (lf 4094042157)) (lf 97322144410151951708749891) (lf 15839297700)) (node (node (lf 83418980732527781374738436) (lf 3359091) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550824083) (lf 100344827939109294114947140) (lf 13503521126143666798638)) (node (node (lf 10805813403) (lf 12080021511) (lf 10805813403) (lf 10805813403)) (lf 136902151184565) (lf 121510330671253) (lf 8523800663)) (node (node (lf 11342749859) (lf 16912449560) (lf 11342749859) (lf 11342749859)) (lf 7084401006900703232156) (lf 12839352759550854397980) (lf 17249050865))) (node (node (node (lf 647175) (lf 3440955) (lf 647175) (lf 647175)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (lf 13758963909) (lf 59930565173291)) (node (node (lf 47832446984211) (lf 3441021) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163571348) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 2080595991) (lf 16643981319) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 122060220809366) (lf 14020088509751603462204)) (node (node (lf 100617059377319) (lf 102266661453876) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 139103053717661) (lf 3449251))) (node (node (node (lf 270353) (lf 3457357) (lf 270353) (lf 270353)) (lf 12819226791) (lf 7896134315035445444742) (lf 68727060930667)) (node (node (lf 18143619751945) (lf 196613) (lf 18143619751945) (lf 18143619751945)) (lf 855785096552530070) (lf 12396576851988690042896) (lf 132507192107217)) (node (node (lf 14966841503) (lf 12885426193) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 1794139) (lf 141304358887647)) (node (node (lf 97318121824421) (lf 119858981978166) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 14967038111) (lf 3326223))))) (node (node (node (node (node (lf 548899) (lf 3277077) (lf 548899) (lf 548899)) (node (lf 792726454291169416) (lf 139650191573046) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551833759) (lf 122610245099679)) (node (node (lf 1450129) (lf 3424597) (lf 1450129) (lf 1450129)) (lf 62126769446959) (lf 114362699792580) (lf 68727060930637)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 16174948553) (lf 1153054011731837136)) (node (node (lf 10625473221738958618640) (lf 14228267092) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860085) (lf 51133398212635) (lf 140754603065534))) (node (node (node (lf 1351813) (lf 3211559) (lf 1351813) (lf 1351813)) (node (lf 129204361715875) (lf 131954281152576) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 1153043565163184288)) (node (node (lf 14161207443) (lf 3539307) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 129207314784459) (lf 16980484301)) (node (node (lf 837756402579759250) (lf 16107217008) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953443865) (lf 14430134419) (lf 1728691)) (node (node (lf 11476983971) (lf 12080021528) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 999920078253801626) (lf 141304359002353))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 90673421238059478307651620) (lf 136353669906516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14161600707) (lf 1622182)) (node (node (lf 810733704834072708) (lf 3375481) (lf 810733704834072708) (lf 810733704834072708)) (lf 93091568025198314593337364) (lf 14832771277) (lf 16175194319)) (node (node (lf 12684894365) (lf 12885426183) (lf 12684894365) (lf 12684894365)) (lf 1116994424628740264) (lf 120960574849172) (lf 2097401)) (node (node (lf 12148088997) (lf 105564391079976) (lf 12148088997) (lf 12148088997)) (lf 9298023808193998979228) (lf 121510733455565) (lf 17249018049))) (node (node (node (lf 1302673) (lf 3277119) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 138554169589866) (lf 7449468971) (lf 7449468971)) (lf 43435608825923) (lf 13355938164705535279146)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (lf 93696104730989123407855654) (lf 16040730831) (lf 62129856946225)) (node (node (lf 6375858207) (lf 17046757502) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 8120885333) (lf 140754468831420)) (node (node (lf 12282355879) (lf 119858847760436) (lf 12282355879) (lf 12282355879)) (lf 96111964126363120197550110) (lf 69825364451407) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (lf 9371810785588751483038) (lf 140202699579551)) (node (node (lf 1812111379) (lf 3359067) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 114362699776136) (lf 132507057873101)) (node (node (lf 10404224882845128286226) (lf 12885426181) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558569) (lf 6107603027) (lf 1153054011731607728)) (node (node (lf 864779649745649808) (lf 14630920282) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738221977629) (lf 12765570287955625000986) (lf 2105473))) (node (node (node (lf 319495) (lf 3408169) (lf 319495) (lf 319495)) (node (lf 1053937981860438178) (lf 116561655005256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 7181459491)) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 129207314768067) (lf 69826572574827)) (node (node (lf 1946378261) (lf 16912523388) (lf 1946378261) (lf 1946378261)) (lf 106115288719541) (lf 1744981) (lf 8121131061)) (node (node (lf 1351717) (lf 13422362648) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 51133398294605) (lf 141304358969537))) (node (node (node (lf 1417373) (lf 3359031) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 128657222615126) (lf 15906218155) (lf 15906218155)) (lf 42336097181763) (lf 62129453998121)) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (lf 101716973740197) (lf 15906611405) (lf 17114718443)) (node (node (lf 14832607389) (lf 14227767303) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 7986667543) (lf 2072701)) (node (node (lf 30239321546787) (lf 119858042454056) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244511) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 1433735) (lf 3440961) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 139654083887216) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 130307900137643)) (node (node (lf 819742003734659206) (lf 3506559) (lf 819742003734659206) (lf 819742003734659206)) (lf 93696104730988573316399126) (lf 14966972615) (lf 111225898279995991999184976)) (node (node (lf 12819112095) (lf 11275477032) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 8120885273) (lf 2089087)) (node (node (lf 57727649128487) (lf 138550545711156) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117051) (lf 12913148743045081579550) (lf 3293453)))) (node (node (node (node (lf 873787397950718084) (lf 3408159) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994520702001000833058) (lf 136351925076026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96718788228421268288241712) (lf 17248805073)) (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (lf 132504104607913) (lf 50033081278531) (lf 15906726061)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 6107586627) (lf 958547)) (node (node (lf 6644080675) (lf 16107315312) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 121510733439179) (lf 70927023808625))) (node (node (node (lf 1368199) (lf 3522857) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 131954818023496) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 1933476)) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (lf 12282388643) (lf 6241755211) (lf 69826572574767)) (node (node (lf 4093911069) (lf 196615) (lf 4093911069) (lf 4093911069)) (lf 136902151184567) (lf 121510330785989) (lf 8523817079)) (node (node (lf 10773132750418740527108) (lf 15704342552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139101174472861) (lf 68725718605853) (lf 141304224751857))) (node (node (node (lf 253969) (lf 3522871) (lf 253969) (lf 253969)) (node (lf 15906218149) (lf 139652339056726) (lf 15906218149) (lf 15906218149)) (lf 13758931139) (lf 61030211084363)) (node (node (lf 47830836387863) (lf 3375485) (lf 47830836387863) (lf 47830836387863)) (lf 101716973625493) (lf 7449747535) (lf 140203773485231)) (node (node (lf 2214846487) (lf 14630469639) (lf 2214846487) (lf 2214846487)) (lf 11584825526706189451290) (lf 118211661586583) (lf 14020102025498824900668)) (node (node (lf 96218610196643) (lf 138549740404776) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956087) (lf 16980353229) (lf 3252619))) (node (node (node (lf 1695919) (lf 3457347) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 13893165251) (lf 129758144315562)) (node (node (lf 1677910037) (lf 139269) (lf 1677910037) (lf 1677910037)) (lf 105015642841255) (lf 1712209) (lf 111225898279995991730552880)) (node (node (lf 14966579355) (lf 12215001142) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 8120770585) (lf 14093889002893308837950)) (node (node (lf 89464347790445215167578120) (lf 109963377180726) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117039) (lf 14967070879) (lf 3244303)))) (node (node (node (node (lf 303109) (lf 3178789) (lf 303109) (lf 303109)) (node (lf 102815948431523) (lf 116561118134336) (lf 102815948431523) (lf 102815948431523)) (lf 96718788228420168508112928) (lf 17248690337)) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 113813212455107) (lf 16175177933)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023605) (lf 14295916739) (lf 811091)) (node (node (lf 6644129827) (lf 16912621692) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 122610245066907) (lf 70926889590849))) (node (node (node (lf 900799099506311300) (lf 3309867) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315267629) (lf 117661971955796) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 16040648871)) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 13758980293) (lf 16175194347)) (node (node (lf 10537361557) (lf 12080701492) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 120960574963908) (lf 8523800631)) (node (node (lf 11611185315) (lf 17046683672) (lf 11611185315) (lf 11611185315)) (lf 9298023808194401697964) (lf 14832853205) (lf 141304224686273))) (node (node (node (lf 385055) (lf 3473723) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 14295834821) (lf 59930564976683)) (node (node (lf 47832447049751) (lf 3473789) (lf 47832447049751) (lf 47832447049751)) (lf 828761849185206420) (lf 100949364644900102929465414) (lf 1974385)) (node (node (lf 4228112411) (lf 16644104312) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 118211594469526) (lf 141304224653533)) (node (node (lf 11745435815) (lf 105565196386356) (lf 11745435815) (lf 11745435815)) (lf 69823216705583) (lf 9298154428528259072156) (lf 3482023))) (node (node (node (lf 401425) (lf 3490125) (lf 401425) (lf 401425)) (lf 16040452263) (lf 1646665) (lf 62129722712141)) (node (node (lf 2214797333) (lf 1089560) (lf 2214797333) (lf 2214797333)) (lf 828762948696850582) (lf 14027448521) (lf 141303419363537)) (node (node (lf 8191210140627843104918) (lf 12886089792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 52233044189267) (lf 141304358887615)) (node (node (lf 101716168335525) (lf 128655075131446) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 17114587343) (lf 3424531))))))
set_option maxRecDepth 524288 in
private def p2398691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f325c8c3910f3e1d625c7c0b7058d21ee10882150b1e1634084810d0936125454d43c191a621ea1dfc3c1009e0efa591c51d0b491efe3df8b8d160a1a8c5914b8d8ed21d9c2ee86a4967f141459f4b8b814a03ba5c4c1e104152c161db8b04970f13242628634970b148c28d85de97071b245c0c1e30c852dfe19a82fa96f32de45bec5d70d4e1d925bcca9716f12dee0c685d90c492de63b287670bb22c125bbc7850f120fe45624b758c9e11cc51c4b1988f62c625b9c4cb08c52dc6292847916e219042b186c90d8e03b403c4b71802a11e432086470d9207a25b0c6c90e1d2d5604280890c510ed61da86a70d522d525aec02716b700a431d4b558b9a01541db8768876b1d943b383b50b9b173c2e643f587ea1e225a1c4710c812cf62fc862096331b1c3204af18d8a190a576c25500a923f60e686428003000447e4ae58eaa2a0e57c88d691f32c643b948f791b620ba47ac73f07ae1dda445c8cd11152226473888890cf0a340fd43e780ca0f9c3fc88ad10cd22660e38636908f13545b0483788e61232419c2af073a0b6a3fec8990fb301943ec87fc90630e1c1aa42cd8a462d72000c0f9059a00023ebc3a90ed5058e092837681f71a7c02a40e587661da2000c00115ca24a200dc7e3106d000648d8001121e033c3e38b42800300043a34019919a20c2000c01b1212246c07d80f9019e0004479883302c6039440487d70fee2d5447c88f511ee006447983d907a2019448684d315da079c0f28a8300f120ce4198b3d126120ce3c7801f003a2d5c48288330e261c74164884715e21f6c480886d0f861074146892490672d5c482878f10652d5e199874c80371d1c48d80fb01f2033c00d83d716b52d4e543875880372d6c5ab878f00362414419c7b90f8624b449287331065006e5ab878f003e006c58089010f862494146841d10d621bc3f287dd11ca20c45a981fb0c9e244a5b7c45f0c692cfe34f87108d4b1a8c3524a87950e2122598c3e91661153e0f0864285fb0ad41ff8370859b036448480cf003e00742a7856f0a9a03ec49487470f1e1f1c3dc87c30f5a2cfc487892d124a24c41e483d1165a243448282b507221ccc17e82cd0672211c48087db051a21b420f4b3f8f1e1f1c3dc87c30f5a243c496892512621ddc47287e510d6106420e8391051a2cfc4824b6d8c1a2af25b5c4730c812b9648d80cf15c92da613e807896cf0cdc5b2c7c70e952d8e5af886c96c3135c3b94b5f91b6211a5aec5f10ab92d6e4988b0d16b51a963528054905b2a644164b5b922e15cc48985fb169d2d6622f863a96af1cec39f892916ab1eb44984b538f1e2d463bb85e1169f11cc2b0445b8ba2116c29f484f909e239c4354b4395ca2d0a5a6c1cd15c12d2e3ee88ca9693104413c8374901f234c4074b478a362bfa5a2c8cb119a21ba5a1c74712512b962ba857715c92d0622f853e967b2cf43d68928967f2c044804b3d8aea2c3448b4b3b82fa104259cc77709ba1dd259bc2af06e12cd62fd8788902323544084b338d6a1dca598c2b505f920ce00f801d07220b0c4228847166221223efc833082e1f7c4384b318fca1f6c3ee88e510da23743ba84170dce1d5a597c46100a92cb6156833305f92cae1c0875896531f7c419474986821d22593c6c50f0d2c9623c85629647176c3b24b218eb22c7e4648b1d91b6236258dc7c70e8d2c6657c884495e30ce40f082ff15e211e453f4a8395062c5e2fe855c962b0cf43a44b1395322112588c5e10ab92c3e156832f05f92c3628d85fb0ab92bce579883296171ab43214b078a3a2c1a584c4af0b552c1e2df85a4909b1f8c4264b05876a0152581c2ad06620bfa580c33f0e992bfe22f8afd8ba614fa57dc8c715f3239c4724af79196233445a4af58c0a158a579c8b9119d2bc647a801905720adc00b4829918a20a2161c2c30e320b32577c35310b31f9442c4aed856a0c0c47c88f507fa0fec03c4aeb866e1d2a572c917122621e62398ae4906b117c24747e1906a1f8443c4ae98d261d9a573c7c50e912b9628d855e95772aec4234ae38f861d1a570c4730c8d2b7e151838705892b763c8874495b7132c02a4ad9875e0152560c4c115812b5e28d855c95ab0a8447288eb0fca1f74422886b10a60b1c20c80f505d1096e12d821695a718ec31b84cd0d420152568c63b0c6e13342314ac589e22b12567c6db09e201e2566c22b0cf12b2e3c88ac98e6e1dd2563c8d71143239c4504ac5850201e2561c73307221e543ab4ac189861d922ccc5990e512afe36587a70f092af636c87849577236c4644a8b9516002255cc1af0c792ade201860f0f192ad6290872895670dc40be85a4956304942d24aaf87da0dc2556c0d905d11f4e3e980b30fa20022555c6cf0ce117362e6805495530eb434d4aa785760af400b4aa58ce619e412c84c300a92a8e349867295431a4c3b54a9f839a06bc0d647f58fea1fa602387d30fd11f363e68008953b12bc33b4a9b8012011c3e688d30fcd2a66473884e952f1aa402a469b8d361a6402a4a95895a18242d14a938e5e0b12548c73f07ba1dd2547c3910ead2a36239855a951701943e888d50fe92a263fa8064950f1f7446e4a85888219c2541c5250a4e005a540c1db0c8d29fe0f0864694fb11642a14a7b863e27d253cc0c500aa25ac4bb831112fd29de186831313bd) (ReplayFast.packedGroup 6 0x2b5a205c40d00e6102a611c5ed0eed30863cb8744983f0ff45624c1d95762a4a2edc5dd0bb6015260dc5d70bb2015260cc05100a60ef260bc17d081d305616f82db029603225adca1307022892568cb5b15a1304e1548c1187960b9a45fc8bf0e49303e0de863696d300dc5b44c0d8d9a10043c34c0b851e1b343874c09880e1e22603c2a3054227ca602c51b0a8111262d285a7089212ca3f9c8d30fe5300e22084b290170094014854481c3019407087f9115a202a600c2a305892ffe1508aac97fb0a3437c4bb385ae18ea024c04917be16fc5d94887919a221a5efc0490b862f7a406c8cd10192f7e1ce8bdf0f1e2d525fdc3d717d51f163e2874697f3148c3944bdf80920e744c585230aba2f7c033893517161ca25f6c28d08392fae1508bbb060e2fb25efc98b17d6266c0248523073a16b42df8b55130e1f1c4b5897f133e2f7c3988391016e0c745dd88dd119a2124163829f0e512fae4c580490a460e745fc89870ab611cc5f54bf98b7e01225f6c8dd177a0ba242bc87510ad02a6054812697cf1a4c5f34bb58d9e1e1257dc7a710a71b143c2459995f61dca179cbb50eed020e45b887080930e740448085009201342d68083133e177c314878f17da0bcc429859897732c7c3a248538106012402685df133e2fb4179839d0b5a214c28d8bb90ab52fde4cd8bf58aee25aa429c51b01120214314878f00d2019c49a87c715ae25fc06788530e321ccc4b9874d16020c14199897701de0f5c174801110ae07a443a864311e21ab43ba4be987920bea429cbe912f6214c5dd897317e70abc3944853819e23944298bf1860a1d32472cbdb12ed214e46b88e711ca2374466885307ae0bb43ba8bef839a2c2a5f4c0cf07a22cac46e88d7119a239c42988e50eea1ab4321874d039a0c1417a82ed12ed0bce28d839d0aba2fa44d187370e7e266c4bb874d05e61ca25f4c39d0a36156c04480850c521eb45dcc99b08e625ac4c1c5771305232e39c873d13361eb44d1459993461eb43d887b50b32266c4cb897f12f61cac5f48b2b11ba23344658bb90e892fb64c58049009a020c2ef896b0ada1f925f4c64b0fc92eee1c887330eb12ed657d8744916f22e445b40838106266c5c8c7b90e8d020e04480830ba6261c2b88983091a11cc5da4aa78a36156a3fbc3d10ee914b600880150a591f6e3fb80648b3316641ff897707de25fc3bf878f073a16b4035804d0092267c55385df0f5a1ec44cd89970e760c4c3958bbb11921f6c46c8bb10eaa2e444c9867b12e619c415784b117c7147c3944bbb8e8a2eec325898b13062f1628d8a8c954f16643d685bf13362a9c4c34bb18cfa1d52553c04d00922f8c1ce893511f61ca455383670b5611142ad8bb4958f21b420c48738026049443945998f5a2f142cc4763958e19922ccc76317d20dc42cc8bb10e512fa61ce878d13361d8c49a804d009623ec55382bb057a1ea45f485bf130e1b3c355863508a62fae2b8898297d301a4033804b009204a41b986cf045d2f9e39384af153a0dac2d54bd988b218d23b1c04b00921d8c5ec82af0f6a0f1a5ecc7630f5a266c5ec8729009a01244c38be3970a2ed25ecc99b009a01243948b851776262a5eac51d0e512f161ce86c50f190e7630a839d178923de47b88d897a719ec31b439d873a1f744c54bcf870e1d625ddc56b0fcb2f3c4c147dd8ade25aa1cec5fb13462f544cf839d0f1e1e445e2439d8c2a1f741ce874b13350e7630a8bd312ee2f642fd8bd5133e268c5dd85e10b5a2f8c1ce47dd8c2a2f4c4bb8bd90bf62f544cf89a3177617842d683050e8e266c1cec51b0e56021c042893511f62f9c3f288e50eee23d41e483dd12fe25ec2168379073a1d644b988dd05421f7442482c7015e150c22c8aa70e512f9e3958089010e020c46388d715ba1d5433d8711132e192c41a898297cb239447388b097932f244c14be3863225aa5eeca830eb12f4e5e989970bf62f544cf8bdd13361cac4d1879117b217842d68089010e1854388870f0cf61ab43aa8be195061dca5e9c5fb17aa267c5ee899b13462f645dd851b0bc216b449a88fb0c2a2f4c39482b705720bcc00b84790abd2f4e39587910a36021c0428be111ae23643f287db11ca23243bb83c9085e2f4c4bf89831772192c56e4be18e56021c042875906f210c44bf8b9117bf1ca4156897297bb1d345dd85fb13462f544cf8bd90a3617842d68337066625fc4b9879507221ccc3ac88d70fca23943bb83d112f62f6e15a872897b317ec4d1873713362f5e30a874697ab174c5dd4bd38a360224041893511f611cc43c848901d6114400b8bd1856e1ca25e7c089010620d25e6c2a105892f2e15687288f6f1edc3a34bc98112020c41b4bc7816e0b225ddc61517762f163a3899a97871e6c1eb88f517830b9c5dfc8eb177b23344294bbb930e15d44b54bb9865625aa5dbc28d03f12ed62b3898a911322244634bb3975e261a5d8c067009202ac0944baf8ad225aa5d6c28d0de12eae58982e89713021c041833917112ea63578772974f07943244ba583ca191a5d1c5c30ed121ce25985aa8fc71f8c4394ba186660ab416d4b9f83ca06b25cec3cb05d11f4646a87d08feb1fd40324b9b81b20baa5ccc2a105d12e5e05a82c6972b0dec20c4b93863e0a8c1bd8a928fcf1f9c02347cf93461abc4cb47cd8f9e)) (q (ReplayFast.packedGroup 6 0x1fc0fd4ccb9256332a404cb4b10b9038e1748c691012038a673c44d0c793396288821899c728943578a2699c30e0c0d98c0083e31bbc0f886f48a23144466fc62d102d0886110867299bb02dc4d24cdb85460e1466cc0b9058d335e41081b499ab05c42164cd3801e002c01b4cd1819e1572645c4791915333e408883b04320d5c0478110999b1a3431b4ccb93360ed2664c849198f0b1c0578540984f1da43b28c270b49331634d8766985317243b4876504b214744058c290d261a9c02a8141029616a42a28cc389d6300a660ccb906a932fe12a81ca997b18bc3e88a8907be1aec5644cbb8d5e2a4265cc84311e1328e19182a31945144e28885130f9932de2f080cf15ad32d665988770a33146400442f387a20ca41794cb38c5a145c43b45998b321d12658c1af0c6d32be5c981f1082d32b62268cab8c7618d412b81ca995327546498a6a994f0a3420b4ca58a7e1db42308b0499470e0c0d98a92994307ec0fc819303a9327e28c851702162a2a64ec01d003e0b2264dc44d193306bc31d4c9783d200540d08ad0992b1f8c4784c93851a0c6c20b4c9187ba0ba2647c307058d3236278829a9917147c22c844a99130f841ef87f4990f1d2c19b89ac990b043454d4c8394961cf451f480990121f6a633c6cf149d30c66188329063e2702618c9c70646277a615cc2b062e0c8c4ed4c2b93820c344e14b7985520b9a499c93512652b76306860f001d2ad61e58381082d259e1158aa492c703141d882dc92bf05dc094495581f601544a8c4610c79253613d827f035925260f1864892871a3c338493f807200d42af493987a20f744fa49358eee24bc6184933941223d44f9492f8e7e0f743bb448982f603c2228c451091124761588728922324444e1831113492446193830f1351242e495899b00a9241e4da80d913f923ee00a81ab096219e215fc02908b20afa473c543029a14fa46dc2b315690afe15f8035006e0c0246ac039006e1922469c63d117b068c45e48cd8ce618dc0d588bc918b0f2c1878416918727dc15b82b910fd2306257844a917f19c41278678917b092c0e548b9909e105a456ca8508c212c4338489f8f822de244ec72b15b9005e48e80169137246444e48979222226a449c90b112d22464978892911f24ac44848819266223a43fc915110121f6483887e90d323fc43e407991f621a2019c023006500f6011803c807f008c01f400f801e01e2006c00d00f1002e0058078802f255400b489d92a2005a44dc949002d225e4a180169127258c00b489192be005a447c967002d22064a6801690ff24fc00b487d9272005a434c935002d01be037801680db01b400b40398072005a01bc037002d00ce019801680e301c400b4035806a005a023c869008d019644b8064903b225c40e47ed915a1fb23eac8ad0fa900264628008904323144104809918a2022402c8c5100918c646a86309077235441d480391aa200a41cc8d3107120964698824902f233440b4099919a026243bc8db117d21d646d889090b7236c42d47ff91ce1ffa431c8e7111d091e43a8246908721d443147f991361fe2420c89b1125137e45c84de897b22e425e443d917210f2392c8c30e49205e46087248fff22f43924631913a18c23fdc89f0c61137e44084de897b21f425e47f990fe12f221ec8770879091e42182468fe321041234169902e05a204cc7ff013101963fd80648fdb1fe403240478fe2011a3f5c7eb008d1f563f6804680131f540044ad586162b525e1c73f17852dc60078b7090e714ac4394b7780722dda53cc02514f130863998c66983f1cdc6104add8e6e2b725e7c039183d2e2e15b8c2a96f71ccc5e74b758c9a2dd25b9c7c116f52b7e3998ade959f00e456740e3805a038a0c3c07d030d02f600e80bc836f007c0db41b5803e06d20e9c02f03a5075601781d489fb020427e40bb803a02ea284c02916e511f601a8b8a853700e423e429981121422063c025018d032e01280ca819300940644087810e0a6a12dc0870531063e042818e807b00cc01e403f806600fa11ac23504b52b1601c8ac481df00d407740f1806a03c2079c03501e507a601b81e888c700a423140cd804a033214ec0870539072e01381ca980712fc6014c8180a60f1a63fc47b0c9131f6256867098f713cc272870e98f31c24273871098ef12b43688670914b22e44524c75858a2126466884898e7178c52048a391b6228a638c577145d31be239856f147d31b634a8671097e18d2348c17706e11a3e347869100a931ae111836e8fe71fcc0324c6984da09ac1734c67816a0e641634c6582760b1a631cc63145d1fbe02388970fdd318e2bb89b098c319f43ab4c3f987e1bba62fc3410e9931765d48a831761316e2f8855a8fa31f440044c598d5a2daa62bc0af058d31560d481a706dd314e5f286f091b3236c46c875698a31ab43204c4f8a06188a626c22b06dd312e235855e989318143c64c47947e15bc4d84c458a2a2902621c7c90a0e1c3a620c6f1187f1d5c61ecb1d116530ee22e8634954b0ddc1b78141154930e633d86f881f71a8407d4c3783c20bea61ac2a907ba0d52619ca910eea30c61e889f4985f30bc39f874114ad30be4fd873d140d30b639c873b13f530ae0f28302985314742e487691646309e2d1825902822b0402a4c2588e2191a206c17902fa) (ReplayFast.packedGroup 6 0x332c5748a5d14ca143c6c4858f096e12646444db79b6e15a45234db7933624ac6dac5d316de1a9c58287689b571ab43578daa9b670c846ce88c715f21dcc5d486ad0ade36b65b58dac9b5f117c31d8cab0342190a6ccca6b14da26e42b78a51168e15d45224d69854636646da8da5195336dc6dd8ca91ad225744cc8a2907a236ba6b4cd9d11a21f8c6b48db2995336ec6d282a31b7a25744cc8a2914720f441bd828d0c9e00ec654886f10da21ac00c884910b62be40fd81f919c20d541a98b390eea06c413581611a7536f66ce88d10fc636f46d88db89b7b0f446dc4dbb9b4a0a8c535895b124a26545138a3707a20dec32887451192231c5af885b15f233845c982c706aa0d4c59c877503620584047812f04ce01943f68a890fa220fc40a8219196604426dbcda51b6e32545148dbb135932561e88db1192a1dda6ddc64d05e636e62bb8a1c9b6f29ac5138a370ca20bca6dac7c11b4728ec5388577137936666cc8da30f96202c6d2c323063628a2405cda5101635a46da877511d623c45a587e31b3a32a26dac6ad0d5e36d46ce8daa9b6b23443f18db39b6226b26d5cd9514c936a62b38a1e9017369415183211b5236ac405874512ba26645148daf99520dec6bec86f10da21ac424885b15f2338460083551afa0d4a405c5e11192231c5af8af90eea1ab4357880b0bc636ba6d8c37b194d36be1518dad168e36bc6bb837b1b3536b66ca8a4e90170c84151834d1b5a170c4058daf1aee0de41bd8aa1144936be6ca8a429b5b365452c4dab86420a8c3268a2919520dec4378849180235dc0d78b59148d36a62f083d1145215bc5108bc50aea287a6d2c5e11b4a26e26d3c5e30ace296c6d08a449b4b29ac2ba856f148a2f145284caf8fc632ba6d1c7c114e2367c4638af9112322443ba8d978d5a365a448c9bd133e00f41ee8a050bc215bc52a84730ab6122c5d28527088622426d0c5bf0a3a2d026cccd990eee23ac478884916961f8c6cf87c119520c8c3a283230c9a32ba654ca2906f632a2657ca6b195e289a6ccc3d11b3223ac5a58d9f0f8228a46188d9d144d367e5388a6d0646367632687449b330f443b986ad1b3228ac5138ba91b3736545124d998ee61ab43e08a711b2f26f42b78b6b14a922be2d68b4087130e243ecc6890ead1af61ef83e10fb2322445783890d7a1a143ab4d958d26364e6aa86729b230cb44d34d8f8c5a00226c6c0af0a89362e28e85c90a81362645188750b2a1c7c3344d479a8e061a6c3ccb115bd36162d885b90b7619ec3ea87ef102a20fc31b81af059602cc2988111102e017c68bc19f1a2d349615185ad0b0630141aa80af1a49360e42482c69a3716e42dd8c890a66346a685c7ef107e0e1c1518d0a9b030e1c422884d15f2238c3b98b7b0eae1ad42dc85bb0d1232226bfc3df07c20e1c15183211aca308456f82c71a66348c3f581b1016213e400484671a9935f659c8775036205841338d3b95121abc69d4d7b963a21426bcca8716f535de1908b8e9aeb2a1c1634d6b8d6a26e2685cadf1a1635aa469c1af15a50afe28e89fb149e1ca415c82b7002e0afc4698a9c9ae70a2434486f09ae3007400f82ca9adf22dc37a4d6d841e1ab435b8219107e1fbc33989909ad70d5c0d882189a5702bc6954d6987a226b26b3cc59147d35961908b9719c21fa26b1c3d119270dec6494d6187a21dda6afc3430e99346e15183831a3535766028d5b9a862c8a6a4cd490b4535663468634963f2c7c5bd4d578c7a22f433b4d55917a18da6a9c52b05721ca26a8c8390431353e34e86369a9b1fa43f38a890f9a1ad424b84de995f0dec6574d4b89f619fc3774d4982ee16a26a3c7ed1035225e15c82b7095e225a6a2c1e70c91350e09f809d018d350609f85449a7f216c4364b7596ea2a9a405c51d0b92202c29f85411646168c057813f013a049c22084bf058e01d4033837909661a6c3b54c6585460e146324d3d89761fa269dc83b04312e5e1518385172d34e61ab8d37841e19ca69ac3890eae08e41a94d3387c20f7c5444c91855232424b9c65116de278243ec9730016003c006887c919b23343944d31892616320aec50f0166205c2c6819702b934be46488c710b62be41aa85830eed34a642d8d2895172a0c3bb415d89b610ec545409582ba02540884d2d96f634ae2d685409a17057c6854cc78546331a694c08f01260d5c43b82651a2d349e151838716f61d5c25d8aef1a4604cc09d83551a4b0b1c424885c9a4716f43ea88949a43335c3f54bab801a223a000c001193a2eac4844aef85462bba68fc3251349347619189ba9a3706cc1654d19815e301268bc65d0431345622f86389a27291c28e85409a2330046708d0f83622a6a686c4590a7d342e1518ce1058e1f5404788150221342660087571a0f06bc5e94d0385460e1c6828b3911d623a44248b1d10b6336c6708b7b06aa16e4681880f0fcd341615183870fda1fcc40a8d0516f61d5c2dc85bb0fce2bbe670823915de2112682c2a311ba235c424885906aa340e1518cdb058e02cc0884cdd99ba0b1a643cc871351340610c835699ff1a744f54cfd93d21abc4f54cfb889a18ea67cc64108f22b4267bc1a704592c4642888e905d21ddc0678b1099eb0c844df4cf38a1a295a678ca2d0796281a677c32319db0c844dd4ceb83ca11ec6694ce980f6))) (q (q (ReplayFast.packedGroup 6 0x23ac4748b4b163a216c6ce8b7b0eae266452385bb0b7219f4685492387be0f741f0890317521f84491490392ba159c4a747e195be06c46708999120636740ea88c90fc2209a491c7730d6a2ea41ef83e115be06c467082a3070e0b1c64e8d330fc223246ce8a4719b6346c6678b7b1113210c47147e185460e1c1638b1d10b62dec6328cce8b2b0e1c1518845109a216457c88e311a21ddc3b98ba916f61d5c1c48d9d0d5a1ad4532867b0d0e24a44ae8999191204cc69c4029870e0a8c16380af0ffa00a43bb88eb11d22d2c58e885b1b3a2dec3ab83530b5a19ec33e820f0a82151c532851f08c200c633b86730da212c2014c2a3070e0b1c0578adf0362338464e852f005223ac47488ed16962c746ce8b7b0eae25744cc8a5d0b5a31942da85470fce1f5422f8839100e28e46948d7f017900a61ef83dd15be06c467082a3070e0b1c297877317521ad401487e10a2a165441381d5120634cc018802d12ba154c4448d9c920701ec03f89990c9a3674401caf303f11656401883b043222b41ab885d10c2205c420863108761652456c10d021202f23f0cadf036233841518387058e29744818d9d18ca2c7a014c7730d6a2ea41ef83e115be06c467082a3070e0b1c64e8549184202c448185150052237446b8b4b10c636744ae89990fb6322400485b51a6100a61518c210d6a1ab41c382c7015e2dec3ab85ad0b6a19ec37086e70dca15042a385210a3e00a446a844d19c20f7c1518c9d07ba0f245b788ad1aca322441380310056252c65084818fc21202456c99112ea22b45c5807501e1240e1ef83e114ba255c4c68d9d1a66232442d8cce8d7b29ac4ad8925132a240c5288923148a2d54422884d15f2238c3bb877316f616ec2dc85751ad61af25aac38705462a6e6bb89b892470c8c1c382a30a36248c16380af004f15042a185ad08be2dec51b88dd0ca2009a481c9030ace2912481c90312470c8c422884d15f223443b9889d0d5a19446d78a3692070c8c56f81af0ad62d6451b402796962272012c025004e2e444eb42f3863a2e3a013c02505460bcc58d8b9112c226745368a2b07a20dec18d802691070f446d847fd8a3a16fc2a045ef8ffa17ba179c02505e62e44536838514552076222880b89d20a6a330c5d90ed10e1618d8c9485e72c6c012c02513ae27544e982f3138e30c41e883850eea1ab43578d9513a10e161bd82a311d623a4478884910b61f8c5c982c706a60d5420c8195046e04bc0aa80ff036a061c40e882285e7009417989d5139215dc4d242f3804a275c4ea82f3070a27321dac5fd0bf2334a1c2c7c1120625bc6d58b6b08e6191c13f86dd0bf2220a179c2f30707159c4e542f38f82240c4b78db4804b0bcc0128da5054632a2013cd7d1b6100961798d691016368c1c185e1004a24ac4cd8a391996294c3308a470ae626ea012c3850bc2248c1918d9d118e2be44648b5f1946233c45b864d0546009c357877507c200945b98a971a962d5454d85c3076a1da448c83791aee23fa5b9c08100fe1bda5aac5e7064636744638af9131e23245af82a3193a15c44a78a891aca26c254dc57114812a5e5178575135d009629780250d5e178449182a3193a0ed4330898912a628c45268d4b0bce32245cb89b2924702140448bdf0c4d009e2f08923004e28d42b88a429247174c49180850112189a491c027149e248c330498f87be242e35b87748cc332945b984f98d4e2a5a1c2c5e10bc60e1427c83b50ad6245227cc5e30ad628ca1c2c0850112263c2e1862687072d5451c8caf14a6193c4cd892b1b5629945d488f10706266c4958dab14ca1abc5d488ed116e352c1da8a5d054623a4659887510b623ac4cc895d125213e44858a470a1e205c317838515361f9c64486610f9a04341ac490b933624ac2e98891194a19ec35386a90dde242c27b81450c5513e64cd892b076a29746d58a651332257449484f909321bbc33d8ca5148e143c54d862f102d32962e9851b194932be5aa8a390c9e26644ae899b125624a41518dab076a299452e8ba90d5e145447588e911da23c440b885b10ea32cc45b83830c5e352c657838519121f9c3e6810d1b2e0d621c2c2a3070a04241ab8d978cc21652657c4f908d2126426f4b5596aa0e74013cdab0d26009c014863c96ab0c8c6ce88c715f22ea451a8577136d0e761ce8b54804b009401489190ba6151a1cec08501120e7431548918ba63012405ca6b069f28dc2bb89b885e70d3c6d282f314da28ac6cf83d1168a36c2179cda5101636941798a6b192a28a2179cda505e632546ce88c715f21dcc5d486ad1b350bce6d28a2707a20bcc3bb88eb11e22124657434f9ad20d3c2f08d97112229c45b9899b1256227a665c5e319962972448c3231b3a231c57c88910bc22d545ae85e11105365e2f08a6d132e249c441cb73113d0d3e6b48d99069e29c46cf88c715f2365c3b9434f869e36b44dd44fd89fa011c4414a9b8b2a163408681090b5e2a6a1c1c38303660a241088681048d36b61918d9d118e2be43b98ba90d5a36bc4d885671b5936ae5748d89876e227a1a7c2a31b66266c01e834f0eee23ac4248db714a62d1c5238d7706f22ba41a8cb6b08e6191c246827f09fe1b721a7cdb3133225744948321054636ac3b988eb11d2212443a8ce1172e36dc5298b47148e35dc1bc8351069e) (ReplayFast.packedGroup 6 0x125e1e883dd03aa240c49385e1070e2dec3ab89230b5a16c433e85eb092e0f4449c8a25144628842918729112e168a24bc7c70c4a062c3e3859515d627ec166852308fa1ca215fc2bf09270f441ee84378642162215fc10107a20f7c1ee83e100521d0c1c382a3124e240c0ea8497057e237446f8849116e2b7c16381b1015e1ff42a585950bce178c69987f3111a16246b2868701621f442498517102e15e421b84fb097916565118b6713f9152e6708adf0ee231941338687097207c215fc3dd07a2125c0ea8903124e0f7c2f0838705462dec3ab83890b5a19ec343867d04ce04ac2db8c650266211442c8357057e17ac699883b0432067c2a587fe8b1326b43e38c86892f287c5b389f8857f0f441ee83c9069a0afc6028ad7070b026c06342bf944229344fd8337057d099e69185e7191100a60808029132a24944ad83850d7a0e1c151849711ba235c424885915f22b7c1638ce106a60d543ba8b39036202cc0b082670fb60194004883f19c9125e1c38b7b0eae16e42dd8aef0fde22a434582a3092e212428882c70166344224bc85d11d61f821c2c6bd148a2654492895b070e0a8c1c288dd11ae212442c8af915be0b1c670835306aa1dd459c81b1015e023c0b082670fb6019400487fd107e296c10c858919bd0e165228995124a0e1c5bd8d270bc634945284101870e04043bb88eb11d22c743ab867b17e20e1221ccb1b12f90e164248d86820316545f883df07ba0f841c283870546240c49381d50202237446b884910b2218c57c8adf058e33843b98ba903621ad4544883b04320d5c097808f0fd2333c3e885b5193e34c20eac97d16ce25d2080c3870eae19f43438b7b07120e141ee892712060f7c15187f919121f543f587ef0d6a201c414883f0ee623ac47488ed0032212442d8adf058e342c0d88d290b62002405e8517092e205c21c84df03aa1bac376810103f1249e4848b67121d240e4a38b6712811fe61ef83dd07c20a8c632813310962114594885915f20d5c3b986b50dce1b843fc8219107e20f45aa80648ff306c40cc81f48b2b0e1c151895b124a2654014877711d623a458e885b16f61d5c69a835306aa165435ec3211371165609984bb0fde22a43f58849070e0a8c56f82c70d1606c4047865d001232d42888d2280530f741e88a0116ce289a013c0250052009c3fc8ced0d7a009c3fc899912ba24a41c382a30b2a179c2f4858311ba235c424885915f22b7c6708353131e1dd40d88d3a8b0717a42f3838705462dec1c485830b6a16dc1aa87e910862a24478898e8b2b009c3fc899912ba24a41c382a314ba165446e88d7109223841638a47015e1ff22cac0270ff226644ae8929070e0a8c69388e1108a1652470c3870546216457c8355131e2ce40b08d048d7b009c3fc8ced0d791f4e288862f0fa51af601387f913322574494838705461af4422884d10b2238c5bd875707121a1c33e88e114ba179c31848e18b5a0f7450183df1332257449589290bc223842dd89030fce17ac41c8a530a460b342ad85a30b4a03ac2228107006a0d5c0c8821891c3291c6ad8d128d7b1fe43b8899912ba17841c382a3058e02bc47088df116e249c2f385e31a66294c35e899912522dd428d89bb0a86359422f8687147213ec377492785460b1c0578a5d0ffa1af2470cce113322574494838705462dec3ab8c650d0e1f5464488950bce16542de47f9870e0a8c191864d1b3a232446788c7163a2d7c42d88b715f22dec3ab83891ae22a4c4c78c650cf61a1c33e81b10ff20d4c6b687748ff3319415183871ae21dc45b987e71a1620e42c18d008fc30d4c32c8774804f29ac1918995124a256c1c382a30fc2009c422884d10b22be4471835306aa1dd45bd826702c2160c6818d26804f29ac191838705460b1c05787f906461ff452d85e314a2146c01347e18646249c2f083dd14021f8442688d1113a194451b8da714a211cc2b0855b0c8e2e940758525006d1f861c382a30fc21fe654d8a448fc30c8c1518387058e02bc3fe8a5b0bc629444dc851b0a86117c2bb8a368d7b291c2cacd771375113e5228575137100a601283870d7a00a4227877711d623a44248b1d0eae19ec6778d86889f33bc1ef83870546165464e82c719c202bc22788eb11d22d2c58e885b1b3a2dec3ab899914a616b463286870cfa342c2d88c05148d113e15183870b2a0b1c05783df07ba0f843b98ba9089e26644c487e11b3a2c7c464851b163a34b2227c6b50d5a0a8c1c382c7015e2b7c0d88c9d171e25745298d3316d628e44dd80b70162359452387d10d0e13ec227851b0ffa1d5c2a08a5d11c216b424987f8971f1ad467082a3193a0f7c1ee83870c9a367446488cf163a2ca45bd875718ca1a1c37387eb19122d56414802b194100a601286bd19de00a2491cb7b0712240e2dd85b9191118c62da85b7191100a61c382a30b2a0b1c01486310eee23ac4748b4b163a36745bd8533148d18c648189230a2a2c7c31888eb11d22d2c58e8d9d16f616c45234b1f933226146ce85b1163d18c63b986b515be06c467082a3070e0b1c64e8d330c6236745238cdb016616c464487d116f6124c46b88630b1918c63b986b51a6620ec5d483df07c20a8c1c382c7193a23244678b1d10ee2dec3ab8631087231942da86e51a523532491c3df19c20a8c64e83871246)) (q (ReplayFast.packedGroup 6 0x160e0ea819f070e0f4400182a30aea35dc4cd8a29109a00f44718b7b0eae16b433d854b0aff15cc51c44bd88c618e2133c6bf0c8507561e8800303aa28a44d683d1143e25fc01e80291b710756001819f04ce26c40ea89af1a3a26ec26d88c9163a2d7c5bd85ad0979136e328889c897b0a8c1c382c7015e150428d89bb0ad626ca0eac7c9073a0752133cb5d00061f241ce803d033e0e1c25e884d11c62dec3ab85ad0cf6152c26d80030f920e7401e819f097a21344718b7b0b5a0e1c3ab867b0a9621141ee82a30afe1ffc2c485790a36150429f8d4308b211842ca8387109a238c3ab867b16f6211457c86df0c6e22f42bb892912ba266452e85b704ce1a145328b190962160a133c4bb0fde099c45487730caa1a2a2c4ca390ade28c431a851b08b216222bfc19f109a238c5bd85ad0a16150429f845908c2350c285819f070e213447187570cf62dec2d6884515f221641ee8003054618dc45e85890af215dc2bf8501167915fe285867b0b5a16542588a5d0afe16143b983570d5a196433a8a648b2b17c42d2458991861ca22c1c6bf0ce915e62bb856d14a5152e3e4839d0a0e123431587110e0e18dc278818b05220a5400681ca897b000c3e4839d007a0c840cf838707920a8c56f8d71058e06bc0d880b1097a136c31b87c9073a03ec2ea802689b731c452344bd8f920e741f083c90a0e00a45238985129e18dc33d868d01f6009c25e8757148617140c685ad11ba235c5208629102e218c57c85e10c5a16343b984db197912f64a789850f920e741e4867b0d1a03ec0138757148617140c688d7148218a457c85170bc21f443b986b91a65067e0018ae3033d10de2308634884b179c3b9419f87a20f2400182a3033e12f4495899b14e228a43de843706f22c142eb85050d46188431585e1084a1c344dd86ad11f235da21bc99b086d12f625e8575137a1ef41ce8575069a1a742a585d7029e15e41de857b84aa18da2bcc8ff1609152e2ba83d1135a1ef41ce8b5d160a141459f84250c5512f62ba89bd0f7a1a743b340278f9203ec0c68026886f1ef434e876d16ba10da24bc50f0b1d067e1e88003033e24ac4cd8a71148e1efc51444938a0a18820cfc3d10792000c0cf8a49130e246450f869d1b121ef43b6843798360a54216861d0e21067e00182bf033e26f215fc7bd0ba61a743b241d5807a00a20cfc99f007a00a4080c577147500a62838834804f10b4382862a804b1ef43b44003804a00044e98027127625b41c382a3000600a44ea81010eee263c3ba8b390d5a1abc4e8819f11ba235c424885906a60d540b08065107e07c45f88ade833f0e1c3ab867b1b250406480896d070e0a8c47588e910922c7442d8b7b0eae0e241a98d8506a900a6001893b12da0e1c15180290202237446b884910b22be41a98355131e2ce40ea4101927624044b6838705462dec1c485b90b761fa408088491a3e0182080c85d11d60d544c78b3902c22a22031cabb058d00a6001890112da0e1c151877711d623a44248b1d10b62dec1c483530b7216ec3f788230201000e49d890112da0e1c15189cb00522754031800311d2263c3ba8b390d5a1abc4e8819f11ba235c424885906a60d540b087ed00ca201c41f81f115be0b2c182808f025e02f43a5831d0f8e271a0f8c195046e08620cfc93b120225b41c387570b0619ec4e7851d1199018e480896d070e0a8c3bb88eb11d2212458e885b16f61d5c1c4835306aa04cc3438d230faa1fbc2c288071046205c0cf81b515be0b2c08188ac805324ec480896d070e0a8c0148777131e1dd459c80031192018c46e88d7109221641a9835503ab05843ed88210203347c5498195046e06d2031c3870eae1b8468f889c80530e1c15188eb11d2212458e885b16f61d5c1c4835306aa1a1c09987d50fde348c40388230b0a205c0cf81b515260b2c19288ac804f0f741e889c3138e2d9c4ea802713a6347c0148575134900a61c382a3139600a44e5893b120225b41c38b7b0eae0e24343826718ca16dc42689cf11a2368444e864b1391009e4ea89d31a3e009a02ec1970369009e49d890112da0e1c15180271396360466e4027870e0a8c013802991ba21245a58a93113a06bc3258b591391009e49d890112da0e1c1518b7b0eae0e2433d80270ee623ac4248cb11525009e34386b50dc2322444e8abb18c900060128027020200a40ea800106360c2421b4003870e0a8c58e885b16f61d5c1c4858306aa1a1c0998d2280030afc0f88001070e0a8c02e849303e20004001884500c5000e5bd85bb071216e43f7883f070e1d5c33e85b10546216457c88e106a6263c001821880c707c45bd83870546018629982c680bb018402e80630bce340a0f8c001057e07c2000c2a3000232741728b5f124e21b444142bf870e1d1c3e3897d110621bc4368849163a34220f8c387054607c415f849391ba235c4718849177a216457c87e315be33841a98355131e1dd444181b102c21abc10c883f00ca00b41748902857f0e1c5bd8d270bc6160c4a78d2512a507c62f38b391506349a0eac10100520afc249877107a20f7c1ee8743070e0a8c493890303aa125c46e88df11ae212445b885915f235dc66d8adf058e33840d880b3097a07c4343867d1912179c68544bd87be0f844238d330fe632243e8888d09f614442bd85e3199d) (q (ReplayFast.packedGroup 6 0x1f8c20f4b5d850e2d726e5c1cd1a752f7e044808513162f7c2fd86229b9316343aa84910cf619c25e4c78f07392ebe5d78bc89b8f0c9c5c4896e9b8b02dc1614dc3866a30da558c52b156137060e082e09b7f193c433c03b064e219a5e4c96b131615cc5e44dbd857601e26ddc3810ead137606482e089ab135426e86ee8fbb0e743dc87dd13352d1e4bb8aad87ae2ab24c1c4af0b451f764b587dd131615d44c38b47130536e611f84169b6f1ea43b44db5824a0dd26d9c269083136be09285a89b5b31540f44dab87222bba6d3c69508ae19c4278844a9b470abc15689f51b3f0e044f94d9b852e1c226ccc7970ee5365e3f184169a7f34fc1a94d95845619da1d3c3a5074e01526c9c2b105be0b6c31b863b0296133412c805484bf097c4854d898eaa1d64343838b0fcd361619f803c91df2104477495f86ee05044af4d81899e053c02a45198a2e1462352cd7f0bb2306c35283ab0ecd35fe3b48765075a1a926bec69b07761da2334c2130cd135e628386209ae3077c3214d6d87f21e226b5c6db07ee1e1a449c977001a002c00788929ad3210c45342618eea2ce40ad8261151135966ad8a2b0f3229d26adc7910f3e28b2608ca2b143230445024d4d8a0e1f243154d4b808e22ac34548378a3a20dc591486992d60034007800b10d134ee150830705cd34e639382fb05fe05e40784d338142032a698c78909120c0a5aec28b0fe91d2e5ae874a80532d7401447e196ba1f821dacb5d0769009e5ae802689f32d7427c483596ba20d2662cb5d19891c965ae872482bb2d740ae4c2796ba309a675cb5d19d5334e5ae8cd292ab2d744aa496796ba259a037cb5d00dd250e5ae894280db2d74036403596ba00d2038cb5d00e100de5ae8036927f2d7449f403996ba00e22edcb5d0bb503ee5ae80fa98372d7460d4aa596ba2a92347cb5d0d1d30565ae8c14971b2d745c646a596ba1a923dfcb5d0f7d227e5ae889e960b2d7458245cd96ba1732569cb5d15a501565ae80548d372d7434d4aa996ba2aa2696c14f02860dca694c5e30ee534065ae8d009a4f12fc258435f849a0d7a692cb5d006e00e43234d1d8282049a68dc5d31a231ef43b248d596ba2352687c24b0459342e5ae8037007201bc03886dd0c9134260a181289a0b05340644c1d861a1cec1508c1d0e89340e06285409a031c9c49f4cef8332074a676c7a90ec90c0619a830099cb35e456f48f98da623e2670c6cf0f0d337e3d3878699bb05cc0784cd982e604a2667c5e31751332e0768302999314043834cbd8bc61dda65ac7a70f1132be2d184f30ce132a636a86090f19056e0ac815b0eed3296399828d0722310264fc75704d32c74436425d84d209720cdc19b03260b1212ec25d082d325606c82ec990f1cc42d8875898e30e340d982c484770e34162823b082d31be1148376972b21b458e8bba971f20a40e94b77850210425bac22908020dda545c7950b62178c5458bba96ab0e443ca841681bf1d04150830707aa037c1744b3d8366343a1c7c735071e3362597c30707962e5258fc6af0ee92c4e3bb8b390bdd2bbe3998d750ead2bb60f4864295b71ae43f94ad98e7e0f9417481650eed2afe047810e95770e5c3ec4a9b8e7e0f9406a82e8952714742a24a8f8f761d1a495c5b90ea9219658982c687371f54432839a924f18043c4492384ea021a48cc7ab16ed04de20e8137082d24563d4878486bf0d7c11649038bea1e2247fc7c10ed123e6114867291c30f5c17348d38d7e2daa466c17d02ee0dca461c5ff157d225e32086470d9207a2446c28d1189220e3e38b1490af1d04556484d8ffe235a41bc4eb0b5120d634b869500a91fe63998a8e8fc30ee41dd80548e971d9c3b283b907762b6a392c7670eca18dc0a78aec8e0b215c39246a384aa1a8a375c50709191af628a88168d4705041e3459586e209341bb45898dde2bdc3a24583872a061420f44fd8eae1d541ca8393097213f20b8c171031d152e1ff836e89b718340eac6d90f19067e0b980ee82bb15042a1814f165d00a64b18ad8804f00340078034804705744dd815d033e009c011806100060d343a783bf0f920e742838567007a20dc4d94023864605740cf8027004600a446e8b4b03a900a61918029109a23440eac4db135d00a61c387570cf60c8c6c3402380060d343a783bf0f920e741c382a30b1223744248adf058e06bc05789b10052117c01185470c72175407d415d80060d340cf874f004e0efc3e4839d070e0a8c01e81d50aea35dc42688e302ba15fa0eac003069a067c3a78027077e1f241ce803d06420e1c15181d51256291c0148a390a9623744248adf058e06bc05785790a3615042ea8ad28a970d343a783bf0f920e7401e8a47005228e42a5857883ab0c84001834d033e1d3c01383bf0f920e741c382a303aa15dc2b78915145e28c428d854b11ba21246648adf0baa234a2a5c51b070e1d3c1a68b7b0eae16b433d8541029615ec1e241d580061f241ce803d0a0e00a4637848c82bb0e1c0018b7b0eae16b433d854a804f07542c189bb004e01862b889ae804f0f444d68323033e0e1c1ef83e10792000c151858911ba235c424886315f235c456f82c700c206bc3e4839d0a0e18dc5ae802701f605242e286290bc21dcc49b896902ba26d22c4c0030f920e741c38b7b0eae16b433d803d0a95) (ReplayFast.packedGroup 6 0x20d2662c04919891c96024872482bb01240ae4c278092309a614c049185133ae0248cea92ab01244aa49678092259a4a1c04912850036024800c80170124005400f8092003a56ec04915b9176e02485da81f7012407d4bcf80922f3a60dc04918352a960248aa48d1f01243474b7180922dc25c6c04917191efe02487be913f012444f4b0580922c122e6c0490b992b3e0248ace95a70124569403d809200f201fc049007d2b160248ac480ab012402a469b80921a6a554c049155138ce122839a9a1300440d1837502ea34222e5c6c708e219122e3c0490b96171c02a4e138a360ad458685fb01d603b43c6855b09e2345c709827b06ee05040944e3184ae0b825d5c049001e2eaa717c73301620b1a716c7d10fd20a946384e2b8f0e33741814e298092176c3554e2794de0f5c5134e258e321c4c1eb82e89c471ccc0014e2186263882263c6250c52131c14c4e218f421cac39d81990e890e9e02483a69c3f09540a783c29c3b09a46dd4cf780921a6c3394c3d80920bfc3238cf70c851bbe61e86ee9c37148c2d580790b4638660a18d989c2f1e743cf8a269c2b026c0774e1388020dbc13d878c8d2305f43484e118c8e190413f81e89c1f01242e885d500a9383633b867104f608b2705c279045935f60248d7d0ec935966b28a709c13012422f8b410c6a18ec47384cf04ae0152703c4e9088a12c2702c049094e01542e281170b49380e07583029c0306f44a64dff802603c26fec6db0f1936660b98d988e07189438186229bf719f44f44df99336190a6fbc5b10ea937d608e83749be717e42378aa6904b0c644ed481f904a207a6f8c32b134d35461c9828b082d066646887e3118e2a64464885b163a0e041548b2b1b760e245bc835506a612ec099867d0fce09740cc8d50957f164c2c68161157d21f62fc85fd10f903a6074806c9bdf05e40564ded90ee2c426f5c8e915210bbe1ee82a905dd37a614c86209bcf22dc3784be18eaa1cfc5f04de58eaa2a0c47a4de387a2277a6f0c20f0cc9377e0ed82089bbb079c3214ddb90ee23a43bd4dd99b76375e5418d609bab277415489da9b8f13042594b9d860e2e726dec1790811369e2d585a30286049a6ccc0a3024d35de024878919ee1e1268bc0490016009a687c1dd05f533e620286d70f0d2196432885699ef05e45624cdd84fe265a66dc0ed0ab9265e024899699a701243078add001a002c4498037006a0c0a011c2c1004500060f5800080071dbc0014aad86222ab25ffc30b17fd32f6024813f00a9008e0f5802280031dbc0004ca58f423292001c2c10005127e24f8da6955b1cf45564a8b8e7a2a2a650cb6b19f11f763d087dc991f1cdc6cc4bc78e6a2f1a470c73f11c12ffe3a08bfe95771ccc55d4c1d8e5e3072638c31b18e1305634f843697ef1cd46bb4bf58d9235c25efc73d19792f263ca8bba975f1cd466d4b898d9e19222a5c2b50a952da611c8d16968f09dc67b435f83560d7a5a1c1a31a1d067e051819e95eb2d0c4d14a79814633724d1c0490016003c00688d4933f07844ea499b80922da24cbc00d19a50e8e1d1876893170f745bc4987839a2de24bfc011038230524bdc73312ef0e444b7c307179925ae221851b08c5239615d87289197146c394483b8022031a413c38715dd1f9605b830b058d1f761c0888c873b11642a2426b837a06a410342418e660e1c3ab423d87ae34ea0fac241047a07d2044c1a903d10216115867280f3148c57a406b87de1e1a034c2a105d5019e00980c6809b2f743ba404b8a4e1ca2024cbaf130e1f945fb87dd133e25fc03c897b07020e745e48049175e261c04480850f5a188c4d185e107a2232c4c58c0504d625dc39f892f055223ac4788bbd0fc6012c4b582e901f21062025c977082601a4033804b00d6013453c830710f909ae03c897b12fe0e743d689a307a2021402480890c4617843e189970fba267c1c08bc905ca2e244b5896f11ca00ec327828d082e21bc436886b0032216c57c81f903f61ddc3bc826b0e3a1abc6508353104e20ec0f848cb80f225ec4bf839d0f5a268c1e880850092022431185e10f86265c3ee899f07022f24465877711e21f8c4cd8b8912de0a345a38416933701e44bd897f073a1eb44d183d1010a01240448baf130e188c2f087dd133e2f24465877711d62ef4424806b00ce152430887fd015e0e0403489770552266c43e8733191d266e4bb84130096013453c8aad12d501e61ce8bdf12fe2fd44cd8079168f25ac472cdc7062225da03cc085009202245d789870c4617841ce876f00f225fc5e4806700d625ac472898b0c22232c28e877311d62ef45a3872891cb02140248089175e261c31185e10fba267c03c897f179201a4033806b180a02bc472877311d621246de89771baa21f43e7c7330f9d37565d789870a362fca6e9c1c10c6d36f65d789871327146c5ed48e5975e261c28d873f11c91f3e1c882a1058d01e61ce807913262fd44cd87ad0f861f3a5a3c29f056a2d1a03cc39d00f22f7e4d187ad133615ac5ef40798d5a01245d7898701120214033806b0ede188c03c86110a3a1ff429f8729013e11646de4079810a01240448623175e261c28d85f100f21ca24bfc39d12fe1f1c5fb48fb8b6e16d43f4407980922ebc4c3806b009a23ec15e853f08b201e26e8c731072a373e2dd87589b9b))))) (q (q (q (ReplayFast.packedGroup 6 0x25421d1c72705c2390429c84f90ed503f628d85210a3e005c1d180fd0e561cbc52a89e50752070472084f91c7d0e8e28d878f07de29443d1879d144229542e983a287df146c3df8a570f1e148428f801707de2e3452a43ef8f1e30343cf8a2107de1e1c3c486cb0c02003207ec51b0a3a29344c489531236152c46488c7163a2d7c57c80fd1036295c39b895f06f220cc1e4835d0eea2ce43bb86a50d5a17a452a87570eb219ec25d85b70ce6293c34286bb0fe920ce2a588c916be231c57c851b01fa206c52b873712be0de458e85210a3e005c3938e0b0a9623245af88c715f2146c07e881b14ae1cdc4af83790a3a20cc290851f002e1c9c54f8377025205cc56981af0342070418189e5179a27ea4afc51b14ae148428f80170a3a1c9c4af897706de2a7e0d1821f12a925de1e487750d5a390c1ba81750251257e28d8a570a42147c00b8727009e257c1e487750eee1ab42f086a51c1e2954721837502ea04f466c81af0382279454f800d07f60fac4fd89771441336639381ad04fa2a7c006495f8a36148428f80170e4e0dbc1b88c55044a050c08a813d001a2a7c279895e953f1404311481b81fa146c290851f002e14743938c15103636e402a8a9f06de0dc41128115001a1b2c2ff878c953f146c07e8c150e4e1474290851f002e206c6dc80550a9623245af88c707920ffc20183ef080227ec616800d14421b2c54f81af038234244f28cd912de0e4452a4a9f9532146c290851f002e1c9c54f8e43834e190a720c727018a0b8254fc375035a04fc0e68e409037146c07e8c150a96231c54c88c916be148428f80170e4e0de41d389e510360f241ff835d07de27ec6168a2112de2a7c69d481b86f2146c07e8c150a96232458e85210a3e005c393881b1c170eb40a08a5506ee1d5c0d18bd29037005c07d81f580aa05660df863681fb146c2a588d10fc6233c59488c916be2c7441985210a3e005c28e872714a207d47058a5501fa056433d875706f2206c31d4e4185c234ec4f24db9809e087c1b78375080604a240dc67b0a362954290851f002e1c9c230853b05c227943fc8a2107de0dbc115821f0d550566393851d0a42146c28f80171066152c4648b1d16be233c59488d10fc629440fa8e0b14aa03f431e84610a760564510881b149e19f463087f906f236e240dc22b0ce6365436a84b082b3294458e815883f70e841cf805482b30fbc393815918c20de41b787b503aa08943c48691001905665278c67010903f65268989123606bc0d081a3037a07044e689e50c9a03f451083ef06de0ddc1bc83a1025230740b9830313f503f655d87f9051a0e445dd868703f6105c20f82c30b6e1f540ac80fd1036061a705ce0b03e938fe31e84610a6e1dac71ec3ad07560152705c7a91a63174c2c0c7690eca0a2e1d684f884bf146c2c041f58a3629442a588c715f2233c45b88c911462c74290851f002e14745268a570e6e07d45278ba90d5e1dd4705820f0346087c1458a5504be16063258d3085172ec433e85810ccd097e707851b0a3a29345d485e70bd21abc4c489531236254409583ad0ed61da433d87c10de2199c510825f051638ee24a87f492a3015427c89509c170f2428d851d0a42147c00b872706de0ddc1bc8141025205cc6308a5509f2227c7058a2108c20f5c31e89fb03420c0a0fac51b14ae1cdc28e8a4d14a2152c4638af9119e2ca44648b1d1066148428f80171312254c48d8727045638ec1e4877516721ddc35686b70bd22b3433987f30cf620d434986950256295470387570eaa19242da81cd03b638dc3f381f5139938ee00b822b06de0ddc0a08129106a01d46ca8e399a4e18d25c6ccd9171a35fe1d585da99b31e9c6bf476386920b6a352c7bd0d49152e2a5851b1c6e191c28f864309e20a6c66c8763185a20cc29080170e4e117c5b7863b034606f41b78377139a05046ce80fb14a138de28d85210a3e005c0d081db139a1944698cb59146133661e4851b0ec630b44fd85210a3e005c39386430c8e1ab42788ac505360fb420181751442295c3ba88eb10922d640d781a306ea0de44b78c4f838227923b1c51b0a42147c00b81e5174a190c5e7851b0a42147c00b8ba503ca190c278829b0a3a1c9c5c58763189e068c1b7837702823362627c727035a2534115821f1a2e1b740bd816d0a0e383c31147638a36148428f80170e4e2e2c0f28ba50c8634c414d8acf02e60ddc0d18b588a9720cc28d85210a3e005c28e87270e8a1c6c39b8c2d14ae0ffc5c581e50a9634c468b817b02e605b417e837713661d8c126857713ca383c5188c4f074d34c636c878d12bf13bc324454b87fe08946fe895f0a9507562ff81d48ec70ffc71b8a211a62122407887a90f621e340b98a5514a21ab46338377072219f410787630ead38de3da8d309067146c4198e3513f520ce182851b0a42147c00b872710662794191831f139a28840ec83e905f520ce182851b0a42147c00b8d39060a06840ec8833139a0ca45104e35863226ca3dfc51b0f221e5c3cc8a5514a21efc5104db985c22792122c2451b71382e094805502ea0eac10f836e9b030da47054049809236026c2c0491b091a9602486a49aff01246bf4d938092364a48cc04912311d2e024874a8053012401447e180921f821dac0490769009e024802689f3012427c48358092) (ReplayFast.packedGroup 6 0x1474526832d046229540dd8a21070200a452985210a3e005c1f7825f0eea2ce42448ae314a11226356898912a6246c3578489149e34dc1a943ef8a3600a43148a52865b142c28e851b046229540dd8a21070200a452985210a3e005c39384930cf60cb41f7862985520a8c4fd8b5713c9124e474885b163a23ac5de83810eae090438c89e506a6083c0e081ad039a1d34182833311c227ea1f7c8e910b623ac1a98817041e197452786770ce613b471c432d8a36148428f801704bf1ccc6e989e48463146c0148a530f72146c014874714a506ee28d80291636294a07ec643191a191a014c51b065a0fbc46887e3118e2be44648b1d0a36097c52881bb14ae1efc39b823114aa1cac07e8a0f0e86148428f80170a3a29344c4895312361c9c3868a210c52068401483dd13f607644e6802313ca0cbc16d8963075e2552014c51b0a42147c00b891b12a6262428e8a4d01fa283c1188a550e5606ec52b87370f7e0fbc4648b1d118e2be446887e30e1a288431481a1039a2a6412f8a510e4e1ddc3188b790bc227944fd87c9065e0b6c16f80290a72124a386c38107a22cac6dd8419082e16d42db82450fd20982314c3ef118e2be428d81bb14ae1efc1188a550e5603f45078727161618a2318c8c9163a0e1c1518d2f16f518a652b87370e862b2454883c913f60bec5bf832f139a008c4f243ef8a36097c52881bb14ae1efc39b823114aa03f450785210a3e005c1f7889d1c6e190c5c186470d5a1b1c14d800d0c62235c57c87f70ee628842f087c90a0e062c31446318a3606ec52b823114aa0fbc44e851b04be294471b86430d8e147c323829b0376295c3df823114aa03f45078521002e2dbc22f867b0c760904627425f8a3606ec52b87bf0462295439580fd141e1474526898912a6246c12f853707de307a29bc7370e5623244638b1d15f2263c29b86310d6a179c647463187c20e2431887f31b1114de4638af9131e232458e83890eee2ce42f487f3151223ec6c443ef8a360cb6290830507de27ec1968d388913216c42188e911c6263c3bb83890eb217a42da85b70fe90cb628d83ef13f6148428f801703b2273419689b287df146c71a41bb8376146c290851f002e0fbc1fb83f9001a1ed436c881a87df06ec28d85210a3e005c3da881b0f1213cc3008951001906ee28d891b131203f4507823114aa288429b87b114a2097c2a589fb07de1e7c39581bb177212222a5c3cb1c4106ee28d85370f62294412f8c2d0912237442481ba84bf146c290851f002e19344e681bd04bd122628d85210a3e005c0f285370f6229441188a5514421e7c07e8a0f07021cac3ab8c610cf6293c63386710c922dbc40541bb8a3608c452a8a210f3e0fbc290851f002e30b40f2871d0a6e1ec452880fd141e0e0428e8a4d1312254c39388df11ae238c45288590fc606ec324848914620a6c2bb84d303aa0f2420c841706aa055414381091a8d122628d85210a3e005c29b87b114a208c452a8a210f3e03f450783810e4e152c2448b8a837730b40f2871b0f3e0e0439586ad18ce19f46208665051a083c4e681bb0359122628d852109121e322a5c1e50efe101c324847112ed14de28d8a21046229543cf80fd141e0e0439585210a3e005c39385370cf61d5c46e88e310922d2c3f1854b0e1a294454f895f149e17fc670860112ed1c361f7851b046229543cf872b0a42147c00b88530e8a1c3461648539c6e2bc2386c1e515e1152e28d823114aa1cac07e8a0f0f3e0e0433d875711ba2d2c290851f002e1c9c707853904ae093c12c81ad05c238dc4f2831f0a961d1229bc51b01fa283c1188a550a42147c00b870d0a6e18d2386c919149e2a7c52888530bfe180400686cd0f0e09cc38685070536252254fca210f3e0e04395872718c2237447188490fc6257c2ff8601001a25444bbc00d1336101413c89fb035a22340dd89cc92bf1e243c2828112be1b64006495f82de189248cc65318ce1e1433985ff0c02089e113800c876f174c67642318a3608c43df8a57076e29442e988338d3a33b21dbc51b04621efc52b878f0f4628842e98ced0ed20edc27c481b8f0a1e1c0be85ff07ee00321f7c51b07dd152e0f28c2c87df0cac4d941bb835e06ec5c989e484630fbc28d80fd141e148428f80170e4e08c40df85db0a961d9440d87bd14a1206e28d80fd141e148428f8017046207044f281bd139a0c8c0d783ef037e176c393854b0ed60de46008b5f1192193460f8ced14ad152e0e089e5037a06840d787430d3a190c323854b0e6e30b452b8acf080e2e2c17d817b12320d2a2a5c9cd14a2193419180030e8a295c4648b5f18022e4c1bc8a210f561da2118c54b10361a4c28d854b10361a7452886a90d4e0e8c4f283ef01fa283c290851f002e1c9c7148769046206b40e681db03ca273461589fb185a367400088c714ae2a643d58b7907962882118c1a7101208c240dc76b0a6e18f2404c94d0c85152e28d80fd141e0e8c4f282a307de148428f80170e4e0de42a5804f076e288418f8d4f14a2097c31b86930ec2206c41981ad041e08c413c89511012295a4a8c6db0f0d20ce18f81db03ca27346168db1168a367240dca0f07920f441e58a5713f61e1c4a68231173d20261e88c1f10120d4a2a5c4f90c6d0fbe28d85210a3e005c39789e503820e8e1d183b90776)) (q (ReplayFast.packedGroup 6 0x1e32642c0170e761cdc50386db18cf09f43214927821232123c1c7a30652329a39cc9f70aee26a2228c9f70ae227e200bc73908a21e0c00b86c5124e319c3d8878698cf1b142028407183e2a7e2778640924f114400b86c50f621e12013c2b9056e349200bcc670e72005c3c189cd14a21144493802713ca334c54f85ff1bba307a54fc71d0e261e143c68a9f122a1ed41e48a0f14aa2884649838710da2c7442d87f918c20d4c33d8d37149d334e20386010f19319e39c80170f062734528864d004e279422886ad0db21b6c6338c1f080e334c3c487a90f6a29545108cdf8cfa3292669c4510e721e0c36d86d90c02307a493c78f19a61b6436d8c1f080e249a669c78f0f0e1e1420284070bfe307a627c26919251e0e228873b08eb11d4307860d0f061e043be89a315bb183c3068adb03ce2b7415b8e470c912b760f383031c6e15644a44adb8572002c0f38e028f0711d4306860f0f0603ac15c800b080a38aa3c1c4750c1a183c3c18787080a268a3c1c4750c1a183c36d878315ba334c6278d0088eb2b6c23a8cde95b700446db8adb080a101c6354adb9b6e0ae43c6863f1c0511d623a878d1bfa39145c58e470ac62b6c3938037060511d620284070efe313c63589a300e211d471cc2f90c91337e3c48785080e39145628560911322241aa4c8d856e01b25bdc6cd19bd03c62a188e7018d005e07882b708a238fc71c87390572005c5c68b7b14612e362368a7e81e3114471f8e390e72078407889b30c8e153c5678e4f00da11b45c640f18e7238fc2288e3903c2392c0788303080e26cc60f86d9191a1922078ca7f0022114471f8e3901e201d439c8a3f002a0a6c39c8e5580523822725c01100e610140788b8a9c73078472a8ccb1c9638e272bce0f0a822dfc0634e3983c239546658e37080a31ac324840518d638e436c8e450f06003c2b1851b1135395615c82b71c8e1c9c0f086491c8a157a729c9e11ca315dc4d34475801e11d456d4e3f8e7238fc7268575136536ae38e867d1b55393e20380e7060539360f08ae09c7f1ce471f8571146138fe2288e3f03c20adc6658e4b989e1b6c3214e49816e2bba71fce3f057229fc723c479007139160768b449c7f07842288ccb1c6e10146358a7e9c7336dc306800a9c6f332c1818e03168a38dc01a40618aea0182665c4071995114639b873914ae114428d8e209c6b0e4420c4d4588f62f3c1fd83fd134521e666e864688a31cdc39c8a571c6a11440758879147a15dc4df44518e6e1ce452b8d450abe351439b873914ae38d44df80ed1c72220432381e703c2265c01e84511a1138e65d28d458e6e1ce452b8d45137d38de23c86489c6b1cdc710ca4b0aea26fa705c3e906e13816582876c9bcf1e745374451978a13942284de18016003c4404db989e605f4140800c9b6f03ac2938562804f1cdc013873914ae26fc5e5851b0aea292a6d8c6d30da2345a6cbca2d0f4629ba6a2c4731a1315dc51e41d58e1e1c1c129825a804f0ab4013840703aa03b468483029a5f20843f54d09880e183c3c6895f8c1e03b42038073171618fc56d85630a4e01b20eac027080e1ce40ea8a550c021ea43c441d5804e101c39c81d5055a34245108b0f065e05ec0b682fb1a5e0ebc4af8d3d8d8a1ecc3c5495f92be1ed42174d39895e3832697c42b084e1ecc4af825105b5342639c8027080e07544e682ad1a5e18046844d2f8f3e1ce438d87130d5a1b146338a510c9a19f41468c410de20de41c088b3141e228c6f0836e9a13009c203878c99b30a34647cd9711c507561568331186d009e1568739004e07544d94c8d88e22e320eac575147e00a4394402783aa101401385fb189e1584635c47908f6002c01c4c4f83ca003436c8c7e983f003c005800d002d075615680270606079c0ea8996979b19f46f34bb983ce33ac2b144f5807a1232104c20b0412094414e43ef855a0cc4687402789ea2d14013864908f615641f78d16973f0154230853e96ff01440a28b638532188a013c4f501d6079c0f2802719d600d430685250ab513d627a8b4516c60bd43214b63855a2d8c2ff8d1689eb03c400984f516fe13a45cf829a96ff1ce44d98b7f171b15dc5184b7f968a351457a44f58e722d145bf8a31171a2e7c27a8d451a2d2e7e5a28b9e971b1ce45bf8a31168a2e345cfc4711bba345a5c6c73916fe28c45a28d4509fe345a271c4e305352dfe39c8b7b8aee26ca5b1c1e7080a0bea5a2c6d90db6345a56dcadd0a4a158a237c46f0ac12a7e1ff878c84c717dc70242618326098c11b826092ef0acc158888092bf09c404349558d762b6a48cc1e105fd0ec61d883af00a9214e42985a491f7147459188538b4604742538054903f0e4412e84170e660b1411d81ed04c3074c40f81b4847f0e443ca886f11ba23ac5aa841915862eec11f8261027234f2421c679117e2d1a40dc41710172d8c16247bf867200f2386c3ab18d518c62e98db68c531ea459a449386721d32244c489135a0c4c4d4448986560c644fa41718c5605c431043ef880a37f2196c72b0f3a19342c4425f837a18ea0ddc51b0052294c290851f002e1c9c0dd83c907a20f7451089fb066e079417d41bb8a361474290851f002e0cb40dd83ef04be29421f7c51b00522b8c529425f8eea1ab43578a4f04631a5432086431c0e069c33c41bb8a36) (q (ReplayFast.packedGroup 6 0x88c02a4dcf8732373a7a6c51d1e99063e3de876c82d705ac09e818e9ecb1fdc1468bcd979a23b2631c06118c53d8e5058571141917367b181c90b9a2a827b1c2550d2607043f084a71c193d8650a8a911401112603a85f708913d7e45288ec9ebb16ec2dc87e695732d7c58e824115be19ec55c4f5b870e0a8c1a94d9186463642705c2b51c153cc67988a729647171c5914f59977a34ea7abc3ab0b9936d615e8db49eab1f5c0e485cc95cb2b943ba4f538a5216942d1811d094601527a8c125156216547644bab80162eaa764c5c11d913d3e25686c10ce13d362df853e895312a400744dd9d8613727a5cb3706ea09e41174f4984aa0f1a7a3c529001e048c2d54f4594520e444f64939927233c27a1c3a7055e137230ec61d08593d0653489e9179228926eacdd514313cfe0fd837289cb139431142db867a0b6a79ec4f30db93cee2f985f7001d3ce65228a510ad226e279bcd97146215cc4d94d978aca15a44d74b6380ea2d8a68ec297066a109a093cd1d024d2e6e4fc8b9b13611e5e3cb8a7314d61e6c51447978f2e365a79ac7771e5a2ea47914f33948a159c5284f3194060f5c5144f2f8ad62882796ca2511ea27fa657c5291a9232bc77a800e989b0aec6264f1f85763c7a618cc310e893cae4ff83d714493ca6091837698a72ea43578c529e4f0aec73b81e300193c9610f81ac9e47389c5004f218722318278fc22b06ed3c764fc873114093c6e53a8731149539de73b800c89cb0a6403a84e51d15240e3d689029e331f8c6494dd79bae2caa78bcb2b15061fda78ac7591d72286c4ee8bc914113c4e5068567141d0e0e3a2832907053c4675c8e9913b93c3e524856714a93c363ac875516b619f450a8b2b144d0e0e1c189cc9b5336a45104f0b804e1ca276fcedf0af215bc5184f098a4617c42d14f07942a000c4f54f05814600d26fdcdfb13d53b367638ea11d9a39b2678ccf114353bfe0bd8efe9e070f5c5044f01943629d45168e971b753bfe0b985a699e733cc5254caf895a32ba77ec9f1063e28b2054c14101513bee25685f30b453bde1a9815f0221080e01f8345040537361468dcd11a13af66238a53148e15a44dd4c479d7a311a10cc35706aa099410c4e99872228220ccc985122e283452289f9143e3bdc0cc4e6b9cd63a645384ef79dee27e277cc2a9140525264d1894911a9018e39780630e89026e04d80349def0f2c50f4ef58ce209ec33b4ef3861a0c944d44ef183ae06b2777c1b90359323615c8c8c8387070c16d4eed8be22a9a2ccc0170b313bae50483d713e53ba61c383569dcf157c04d893e9dcb089c3394ee3822e048477180549dc3168c77085a89dc708840364127824e0b826eac3cb1409301e6038dd49dc305dc0934edf936615ac4d74edd94320f445154edb94260f445124eb79d6e16aa76cc2230ced3b5e75e8a4a9dab1ca415e82bb127d3b4e3028e629d6b0abc75a4ed182f2345a767c9ff0cfa2802766c5671d973a6c52b47978f321e5c5134ec98b8a0152740ce5b1d013b1e5068a4b0006278a762c9eb176227a2750cde71d413b0e0a6814f05c13b0650780d913553afe397872d13c53af62ba856713653aee75d8e179c2e29ac3d08a289d7728ac53887a314d93ae61c3838113bd3ade1b3872886bb2a841d583ad06ba015425f86769d6b0e9c1704b8993362e22747cab11d1e168a6d7c52b1b5d3ace0cd881e9cf7285c5328a7114d639ec4f64eb18ad6295a757ceaf14921cd44f74eaf8e661cc44f14ead943629d44f88e9704813aae00b8e7914e539b650b8a731cda2752752cea514313aa62b58567145d379e6f38a7514e21e5c5364ea7943229d4752c00313dd33f667e89f09d4712fc22084629d43286453a8a7113ae27bc00b80009d3f0ec41704e9d942e27b415183549cb7396c73987a114593a6e5078e2313c93a66396872b14913a5e534867d14dd3a56151837b06a93a4e4df857514e53a4603b84089d1f300c22080709d17147474585a69d1b281c18689f09d17049c2a04e89942a209c4f54a7b887e0a6a53bca7714060c1c5144a7794ee29ea743c5290a5601c2742c0171d0a29ca6f3cde714e61e4c5354127813a049a742c73d14a53a0e294852b00dd0f0e028805307853a0653a8a6d0f3628aa6f3c7911bcd39f673e8e7f8e561ccc4f64e7d94e21cbc4f74e7b8cfa090273cc0170e7e280a13ec2bb04fa39de11281ac9ceb1004201800c9ce71e4c72d448989121d12738ca17141a15d44d54e6f850209e43394e6d800227b2735c72b0e62291a734c17d02ea169a733c407080a0032093c13f024d399627484ed174d20c615188309cc7148c2ad4e61960a1daa72fc6090b4d359639c8d649cbb0cfc16d4e5b94de1e545134e5994aa29242b489bc83b307640d64e37802e280c3a08a529beb0eb402a4de1898a118a6adc11d02960dd24a1c055094e250a642c3a71be930b60bc817306ed0bbe39f82ee9307014402983c4913f14a44c146618f82198444f48938bfa17e441bc00d1bc11cee14b820a8e6f147441b8c030b51005e00b873b0e6d1ce66ad8a290f2a29ca39bcc85185a1cdc50388931c6e27e45e287389c9f1b3c3c648938c1a183c4494e4b8e520ac415980389c7f19f43314e378aea26a2715c6cf16d534060de8ad0990b1cec00b8c850e6e281c36d8c2d0bf6) (ReplayFast.packedGroup 6 0x40644cd8ac50c8540be7bc8deea05b0a0436e4f5f8cc63d7c3ba502b8a560af439450298b4616940919019088a00e2813c47b0ab53fce007800d1fe54096723855a9edb3ddc80d48799eda3fdc47c800f001a00e443c50238c8e190413f86dca043259c369800c90f321e44a4501f88da3e0280ec6af1485406e1eb8bc09e53190c0f181a71e52268a80cc64719ba19027a1cf430382342a460c46d08a623026dac29b1b6a2b4280bc4ed09d219026d6cbdb1b59402e32184f10c8d0a2e805828b0c6936d601b864680df3de46da82bb00dd40568088ac3202727942b489a6a0232884807c569135940367ed83c682c70af40b1500b8c7632ac45e82bb06dd40263bb8a830ead401e1148aa49ea73b247a9500581b226b25fdc79517f5400e00a8caaa003088c41a86768b9f1ee42e7429386820a4c0e2803f04193ffe7fd8635098601527fec79315c91f9615087e490a73b24429415b82b610627fdc63b04ae18d27fcc2a1060e35d27fbcf5702463db478f806c9eaf01cc03a8f4689931ee42e18ba31eae38f426486209feb02dc16547f5924225644c887f49fe700e401a85629fe327bc50282a113de28144de830b178d082e14781dd04153de67bc83749fdf1c44383827504b53fb60768d16989724fc0778c4a9fd72c745884f6585423d927f4c2e919223c0a7f3ca1f13620c444fc4fe5932e08226e3c5ab1b8e1692687c2b507f6343a5ccc30717313f8e0e286369fc309d410543c784b20f1a2e7c5cf1ead2f065e087749aeb35d43ac4fdf895a3a1c2d44e5d838e3972596c3fd01ce2cb27eec69f18753f6e0288fda9e8718dc31d84cd1e863f6e02786aa9efb0abc0e08f7c9fb3013c0e48ad29b5f36bc4404c858d2a32127aac6931eaa18da3c0c6791d0e1e022cac595045d037606e80689f1b182c20187889eaf1d947ab87669dd3100c7c64b759dd20af40928b749f1b048c78f80730c163e347a3c4af1e8d3ba636b82291dd212bc33c4fb585420f5c1838fb49faf1a4c5344fd594ae1e4c5284fd3945a0bcc4df487f8016003c006887e8fcb1cd43f24fd191d21fda7d9c7350fce1fac3e6882101660b1c165831b03693d961c88fb2973b1cfc5ce4d8987123622790c6af1ec90d76349835c90cb0a844324e038a4a3f126b1c7a11e412b762028adc96fb1e6c6b142b98572380a330c7c10cc22df45824e6f8d9e1eb43c285f50bfe1e1c0be899b0c92268c13c86791cde130c7034fb38e623eca27ec08109f92c4639f8b10973b0f5c5ce4fb98e663ee2272c5bf09c93d963d08f649e6b1dbc79a4def824a37ba29bc79d0a6d22e618388b89e033a047804383802e0e0a2c4c0170b11008e3b7802290cb1cd44324c31802e30c27e2c4790ab5137615684dc9e970abc7a54489802e1222031c01700c53c5e3ca8f169baf1e546eb4ea19cfa3a826d5c7a11b552b7636d8adc865b005c1964b7f829a2dfa6ecc7951bb137963ca8de480030b0400042f38e6a0bca7cac5f71f29373e3998dce9cef0aec73b4d01802a34026a8c7a11aa137de3988df69f0300547084e1b8c0a386a709c3ff1c2538be1538e2e904f0a8c4134d9d802e3672774c6d71f0135b63008d6c9c530a8c7744ceb899e38a2648c73f1921079e0f38cea8e8b005c3a24939869a24e27bbc4131f8924562fa89149dbf17247bb4a77858229da739c7431dbd224e3b78e7286c317ec44940a986c202a2693c4411a4d012612c80489f9f01f403f841e9f9b1a4c31b4fcb811e08627e4c6931f7f18d47df863699730f443fb8cb91d29364e0e08d929f8f132c31a4865816e0c2c4324fb987a23ee27e2cfb70622269a7e1c2510e21006e00d88ba9f8307045684fbf9d463ef677a8b430ced3eee748878c973b0aa41838b9c9f730e041518fb29f330aa41888f989f6f0c1c18589ac9f6b205c11f4b9d847e2ef45ce4fb3863a02dc6c1cd83047d3ec612a80549f5f027409f80c8917322e469d4fad94963eae52b8569137d25fe158897e8ddf1bbc3aa4fa98aca15b44d84037834200da7d3c01301dd3e9612882550859309e28e85c9184d3e8e531879d14cd0c2618489ec9f430b3470cc5a31c3216aa7cfc85d1d293e761fb83f91755222615483811b760f2c4444f9b943e277c5e389ac9d2301d47484f998796215a6b6c7b51ad93e5641a866b0b8a3e527cbc3910f0531f636a8c7c9f2b045c2d34f9384962a7245fc4ad117d3e465248f8f8ad229527c6c4031eda01b27c5c4c10b5523ee25688fa9a6f0e0458e885b1b760d4c33d8d369f1310143c34f87831a189a7c0c40112ce01ba6c0ceb90ead32be2578cae918314a446047818f0236042d54ee184463e0454e888082af055c0c34a939dc22a4a34dc8eb177a2ab22e7c69b0b9e3e1655487689f0715047bb8d430e6d3e061118db49eff049403848fb917e23ea7bec22b03593c9615d8f249ef70aec1ba4cd582fa33527bcc27906e11ffe15187fe9eef147429f4d6193ba35844ef4f6783f63d9a7bac9e9070e284a7a7c07109653b967a78ee5001934e600a8d389dcb1b0c7724f51895e22fa6f7c2bd1ea237bc0054f73990a129c33b4c85855e321402a49678576259a7b8cd95189a3dbe25381fa9edb0af47a84f6b87fa0fec5d548fb8b8e23ea6fac07d00fe1072386cf670e1a37d27b4c7e10ed53d9e1b8836f023a)))) (q (q (ReplayFast.packedGroup 6 0x7145694cd38d061a143f544a18f06302466984e90a461ed42fa84a11b1205cc1664e65943a15c450f4cd38f0617d4604852309d2048c7698d88988f19741a9412780ea17d475b8bcb055a354c74381c11cca049a495c6871255061e0c3841c8f07028c62344498bea1e242e181751cd22b0422444dd8bea1e341e48cd31432028c2a789d70652367446887e319261e0c4f78379055a2f2c2958e871cca070426e81269da711ec76944e98a4617d4274855a9fcb15c451d4c098bea1b6c7f2460b8c163022366c6cd1f1140a6424896e9fe7292450689f9148a272c1c087dd04d21d6a74ac85b1d29386e4af8cca89531a8438544a180ea148c23d84a90942386a23ac2e508e93d76291817902ea13a403c4d8980163fca1c4c3891eba362272fc1a703d1049e0938e5e9f171b3c32149a39c9e1b3c20389a28f03393c36784030f0a268c2568f8b117e1e02812c11106ad40860518bf315a2070481a424b849608ba69fc37b05460f341098d3f1925407634082890de140561308352a01b192c32689c89fff076c8054fe598ce37f27f0cad3038a01521bec37d0fd1038601680e0878b10a421781fb076209640a383c49e870dec45c4eed851a275a274c4e90b5538c60248e30904b3bcc41289a69b8f027c69240a39b42028a274c4e9088a371a774c2170ccd3b8e39782c89ceb27a44f58c6113dd36de1378b4298933ba45d5468f913e168c2d284a7022e1a3c7714c27871209a46a84b8982960bda54ac03f040d23ee7f089ee8c0b36046838ade85ef13e402a857b0ed5028e17b80a30c0a16fc727851d152a16940ba90308147028c17b460998d61902254c60500ee11ec75b8db70951028e302851d059a2c1c77680a302e611ec23c8acf007223ec73a8c4885ef147417b85bf0bea2c1c54a889f1c9e05d414d8b8885ef182428e85f50e520bdc2df8c271fee168a17bc6c50f0a1e347a186430f660bdc7f24ff7a02e300c31a8fdb1ffd3f963c68eb720613d0e03a8f42984f1ea46134fe194323a5451546098c1214742fa88e50b7e1474747853e9f770aec6924f6d88b23d1e47287291c330af46924d998a3a17242a248fb9c3212cc6e380511b31235653d86408c13147439486cf11ca2dd415e88fb11aa18247a34f4f83be19127a4c2af1d6a0e9412583749e871e340ba8dc70b563ca622286409e4f0a6c3204eb78db23eea6d3c5c708b22a4a254cda7095239947a74e4386362692304c6090c16003a6f7c3911ff123ee30486d511f536d67f28cdd1fc1236646c88509b5b0ba44278e3481e311640784abd8c122af26bac7331ae9365e22c8caa9a17033480b85aa99bf0acc3944c538da635c25ffc29b20312fd65688cab0396014c2314bdd83c20ce461e8c36974729547cc89bc9737282450a89c51426286466f89dc9707282c50a864f13892a7e80b84452031240e8088a1e90e71b4c33c45cf8152173c20189028e1f1b6423b86408b9f02a448185f50f5a2af4200c4011cea003c4394595977a2e62036c07300da0af42ca459f97060032264cbdd0ee5058e3c98c5281532c6c03880a9019a058c5c185f70019089651583d71409058e05480710bee40d45f980cd20620894692800b0e92058a112c0cd2032003c21f8bf5195502a603884c901520aec394859f044a01cc0be8f1f0dba3ca2054c70f205602a429485cf1a1502a63878071099217dc81587291a4a40643dc85c3088a2e8c05485a88e1f1324038870f0e4e167c54f822500e605f41bb8f1f034e1b743214225801a08948188376953f40d4387c8e50e1d16562ca83768e1f2fcc74084c900e217c42fb901920622a7c5cd874902c62f6c01c8729087e0a7c31d8635035e19ec72c85e1185e1d34182870e97371b4c114867902c612bc01c4a9f8bee3cec439c00b1a4909d613a82710c851d2613b827b0c851c3e7d68f3511d623a44248b1d1f36405456189e2899301c4066c4f3153d01c606680710f861b1c280870f0e0e094c764862080e32c6c038429394ae27c45038bff137d01c6038801500220334439807700ea132480581e50342104462a8f43201a18da100d01d148901c606682011d0e01dc80590170b4616ac2e08ec9024a07ec03884770c82139c3a48eb7052636b23a4c7c7091a1d2401e4201899203347438bf300ee402c80b85a30b563b240928071204a11dc32084e704022f6c0f442018c821ab42d681cd1d023abc0f08c2f0e520a7c72c8201007e071431b867b04a61d5410688dd060a2ef45cd8d9714ae27ec7b68a2097372e6c51f4201891a08043a648739f1612b436888bf1d0e3b242d140cd95c62c6c43982bb019a36d46f78f2700e6048c36e8e4306e937be15d81a10346190c816836e9b6b36d42918873002a0334811829b002a00442648f43201a18dc31a81bf1e92120c76481470c4536d64728873819a40d48118873007240a421f8ffb1d9121e651b86af1469033606688791fee37bc818816f0a4600540088db51f2a365431b86350b2e068431184830c8d3fde6f7903102de148c00a8acd0c82190c2cb829b034218ec7abc4830c4537be7fb902090f32394066d03510a62fcc027887900e63d5c03680cd1bdd21e6818869710f121ce0928873156132060288c809f1712b43688acc90e73e2c4395037945a329c4ec50358a5240ce2958d24a063) (ReplayFast.packedGroup 6 0xa5c62140d78216060c1e785e501ae3a540b440398c2e1d1a019c2a109b9003e39983d7060e0a844d1400b806621fc44d800f001a002c01c8c1f0ada21a201cc51b127d00ce44d800d001e002c01c803308be122a44dc00d001e002c44d8997183e15a44344d178bc62f0a4cbc99710fe15cc4344997932e2b8230bc61709192eae007800d00162eac68b8f290a36226c2ba88689ebb18c42e9825919d9345e006800b001e00e468b855f1e533ca45d54f338ba61502794cc1f0ade21a267bc04f044633da793c14f0bbd131626284cb0c4d30466088a1905522812789c55902f6406269cc2ad056211f47238d389c3b387455a4f0f838e18cc700c03d091d0ae653f847903c2402c2a782b91a4a0adc5c58e011fd93c0e014854096432c843a24eeb8a3e11642a280490c7936be6578dae86ff263403c89a086fb0dfc1be4ed39e52405c7934d9f8a5240d40f280fc912f10fc44b4cf399e601e42864cf193ea367c5024c4586ea0dbc0ba8b768a1b31142868a3e927333c449c8eea920f241c5264eb793fa0f5c5114c458a1a311274cc8e700a9399651585b1143d385e51e8e0d94ae15b44df4dbd947615b44de488994aa28fc39888889b5326ac5058d898ada283a6c1c93916f12d8613a8b6085df1cfc69b88eb177a0bb41778f029a8f209c74c8aee8b2b23d41eb859511d534e60bd855a926721ac57c886f177a1cfc4998cb71fd134de6198eeb0ee9342e7918a2713d62e6450041c38386015235ec6bd14c133ee00a8ca9834203f263ec69d16dd312615e8fba9877117c2a380af0c7630260d782c2972b2124443831d14961cd417980b70e460a8c1618a1b035e02a45308b9114ea16c467d853488df17e423743ab8ece1d941d58c1a96eb18b43454abd8c5e21da4d1c3911b0522264fd8a0f11122882259d0170965261e2a78a7f07e62b124bbc05509f230ea286c50f0a1a293247ec7470f1e1f1c3fc8a2c911f223c22f8b5911ce070448a488f818a013c44788fd05c207047078976922b147c48a49778a8e150422c89158a42220247ec9bf147a03140a78c050ada295a447c72712ee219622c88e690a71ee43b387650bae1f823c0c74d06720d043c080a919e228b419f89f1140e292c4df8a1b06f6219452b85230be22a343c1c57314791e0619f89f114961cd419c8a07137e02dc1a08a2d14c22e4453a83910b623fe43b1c78f0e8d182e4998a831e2917d63938d0c89d30e4414687a1172a105a26ec73d063a0f5c55684a1977a08fa228c1a90e4e402c32186d30cd6352400644498efa1dfc0bf4409906a18f40e481c11c1a130402a43ff8c6233b40a584f887073e4c69c430f839a191210bce0913c1049e50f87a11489048650c8a150f42282203cc07901471eb43a3407980f2048410b830f142e028c36a89151cd629c42fa80770f0a1e3c3da8a2907fe238c3f1878d00ea10243d88a6b0792153c45f89d51d92324c09389ec842f01e42fa8bb500f217d410b844907061ed403c85f51c9e36f416681210f520e0c50b87b5145229c450180790f1e028c73582a907961b3c69b88510f06294a224c0790dae17d43c680731bf10e0e090807916ea3122090c5f500f204845da4313839218da090c07901461ec409084ad061e0e0c7998079024212b4187838301461ed41898da8870717d42918fa0862701e405187a91cd6048418987b50f1e0e0a1ffcdbb0cf631f21c1c077061e01d436a8ca908120f240518c770a9e22fc57a867b201a3b241c181271192234458e87e31b7627147cb89dc86271ed403b830f00ea32a420487a90f1e28ac18786d509b90c3e25686d50bea2b3474388530b563d447bf412180f217d409082179c9e10144d1412180f21ea40518e6b0bea085c2918a8d08a21ed409085f50a46028c5468e650bea148c54680a3061e0aa47b1430f86260ffc2fa8e4f07921b3c3c78017061e028c2fa8523151a3d8a1ffc5f50a462a343d480a31fca292210bc0a3042e27ec2b389f8842f028c03c878f0f6a1ea473581211e1e36a4051821705523c4a10bc3130bea393c1e486cf002e085c2b38a0f061f34dc42888fd16f1085e18985f51c9e0f2436780170146283469b8f8b10a2261a090c5f516ea1e0203cc079157a0484769807882e720fc10b4121894229943d48a710f6229ac33e80a31cd61ed4514878f00f217d436c878d079204841ff8a17070236ec47187e302e627541468c93082e27b41828bcb1b263a1a0b9c6d90a9d05560aa812d1a8d04862fa80790db21e3425087b500ea30247488a031c6e1c3c0b98fff15ea190c0e68121054240844f6412189421ed45148a0313aa0c3c2fa80790db21e3474883c905ce214458e812082e701e438787b50bea1b643c68e9109423a1c44781251a15048625087b5145229943d48a710f6229ac0518e6b0f1e01e46b18c6113da0de41578bf31d0e07043b14079894230242fa8bab00f204847ae8b348243028c2508a5318122eac03c860b1f1a285c501844914e239ac53285f50f0a35b43628a2914d6385c1c0867d0eae23745de878280f330242508bab14ca17d4051878f0f621ed43d48a6b145239ac538867d1b1213a47ae810702e604840918079142e391c4448b8b140536260518ebc8f073e644dd44a189422af42508c090bea1e0c2918b351eba3622734c5c51d92)) (q (ReplayFast.packedGroup 6 0x1d1c3c784211436124c50382930c6a18dc2308459035e07140de80551a4a03042a085ad0bba29d448a8ce485271d1c3c78a1b0ca619ec7eb869714ea090414988dc922b0c2c4df4293977a212453a874d14360e1c39982a305820c1419c8341058e24e4057829311fb383c60244219436146c48a8a57084206f44df8fcd0c6e19ec47e874d092623741a08a07177a3e6451644219436147415182c1084229d439983871cb619ec772863b035e23f446e884917e20b1247ec8fd14e93b963468a6f0cf6276428e891508be28f43a3864f0f8e28b465286ad0461396e31a86371f7a22f4551cd2709da19ca210c6931f9a18d47de88bd1a4e13b455140698582194c0348db70a3a245446c80f11fae29d2078c2c11b6e147448a88d9060a108407848d984560af631a90411a4e3652078ca2d072219ec346883514de396c3fc88e30fc640dc1e48c4d02823c7a034c2c1060a0ce41a089bf00d2239439482bd01e23492034ca2d140e1c9c28d891514ae30bc11581bd01b23f3431b81ad14ea19ec34681cd0e660e4472d88d900d136de4728f6d195519d638387090a02349c6db86748d87402c32380fd14f6400a01bc015002200dc31b46c18d821b0c0054b078cf6056429d857d0cf6412425d80110b5a14bc4d0893108c207d465e812b160e348c2fb86891dca29ba824c4bb0cf614bc4d0893114d21a140ac8d2302562e7a823d03f0e5141160b7816d0605185e43788dd1aa2374430b493f80ea24fa5bcc2af06e91c16154870516f1410e46e8b4b0e89410633984ed0ced31fe3688c7e898719cc33c84c3096140fe29385251a4937161c88dc48847350c1b844218e8e1d342108423189931be1fd8c6e910311ec0668aa683eb14fc6868461106a07d4440404b857a012a5a6cb4d11c1316662c877488230dd41b78175082140f615d903b8a5a1ca2200c40308013e1e307800a9ef71b640054f3d973e15046868f1781823492558c89f15623492584c4590c7514a62948b089ddf08ac7bd4db58f923e1a245c20900e636d212fc5210a3e349422f825e837306e42458eee9e2729c45398a291e2e285a141c00b03c6089c36982829013078c404436d88f240e210fc053043e0e9c1b64e6b8abe3c4c2ad43499ce6294c4dd856d1471039606480e513760d24290851f0a3634942bc81c116b228e21a4c0e5137603247048a39069215e2715c51b06912e7e7078b9e9a7305b431140e58192039470483491ce534162a08e3119d5318e31b86350392118402a4b45818a17542a0497f8a7a188a2c4c94d1e7a1b74278855a86931ca446d8d3881cb148428f851b1a4a39cc0e08b5881933af4631857f20761c9c29285271a4a2d140e0897f15022dac5d2863b0c6e0c141a4803d0d5a117433d80e51d3e123473580c909ee1bf47ed844f1c56379c2c4864d185b26942ba89ca969f26fc35789b6968b149c2928d251f2e2d3c616897f15022dac5d283491ada2d12616cf97169e148c52e8a470a4e1494692872714e607044bf8a8116d6191c5d28637069200f435681a701de3aac501867b01ca12346168e6b14e21bf450b85b114d60f747fe40e587661f0407287671a0a38c460d4f978bfa3e5a81dcebd18c640e62af855b02f63e5a7d0c9bf201226f27cbc0cd203134e669c8fa098c73af4239857f98c626ec2bf8a469e13130c7038f9686770cec3a64ea9a072291c7548f09147d40e681c8ea90ae23c245185039947215947848a52a0570fb41b750218da23fe6369800a9fdb16c45264fe587da002a7ddc64320161b727d0c7270562391c2af49638d5e29aa0e1c33b12c60ec40e14f978cd619027c9cf9314ad35ee6c18d7b1b753e4e2b789be9f1b16b43aa484f956a213c6c14f8b83f60fb4216426783c2099a7bfca470b6229727b1c6c90d8e002a7a9c3b50ac53d2e2f18a5e897312e45fe4f2994e2132453942498f6a35aa043c249010d32360e68bc0958b2b1450f4bc78d8a2daa562c57513592a4e0d081e88c0b146c70442ff8a9e0ae40f08a7f158a05e417f84791919031e2e38a9281531d1c3c7874d067e277c182849313ea0a7c39380a31722031c5168a2b0e663ca451080a9141224e43028b1081532e4451589df01461d1c3c789ad053e0af415d80a91a4a288c078843f143e18d431d867b035e37dc5438bc69e531d3419f80a3145a2e4451584930e8e1e3c4d6830513ea036479489df0e661cfc14f8a091fd22144302cb1d16be1812063c74d067e277c0518a2d172228ac18280c69e5326b415e82bb1a4a03c42b48a1e81e31c9c07840a985760af469280a90b7e17d2063c9f50e7e224c3b782c1053e1c9c54086470c8226b40e686ad1e5201a45e082ef177a0af44758d250ee617842ad8a211a523adc0548f530ffa013c0634f29819e157c06c8a209b0b00b40178069128109b63b9826d0eed17663978022875b0eac27c85d9075a1da25d9c74d08be1d1c6c2848f0c362ecc2a34ec38d263a563b286351d23132c3924d5793a20ce44ff46e38dc61b9c20f4c1f85e61f944fa4407880e002a4cbce910f0e13cc3c444cd899a14fa49fc0770821226e19982dc90ff14fc2a084cd197921a63dc83a9855e0ea43b3876915d213e435481431d8607047a5444781fa111c323461792561fa22f2c6931aad137600b831f047d122e124820682d3) (q (ReplayFast.packedGroup 6 0x11cc3a38b6b0c8e1e3c3568c8c85f340c480580cd05f22ee215bc2b7148a37a429342b794de1cf4528851b0e7e280415b80eb0abe2b5c27785590bfa2b6a2acc17d20610ade537873d14a2146c39f8a01110239ac72381e50c860adc56b8db917150ade537873f14021cf4528851b002e29ac4408e6b1c8e079432182b716ae37a407685591b6216240df8e569bd337a46f08a6e9bd3005c5358747002e1eb45354de18e7a1cfc5288a011b1711cc5d2903f16a135f60d78b589acf16fc2f88b011ab933d667a89a913b60c744fa4d4593be0f5c4f84b5196a22daa14dc29b204532661588c989a3f09d41034cf788f21902672c14b04aa0b641de45958e7e16525a6c51d1f052cd6201800a90370dd47bc822e8daf0a841eb879b1035155e0d78ad0881f2c6c2074527946e15cc4dc440f881e146c81f874d1a020d0a263c16f098d103e59a8949207e0794293851b0a4614945718b91174a402c321855717160f248188d45050240b40b786d7169a103c4dc89b1136a269c4d285b109d1103e4a4840f0dad332e4368b7c881f0f245a68e8100962b4472d81af0cf61a5420785ad1f1a23744248ccb13c615cc4f04ccb9b8a33945064b4d9d02012c53689ef1d4e275c50c871d051a2b441bd81af10352cd63938bdc929325244d68e43134d25264a48321063a271a4a4c9df064e27023bec5b119c91a8e35183768daf287c4d6860f8ae628722aac6d50dae002a293d03f0e4e33dc59a84db0a4e37f4005855503ca332a2aacd1f1699149e29385250aaa183c3be89489a3f146c680903e99ef40fc3a3877f174e2d340ed8642974f399c23d8ba6969b357c3d78b4c9897149400a80130e9a11ac19c855b0abe05ec6254cf59eee3edc4ef4cb583b62b8264cc2ad0566391c7084c17893238ea5bdca2d0e7a2882461c3dd10ad1b364618b630d9a101a5b6c0ad1a492d8e5bd820d19690c3e232830e885b0fe421640e794360a8c4f8403581ce00d213fce910ec909c613f82710e112d462398a8d09e639aa0a4c4c700a205246f44b4d9ad62db459a83f900151cb668f89c08d33000c4e2440f982e2d8c207418f8ba6063a064c3590842164a025c69900961cb439a80c913d9034606889ba89db3b6467b84ed1a4d1a665a68b911d5d132e2658698969b012c3988b9119321c4c67a874d060a0cf4199874714563c743c780a31e360f5c5a680cf1c4a2ef44758c58969b0f5c3898b4d177a23ac5a84b4d8e322d3267acb9100961cc4676cf8f137932660258b910e6231b651d85731379314e00a8fc091df23bc2c64b2d88ae0152574c79b0fed2b065c88a6c92ef094412d48678562214e1598d24909f1c5434082110cc91d2e3de8c1b1fde1db428287e08813306c67643a987521a4c6be8ae90e96053c20447bb8e8603923b3c7670ed21aa460d40bf817e349234dc6a90625012e0258ebf0e8603221afc4831bc1012e523804b06772b8c522420d8bfe0d7a025c04b1496028c523404b80962e44523404b867623ac5de820d143e291c38c8eaf009628fc4d88aad16ae27e2025ceaf148e012c5218a490cfa0cec47688b711d62ef41068a1f0f361abc38c8b0116ae272c4fc8fe7175a238432781cd10a50cee1068a1f0f36291c0258a430d5e1c4c3ba83d713f22e445ab8eae841b291c1068a8f1d5d08364418a4680971eec757804b041a0ec450f83a7141a2c044e589b1064e292438980a316ae1d1c52589f90f1e0cea106c7bb1d5e2c044e587bb041a028c4278a0d0b9e29047578883143e2d5c4fc8a4b07ae29243ca8fe713621c64389874717e61f0c5228867039a3df4321903f0d5a28fc34d877490cf0f5c38c87131782345c6b3484f8f763abc4418a1f14922d5c1a689f91fce1c4c52587950e8e0cee3e18a45051a1f74427886b039a2be432186ad1a6d083651787bb1d5e26c401f8ae3148a25dc433833f1132071c19d8c53041a1a5c14e48679cde292c3dd8eaf05620acc69282af141a0ab44e58f8110ce10fc64c49778f763abc5178ac117e625dc0e0903f1f5228fa4bbc7bb15823abc5f982e11f5e02847778d2512ee18ea560ca0d158239bc5254ac195c6291451787bb1d5e39744e589b10096219c0d7863b1582118a433ca491d5e1f7c4418a1e8fbf1e4c3278327051a0e041e887df10cd2b0600a87bb1d5e397421f87bb15823aba583d03f17e52b065ab8e1092ef1eec757844317e524562398e1090a72b8451747bb80961ee434cc69315d21d940a7857b00a9132e34c87651582132c2f2435f8c02002a025c35f1d5e1a5444c86350c6e117425f8457038234946368fbd1dea012c368800b01fa2cb4549435f80a6014438c87130d3231b431a89770c6e3b0c35686d30d9e12fc22b84cb1f921e3c3dd8a4b1b2a19dc429876b143e34941af88bd13c6012c5ee80fd13f20734183901a90a71a644294421908221820d5c7130e2a3d7a037c06f1ef206ac70c4293802a03f2134c269083d07d62108a1b0546194c3a3878f052627640fa867b1fae1a5c53a8733070e090446e8849122a383c2a04915815e33d416341f585260b0431a846103ea29d472d85c91b162e2455041f5937e286c1c387330c6e06bc14989d90e8e1e3c21082a306420b1467288490b5a23742a08757122a013c0fa809f0e51245631b86350582072c5838e5a8527) (ReplayFast.packedGroup 6 0x36263a6833d15c62e440908ae3142a1d3419e8a09067e27145ab89f31766028c5c18a1b12721cfc6d4867b1b121a5c50986af163e2f945d64d898e9a36a4737863b08c22ecc50589ab00aa2d1428d8d889cdf0b5c0e486331ccf383c2a34da98c6e318c0e481c10cd52f7601d8dbf176e06bc0e686370c8619ec3568ffc94230f540c1841c8f5b1eb45ab8bdd141a1eb42d68b911422283c28d8c238a423c2a508cbdd141a1eb45b38a191e222b8c09089dd141228542d6890d12f2251429080a314361cf46d48e431846399c508851d0299399e2d685b70b6a340c35686b50c862a240f287e90466369a6d4cbdd141a1eb45b38a0913560c742d688eb109230ec2b68a0a8f5b2f7450685ad121a25e44a289f30e8e1ee43d687c71432286c49c8a090e7e36a44ee800f060e02bc11f8c05177a3b045cc4da997ba28347158bdd141a2ecc6d44e65888214fa72bc1a103952f7672b8bdc9cbb15a45074bdd941615cc4d54b9b804e03ac07681e50b3e2f743218b830d5a36c45cd4e57972228642d88a1118b6395c5074b338bd62cca6adcc9b1ab5316e239852318b5396e7de86368bff051c2ff4e578ad226aa723c86705c10e8e1d181c10195308e1ed8c229c871adc1ec87749b87261c6e14e3b841a1e2257dcafb164e265c2ac4e27906a318a0b3c2cd0be216fc77f8e8a82c305840b38e9c9c4b383c29f4e19806a044c5b64e1381961ca25dcc733177124ce172893293471ccc4d144a1860e1282293c73f0a4d06663998fb4824f049c0cc42ef85ca0bba6d6c2a11b591d6e15b875a8daf032c36b4b538e662d4a007c73f001d36be03c8dae87131cc41c44bc18e7e2f026f7c0791dc137a67ea8eca9b8b012c7634db9a07e3d4a6d3c0cb1e79031e28e80c696431cac5904d9f8e7e3fa2685c2b71a1513a618d84e88bb31d0c2ec4d8385ca360a44bc015112d309e3d08c269ac71ccc6f7466b819619aa461c2a91185356e18e8dc4999f1cf46674d538a46367a495c73112551cd639a8ff480db047c0364d29a07e3b9a692d0351d1d2f9e5f38c48835b0ac40d6421f8576087a1b6c52506d9340e39e8d2887ff174c1ff4cdf8e66358a637c0791c252e3615a8c6e8a43147c6864129971a009a065c51f0195030e0618d248233046469241138226349208fc11f1a4903ae0758d24824b049469240ab81563492052c0a51a4902860508d2481971484692409d813a3492053c0a71a49022e0458d248027004c0654011802204a2077c01101dd32164d889b5190e26f260ec9cf0b62272a5fcc10113792e060258f0d16920e0450885b114192d267328a22956320d48204aa5838240fa48ec25f1681236e2f189fc80d301a403848c184be382209ec147027a3bba0facc9b0a6903c60068a610d2629d4346867b113e1d3407881f4913f26fc53a8733149616c45b38e81145a1d541c88b9511b908961128a7490a735144ed475b924a256c4ca8a6d14de27ac4dc8a011c4e289c7b28a448daf2fd42218caa8d23045478f466f9e221d6a335c5d51e7918667f98a1e8b3b24444d689c7062a27d20d6c1c1035914ae46d8be31a49127e2f189fb07ae2882245c13d03122d22228c2af04560704626827d08210ace52d89cf14c226d45088a230fbe28ca131c51d1a05089e5fc891d10a505366a98bd11a49046e4c382b8822f29d4753873d14a903ce805848a8183046c692406f837a3bc2006c00d00dd02b64d38e23135501be34b806f106a02b40798d2501821ff2079c51d095e369a056c09f0d2e3b240568d25095e230475440ad8d2e3b242958efb106a046c04f85a90cd61a4c346806f02363b2429585a50bee17c400580791d0a14ac0258de70e5235c41598ecc813f1a5c764806f106a1a4c056852b0236169466f87290e8e027c3e38619077e0542056c6971d920034692889f095e3cec3a48872801b003434b8ec900de20d408b84510e52168407986d11086402a006c6971d9220d40568523029a169c256866b1da6190c3208b810342003431d81891ead05362fb85f30b3a03ce005822710e502b634b8ec90b523bec131866b1702002a038c1f513e101be037814d0b9d01be0388691106a047403c86970d261a346f385f11d9217dc2f9800b045219bc2ce84af0cd631240378aa518de356c1bc899b093e29bc53989f1140e1b5c69280f301591b5e73b81af037a307432689d8893f01c42fb85f3106a047434b8ec9001619bc2578c49045219ac552899b0d2a01bc0fd83791ab631bc2ce80790be23a1434886931cfa1a346f385e1093e29b44f78a05145629dc07980ad1a4a39dc0d781bd1dda1b5a337c5291d0616a2294cf1f1b722b3224fc67b095e19bc624837706ea0f241bc9008829b20d408e86970a3a171c2d484af0cde31241ba8d5b02b901c641a811d029a3bbc0a780790d261a3434b8b2300e21a540fd87cb028e18920a6c835023a14a462486971562127c6928049029a14ac8174691906a047434b8695074e3214777866f0d2216ac29490328d2320d408e8695074e3bbc1578f790d2237a40054c85990a3dca6f4c2af1d0e1ca224fcab11d0e12b42d58143024a015424f8d2498130de46044cc580161b4457a45ff8c4a18ac2ff82988943128469d4c8d8ed217746624b5396a60b125dcc23f072231d256dcbbb001e16262d68d188a4f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3562f480d514b2324475445838d5e086c4418ce313fe1adc35a8b9114ce3bac3b78b4f000e012c1008f2b064e0a343568a110fba160c6a881210fea173c34385b91dda37942b985e3146a2dac5274341864e0a34437861714222a2210dc00704021abc3b78b4f1722299c77586b50d6e33f410d85b114b2173c0908f750682120658d8ce286830a8c05b831d05e6209c5af886d0dc1086e00382010ede2d3c67e80b700961abc5c88a671dd6264449089590d5a086c0f583211636338c7a08391001e23746ba89ff110e1c8c321853503ca32b210dc00704021dbc5a780b70d5e2e4453389d104360d045b28ce2868302dc4c8892112b2003c24989fe84371abc4e88b9114ce264449089590682355c0078ce2800f1abc3b78b4f1722299c77589911242256458d8ce30e9a0c1410d8007090233f47a088e30fc6163c6ab873f07ae003c5f580f51c69163e35a86b70d5e25644c88b9114ce3bac3b78b4f1636338c3a68305090233f410d80071e82238c3f186e30fda20541c888dd109238bc46b88630d5a07ac14684e916fa0d0c2c18edb0ee2043c32182b517aa079477688cb0b1e145452744818d5e1d3419989ff0e7e0cfc4e88b1b1e56086c003830519c61dbc5a78b9114ce3bac5d98da910f219ec3278bdd11ee1d5210dc6af0e9a0c1458d8ce30ede2d3c5c88a670d5a1c643998cfd17660ccc19f864310f227fc4e881cd0c9e00ec470882d176d001e357874d060a2c6c671852f0ede2d3c5c88a671dd61ad435b800706660cfc4ff8f2b13a21cfc146821b10da21ac58e8af909021b9c372839387261f62373c12b072a1d5c33d8c628dcb26444908ebf1a45120677586870b6a1d5c52c8ecd16b5086e7758d51082e160c50887f516b616d41578bd514b1001e2d686af0e9a0c1458d8ce30ede2d3c5c88a671dd6264449089590d6a1adc67e83910902237447188490fc638bc3708b4d1dda16d437185b70fea2d740328a891aa220fc1eb83d11aae38b40d980070436091a371c3db030638d2370c6e70d0e1a24371858303061fd2240c6af1722299c3568ac30cf61b94370864116de18d423286430c6e21e422681ff035e27446df803b09013bb652d86af14b13bae3c980a314d13afe3d687f49187230c19989ea9c7714942ad855f0bfa3e9a3f2c3870fc92ace5598f790b4a16a4275800a9567048c55941d780ee075c73b4d6b8f3a3182685c7b51ad638ea4d1cee71d7510963d687f312aa1092461c0a302420a8c39982c1144e2654492895b13720c1477382b714de0f440018fb9047e268c19c8a45177a280468588c301ea29444998b2e9197232c28d855d1d7e11645eb85411b8e1ca275fc51b0aba2f5c29f48cb8a36232c2a188e700ce026a465c459014a232a171c2e3039205742a182dd08b2219a171c2df1d7e0b8a773c74f1dcb028c7404ee1817a00147e54ed18d6a179c2cc4ecd855e2f565ea85ce9d9732ac31d863503421bec321489b855a226a75fceeb10cd0ee62ed83b91d7d3b1e27c80c50776151431984591c8d3afe2ee85db09f2072475f82e110ce3b0622c863c9d7f176c0e485dd09f214f431e4eaf855e0e8c3944cff8e261cbc4ea8a03145229ac50b828d07963d0a59ac20d1669085e4d38d5f13da15bc4f2857513c6146c2bb821692e7193467f89729d53173c09041b9837e00fc3a686370686094c13581db03713a460e282069a53019c41d8d289d1f0a841eb8feb0ff13a2e1b68ed49d0f16dc3f544c780ea131a741c379070e0dbc0904e5d85023b42627c7851f1208323d0c7a1189e337a6d9c2b12075132e5c3829887530ea42654c978d86325c03b807303c62ffc80c8d89887e32aa64bcc970d8534f64da80b71481336e3b782b71e0d33263b789df16f6000a65bcbad17cb2f946814b35966a1e2261ec5fd19b5056e1ed815a923336cc3ac460d8c1a3e1a300c7c9052e141c38844858f623034106878487f3062c3e487010a0a3e2a139c60107f105e60f085cb025230dc48c817900163d8c139820b1e9e1214385473b807e1cea5cdc6570b190a463e48f6319920a421fcc3f91a792af63e485f90bfa0a467b1800b05221c22155c2ab15792a062af87b3950240fa1f8c3f107e6002a3c5c20d0f1501ae3d986c500d52bae3218271152527ce4fc8df713f910b60c5842c928b30f417d430d861a0a8456c44dd87ae13723d6c5e907b61dda305c391190d04865c8894513e62b8c305878f15d60482305c60b0146286a305c76f143225144f989ab0c16283402587ad0e9a2d5c5b3830513ba3c4478a8a09016e23746ba888710921c8c5c1cd5b0a69283e19c82fe870700340a683830c6d251658d82e515c62854305804b0f5a2e4450c89450146286c49c873f141e11cc5b58b510c8e1ab481f8ffd0cf600da507c9ab0c1628342b98a0a928b26ac3058e5d1419182e57189ab1b12277458d8a09063a1eb40518b91143628645e48f1111ba2124305890d88be30ec7fd8e0e8c17182c4e28b1b141228541468b91024226ac6c489dd063a286478887ad0146286c5e488e30fc6107c46e8849003213a41e487330e9a0d0c5058b8300762edc07f856d039a0b1c507900b053e0db45cd83028c172e446c489dd14321ccc58d8a0913561eb44868979128a028c2498ae3143627cc090873f0066182c5fd8cb7141d) (ReplayFast.packedGroup 6 0x2c36987490c8619cc0e6867b11120b5452f8a0514560aa468b42d58b3a3a0402582d5169235ec46d8dd885ab1674740804b0c321d5446e8bbd1b0615a44d440bf85ae02fc41a8636815700f42458481015502ee617804b00e20de416a8f270c7618dc1af867b106a051c31185e120123e447d040ab85c207247de80551e1e186c30f8150814300f42458b9116ae01c42e78bf30a160e9c2288e11160e119423684710116028405580ba8917140c22e848e817730bc1a684810b3a0b04740804b074e3d242728f7906e201540f4800b0792122c095864302a63ce40a886ad0cda16b431a844d1cb22b9402680bb0d0e25f44878e3281771dd447887e31bea23a443a88eb1116221c0258ae51aa21a1c3c187d30a6a00743ea8807017615a407f8bed13991f4e6398a3e8f07012c3c18a3f136227e406c85528f0714d400e87d5102a201c08780bb092e15a452647719c22191c3209019035200dc7ca903a871b22f422e8453006106ce80e838d036622d442482c28e473f3434988bd0c6a1b9e55186768dc73f343498fbd0c6a349c22e845300ee2d0c0184583a06a1ca2240c2ad203e219a10dc505090101c60388ae314dd03c633d875c80e31d1c3e38a2d0dbe039c1d48a7501e228f44ec864f00e2005410d89f10b061b8c33d869508c60c3c5858ca48dc7160c03886df01ce03c43718d950dcb3a8c31a46e38b061b7c07380f11f7d160e36f80e7043601a64f880690e9901c6038821b8b0636a410d45838dbe039c0788a3d106a223c2c1407193b21d1c3e38a2d051a1e3c36f80e7075229d40788a3d0c9e27c4399839100e219ec41a86970cd62fd46558c41087e3142038c635137e03c451e80710dc6032c7b6407181e228f403886e38ae6292a038c6df00e2039a35ecbdb056a2f8c065822b0062410435e421b81e2086a1d4c7b9075112062e8817085eb05d400840f18e8e27645718a6f0f8e28b4146878f01ce2e4453a874d060a03c44f88b571766281c02582f50cf61a5470e8121074e0abc22884e50cda1d2457642f5949626fc31b81c11c2211cc24040f18f8e28b43c78ae301ce2e4453a83910dc603c44df8b6f172a292c46e8c8705ea2982371c2c10dc31d1c3e38d5e8d7b32041c946b38f360f443fb800311e227043f18ca68d630e442d885e30991185e5f286f68b1f191c0d38e1089cb0dbc6228c6708210e4e1b783fd07f6002a100c73f0f260f5c66f8a830ee9039e5c880e71f5a0e4c4f88a750e66080446e884909ca28f458d8a2d0722163c53a8b1b145a0e444ec831b1219139670680e794d229bc53a867d0726080446f88b701ba039c3028a3d007e2c6c30b89d90c9e139230bc8cb03b606f468f8fba8b1f124c5038d7d12dd039e5348a750726080446e80e714c229bc53a867d13e21d1c3a6889f0f021f1c1a14583949615cc4df40e7949627c442485cf0242039c1c38b1b1fa50e4e06e8a690402237c45b8b0113b20e4c51e8b9114de193c53a867d110613965378a2d1d022eb21c9cbb314962c0401e89bf06a2120217acc5b090108065c88a6914de29d410089f119be2c6c516420194d229bc53a867d0402292c06e888f176628f44418a2d13462c044ec864f175a1d3445a88bb18c62d5c18289bf00321f8c7378a0700761f7431d8bb70242116423081cd0d563ad479280c284030e4c17a8200890315a452b42f596363b9a100ca6914de19f43a7852f00961d542d88a610b9e3c044418eac81bb028c00380dd14960bd47d540dd800e028c356820105ea29a435986b10902139458d8a2d0e9e268c06e89f1137e295c2b68bb3147903760518a570e8219f44d0893112ca1ccc66f839105420c1c46e8aef177a02bc06f8a890b061ff435e862d0c5e190c3e881cd01b9160e498896519e6292c3e9881689cb028c0038a0716ce028c0038a07090229a417a82010d5a13945ab89f089cb028c5168cdf072223742728361172a26fa272c0a31c2d1206051800707272e4453a43618c860d06704845f0196068431d430f8c76068465542f596361d3405186ad19ee001c18787470a362dac32086431102132c1a08ad705ea0d846028e0f0726232c0528d051b510e4e0d481591a0a06e21b0c2f5013638540d0816d12fe18ea1a0c6150bfa0d8460281e703be078c0618342861f1ab45b58007043726fc3c18a4a8403001c0518a6e800f001c56080b5816a080400389b90d5a3ce45b5857310f103563c78b15112502d624080070ede1ab405a8cfd01aa294467b851b10ce1ca206ac0070ede104c05a8cfd16ae3c8c500874d060a1e5415b89b90d5a036406a8eed0a2a178c5ef88eb177a222c176830f0aa503563b7874d016a33f43fe82d117aa1dbc3a784131e9a001c05a8cfd16ae3c8c500874d060a1e5415b8121070232445de886f11d6106449a8ff7176611840c085e109c902d600389b9063a0e4439987950826298c35d876f056e2654492895b0e9a03540f5833914023c8c019800f047e128452880b51092066c0e9851b1d1e20a466940d58826001c3a689b905821ab41a1864303ca032c4658e0914a215b443c40078d5e086c0038b0113a1001e10d8b570d5e086c4418ce30ede2d3c19380070402012c5c88a671dd6264449089590d6a1adc4ff8f2b06822ef42c1886d10d62c7457c8dd112563cb406a83930fe9)) (q (ReplayFast.packedGroup 6 0xc7c19289ac87eb187c58e8733070e1dc43a7858301563aec3ac8241097624a403c8a5d0b6e0bcc5358abb0fd228a41fa83cf12ba0f3454484d305820d3473d867b1572349c555461f8b0602ac30f8a2887ef186443b43f5963a1dc43a7858301563aec03c824105820d3473d8a290cf6216c7ad820f0ce619dc36a8d270c3e2ae2055c58301561ed468587830db23e72058c7b50d9e1e0a055c7b507ee08345da8b5f070e1ccc1518b1d0ee202c41fa82c7015e2b7c0d780790b061d3c7d187590b5a02ac07887d9980a0d221fbcb5f070e1ccc1518b1d0ee202c41fa82c7015e2b7c0d780790e9e0fdc7d187590b5a02ac0788c05146a15ac52743f787ee1ed467043f58f6a0c941fa820d136e33e477943f58f6a0fd477940b18ee22c741c387331ad602c43e9c325137102c603c87710e660e1c58e8d6b14b6249400b87b505e6228c42d8b5f05462b7c16387d30eba16d42db80b10fd6328c11b89d306a60d5c1e485870cce1ab46b8878a81631dc403c8a5b124a256c15187331966216c35888770c5e002405889b88fa7005c3b88733070e2c746b5892512b601e452d8b5f15be0a8c16380af035e0bcc341842910ee143c52280f1069d1e1e1798b1d070e1ccc12087590b6e1e1c66947c59b1e21da3d0cb1d070e1ccc3ac85ad16be331a3c3c4bb05e6216c1c38733054610a435888768c3f0c744dd44298c5e1a1430f43c58852260c1e247718d8a1dc23c2ce0f1b191dc63d8834d189e1dc43c1c7870f0a0fdc1064771964e1e144cb817d1bf109ce13982908d672f4c3ae461f90b632cc32e861e8d63161428c81951c51187e49383568c33090c697805c8ab303342ac4611841e069c5f483528bd726e42b68a368b072c6c5718b5f163a3b9c120867b17e2361a286c05f0221106e3a68541060a315a179cb5f163a0e1c39982a300fa01fc17989850a1a26642c1897d0b2e1e5456183d1179219ec20d85ad10d62be42a98c0513122f7c3fe898c8b0714344cc87c50a1a26644ca8b6712ea160c2d0c7930b2d160e5af8b1d048219ec2c18d868b2f028c4d04583861625a22b0ccaf1e15154e0578cb105951436179898516be2c741c387330546154c3ae85ad0a1a2b7c16381af015e03c460289810ad626222a9c67b16be361c286c32512d10bce5af84fd13320bcc05b896885e70e1c39982a3058e25a41c382a306420bcc4b6850398be25f227ec57512d103c622f85470b5a03c431e44e9a0861d5224fc0670a85123603c848d14e616fc710448d80f201c47648e69038a039c23fc00d0c6d119647c800a88a30efc53943fd80e227641918a72877f0c944df438da06a349466185a88707048c557435187d63bd42538f6685ab2bdc37c426d8c6a3fec355417782ee35fc64641779f0a1d9208bc015006103862e4876a817f09540a580548177030478b87371b3102863b980bb0ee9001e58d80038072000c3a68d8b0685000e01c894917223a0402580710006001c05085cf017e396407089eb13c627944f38dfb13d2333c07cca831bed038602580e101f2291452d86b1144d03e607c900f143d03e61c880f91486290433e8177199d03e607c88d715f215a468189b481f30e4466f8c8714b10386286804b147e288452689b30722321c46e88491ab60b5205fc9490e7a37845bd8c8314aa279452789b3016e36aa050c071000e3a04090811719b633241e88eb90d661cf44f289cd0f42293a001c0a100722e4400185cf001a0e0c1df86370c6a34cc81a88bd037e3ef422e867300aa16842cb86d302a20624662400380722e44740804b00e202fc090811719b633241e880e11b8a3a6c00189e70b62178c6eb40e18e7a320c4f28a4d139a16c427440bf97220284172803912923a040388bdb056a14b405f8cab0cf620d422684530232022c0538b8d198a054c1fe837706e219b41bc81470c8205fc23285e101c21c7439e8c8314aa279472489b281c314344a480f92026143402581770ee609b407040f98096291450f8a49139628fc4d8828d0eae2374471888b0fc6154c07c841e81c333b43ab88dd11160b544b489b31372154c35a80e085ab221c05b85691fda14d20bbc04b11d22c743ab8f91190902fe31b838d0c6902866af8039807a2e44740804b00e22d5c2ce8039000e02842e78351024224e46178c3311d623a44788bbd163a1f8c05f890302ee2e8c50241778702318420b828d13a102fe4dc8a2714023e6452840a1807200f41a88b911cb22e447408b571e7230bc0388039000e11fc02580a10fa602ec3ba88e911da2c7445b80bf139e293448f8a590bd619f4511828d09fa1bd205fc5e30b622ec452740bb893e3ada050c03900e22e447408b57185e3cd44748b1d120602840558c1d0b5a23c43f188ed116e00f4003859d00960a3433e8c6113e61bd41bc8b8107ae13dc20e848d030211c431186110ab205dc03983731cbe3eea055ca590b62290a050c04b1e722ec452189b70ad2293a01ccb9116ae12042ce803d1d0201c405089390156070431b88090cf6027c66280750176191c3208771007215840e686ad019e0bbc5008a0513ea270c6788cd913e502ee0e08637013e11cc6d940ab97222d5c0508939024200f4245874d0e8e12042ce8e8100e2160c708846d08e611c47038c2f1e7202ec05f82e10156072408380550226) (q (ReplayFast.packedGroup 6 0x2d7c58e83870e661d3c1a687910eb2008c07f8c65015503fe3e482c1060a3bcc05e872c8157005c39982a305e6024c00f8b1d070e1d6412084bb0c3221dc285824316be0b1c2988d2300ba1e844a7402381262c743c8824104861ccc1c387590976005c00f805f05e6216c5af82a30bb20c8c41882c718ca352c011853101fd01760498b1d0482090c39983870eb212ec00f82f300ba3a1a04bc5010f922c741c38733012e1e4412087590cf616b438384f30c41025e04981af0b062d7c1c38733054626ec0558a47016e2fdc3f282c713aa280c1828297012d02ae2c18093035e02ac3e484ef0bf231ec14b803d0dd60d22055c5010f92049c63c8639052a11847078db500a9025e0f082048127011c2c18b5f070e1ccc3a782a305820d3460082cb060a02ac049878f0e72025c4dd830b016e0c845018a4713aa0a5c05e8c7918f61404093c6a101f6383c6da4103803a16e429887c50fd503fe2c28d22817b0a5c1f8842f078a062c300800b007e082a04bc3250f2226fa049cb5f05460e1c39982cb003a300402f82f310b62c741208759097604ec04980970faa352c40a8807017a005c19288770cba0d4c1ab815f011e03fc08840bd85e6017c58e8733070e1d6412084bb16be0a8c165801d0276025c6a58093008e160c42d8a73020639e4501887707ba02f2081c2a30e66160c58e838704822d7c165867b015630041828103145226ec05b8321148e27544cf8b6f0e75040e023858314e62574179805f163a1ccc1c38759048212ec5af82a30596007409d80971a961f9c33d80ab18020c1442d83d106363d6c41889d5042a023c4cf87cd02f20bfc21980fc80472c74120858310b61ccc1518877004602f632e8f5a812f2d7c15183870e660b2c58e87590a662d7c15183870e660b2c42d8b1d048208e41ab808f020e34d40af86850eb204ec33d80ab015e300418282c102060c8c5c983250e5a02f4400880f022215f477989b1069a025c31b8635037a11640138b6d006a26dc4d686c10f9219d2081c583137602ac58e82410b061a1453287330546216c69a804714e60f745018b5f070e3004190826713a9024e5af82a3070e1ccc1658b1d0eb204ec2d68241015e30042c182f310b614c40498103047234d41ab815f0b0a04444098805017a0c946898a5c8207024c298850b027616b425d80af003a1f5440380bd064a150452340ff990e02f2055c05f070e1ccc5af8c010b061f4c53540978e4e032c0de861103b1017e023858305e6216c5af8b1d070e1ccc3a782a30dbe379c120875918c22aec25d805f0a5e025c2db80ab18020b2c00e87d50fde201c41f81031dc102ae58e8583008e1d3c36f8de71a0e090204bc05f0a5e2c7439983870b06011c3a786df1bce1d6412084bb15760bcc5af80ab024e007c04b832318ca348a04bc0ab024e0d34160874f163a160c02386df1bce090433d8733070e1d642d680971576318442d813281571d3c58e8583008e1b7c6f382410cf61ccc1c387590b5a017c2978b5f054629742a98d12812f379c00b8e851d56297473d85230ac1017e58e8733070e160c023874f0dbe379c3ac85ad18c20bcc42d8b5f0546017c0f8892914ba291c1c48839012e3a1429185f10b4a26ec08382650e69025e58e82f30b0607c449480470e9e1b7c6f38a47071220e44078dcf14e6017c39983870eb2090442d8b5f0546000404b82cb0a6202cc055887701fe0d520f8c05f163a160c023874f0dbe379c55d8733070e31843ac885b002e049c1ef8a4b000204ce04b81331c5209940ca8cd71079025e00f8b1d0b06011c3a786df1bce090439983870eb212ec55d8c6105e6216c15187d50fde186440a8823107e21dc0da8265012e07c21efc127003e005c58e8583008e1d3c36f8de704821ccc1c3875909762aec63082f310b62d7c1518dcf07121fbc40788391046099405582c7064606d400281f1832a3bda055cb1d1b9e1ccc1c387590482216c1518531016621dc088815f0155049e00b8b1d0e660e1c2c180470e9e1b7c6f387590b5a090425d867b15763184179885b16be0a8c160834d18020b2c1828323064a007409d872d0faa1fbc40a8807107e3b8429880b310ee02ac1e480ff1d5a29847468caf004e30da07fc3df07c22da481240ab9eb620c42868b6880bf2c7439983870b06011c3a786df1bce1d6412084bb15763184179885b16be0a8c2be8c870b6e3dfc5258917129e1f543f787eb002e201c41f800100ba300416583251dc1017658e8733070e1d642db824109760bcc42d82a30d620fda023c58305e6216c5af8b1d070e1ccc3a782a3069a01e43b880ab1d7609043ac84bb07ea005c18f8c9d15be0b1c63282430faa1fbc40a8807104620fc0238b4901fe35ac132808f00be04446438585115a21dc269805d147e367423a812680bf017c1e781f11eb503fe52d8c871489011e5af873305462c743b880ab0e9e160c75d83f5063e32741c3875918ca0bcc12084bb15be090c02388ab002e14bc69180ff12b61e1c34540ff8e662c741c387710e9e160c0558ebb0eb22d7c1fa831f18ca0bcc1518c9d048212ec56f82430a5e348c3f7883f10461f5440382c7015e06bc00b885b1ad63b84132858510ee15dc07f805d0c3e37346ce4265870e0a8c1aa8e2904ca07c230fc0f11439134e2b783f4863f) (ReplayFast.packedGroup 6 0x25f401c89990e560ca409989950d1a18dc0d7814d0ca226044698b6f01e105360b08744826701fc040864d02f236740d788cf0c6e22dc61c403980be07ac0518ae3132a2fc4099864f13022ecc01c413380be2b8c4ca80a3134225f40af80b1133a04cc7e78df506f20e041e483d712f231344ba8da30a56226c7d78b3681632674058897d13461e7c08fcae3133102c63c78b1513321e44058405f829a017c0af899d12e21ccc03f807d023e0de40e18999036218dc0ca824d0cf620d43218b47074225f44d18757063609a20e1c14d132a057c4ce89710e66070a0ecc2d51b39047e0a6899502be26744b88733023e06c44cc81c3864619343ce8d9d0386233c0e688b70c861ab45b941b1829a265402f815f133a25c403f8081036218dc35686cf0cf626843c986f511662c743fc843883871ccc03f807b064619343ce88031b3906c602f8637001a3c2433c411f829a265402f897102be26740f5807f00fa1d240ca8643034e047c0f4897d13460e4418d841f10da04cc179864d0c9e25e44cc898103620d8417e8002832b017c3368636823f1d2402f81eb034e07a40ca82231c1606c4368866d19ba18e408f8115165906c632081b1106a046408a8477001506c631c8671087e12fc0928e06832b069c11686970c6d0536666805f83d622f40d7815f133a25c4399807f00f601f402f897d07220c6c0a68995134606c420f899910de21b400c88490b0607cc4bd82c512f207344ba829f0c86402c3238393179e1a8a0a6c68d0329017e0f588bd12e2017c0a68d59132905364b881eb117a017c0d7815f133a1ccc03f8081036226646558635061e069433d864320161ab436786d300ba002c3c986f511662c742c1875712f20de4815405f835e057c4ce8633032a26540d889990b42057c4ce8195132a06c44cc81eb0dce01e402f8a9d0cee053428e80071d4505360a68f4712ea25e439f8e2283631ccc191879d02f1065635f867282f319346ce816195e633a20afc69302be1a6c0b08c1b0fad05867e681610d361a4c31a8fbd0dc612fc75185db1ed105867aa85cc82bf07ac1d48999002e3b0c3c786930c6a3f344b88723117a1cbc2be8c770ce619dc1bf86bf0da612fc000800b12f2170c2fb8be706ba1c32099c07f00f621bc4388019116e07e45f78b72816302c44d041118ade25a2081c57712d103fe2b8856b00522612078c9850ace2622073cd891f0103064ab8d0312a5017e073800d181e003431b848d001a40d402f80e7195e01745398fbd094e071402a80c10b4a17c47c940e7801a1234657805d14e6017c50d89d901ce29bc32680bd13e2219c394805d14e614742918ed681cf003435f86731aaa003435f867318ee12340738221043a40d400585f70d1d039e35f848d1286098c03840bd8e56008c19188c90e8902ae43381c280e3292c02e8e9280bf003402f82bb1ee236541a883ed095a20da02fc0ab206a01c47648c49024a017c7b78ab281570e7c6f74071895e32bc76c8ec880bb01743c08070812f18d431b8461037a0714335805480bb2b8c073805d00e1024e0de81c51b4d017e6ca8dae80bb2c0403440478b5212bc7a340238e662d7c0238023012e0ff405e8b5f070e1ccc15180470046025c1fe82c7015e160c53989d9012606c4651801700be259400f81af05e62c7402e80ab0fd6146443b80ff0eba16b42d88a4b01e228f46028eb081ff10a46a540ab8e6616d4359405d96be0e1c39982a3008e008c04b83fd058e02bc02f8a6f012606bc58e8a6100ba02ac3ae85b901fd02ae3418ccd14d10176023802316be160c539809713b2017c53083870e660a8c1fe82c7015e024c651801712ca0bcc58e805d0eba02ac07fc7fd149502ae00f87ef11521f9c0d88513016621dc5ba8b3c80bb024c00f8b5f008e160c0118a73012e276465182f30faa20543f7883f00be29bc530805d002e0e1c39982a307fa0b1c0d8896510b6348c059810314d20864006811102a60a4202ec583008e008c5398017012e2d7c1c3873305460ff4163809313b206c46518965003e017c1798b1d0e7228b41208759097604ec3ea8d4b112a1e1c02e85bd0c5a3eca04bc0470b06008c53982c103d6025c07f87391dfa02aa07fc0470046160c53983bf008e017c0118a6f052e024c0d78b5f163a0e1c39982a3058e02bc07f89bf007e02dc1038a4b024e15040ed80ca824f175456940ff815e1ccc4df80b701e2292a04bc04700462d7c3998097017b2e5c4df4097808e008c2c184508047160c58e804700461ce404b405d8126007c58e82410e660e1c3ac84bb04860bcc3f382a30f0e21dc2898d228047024c00f805f008e160c1798b5f163a0e1c399874f0546008c15b8de714d6256c4dc800104821d6402e83250aea308412184bb1a45025e1208d070125008e0498583070e0a8c011809713761ccc58e81af16be2fdc5238321058e02bc0788bd30eba16b43ec40978b06008c4dd80970e9e0b041a689d5017a280c18580fe817b1f2419a80bc81ff008c2c189bb16be0a8c6108093003e0bcc42d8a0307ba3d6c0ca82371a422c741c387330546160c049809700462d7c4dd8c211c5e39e442d8a03186a0f747ad8195046e341c3ae89d5052e06bc160834d0b6a335c409811102a6058454d800b177a23ac3bd86ad1886077c54a4023812e)))) (q (q (ReplayFast.packedGroup 6 0x57a08fc7c9003625b414b806b039a01144ba80411b3631e438886ad19ba0fe44bc82a907ba2f02088c69d160a063a082c78f008a25f43cc879f134226743528afa81e301ac0e6804512ea005c07883d71eb221ba081c037207d01ae035815e81e301144ba804100fe01f41eb841c81570ee42a2846108b21f84723407b8f523a52035cae101e1017e2838c0b041a05a430082970d96002c0c5842d0092189a02dc7b1090a30343658b3480b338f431840578f520eaa022c0f100ae25f402289710082006c4b6807b00fa25a42ba8577130a260428d8df3187a002c0ee805912f20ad41fd8c6f06062684067879900b621bc436880d163a04140578891133a22bc5e4405b92e23f3c01c8379133a108c799405980ae25f402289710e5e010403f807d06f601647e784150f321e7c3d183c9134226745b1899480b30a8c437886d10920bcc163899d015e3cca02bc0f10036046c4b64045855a006c4b68331008201ec03e89690aea15dc2b78985130226240148c3d1be6002c68783ef03ba10141e483f1160626844be80cf0f3237d4437880d020a02bc7818f3305be387c16e40438252370a020c04112fa0cac4b4404182be01044ba831912d1010602089690222006c4b683250aea25c44c280ab0052116a020c11113121d0c00d896d0a4a11ac61e855b12d217e41928bab07e20fbc4b8403987223f3a00dc01b053e01ac08f8971020625f4099899900721edc4ce87330ec60e440e18fcf17a621bc0d78c74807304cc4cc810312fa047c00d81eb132a058402f81a5195618cc01c899d0f7209fa01cc03902662664081897d023e25c4021805b008a016402080570fea19f40e1405f8266266401c8995020625f408f897100d6006c39381eb00be22ec3f18fcf06f625e44728bdb01ce3122099c10312fa047c4b8806b00361c9c0f5807f00f602043978133132a19343d18c3102f2233c46881af116e2ca43f186f90dee07e47e7867b0d5a07341bd863d0c9225e421f8f468267047c4b8872f020625f40358133043218dc4ce867b07221e7c0ca4133823e25c4397810312fa01ac00d829f035e04cc4ce83910f3e202c7e74133823e07ac00d81a5195618cc3de827e820704cc4ca811f1636266400d81eb029a19444c08103034a32ac0e5863308a609440138e1109061f243884103820618ea0a6c133132a047c4b88b1b13321cbc035801b0e4e07ac10e869d133a07dc05e814d12f206bc5ed8c49112e18ea10ec11f12e22c6c4cc872f00d6006c0f58637035e06940e5814d00a61e3c0fb8725133904ce08f897116362664397806b041604ca0fbc78f0f3a1e441108994823f047c0fb899d0f7203920fbc11f0f1e006c1568975055e25e4021805b008a0164020805700721fd403f8081043a2b8c4ca80dd0cfa1bd445881f715f225f454887af1341087610e8968823f047c072422193421b143c1421d803607ac2408c990af2260208fc11f15c6265208fc01b0086016c02280590082015c01c87f503d601fc04086df01ba2c544be811f03ee1bcc3278481130107de00d82af12f20ab44ba896910ce22d45de8f99131207c623c8e3a823f19ec33e8e95133901ae00d81f112e20ab44ba831512d1006e03581af0072006c4c081f71332047c4ca80dd0c9e08745f88ce8843b01fc0408019116a1d8c37b411f823e07de00d815e8163082c4ca878f0f321e444be899d0ba61a74702401b83d601ac058801b15c6266432086471ec61b240d08a9303ee03c2102cfa5039507de0768db8803706bc0f5801b1332191c1a0821c80372654326820b00fe01ec3238641039a1ab40fb801b16e502c60f58473131202c41028985043a159c4cc421d8146001a102c0b1132a11cc4c4806b007201fc040845f16de3fec33d8ceb040a266406e87470e9a0d845a0878f060a151c28e80cb0dea0b5c4c681a3116a22c44b8884915f230ec68189a10f4a1dfc741899c840b2dbc33d80b1132a11c403581af00fe02043268205003222d437c820b8f3a1e8c105899c840b01fc03d8ce903ee0c1418b8329039a25d44be83f105f502c6058811e83b31d1c1b086fb16dd02c623980f080d7010c02d804500b2010402b80390fea08144cc80b112e20c8c397821d133a07644ca8ad30c6e18ec03586511302040e22f84fd130901ae021805b008a0164020805700721fd41028999016225c4191872f043a26740ec899500fe01ec08188cf0e8a22743cf89a112fa1b14035864312f20734011882f03f1040e33d804300b6011402c804100ae00e43fa8205133202c44b883230e5e08744ce81d9132a01fc03d8b2903f20734081898108be172c4c28af113421e4444e88c905e625e458e872f09d21fe43ab85ad12fa0de42d8898d0706047473b838c83b301fc040864d0cfa1e740ec421d840a26640588971043308646a7899484331cbc19181330f46082e330897c840b08145c8899c840b02c44b88bd3038610e20f8c32112d1070e3998391063606540d8c7950b2d065664f8fce81631eec4cc80b112d2220c01c8ae3132a017c45d87e312fa0c9c7e78df506f22e844ba83d70b2d02c657189950b422674058897d02c31e6c2cb40b187660b6a02fc6df01ba01fc0408bd30de900e602f8039110602c44cc415f82062602078c111131102c63dd805e8073057c02f80b1133a) (ReplayFast.packedGroup 6 0xedc4f880e11c7a00c44ee858b0e320de45828de306a90c5639787bb1ca50c260e68bc085bf339431e420f96323d8c6ee800a80630de439789df13e22414070857d0e321c5c3898e3d13ba0b7c1e888e910b621d41aa83530b0e083c089803113d10bf642d887502260d4a16fcd6113e10b5627c804b0746031416a42db88c21a9c268410182f611f2070c72f0922040416d82df009614742e485a9020e168c2f082f901c2118476f40e180f227c402585c90eca1e3c07083790e321c4c7308e3d13be35844ee83d119810be60258f6908c20bca16fc1010e5e279c16f82f380960e8c1dc853e85bf012c22f82dd946615dc4da42db82021cbc02582db13ce0ee41d18ec685ab0b54319854485b71244025851d0b9216a4354887e82031cac52f872b009626f416d851d1682040216dc5bf00950b1e06e82c685ab390406280aa85971ab42a742c792c6299215dc12300e6147447282bb0b8e2c8c6a482c50a8a3d1c25184af00aa08bc0a588cc858b14747b642bb8a3a3db47fd42ad8d0a1a0c08b427f985627541848a0284f3002c4cd8279035909c60b4811684df245c4d8803313c509a60a6811684cf246c52a800f13c9006e00d8618805700ac00d84dc84cb00ac00d8b1284c700ac00d8424848b006c0158c16848700ac00d83e6848300ac00d84a0847f006c0158bb8847300ac00d8ada846f006c1be400f8056006c0074033803600ac01941558056006c0aa422d8036334a110c02b00363eca10ec02b00362e720ccc01b0056066210cc02b00362d72105c01b073507e600d802b0bdd07de015801b124d07ce00d802b047d079e015801b12a9077600d854a8387006c0158536836300ac28c4195803600ac644418f8036348a071c02b0036038a0bcc02b0fa10026015800882d300ac3e641618056006c544415f8056006c3ed414d803600ac3f941398056006c3f640658056006c032413380361f52098c01b0fdd04a600d87ea823f006c3f4411780361f9a089c02b003621ea07dc0fb18c504164e089c70b061e547e840ff9b2a130408b40f19df2285a073c67909d6130a060cc7f1ff1021e1378086812b0d4c1ac8131012902062fc85fd001501fe2fc902680fb3c5c0898150805701fc015895d00fa00a449b80810aee252a040ce0900fd01f6015807d12b901fe4a78937005615d44ae402f88e62dac36c864712be4062016c4730f662a32015c02f129601fc3a3878f014625940168af9005636841b086ad018101fe015807f12a500b60168b1b128d01fe4a78569126d00b60408941005e252c01580a3172225944b0802d127a2b8c5808bb3000d00b600d879507ae254c3a0884510d6235c01688f30b2a2f2456182a1060e1ccc1c8807f0bc604e412284bb058e14cc6914081805e252c04080d58146124c058cae3000d02065ab893d005e252c3a68305108a235c0518b9112ca25841c88bc90b5a30ea017c02b12a615b449b402b8e9a00ac6c58a0f06660cdc4a5840f127624f44a387470f861ee461e836d2072256c4b082f903ce009c327864306061ab46d88ca50cfa2562015c02b17222582015c08112ae25043a68305005624f405189650e7e36144288b1d16be1d1c3c7802f0f8e251a017cbbb0c161f3c2d68d19129d00ae3a7874d15c60cf44d1802b01462592015c74d067e24ec571895b067a251c1468305005e00ac016873f07ae0bb442a8bbd165223ac5db81f30eea193c0d786ad12962ecc650408192821d34182802f005a01e44b28b9112c20204571833d067e02c406a8c9917aa0bba040cb9112c2250403c89650e7e1d34182893d1b0a21442c1812117aa173c62482bb0102039a058c6ad19ee148c113408197222584399802d0e9a146c2498c5f060a25046c2894705422fec42883910b5a2d7c20d407d8ade24da035c47316d6191c243863b0342139c81f8e6a80bf01cc03a8393082101167a58a54808302842e78d36807318ec21f8ad0803701044cc801b12da00e402f899d0362140a01cc01b12da01044cc8039160225c201cc01b12da01044cc8039092625d201cc01b12da01044cc8503008a00e44c4873d00be267403e83d700fe03644b44039808a017c4ce801b12da01044cc8493160225d44b882a100d6261458d851b19ea25f401c8e8b126501ae02280411332006c4b6849312ea1cfc580897100be26743b7807d0a5e01ac2d8898d059a173c0678b1b127225f403fc3071b5901ae0208999003625b45808971092625d402f899d163625f44b480b71ac5017e0208b91133101164d0804101462662020c07f00be2654105806b039a01144ba8041002e006c4b681df03b622644b8872f054202044c0864b0e8a231c54c82eb019e03fc2b58989076a157203fc05f132a01fc3258981010302c44b4407f8f7625c4397867b00be2654105804100fe020416a8744816315d42b78e551309017e02289750082006c4b6807f09fa261402f897d020a02c433d869d0d3e03ec4ce872b032a38741c8897912e2071c0628eb48163017c082897d003625b403581cd008a25d4020801700fe01f407889a101620f2420e886f177a34ec08f40f180be04144be801b12da03c408fc89912e102c63d882710d8a1e2a02fc01b12da1f2405889a100be057a058c4fd130a006c4b687c9052e2cfc058811f0d4203ec707818d1a9a)) (q (ReplayFast.packedGroup 6 0x2662ed80550ed6052c0ae40098062012c07d832b05f20bf435486930d3a29ac1a880090132117c3198a390c9e275405dc1db002a012c1928fff0c86146c785872901761b7413a803f04d502ee3d586db053a080a04cc0fb05fa13e400483510ec20be431d81bd034a06840d1809905160dd408a900b2061026601880fb05fa1a4c34e832b009618ec04c800903220d4453286a905f227b42488a17018e297424d84950f820d7204cc031065600240de89d5034606840d281af01f60bf434e8a6b09f20d443b0878f0d262994095867b05f227b449480790f56297451486430c8e0a34356877f159e0dbc0a98a1706f634fc122884f042222843f8400981f60bf41a8876109f2012c2ee803106561a4c3548009142e026440d852118910026018832b06a203ec05d87ab14520bf43c7869d14d60be44f6871306f6002435686e90c8607340688a03079622e2068c04b0196153c045cd971e150026018832b05f227b41a880fb01761eac514837b05fa1a4c532807914ba125424c804b019613e434e8a6b025619ec494800907960f3c1e68a030432091442782110e52229c1238027035e2c22004c03106560be44f6835101f602ec3d58a2906f60bf43498a650cf61c6438a80090cca35a41a9400980620cac07d82fd0d26299405d807914ba12541a887ab1452012c27c808b05f227b44948211042a00240fb8f9e8177012c01880fb06560bf427c86930116032c1a8878f0d3a29ac53285dd05f227b449484910e321c4c53982c7017628a40688a1706f60f4465c8ae9020e23a42d4885b114629741a9884f092a03ce10a81f681a300c419580fb05fa1a74535804b06a22bfc51c864f13aa0be44f68a2913760c7401f869314e60b1c3c7871917b6280c7988345178207340798642817703ec3e083508133012c065813f073a0462045ca650bba10cc24d80bb14b9002607d82fd09f204ac018832b125204a43498a65042a084c1a6804b0196177435484910e321c5c0458009018e151452e80af048a07dc068809886a30bf407d84f900961774018832b0d3a29ac3498a650d521a9c33d82f913da24a4614858114ba285c24d849506a2117c22c8a390c9e27541ac837d0196022c2c08a170e321c5438987691e160de45828a0314ee28a41e5835310ba217c5de88a518262fbc332437d80963014192435d945229ac53289290e2629cc3cb82c70fee32e447481f71146213a1acc04b0bba0d621a8c0fb00960bf427c85dd06a20d660a5876886a30bf407d84f9009617742a342fd81f63a5402580fb0ba603ec02582fd0ed610dc71e42fd81f6124417e8fbd1f990bf602580fb00620cac532876b06f2285c3c782f913da24a438c87170e2618dc31a846105ee2c1405f814114521cdc52e83b711221ef45398a5314d60b1c1e885e3199e32e4474858705f9022e108821501150be607d82d580960ee416a82f8866b032c7a3432b972203ea18bc0cb0a36079422340fb862e03ec1954331864a032a195c0e51cfd03ee07d8b0115c6012c07d83170e66269c62f89df1346028c02e849313b6214c12789e50a360cac2ea8e0f17ae07142ae838516b2150c0dc8459014a1ca2195c51b1682024c602803f11020c2443e81df1a3d0c262ae8b7f0709093e248804b0e322ab45de88eb11ea2f7c2f089e70a3a16fc2d141ef9462193c52840fb862e1ccc02587470f1e028c58d8ae300ba03ec22f82f31b4227044f589df13ce0a345b7806b06c219ec4f286ad1a0623b445b86f509ee380207dc0a300ba2b8c0258b1b0e9a0c143a3878f062e1ccc018871901f60c6c230845916ae219c6d48e6f065607bc4e389c307ae0c240908331058e1aac5e08259049e073417081ad01850cc64d2804b0e26389c5a2856d037507be025874d1b5239bc5ab80a300ba2b8c58d83050e8e1e3c01884910c9e3c8c5138a01061204840f786ad058e210c32141ef94021c647b08bc111e207bc3f18ab48613012c38c83088657012c38c89af139228dc4fb8a1d051a0f5c19583099d6a03140618e2700aa0b1c1848f2486572874025871902422ad44378933177a3e6451843299c56294207dc74d0e8e0ca4765804b05b6239c07d4329809618ec18d82db05ae150a18dc9c113c2193c4f54317806229c418b831b15c6098602588c1147626f4130856d14a90986025803114e2317c3a3878f0e9a0c1453683290926089453a8a05137a07ac38c8d670a360db45888a5f16be216c76a826084a7094c7484261945627bc0258719143224cc47d837b06a62cbc2c58595178603d413082c2865300c40518a70864b076c149431b95c60c6a128c04f095209445694323834a1ca218dc9d7062e012c536864f1476117c5b78ffb0c7632ac45e8e0f0a8e01a418ccfdb107501a6704851d14be0d8435687270c0a29545b78a6d0e8e1e3c4f788350d9e01a40a5813f1a062c6c1ba88f114563b7478c8a18862f2b8c5368b0113ae193c1798a3a862b1014203408b88c2116402a808b025609c2018c72b00622fe401887431cfa0bce025845f1c120b6e02580e18196070431d403181c21cbc3a1849100960c5422f82f30ba62bfc28f802904be151c63e8661138217941ff89eb19fa277c3cb8973051a27c46818617196e23a427b867b10b60b6c018876a85ab012c1dc84f907760b52018c72f0096) (q (ReplayFast.packedGroup 6 0x11ec81f8e390ac504be2e78158811f023c097810e82b3003437281da819f2e44019409b8d6e07445e04033813629540198dbc81372b8c04d8a49006631b204dcb1b0a36026c5e8809b006601bc56b80ef00ea05b426586231c1e3fec0ac81b90a7a2c0464c8e3080df1d3401f85f90bfa002c3a4827503c606b41a1826b00dd026e3a3809b0c2a30142908dc71c25026e3a68ad701360ce41998d9701d5026e5538ad7019e29b47728a2b014629d450282250e7e0db4074809b014a31ac60288fd0e9217540ec88eb177a2e644f78e311b51076658f877514ce1ab4034c8350ce500ce0348605014601a43a38b1b15c628ac3a683050f1e29d4496804b1492001c0f58339067e281411289ef0e7e0a8462d80330462143c2d985af03b221ac422823b1fe204a441081b50322065c81f8dec846301a43a68ae30146001c19c833f13de29d452489bd016e2c6c0258a2b0e8e1e3c019850f03b22214422853519363fc20ecca75140a1cfc1128af918b101a672c80690e9a230458d80d597660d0a034c74d06721efc19989d701aa076422f8ffb0c76122c70788bd04da01a42a3421980f21b3c321864108e211b426182771cbd08461588dc084071a7c7e341db801a396a0eac0b3017209c209fc009035500a62e980290f1e1da43c785d3029613e43b240298e8600a40a581d501960e8c41d40298ba604fc0ed80290ade39cc48e89a483b71d0c0ea413f8e8604fc0ea853b0c7504fe1ff85d3002e1d0c0ea87270052032c1d1876b004a15bc0d184f9027e269c4df8375000226aa0eacaff069106ce3628b6103a906a635a816083430f8c48541678e8e059c3e38a2282cf00cc051805c82bb1cfc120403380661d1c3e189b50ede057452080070ae628ca0aec7470f86296c0198b9114be1dbc209874d02ce18dc5b78da9035e0d0c159815d0d7a19f452c41678e9a00cc4e787470f86296c14689b5064e2e4452f84130f1e19ec0ae89fd1d6e0d0c39f8bb31cde28cc31d864f08c2059c71386970baa2d14062866b180a111c75a8231120e073435682ee82cf296c52c80dd179a2c7a0aec74d0066273c3a387c314b626d4193803d1722297c19989e707222b0c46e88e310921f8c5be812117b60c5c22f8c3b0c36123a019c033148205745198573136900ce249815d1722297c3a3878f00662c044f34033936a27f4188873f08263adc48f82c1054200cc526840f1fd608e20aecb9114be104c48f89b51602279c18e849313fa3adc39f82a1001e08fc6be8d3c822732a431b40fb968a389a06bc7190e262ab45df8ae8818f22040ed81df076a002c0748ad68153277c3ef89e081130abc1158e1281070f0408b404581961512018c0c30a8100260258031008a2c041798e2b018e19ec57180830012124438c87130e8e1d345ab878f060a0cf404487270196147422382db03420734230853b1d6a0b8409082590d56210c35686cf00ba24e40dd8bc113ea28044e18cb713f90226025872910ce0b4453e4045810600c4004804b0e32028c58d805d01522b8c3a68e8101760c1406b873314aa098451580fb02261b0c0e680891c261ca40f2851d140a01145e1411380962b8c05d80a300ba2dbc6d083610cf605743568cb681af020c018804b15c602ec0518b1b1d0202a402e800913ca277c06b8b6f1b420d84460867b02ba1ab465b80fa81af00c402580a901ae124c18b8f0b0d86116418740d78062020c58d89df0152279457180a31d0201744ed8853049e269a054c0310106028c02e804b1636124438c87470a361d3470487291916035c3c7830502260484571816712720d0c0ae80970152098433d83810e66276c5888b1d10b619bc2c38c348113012c1a0830f08b20464089808882bb297c39989e682931b4433c41138226012a08cc07700e62ffa07dc9d70e66270206bc04b0a3603466458f46817729b439989ea81072e4401840598e9a2a3c1a140318096034473e80590c6a13e447380830062034473e80590c6a1a74535869314ca012c7fd85db0d4e13e431d80fb145227b439380cb0a3a146c0de81e503462974529864313aa1ab46d280ba810700c40688e7d00b218d434e8a6b0d2629940258ffb0bb61a9c27c863b01f628a44f68a7701061c9c065851d0a3606f40d081a314ba294c4ea86430d5a02ee2a3812b0096176c0188929001202bc65e80bf0ed20dd44dd878f142e035c69f81b30489020e02580d11cfa2bf402cc03101f628a406889ed1cfa0024025845f08c211640898a0300b214f429d82f70e523db4027814b1e2e285c550876b0ed206a40d2837b0cf61a743c780bb0c8629ac4ea86ad051a23140418bac82270c5c78540598062034402584611cfa044c17b845f01f628a44f68719140629dc08c80cb0a3a146c223833114ba294c0e681e30342353c5358d1714e6016467f878f132e08340a4411982261504025411381a2012c2e98e7c81f703443308e7c81a30b54018892900961c6438b871314e2031c0688a2901f61ca4065851d0a360b6c29d81c11b26297422f846105c23ad4182831705260cc41bc8a17140607344ea83cb182621445de885b10ea21bc1aa83530fba162c2c3811314d61a3453240fb81f6012a068c04b01a203ee393886708b218ec16782d305c50346025872901960b6c29d81c108c23a7a063cda90095) (ReplayFast.packedGroup 6 0x29e41bb872915ce029c0438dff02da1f1c2174261856a2d5c6c5840f0e51097e2e7903c84b314b45e8424f803a007c161423b8242285a0b3c05d14e502ae24d849504e102462a280ab08c218cc7b4400d8122003204accef012903860b38a5d01c208ea022c3a708c218f40e082d9008906ce28387b1036505761c8815d05423aca124c0cb00a211842a280671a86371c1b8424783161892120c28102fa13cc005423b9482059c52e802905b9020e33286670c5a12dc26c8083093908be11186970ce508661f58fe482df1ed41248d6d1ef61e0a0afc3d502c105165c7815e81c315d44da4071805201c206bd03f0ac5016602c8372805300a470440598e9208ba014c02908be3fec73340298e4e2dbc12f845f1ff618ec0708e570c860164014823b0a7202bc45e851b0a3a032c01e883b1a86123c0a5837509ee035c5c888ff0695035e18286ad0cf63f6c36780d716ce01740198ee502ce04844618827041a27944ef8d03051a35bc47640d79cfa379c7428ea11cda37a42b780ad137d016622f86fd1c0100a612f845f1ff618ec0708e570c861ab445e851b0e4e051402c8d431c6e05bc1bb866107fe085c014872f140629cc5298a6b1376285c06b8a2880531e5c0148e6c828b038412f86e108be3fec12f863b01c2395c3218923015e309428d80cb0e4e2dbc33d827f1c6e05bc73e82191bce090434a8835050602fc0a28691068e301c75384271a8e085a120c0e101960c645b7421996de086418c416f8a72097c22f8ffb0c76038472b8643184a146c5b78559206238040b781751cba02bc3568e3704fe22f433d84f7170e1bf405f862506ea1e3c2248c07081623fc73e8ea71cda3a2419689d9041a271211dc94503ca032c704423988e640fc07680eb08a62a7c22540e188be0382118c1bd1bbd08364e689c10e7a388a0fac17b1a7100c6065803081ab2544106407f95c603540fa807f00ea08c411289f90a3607c42fe8b17168a219c6d484cb02da389c5cf8d050c4614f47fd423183fe1b8206acb1b01a907d658d81f4844b001c067407f96362b8c0ff80cf000e27e40fa81f10a3601fc3a6800b068632645a28da91c4e39bc6828809018507d606a89f703ea26a206ac0cf000e27e40ff80d50e9907fe067800713f22c0458d8ae3118200fc04b81ff03e2146c03f80c704a6383c47e8da700de0c220ffc0cf000e27e44d488c113ee07d62b689fa83c71a746a781c90e9506e631b86c515d505e602587570eba1ce403c8f7e825304a40c98cd682d71a1c25c410588be141c060848f038a00f2060c45f0a0e383c48e8e00816b29f47a340a98b06332a046c2c51e9901061eb815c800f1d8c003400d811a0ba2003c00d000e14bc5808c53008232648234021833e03a463590310e920dca006c74f020a2b8c05180a90a5e05ac62f875b0e9a001c680840f001a059c02e836d207202d401c86ad0c7e06bc01080c101d22c5a010ccf50b621cc4297817911ba21240dc89db135208e401041b991ae2be446e884919ea1cfc3ba83d710a60a847cd417997623d020b5c0a90dc10416054800d02ce001c2978c970146017462f81e2815300340b385b1000e028c02e873116ce01042078ae30e9a124c18280a91382277c4f5828d17b6048478a8f1107a2323a054cae30146124c02e80a91c462f6c09040218b62143c39880b70c1e0e443058d75009a132446e88df0e420a9c15283d907b6179c44388a502c2008429a81790ae610d451b8e3f146902a65b3874d060a16c4003852f0e3a02a405b8d750722183a054c9ad07220db42ab8b528083001c79b400d800e14bc051805d0b9e0484020800d163605ac05486c303ca0c3c5fa843f0c821ab4082858311d21fdc80841058a5e27847d489e4815314bc0038b1b001a01042e78121025e028c02e87310be2398c571803919b6037471180ad035e02a4082416b963601046af400d80821b845b38ae30a5e1d3c003812f1fee1cc42e780a300ba010466d8d5302423c44006886d03720b342f88e6306da409c01c80eb099606fc76485a702d6188a0dcc73d16f627945be89cc808314bc003812f18be010457184930146017439f852f0b9e048439889db1d9e08e45438d8080832b8c02040b58c8619040ff8038808314bc2e78c5f1e220484003812f0146017406e800d11d2124c69b400d8e621d3c58e85831ce9001e29780a300ba1d3457180071636124c0ed88930372059c2e78c5b024230bc006804111d623a45de858313be27944d38f9913b5003635680b50c8600340ff863683731d3c0518b1b15c614bc0ed800709261d6c02e88930e6215f42d881e3189607d478a8755176219ec7a081b91e8d07d639880a300ba14bc57180071636124c0ed857d0b62224c0f18c4b044a143c3a6830511ba221c4248239046208ec15083d7135a3e6c05b81f48477028c571852f000e017458d849303b6224c0f18c4b0e6215f42d8822511ba2124443850f13ea26a405b8b8284731c7439f89f513520e4460f42259126276c429873f044a08c646b8af90eee1784016422591263c543aa8ec51e8e19ec0dc41e3a026078c4d989ad13520f5c54541e38b6202dc0f18d630ad227ea0f1c5691441076e580800683b30a841eb8307162102c60518b0101610086010801d0a6906e646c903e835b2b743064159974e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0401080a300ba033c0018121092601fc49c8c0719ea00c40708bdf11d623a45de858310ae269a018c49300fe033c3a780a300ba16fc7a68da10126118401f847f01ba2f040e68047012d0086067874f014601740018121005200c401085490e7a388c0198087041a0c6c79089e9008a14743fe85bf08fe148439481a51b8d011614680a300ba000c09080cf07020f440708bdf11e21f8c5f88416806700840188029008a00cc2f54045939215b44d2403396ae000c09080cf0702028c02e83d100fe2234437886b177a2be47cc8cbb17be26dc070809f1b510086010806f01c201145ab89cd00d22942010c03100060484067874f014601740438021139a2704019851b0b06076403f4087856e02ec783403380662732010c0030242033c0188381014601741e8802901520a344f0831b13ca25244d384170fbe21b40d78b1d00421c4c5e98dba8043028c02e80cf00060484790802113d101be5ab832900060484051805d00fe1cfc0dd8b45173e08cc154859d019e00c41c083d1005201a44e68901134a24cc0108b110832105c06e89d1163a060c0c2828718c219f412281aa80d3000c09080a300ba01fc39f81bb168a033c01883810e8622344358af915d2389c16340458b7e148428e85f1044e3572018c029143a000c09080cf014601740188a210a3600cc03f873f1c4607c481c8e4b042d00ce28d836d1e1500c62b689ac80432b8c28d80fb00060484051805d019e388c78889c113c2277c05689eb063600ec14683d1082e21bc435801915f22edc5f78ae88023068c1254003810e000c02286e08007000c1578021002201a2010c67b1b510046043807f0146017439f80450006220c2ce886915c63b9400880dd00660b041a680211e6a23ac47488ed11e22ef458e8875116e1f8c07f80a70b5a16d42db8031011202343a685211b5203f473781cd0c7602d423087190d561d5c119806f121e082a037c0a300ba1cfc1eb82ed01b226e44d2828d014100c6001888315c6028c04380110a4200c4066806f0535029e0538be081ff2ecc00140e7907e08d2050c6f5083a13dc0c08622804315f4051805d000617842f1802111da22dc5d9808d90d2220c5718ee50022037402280891442273452881ef1759022600180870a3607c47258aa68043021c03f80a300ba1cfc434800311062b8c772801101ba02843ba851b03e22b5c8138aa707922d140cf8b9f074a087c010406997aa0382022cb0118be000c5c880450c0a000c28d8011010e00fc57181f1018e025c073804784a61aaa022c7471722000c0438cf5002201fc3c780a315c6017461780dd008a02844758bbd0052025c01f83311fb62e7c12981cd016a0a844f289a71a8a3252022c08d0007089406780a300ba2b8c043807f1636287c1eb87950e7e000c0088a4301ba29143ba867d040223b44f188b716022eb44e5400395c6021c03f800313c62c6c50f801114861d0c06e8a4504020112001c0031602272a001cb1b03d62b8c522864f145e028c00140458146059a008cb1b00222b8c067800701460174043807f143e0f5c3a68305008a076c4f1826f0542149c51f4045802201141b68e8b15a22a942074045810e01fc00885cf01c21d3418280a300ba0f5c0678795008a001c48b804b147e097c5ef88eb11e221243f1815d13c62fcc19f81e9088d011611488f91e1221ca008c04700d2032c78f851d189a0504008807501fe011441a8d951076349c2a34045808e01a40658c4d1e3e050441a804700d2032c626851d01fe0112034cf4700d2011c5f1836b011219dc220813d1a5a350209ec06917c60dac044867708820abc24f408980d22f8c1b580471a1a34b441a406980d2011c7a380890cda0dcc0248d0c81133d1c5f1813d0292150c22a808900a905267a3813d17c60abc033413d90ca3d1a05ac8e105d6401451040899892110476c4069808e259c06580690446022462480b501ce219402a40e7899e133205ac671150a129474c409d84ce2882044c04712ce384a034c04712ce02240348be3013a0dda034c069008e259c0658c491cca19e2034c0471a5a01a2044c04712ce032c05a4047808e0d9c709808904321b4447280890a3a011c17a83670432050c09e8be306d22b3407384e10c450226023836911ca14741b38be302ea021c12084c3014624fa023c047029208ac15e81491dde08ac044821907422ac2044c1491dde2aa404483c7027a320402380ff002a021c051893f096214a4346862300520a6207fc22b009203fa0a4c089010e032c0a4833517c60d940bb840d048219e4220844511ce34a42a14177866a2f8c1ad804704b205dc550875f0bb613b431a4259866a2f8c1b281490112011c07083c9010e00cc12c86790cee1ab4120867b0d1a100c772805d185e0284474887504c216b42fa426195ca1c5c00487330b1a178c4f24259866a032c044844111ce127a0a4c0cb1e8e08645f184ab06ca0522044c04717e6032c0448eef074e1a5407f8044848315545bb40478a3a2394023851d04323f7c25685c70b56090445f40478a3a0aec03c808716ee011c28e85c71ea23d1a053c71700121632043c08716ae124c01483171b6d021e05180870b9e098412c8493056a1ca457184130e9a0ccc00186d6810f2e440198007143e0cdc59883e90b9e098412c8493056a) (ReplayFast.packedGroup 6 0x1bc340867f051a10240b380fb02ea0b1c58f8bc111d623c40e78bbd0a221f8c6cf88c5026e107411b8117103205a406981568187071c0e081c9012603c411d8031008e012c046867b03c618d403780c310ce0e04394821b207e38442d880ad030a3fbc3c787b1041a19540b540c38cf60b02018c67b005200c4066863717b23f640e080c311fa0502066c08d0cf601fc07980311a3601bc049802900d201140868cf5054203340b3802100b608ec1e58129196225ea094c23b0d061a1404b867b1096211442c835506a6042c084865d0cbe085410982ad045a07dc0a681b108ce10f406cc44d0c69033603f82a1012e19ec07f83d7196208fa018c0f3011a19ec145807900de0edc2e9816701f604840ba8b1f11d6212416784611ed219ec079828b00de174c04683b702ce01e407d812102ea2c7c475884900fe024c5de82cf08c223c43f188e910b623b4163867f0d0200a4034804519ea075c5cc80311e6602bc3b58045012e0de471e8419082e0334161828d025a04a2018c08d0cf60edc0b385d30d02044c065851b0ed6064402e83791c7a03642f18419082e097406686ed02aa00c423484de859f151c29f80af074618f43b5804519ea3022079c0f3059b0a2c088c66100dd03ce33d8635005219ec079846108b21f2431b8291031604442ea8e0f1fc2318c14a808708610446148818b00e61f24312862b19aa2af4380829709c62a4c32240f3811a1184088806f0d061a1403f80970cf60de40fd83b1047603c4022802311d20b34079871f0c5a18bc32a865d0cb607dc139835702ce218454888410ea2164a166c461022608cc2a080bf0c6d03ce33d80f304e6059a079c461022201bc1d8804503f608ec01188e910a202d4078837900fe025c07f80f30bc2178c02e851b19a2011403f8c91032b0c2c01d40f387ba1a0c34280f3125e1d440ca408f8b1619a4047429382b20a4a01acc0f0a9e078453f86350db210fc5678315004e00d418142c5898209ba160c8970c690af60bb8267098212ca147c1e11f75077e36481df051e191438581850c690aee16b8636856f0de41c8876b00dd0ace0898bda85631a0433f8116854f124413542a590c62e6a14ec6c70e0d09665bc8f790021028605082fa844b0964112800a85370c8401d41958d72196414d842106ae0d4c084819481e71dec6ed88e90a2e216c1aa80f306a50a6e35c86bb0cae1644085810904d10a6680689d30ca228da0acc3150db206b40ac40d58f520352149c1ad09b61e346fe8e1b00150a2e046867d00f10a1e014803284ef0a1c13b89e0850f011401489e30aea269a06ac0d50f11041608280c10d423452142c55b1e8e148422282751c1d0a0e2d8850f163a21d46e4427f839a2bc213bce5100890836287884d190d06960d2820c81230e8c0484275809e4002138c57d0bbd09be2be84b484db15f425840e18b520382135c5a301c1099e2d280e0824b049407042618b36038208ec11d01c1048e09180e084bf128c07042598c0e0382129c5f701c1092e2f980e0848b17c407042418b8a038211ec5c301c108d62e080e0846716fc0704227895a0382112c60301c1087e25780e0843b129c070421ba06a038210bc52301c1044e28e80e081370f8c04d4015802a044a106c7b115f5081e05a8ea4840303fc79a41ff8e5613a2028c051043507c607f8d3682c719f40b141998e7e066205dc0bb1d8902461dc809083df1cf459941d5803a07520f4c0271c31017e815805e82fb05f426341db8f36390a0ecc51b0661075e39f823c83771cfc4c5401b803e006a0dbc2b5072506ae03981d6834b1e9c366419f889e01e20c2c43f06bd060e396809c82f30c7c0bc41818b4e03820bccdf113bd05de2d580e08007000c0bc40f1800603c20bac0030f2d05ae0018f128293000c794414180060d2209ec0030afd039600180e4825f000c7b5412180063cc2086c0031e8904060018eba81ff000c73c40fb80063aaa07ac00314ed03760018de6819f000c74240cd80063a72063c0031ce102ee0018e7e816b000c73e40b1800639b2056c0031c6d02a6001899e814f000c6b240a380063692050c0030695027e00187ca813b000c4ea4097800624a2049c003145102360018a648113000c1a2408780060d1a03fc003140501e60018a6a80df000c5384069800628e202ec00314a5011e0018a46808b000c4f6403b800626ea019c0031d7900c60018929142e299408681090155000e58d8002804301e407040198ab604042af4007804623a2001c0cf0e9e000c5718ee48007033c00380210032000c58089e28007006406780070042245c50f89b1019e000c09080a300ba160c436885107020f4418e84190062124c0ff4031863a324407a800e8033033c00380210006048450f89cb0032278c051805d0b0621b45be833a8033008406780071396000c0908a1f0702028c02e83d1122e012c16080b1145e26c4193803b15c629141468c270c9e1f7c20b886f10da21c400c8b1d116e2edc5958c6102d6064c52181b7025e208c07085b70261008657180030242033c051805d004200c4580849300fe24e46038cf50e7e00cc0dd89331622160c4ef8ab5050a230401f81f1012e031c12982071c1e024a019c0cf00063c443a780a300ba0484510891b13ca26cc04e8583043a03d456340318042)) (q (ReplayFast.packedGroup 6 0x25ac61e40ab9ec6153c6ee800b0a0225dc385408f830a18fc0fa830280db19ec00d803100ee01b402e808f018501b60478d8b1632083c2fe863501da01b4231896b164901b61e18c8108ae04bc629806c811f041460a8bd9062e18dc12a80bf00aa23f467d80fd023207a40f0825b00163d8c280870a810f14bc09e40778cf63444025c04b0a0200c400d867b00ee1b1c2a7870b04a2096a025c67b0096185430980871c1e3f0c31b40878096013c2fe820f0035012e043804b009f030c02e404d8bc61e540558759054a235a025c087003619ec0258c1b1b1618d47f18b710a11012e00d820f003603b40a98087008e19ec018804f00b6143c037804b0b5a024c0468097018204ac0c48143055a05fc40783c9025e056411d8167014e0e0459581e7009a237446f88d70e361c7444388a515f2216406c877906aa023c06640c1809e016c1018270809f014c02780c0810f006c2e985d50ba2021c060cb85187a083a055c73d0bc61e54264405991aa18d2018c01b0cf601640238031015617542e885d3170a30f414840ab80b2011c043c105028100c604380310f92189202cc0310f92016431280878cf6021a02cc0590a5e00c43e4801b0cf602ac14883f103163474215832f0066062c3e48d8b01da2dc45c58509040a18e202dc2350482015202cc0590cf6016a02cc01b00b214bc01887c90cf6362c10783f3031603b415c8627161e2e2c5b88505040a12f202cc059015714043e4867b0539016e0a7863704063ec202cc039008e01641d780c102810166023867b00b215ec70740598cf6006c01887c91af218d431b801514f6095453f81ca807314bc0194031803619ec3e482910ab2062c0bd8b0f171600c4102863680630784180401b806200e400d866100de0a2c33d8059046a09040fd8055052a1f2463c87110432187202cc01b00621984037828b0cf60a443e48253048d015e091825306e21c9c133403180fe015c02282a119ea006c0108121012602340b380fb007200c4023804b012e19ec02c806f047a0eb435282b70f1e01e41638b1f0d0219fc5e088eb109214441c7810a80b301141508093012e1a14341810d03e6010400788490a22066c05c822080af006c33d8057046a0904189805480af015c33d803900360e9c02c8635097e115c02d8dd30249016e157802106ee03840c0821b1676070413e4059874e0d8c31a84bf01c2060410d8253049607040d38e7680af19ec01c801b00ae01bc14582af0042016402d836f00be0dd449f8279023a049402a825f0a0a115c268405b80b219ec01c801b055e18dc31a81a304b20474596812480b319ec1894057847a1f5a00dc0390062011c025807f011a025c33d850f00b201bc02d8093015601e41d680570f1e059c07d8121163e23ac443801b008a1f5c2d68c1b0bae072475a80af19ce14d200dcb1f11e21f8c28788e9055623ac5de88490cfe1a0415080f503ae2e6443b8cb3071e0754158811f059205a440c801b03da036c0698186815700e402c86a500dd016e08880598cf60a2c02d8059010f062c1484059806204f402d828b0072032433d87c90a0e1c4414a829101560fb40fd80550856045404382bb04220162055c291031601cc3e486370c6a3f745498457098a2af407e405b8192016c07d81670062011c2d8808d0e9e143c01c834d0096025c33d80930242029c48880ab0cae18d422680f1055a37441ca88dd1232221c09a853481e31aec0f382630bd223ba055c74f014e048404980fb02ce16c4342850f00fe025c33d804d0eea0e5447588e90c6a0ab44438bbd10ea0aac226880f0a6a00340558abe8193016c0b3828b0062011c287803900fe023404b867b0192017407986551132077c58c804500160664078809281e7032402e828b00b603ec0b38031008e16c43a78039009619ec44c81df1632002c0788121014e043402640f18f920a5c0c58b3f1f15032601880c3808e15a401d405b8516016c01cc67b007203cc139808d021201bc341868501e208ec0188047009601fc04b816701f60f7408b85b1019223ac061875307162a444978b39055a1aec2f4814c822f03cc01c80310cf6045c14840d9808e012c06c8534822f094c0198217151a04f2084c661007103ce16680388193143c28888170c5e197432d81f70191030e42e88eb01e500e6078823b0062011c025807f011a025c33d80930796030c0228cf506f600e4145807900de1a0433f810900f6059c0ba82c7163e2f0447588490a222ebc085c19b0441042603d80fa8073030c67a804500fe08ec04983cb0062012c33d810900de008c436810b0f62045c05686c515e22f1c3208709007207f40dc41178046214403f83cb04fe34ea085c06f012601fc04b816701f6029c0f9884902b9042633d87bd021208f43b24109821207ac01880470a1e08ec04980c3008a0dec67a807f079603c402581a501f6042c3ff88170e0a211442e901512dd042e11d8093018601141bd807f079603c4018804b011a19746a78353035e40a442e41098062011c28787bd0476024c061804506f601fc1e580f10096023433d8d4f037206bc07d896f108a216462387fe81e70d541a9810b0212196410981170ef603362f3814c818719ec31b807f0476024c1e580f10062011c025808d012e19ec0e381c9013a2444061828b00f2) (q (ReplayFast.packedGroup 6 0x17842cc4155842e3d1c10f8c8a829f23e4054404b88e62e9411c804a829702940a5411f8542008c1ee8b1081833b440718268803f007400f80c11211023e1cf808f189a0042018cabb1256373c08f4015802a00c4005414d8bda0f843bb414b9372067c2bb8029146d006e10b801a827f364414d8044824f2c74643813f13c502960528033005202940a0408b80520c5c5e8808a814b029409385fd027a141c239802d09e9049e7b18b6b0279029628d836d014a17f42ae816d01d20c8c31b81270e05029658c859f208e2c642cf8f6306da146c6e380a511fa30142ae861304a105262ba810881f303e43b94147817e394a0a2c2870281050e58e88a30eaa198c2d682a6815702ac02d40b7804623a442882a307ba028c56c8c6904c900ee05b803a827f04140118a0c826f044c11980150062002c1148873043e3d1a004c0091ba904be0048148825b002473a412b80123202094c0091fed04660048fda822f002410341018012040206ec00901b902d600480b4822b0024608409f8012027a088c009140901be004806e821700245154109801226f2082c009149103d60048a6c81e7002453a40f1801228ea077c00914a903b60048a1881d72c7401187570f3e2822071c6870b6a07fa070c015009f013c23240db95f20f5c00b88f515922ce40b2854d01c503667978a1c81af0f5c0ae40b9873216ec05c8d7481ab0e64590813b00c502fe12280be819b362c09e40cb842e2f6a055c08f044e09d2054c217044a02a204ac1bb19220aa41ee8094815302a413381230015006676a872908f20062033c0670a8901ee6c881828013198400440018002032c0dd40499102146c5e28308801300243d4876701aa01ec27c8049028e15643124081823e04c4055816110460b9c0e881b4801300243de869d1d2901d6603805910a223a41738bef03e10056091825304cd002600480151b160204004801500ea1a4c5b5847300d61b447e6836d019a11741368fbc80eb002400a84732072408c81f807501de11ba040c009002a020415a8473174a411a040c015001201ac1b6845d189238f423980810b1e1392069cf99007500260048032819b085c122855a819706740e940c5863a00ea05fc21715190206239802d196a17f4040836d15023d3c6248f0501d609ec5bb837681432be454c8b3903b61eb40a281d68133153c15c8281051d02463258a96804b411c15c81e501410056004813c8023086c00a4009812200242e98024801300240088174812300243c78d31012202642e986311eba20cc60c85ff0779026600482bf02e9015631a81d91ed9009e28d8293035a0564013878d08f239142b140118f7a174c008400980a2174c28d8c23001101460148140801300243d480510a3617ec06240518012174c0a0802587fe117c2a340118a0e05c4315814700490026014800902821ef42e9889100a21a743b680bf1a9d002607d85d30122002409081670282146c44880cb0a7e1484230805500222a8434980d301310046022803b00fe024c046801101b20b1c09f8ad480ab0244022809306f6035c11d40098ba6033400481410a36224429f8aa10d261484230814b00aa034e1268677208209b2004c5d30282146c448853f08c22e242e9814101ae1dac0488c070ba605042908891015e00fc04480590cf613e478b80db001203644f88a2d01a6286a004c8eb11d22d2c45180090911036e118829880131c54004872f13d233f433140d98a36080444085e10611035e2e9851b0a423b52069c37b00c5033604881410197044c2e98891048a350c13340c995561b3c76940c58aba35dc2ad40918772024475780c509f23da43b5846105bd03061508ee281570f4c0af40a9844e09aa053c02307ba23a43bb40a3804637aa047c2231db208641308f3e810f0014087407d9dea3654005821b04a609aa01cc22704ea365401c40778d6e06a2027c6d1009d016602c8825032a0112039c6db1ae101b62f185b118b90166412807e809f089c338404d80aa0474133403980b6086c018c227049609aa00dc21d04d5004633d801b00220a2c0378031008e0edc2e9876b0072220428d804d009d00e60148059013a02a4805803880b300a43b581eb062e013e7858bcb17a232fc760404d8a9e40b415c403994fe29ec31a40318072006c018847b14fe00c423d808709fe13d2025cb8b01ad00c60188473010d00c600d8011051601bc81183150c5100560928266802300c4049808d0cf601dc0378bd3002a014c7ec81c5037e02d408680110a16032c10d903f0c6a011c02e84430b62013423181b302cd004633d801b0022030431a401197a619ec00d8031015601cc02c80110102013a008c67b003600c4025807717a602ac00a8fd9038a1904362806f00da01cc00880a700ea18d46018059008e027402280a3035e06dc135877d047501665ec8f0a802b2f4c33d801b006202ac036804b0c6a00540828c15062e01540608189174a01f200ac67b003600c45e980ab00b218d400a804b01921c9c066863f208a023c2ac8622819b19ec3238103009d032633d801b17a618d40608a7f0c8e2f2c72b40c1887e3c2a00ac67b003600c45e980ab0a0a01540c480590dfe141c036804b0182017400a80c300fb2f6403e40c18bfa189202cc0ab00e601d42a7825b0e16141c282863500b2) (ReplayFast.packedGroup 6 0x2d2c00e81f28033029400081011402047c50a4007800e00cc0148141000f006400a8391000205e405280070062010c024864d006e00f414c802f13b100de018800102f200541c88019000e010c024864b0c9a00dc017813c809302940008101164216c423a8a4a808700c400380190ede006c326864b006e30b401ec54f14fe2f3c15c4031800e00ae052844e800f00540008179014a040405a8029000e00ac01888c90e8a0a6432582b902b228f2018cb1d0046337c4c98a1b142606b40ac8e4e805700a402f400780520064052814b00360a64325854f14fe0ae435683c9179e2b2c0038a0a803700541c8800102f2005c0528101016a1d1459088c9118e23442db8b1d16be2be43f18abb049e056c0ed80c08033006400d80328033006c05280290226006414c854f14fe13c453d8ffb1c49006e010801b005600c4326864b019600de00b8037007a00e44ec403d9c9a018201cc0a50002040405a8698806f029400081011b8a39345174031803602940cf402b803600040bc80a5020202d43a288c90046032c063401b842e0294014801905320bfc15c82f10e5100660008179056614bc00a8391014a040405a8745164223245af802301d6093c50a86870d121ca40c7829f01a9005600080a5144e00543258a1d00522b1200ac001158a00040bc80b5014a04043a288c9004628245138b1d0052005400c89f5017a28b406c8001014a289c08080b50a3600147a388e5144a1c3c6458bb118c2100413785ad06f2092200cc001005203640008179016a029408087451192008c4c98a08802b0004014804901b1001628d85fb0509000e023806f000204340498045014a04040018bbb0c160a2c2d68245042e001410f826a802701140378023132608ea008c02b001e15d44248bbd0166035c5cc80db10d50016122801b0152004411781bf129900060008059007a001409f80430139001601e800100b2046c09f809c800305bc00080cf01f6033408d808a8003029406e803d02ce01e4022809700de02d40008013069a005402e85e30062011c036808d006e01fc15080050172006201bc03d02ce029406e806f016a01e4036808d0bc60d3420982e5056a0fa402686ad0d6e1ad4803828311d22f7c121856502a62bd40344031805200540a040198ca616c428780f90ee61a1c34488eb11d204c4099881710ea0a0c40a84970b1a408421d8153010e1fea00ac03d016a059c05280dd0002004c00a8018800b0a8405c85b10a1e1ad435b86af0d5a0a0c42888e915b201dc03288110062237446b881710c6125c2c6810f087600143fd4019827a264c28d8018802b01bc014847316d6011c03590390c8e1ab42d8845d207e00dc0fd8c550cf60f2457240138002029406e803d02ce011403780b5016208ec01188e9002601742f18d03014e1ab42a7807e802701bc0118851023601fc0518bef037500060a2803d014a059c00082c700260d34046806f0516037403c8045012e02d42a480bf042e09140348015013a193c01c82a10136012402380b90096013c47488ed163a228c0a188b7157624ac5d880830c5e1bc409880e6809f2c7c1f281f9108e135461f86ef11660e5c2dc88a3028604c4041862f02e5012e5d48c5d02c623a42d685b90512228c0a1826b026218bc248883f1dd100e605f815700fd00561228217002a3ffc80b8e03024a05da00ac217204611e415e8123024a002c0de81aa8027029406e803d02ce011403780b5016208ec051807f0236012a000c001026e00540fd80130072013c10c80ab00ad004e00a81fb0d2e20d402d818d023a004c0a84001807a014c02e80a501ba059c03c804500de02d4058823b03d60a8c011885111d205344c781ef00ca04e44158815009601fc0538c91000202542a8881710b9014e05280dd007a059c022806f016a152402980b10476046c05b807e802b08d434a821d007201f2009ceef1a66004c6e38f790029014e122801b00a609d434b821f044e0864047404d80de16c40b38773025e23a41bc88751c16041c24b401b842e091402d801b009902ee01481d902aa04a4068407b8ad603ba01ec16f0079017e052834e807b00f402f80718292041202fc03d005203c42bb8108807b00f40a2404380860502025c1e10086261c53f80fd0602111c40e8a791bfe094c0bb403d807a016408d807a807b029406e8413016a012c0a5815d00e224144f8812d007a27046ce864d1192233c0e180e3163a22dc4ee80bb1ca62dac48a848b06da408411581fb1892017a096c02d1ca501c60ae814b0096029406e812d137e01c4684412d814a02d40a3812d017a0a6432680291859051e05a812d005a02f432589af0aea28bc28d836d023e3b5450540bd8542005c3a280d51192231c58e8b5f15f22a6455d801f017900b601684731f2d04b64d4857513f200a42bb89f6817b068418680c08097029406e80b50236052c02589a7120a27c44e08d9d028e070c4ee89930aea278a05dc905014a037405a8cfd017604b46b985b70415012e0a5811b014a037400b80b502be02f42ba8a4b1b8a272c1f4864d009502f608d89a5137e193405e89ab07d2012e025813c82bf046c05280dd016a00a414c87451192008c0af85771326282a0afc9931355057605f813d009309140528233009230120abc2b30279012e5b5804b0d5a)))) (q (q (ReplayFast.packedGroup 5 0x3411d800310da2d541e48006801b029400280790002024c022806f0046332a004c0a500021dbc04f854f05720264726817d2041001e00082b50049000e15a8005163a004c001400584ee001c0388007005203c403d80090002001c28d801101e600840028f4711ca1c3c645840104de04ac26082488013001c0068111054200040bc80b5014a040407a802901e2192c3a288d10fc6231c54c88c910b62d7c085801701da002408a837b111a40545c94011800e0034088800102f202d4052810101ea00a4078864b0e8a231c54c8af902160f5c0eb8bef159100360008179016a0294080800701ea00a4078864b0e8a231c57c801700f6003401380f2801b264c000810b014a0404076811705961fda003c00d00660034015801b0122006c008802b001a001c00a8391000205e40528101016a1d1459088c9163a1fe466f867b003200842d8812714861b3c47c8085156e182200cc67b0b5a029452580191d2e16c40a7401b8056003400a800102f2029408080b508e6006c6ce90390f6630b200dc4730c8e0294000810111922c743fc867b02062d42008c02b001a001c00a800102f2005c0528101016a00b400d864b145e27dc48982a107ae004200dc01d0056001c00a8391000205e40528101016a1d14590801b119223442d68217163a2d7c3f187f9003e035c33d80e11d9d00b60158007002a00040bc80a502022dac23986ad0c8e0734017864d006200b44e1403185420f5c5e0402f8056006c05f401d8ede00ac0038001002e0294080801d127219343258039005a27dc505802300e900ae015800d80a2146c018802f006e00f4006851b000205e40148007002a0e440528101147a281c32582a1164234ac031403d806200bc006851b014a29bc01bc0051e8e1c3c22c8c8b058a14fa018c00d000200a40038015002e029400c805f00620a64325807313ee282c01183cb011200fc4288dcb041100c60528015000e00040bc8c0707220404590858900c500665378931147a281c50d864b03b9003628d800102f200a40038015002e029408080b5003200bc018829903d6003432589f712260a841eb804103e608fc0c98849014221ac06b400d8ede001c00a8391000205e400b80a5020202d44928f23140207cc150800f008221245de819b103e2e64006886b01ee036a018c76f000e00540008179002e029408080b50e8a006c5a589251e4607ca017c51b000205e401480150722029408080bb0e520a6414f8c491642018c22c85ad015e151a00cc007000205e405281010032007432589f7023e282a00ec007180e00043b78939002a0e440bc8017014a040405a874500c6) (ReplayFast.packedGroup 3 0x1fc0018167004202940008093008a01bc0808009008e002e2d8803b1ac50026002823b0002024c022806f004621b405280790202001c03f83cb19260274428800901a60172004c029000a000c0b38073000e0004586888106da002c044803f046203a2003c0050006059c23a805d018611d4052802901160c5c0f0854f006a001c07e86cf04ae04643198ceb00cd001e01481e1161203f2001c1450ede029400280790002024c022809700de040405a800301fe01fc09082a1001e07cc4248bbd01ae21b44358b1d15f21fe45dd8abb03b62ce456c8687027609a2001c0a5000a01e4037800101260114004809d051a)) (q (ReplayFast.packedGroup 2 0xa3432780110ff22bbc65288dd11be238c4248bbd102e22dc3f1897b18e2037c0cb8bfd083e135c27d813501010046002800302ce0024006802900de029433d80c90515003e002802900120114003807f054201bc000810d014a040402a81d90cf63db45778ffb0f09003628d85fb1f8a3b52004c005000e) (q (ReplayFast.packedGroup 1 0x24c001816700160082004c009000a0114003807f0542000c0b38021014a01e40378001021a024c04b8101016a00a4034800d00ba02b428a800f013a) (ReplayFast.packedGroup 0 0x3940008005008a024c0628005000202940048047008a0404003807f00de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398691 : (runProg 6 (evenMask 217) (s2398691,get4 s2398691 0) p2398691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h61 h76 h112 h114 h115 h116 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2398691 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z4073,Z985,Z985⟩,Z1575,(R u112 Z2418 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3684,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),Z1822,Z2757⟩,⟨⟨(R u44 Z542 44),Z3905,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1373 u123 123),(R u112 Z2045 112),Z2895⟩,⟨⟨Z739,Z3991,Z739,Z739⟩,Z1485,Z2278,Z3247⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3491,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1037,Z4092,Z1037,Z1037⟩,Z1620,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u65 Z403 65),Z3801,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1220 57),Z1880,(R u114 Z2792 114)⟩,⟨⟨Z619,Z3929,Z619,Z619⟩,Z1389,(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z821 65),Z4013,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,Z2320,Z3279⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3527,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1074 6),Z4114,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z454,Z3837,Z454,Z454⟩,Z1269,(R u70 Z1940 70),Z2835⟩,⟨⟨(R u70 Z667 70),Z3949,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R (R Z2166 u108 108) u122 122),(R u57 Z3015 57)⟩,⟨⟨(R u114 Z880 114),Z4032,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1530,(R u112 Z2357 112),(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3595,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1120 7),Z4139,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u114 Z1736 114),Z2719⟩,⟨⟨Z495,Z3878,Z495,Z495⟩,(R Z1320 u122 122),(R u71 Z1988 71),Z2860⟩,⟨⟨(R u7 Z701 7),Z3975,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R (R Z2221 u108 108) u123 123),Z3199⟩,⟨⟨(R u115 Z933 115),Z4051,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1550,Z2382,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1001 u116 116),Z4077,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1581,Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3716,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1176,(R Z1847 u108 108),Z2768⟩,⟨⟨Z590,Z3909,Z590,Z590⟩,Z1377,Z2060,(R Z2907 u116 116)⟩,⟨⟨(R u112 Z769 112),Z3995,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1490,Z2289,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3501,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1045,Z4099,Z1045,Z1045⟩,Z1635,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u65 Z411 65),Z3816,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1229 57),Z1889,(R u114 Z2797 114)⟩,⟨⟨(R Z628 u69 69),Z3933,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1393,(R u121 Z2107 121),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),(R Z4017 u76 76),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,(R Z2327 u125 125),(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1684 65),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨(R Z469 u76 76),Z3859,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1293,(R u70 Z1947 70),(R u115 Z2839 115)⟩,⟨⟨(R u70 Z674 70),Z3954,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1426 u76 76),Z2170,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u114 Z889 114),Z4036,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1534,Z2361,(R u112 Z3310 112)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3613,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1127 7),Z4161,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,(R Z2726 u61 61)⟩,⟨⟨Z513,Z3882,Z513,Z513⟩,Z1345,(R u71 Z1997 71),Z2866⟩,⟨⟨Z709,(R Z3979 u76 76),Z709,Z709⟩,Z1468,(R u44 Z2227 44),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z945,Z4058,Z945,Z945⟩,Z1561,Z2398,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1013,Z4081,Z1013,Z1013⟩,Z1585,Z2434⟩,⟨⟨(R u1 Z376 1),Z3735,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1198,Z1852,Z2783⟩,⟨⟨(R Z602 u5 5),Z3914,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1381,(R u57 Z2072 57),(R Z2911 u116 116)⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,Z1494,(R Z2300 u61 61),Z3265⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3510,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1054 u69 69),Z4103,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,(R (R Z2511 u50 50) u51 51)⟩,⟨⟨Z424,Z3826,Z424,Z424⟩,(R u121 Z1251 121),(R Z1900 u69 69),Z2809⟩,⟨⟨(R u6 Z641 6),Z3937,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,Z2124,(R u57 Z2952 57)⟩,⟨⟨Z847,(R Z4021 u76 76),Z847,Z847⟩,Z1519,Z2335,(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3574,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z4128,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1721,Z2667⟩,⟨⟨Z475,Z3864,Z475,Z475⟩,Z1298,Z1952,(R u115 Z2844 115)⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,Z1431,Z2183,Z3172⟩,⟨⟨Z903,Z4043,Z903,Z903⟩,Z1538,(R u112 Z2366 112),Z3319⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3617,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1142 71),Z4165,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u115 Z1778 115),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z522 u76 76),Z3886,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1349,(R u71 Z2003 71),Z2881⟩,⟨⟨(R u71 Z721 71),Z3983,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),(R u44 Z2237 44),Z3231⟩,⟨⟨Z964,Z4062,Z964,Z964⟩,Z1565,(R u112 Z2409 112),Z3380⟩⟩⟩,⟨⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨(R Z1027 u5 5),Z4088,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1610,(R u112 Z2471 112)⟩,⟨⟨Z391,Z3757,Z391,Z391⟩,Z1210,Z1866,Z2787⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,Z1385,(R u57 Z2083 57),(R u57 Z2918 57)⟩,⟨⟨(R u1 Z804 1),Z4009,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,Z2309,Z3271⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1067 6),Z4110,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1656 1),(R (R u114 (R Z2590 u113 113) 114) u116 116)⟩,⟨⟨Z440,Z3830,Z440,Z440⟩,(R u121 Z1258 121),(R u6 Z1920 6),Z2820⟩,⟨⟨(R u6 Z648 6),(R Z3944 u76 76),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,Z2150,(R u57 Z3002 57)⟩,⟨⟨Z872,(R Z4028 u76 76),Z872,Z872⟩,Z1525,Z2346,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3589,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1103 70),Z4135,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u114 Z1727 114),Z2704⟩,⟨⟨Z484,Z3874,Z484,Z484⟩,Z1312,(R u7 Z1973 7),(R u115 Z2849 115)⟩,⟨⟨(R u7 Z694 7),Z3969,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),Z2214,(R Z3181 u61 61)⟩,⟨⟨Z926,Z4047,Z926,Z926⟩,Z1543,(R u112 Z2371 112),Z3328⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3658,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R u115 Z1786 115),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u44 Z534 44),Z3900,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1365,Z2017,Z2885⟩,⟨⟨(R u71 Z729 71),Z3987,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R (R u44 Z2244 44) u48 48),(R Z3235 u61 61)⟩,⟨⟨Z976,Z4066,Z976,Z976⟩,Z1570,(R u112 Z2413 112),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3413,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z998,Z4074,Z998,Z998⟩,Z1576,Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3696,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1158,Z1826,Z2761⟩,⟨⟨(R u44 Z543 44),Z3906,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1374 u123 123),(R u112 Z2048 112),Z2899⟩,⟨⟨Z745,Z3992,Z745,Z745⟩,Z1486,Z2280,Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3495,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1039,Z4093,Z1039,Z1039⟩,Z1626,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u65 Z405 65),Z3803,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),Z1883,Z2793⟩,⟨⟨Z622,Z3930,Z622,Z622⟩,Z1390,(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z824 65),Z4014,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,(R Z2323 u125 125),Z3282⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3534,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1076 6),Z4118,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1675 65),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z457,Z3841,Z457,Z457⟩,Z1290,(R u70 Z1941 70),Z2836⟩,⟨⟨(R u70 Z668 70),Z3950,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1422 u76 76),(R (R Z2167 u108 108) u122 122),Z3052⟩,⟨⟨Z882,Z4033,Z882,Z882⟩,Z1531,(R u112 Z2358 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3596,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1122 7),Z4158,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,(R Z2721 u61 61)⟩,⟨⟨Z496,Z3879,Z496,Z496⟩,(R Z1321 u122 122),(R u71 Z1991 71),Z2861⟩,⟨⟨(R u7 Z703 7),Z3976,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R Z2222 u123 123),Z3200⟩,⟨⟨(R u115 Z937 115),Z4052,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1552,Z2394,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1002 u116 116),Z4078,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1582,Z2424⟩,⟨⟨Z368,Z3719,Z368,Z368⟩,Z1178,(R (R Z1849 u108 108) u116 116),(R Z2776 u50 50)⟩,⟨⟨Z596,Z3910,Z596,Z596⟩,Z1378,Z2064,(R Z2908 u116 116)⟩,⟨⟨(R u112 Z775 112),Z3996,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1491,Z2291,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1048,Z4100,Z1048,Z1048⟩,Z1636,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u65 Z412 65),Z3817,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1231 57),Z1890,Z2803⟩,⟨⟨Z633,Z3934,Z633,Z633⟩,Z1394,(R u121 Z2109 121),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z835 65),(R Z4018 u76 76),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,(R Z2328 u125 125),Z3294⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3568,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),Z4122,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1687 u113 113),Z2664⟩,⟨⟨(R Z471 u76 76),Z3860,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1294,(R u70 Z1949 70),Z2840⟩,⟨⟨(R u70 Z676 70),Z3955,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1427 u76 76),(R u44 Z2171 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z892,Z4037,Z892,Z892⟩,Z1535,Z2362,Z3312⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3614,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1129 7),Z4162,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,Z2729⟩,⟨⟨Z516,Z3883,Z516,Z516⟩,Z1346,(R u71 Z1999 71),Z2871⟩,⟨⟨(R u71 Z714 71),(R Z3980 u76 76),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,(R u44 Z2231 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z951,Z4059,Z951,Z951⟩,Z1562,Z2399,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z4085,Z1019,Z1019⟩,Z1587,(R u112 Z2463 112)⟩,⟨⟨(R u1 Z377 1),Z3739,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1200,Z1857,(R u114 Z2784 114)⟩,⟨⟨Z607,Z3915,Z607,Z607⟩,Z1382,(R u57 Z2074 57),(R u57 Z2914 57)⟩,⟨⟨(R u1 Z795 1),Z4006,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1496,(R Z2301 u61 61),Z3266⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3512,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z4104,Z1057,Z1057⟩,Z1640,(R u114 Z2586 114)⟩,⟨⟨Z431,Z3827,Z431,Z431⟩,(R u121 Z1252 121),(R Z1901 u69 69),Z2810⟩,⟨⟨(R u6 Z642 6),Z3938,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1405,(R u44 Z2130 44),(R u57 Z2953 57)⟩,⟨⟨Z856,(R Z4022 u76 76),Z856,Z856⟩,Z1520,Z2336,Z3299⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3575,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4129,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u114 Z1722 114),Z2700⟩,⟨⟨Z477,Z3866,Z477,Z477⟩,Z1303,Z1958,(R u115 Z2845 115)⟩,⟨⟨Z686,Z3959,Z686,Z686⟩,(R Z1450 u61 61),Z2196,Z3173⟩,⟨⟨(R Z921 u51 51),Z4044,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1539,(R u112 Z2367 112),Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3619,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1144 71),Z4166,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u115 Z1780 115),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z525 u76 76),Z3895,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1351,(R u71 Z2004 71),Z2882⟩,⟨⟨(R u71 Z723 71),Z3984,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R u44 Z2238 44),(R Z3232 u61 61)⟩,⟨⟨Z972,Z4063,Z972,Z972⟩,Z1566,(R u112 Z2410 112),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3472,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1030 u5 5),Z4089,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1611,(R u112 Z2475 112)⟩,⟨⟨(R u65 Z396 65),Z3763,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,Z1869,Z2788⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,Z1386,(R u121 Z2093 121),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z806 1),Z4010,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1502,Z2311,Z3273⟩⟩,⟨⟨⟨Z161,Z3519,Z161,Z161⟩,⟨(R u6 Z1069 6),Z4111,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1659 1),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122)⟩,⟨⟨Z442,Z3832,Z442,Z442⟩,(R u121 Z1260 121),(R u6 Z1925 6),Z2821⟩,⟨⟨(R u6 Z651 6),Z3945,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,Z2152,(R u57 Z3003 57)⟩,⟨⟨Z873,(R Z4029 u76 76),Z873,Z873⟩,Z1526,Z2348,Z3303⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3591,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1113 7),Z4136,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1730,Z2706⟩,⟨⟨Z486,Z3875,Z486,Z486⟩,(R Z1317 u122 122),(R u7 Z1974 7),(R u115 Z2850 115)⟩,⟨⟨(R u7 Z695 7),Z3971,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1455,(R (R Z2217 u108 108) u123 123),(R Z3182 u61 61)⟩,⟨⟨(R u115 Z928 115),Z4048,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1544,Z2372,Z3331⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3661,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R u115 Z1789 115),Z2753⟩,⟨⟨(R u44 Z537 44),Z3902,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1370 u123 123),Z2023,Z2887⟩,⟨⟨(R u71 Z730 71),Z3988,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1482,(R (R u44 Z2248 44) u48 48),(R Z3237 u61 61)⟩,⟨⟨Z977,Z4067,Z977,Z977⟩,Z1571,(R u112 Z2414 112),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z999 u116 116),Z4075,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1578,Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3707,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,Z1832,Z2762⟩,⟨⟨Z548,Z3907,Z548,Z548⟩,Z1375,(R u112 Z2051 112),Z2901⟩,⟨⟨Z751,Z3993,Z751,Z751⟩,Z1487,Z2283,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3498,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1041,Z4097,Z1041,Z1041⟩,Z1627,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u65 Z408 65),Z3806,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1225 57),Z1884,Z2794⟩,⟨⟨Z625,Z3931,Z625,Z625⟩,Z1391,(R u121 Z2104 121),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u65 Z826 65),(R Z4015 u76 76),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,(R Z2325 u125 125),Z3291⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3563,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1077 6),Z4119,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),(R (R u115 (R Z2643 u113 113) 115) u116 116)⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,Z1291,(R u70 Z1944 70),(R u115 Z2837 115)⟩,⟨⟨(R u70 Z670 70),Z3951,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1424 u76 76),(R Z2168 u122 122),Z3074⟩,⟨⟨(R u114 Z884 114),Z4034,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1532,(R u112 Z2359 112),Z3308⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3602,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1124 7),Z4159,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,(R Z2722 u61 61)⟩,⟨⟨Z500,Z3880,Z500,Z500⟩,Z1322,(R u71 Z1993 71),Z2862⟩,⟨⟨(R u7 Z704 7),Z3977,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,(R u44 Z2225 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u115 Z939 115),Z4053,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1553,Z2395,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1003 u116 116),Z4079,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1583,Z2425⟩,⟨⟨(R u1 Z370 1),Z3725,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1181,(R (R Z1850 u108 108) u116 116),(R u114 Z2780 114)⟩,⟨⟨Z599,Z3911,Z599,Z599⟩,Z1379,(R u57 Z2067 57),Z2909⟩,⟨⟨(R u112 Z781 112),Z3997,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1492,(R Z2297 u61 61),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3508,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1051 u69 69),Z4101,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,(R u57 Z2505 57)⟩,⟨⟨Z417,Z3823,Z417,Z417⟩,(R u121 Z1246 121),Z1892,Z2806⟩,⟨⟨(R u6 Z635 6),Z3935,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,Z2112,(R u57 Z2949 57)⟩,⟨⟨(R Z840 u113 113),(R Z4019 u76 76),(R Z840 u113 113),(R Z840 u113 113)⟩,Z1517,Z2329,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3570,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1091 70),Z4123,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2665⟩,⟨⟨(R Z473 u76 76),Z3861,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1295,(R u70 Z1950 70),Z2841⟩,⟨⟨(R u70 Z677 70),Z3956,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R u44 Z2177 44),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z898,Z4038,Z898,Z898⟩,Z1536,Z2363,Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3615,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1130 7),Z4163,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u115 Z1775 115),Z2730⟩,⟨⟨Z519,Z3884,Z519,Z519⟩,Z1347,(R u71 Z2000 71),Z2875⟩,⟨⟨(R u71 Z717 71),Z3981,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1475,(R u44 Z2232 44),(R Z3210 u122 122)⟩,⟨⟨Z952,Z4060,Z952,Z952⟩,Z1563,Z2401,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1022,Z4086,Z1022,Z1022⟩,Z1608,(R u112 Z2464 112)⟩,⟨⟨(R u1 Z379 1),Z3746,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1204,Z1860,(R u114 Z2785 114)⟩,⟨⟨Z609,Z3916,Z609,Z609⟩,Z1383,(R u57 Z2076 57),(R u57 Z2916 57)⟩,⟨⟨(R u1 Z798 1),Z4007,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1497,(R Z2302 u61 61),Z3268⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3514,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),Z4108,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122)⟩,⟨⟨Z433,Z3828,Z433,Z433⟩,(R u121 Z1255 121),(R Z1902 u69 69),Z2814⟩,⟨⟨(R u6 Z644 6),Z3942,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1406,Z2142,(R u57 Z2956 57)⟩,⟨⟨(R Z868 u50 50),(R Z4023 u76 76),(R Z868 u50 50),(R Z868 u50 50)⟩,Z1522,Z2337,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3577,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),Z4130,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2701⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,Z1306,(R u7 Z1967 7),Z2846⟩,⟨⟨(R u7 Z688 7),Z3960,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1451 u61 61),Z2207,(R Z3179 u61 61)⟩,⟨⟨(R Z924 u51 51),Z4045,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1540,(R u112 Z2368 112),Z3321⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3620,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1146 71),Z4167,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,(R Z2749 u113 113)⟩,⟨⟨Z528,Z3896,Z528,Z528⟩,Z1356,Z2005,Z2883⟩,⟨⟨(R u71 Z726 71),Z3985,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),(R u44 Z2239 44),(R Z3233 u61 61)⟩,⟨⟨Z973,Z4064,Z973,Z973⟩,Z1567,(R u112 Z2411 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3473,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1034,Z4090,Z1034,Z1034⟩,Z1612,(R u112 Z2476 112)⟩,⟨⟨(R u65 Z399 65),Z3767,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1213,(R Z1874 u5 5),(R u114 Z2790 114)⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,Z1387,(R u121 Z2096 121),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z808 1),Z4011,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,Z2313,Z3275⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3521,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u6 Z1071 6),Z4112,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1661,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z443,Z3833,Z443,Z443⟩,(R u121 Z1261 121),Z1926,(R Z2829 u51 51)⟩,⟨⟨(R u70 Z661 70),Z3947,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1414,Z2161,(R u57 Z3011 57)⟩,⟨⟨(R u114 Z875 114),(R Z4030 u76 76),(R u114 Z875 114),(R u114 Z875 114)⟩,Z1528,(R Z2351 u48 48),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3593,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1116 7),Z4137,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u114 Z1731 114),Z2707⟩,⟨⟨Z490,Z3876,Z490,Z490⟩,(R Z1318 u122 122),(R u7 Z1978 7),Z2856⟩,⟨⟨(R u7 Z697 7),Z3973,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R (R Z2219 u108 108) u123 123),(R Z3183 u61 61)⟩,⟨⟨Z929,Z4049,Z929,Z929⟩,Z1547,Z2374,Z3333⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3675,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),Z1794,Z2755⟩,⟨⟨Z538,(R Z3903 u76 76),Z538,Z538⟩,(R Z1371 u123 123),(R Z2033 u48 48),Z2888⟩,⟨⟨(R u71 Z732 71),Z3989,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1483,Z2276,Z3245⟩,⟨⟨Z978,Z4068,Z978,Z978⟩,Z1572,(R u112 Z2415 112),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1000 u116 116),Z4076,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1579,Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3710,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1172,(R (R Z1846 u108 108) u116 116),Z2767⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,Z1376,(R u112 Z2054 112),(R Z2906 u116 116)⟩,⟨⟨(R Z761 u48 48),Z3994,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1488,Z2285,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3500,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1043,Z4098,Z1043,Z1043⟩,Z1634,(R u112 Z2485 112)⟩,⟨⟨(R u65 Z409 65),Z3809,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1226 57),Z1886,(R u114 Z2796 114)⟩,⟨⟨(R Z627 u69 69),Z3932,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1392,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z830 65),(R Z4016 u76 76),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R Z2326 u125 125),Z3292⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1079,Z4120,Z1079,Z1079⟩,(R u65 Z1681 65),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123)⟩,⟨⟨(R Z468 u76 76),Z3858,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1292,(R u70 Z1946 70),(R u115 Z2838 115)⟩,⟨⟨(R u70 Z673 70),Z3953,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1425 u76 76),(R (R Z2169 u108 108) u122 122),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u114 Z886 114),Z4035,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1533,Z2360,(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3610,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1126 7),Z4160,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1747,(R Z2724 u61 61)⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,Z1344,(R u71 Z1994 71),Z2863⟩,⟨⟨(R u7 Z706 7),Z3978,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R u44 Z2226 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u115 Z942 115),Z4054,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1555,Z2396,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z4080,Z1004,Z1004⟩,Z1584,Z2427⟩,⟨⟨(R u1 Z373 1),Z3733,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1196,(R (R Z1851 u108 108) u116 116),Z2782⟩,⟨⟨(R Z601 u5 5),Z3913,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1380,(R u57 Z2070 57),(R Z2910 u116 116)⟩,⟨⟨(R Z786 u76 76),Z3998,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1493,(R Z2299 u61 61),Z3264⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3509,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1053 u69 69),Z4102,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,(R u57 Z2506 57)⟩,⟨⟨Z421,Z3825,Z421,Z421⟩,(R u121 Z1249 121),Z1895,Z2808⟩,⟨⟨(R u6 Z638 6),Z3936,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1402,Z2117,(R u57 Z2950 57)⟩,⟨⟨Z845,(R Z4020 u76 76),Z845,Z845⟩,Z1518,Z2334,Z3297⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3572,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z4127,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1694,Z2666⟩,⟨⟨Z474,Z3862,Z474,Z474⟩,Z1297,(R u70 Z1951 70),(R u115 Z2843 115)⟩,⟨⟨(R u70 Z679 70),Z3957,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,(R u44 Z2180 44),Z3158⟩,⟨⟨Z900,Z4039,Z900,Z900⟩,Z1537,Z2365,Z3318⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3616,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1139 71),Z4164,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2736⟩,⟨⟨(R Z521 u76 76),Z3885,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1348,(R u71 Z2002 71),Z2880⟩,⟨⟨(R u71 Z720 71),Z3982,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),(R u44 Z2233 44),Z3211⟩,⟨⟨Z958,Z4061,Z958,Z958⟩,Z1564,(R Z2404 u48 48),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3462,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1025 u5 5),Z4087,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1609,(R u112 Z2469 112)⟩,⟨⟨(R u1 Z386 1),Z3756,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1207,Z1863,(R u114 Z2786 114)⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,Z1384,(R u57 Z2081 57),(R u57 Z2917 57)⟩,⟨⟨(R u1 Z802 1),Z4008,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,Z2307,Z3269⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3515,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),Z4109,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122)⟩,⟨⟨Z437,Z3829,Z437,Z437⟩,(R u121 Z1257 121),(R u6 Z1914 6),Z2815⟩,⟨⟨(R u6 Z647 6),(R Z3943 u76 76),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1408,Z2148,(R u57 Z3000 57)⟩,⟨⟨(R Z870 u50 50),(R Z4027 u76 76),(R Z870 u50 50),(R Z870 u50 50)⟩,Z1523,Z2339,Z3301⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3579,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1102 70),Z4131,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u114 Z1725 114),Z2703⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,Z1309,(R u7 Z1968 7),Z2847⟩,⟨⟨(R u7 Z691 7),Z3961,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1453 u61 61),Z2211,(R Z3180 u61 61)⟩,⟨⟨Z925,Z4046,Z925,Z925⟩,Z1541,(R u112 Z2369 112),Z3322⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3627,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u115 Z1784 115),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u44 Z531 44),Z3899,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1359,Z2011,Z2884⟩,⟨⟨(R u71 Z727 71),Z3986,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R u44 Z2243 44),(R Z3234 u61 61)⟩,⟨⟨Z974,Z4065,Z974,Z974⟩,Z1569,(R u112 Z2412 112),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3488,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1035,Z4091,Z1035,Z1035⟩,Z1613,(R u112 Z2481 112)⟩,⟨⟨(R u65 Z402 65),Z3773,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1216,Z1879,(R u114 Z2791 114)⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,Z1388,(R u121 Z2098 121),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z811 1),Z4012,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,Z2315,Z3277⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3524,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u6 Z1073 6),Z4113,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),(R u115 Z2639 115)⟩,⟨⟨Z453,Z3835,Z453,Z453⟩,Z1263,(R u70 Z1938 70),(R u115 Z2833 115)⟩,⟨⟨(R u70 Z664 70),Z3948,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,(R (R Z2164 u108 108) u122 122),(R u57 Z3012 57)⟩,⟨⟨(R u114 Z878 114),(R Z4031 u76 76),(R u114 Z878 114),(R u114 Z878 114)⟩,Z1529,(R u112 Z2356 112),Z3305⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3594,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u114 Z1733 114),Z2710⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,(R Z1319 u122 122),Z1979,Z2859⟩,⟨⟨(R u7 Z700 7),Z3974,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,(R (R Z2220 u108 108) u123 123),Z3198⟩,⟨⟨(R u115 Z931 115),Z4050,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1549,Z2380,Z3335⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3677,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),Z1799,Z2756⟩,⟨⟨(R u44 Z540 44),(R Z3904 u76 76),(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1372 u123 123),(R u112 Z2042 112),Z2893⟩,⟨⟨Z735,Z3990,Z735,Z735⟩,Z1484,Z2277,Z3246⟩,⟨⟨Z979,Z4072,Z979,Z979⟩,Z1573,(R u112 Z2416 112),Z3405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398691 ok2398691)
