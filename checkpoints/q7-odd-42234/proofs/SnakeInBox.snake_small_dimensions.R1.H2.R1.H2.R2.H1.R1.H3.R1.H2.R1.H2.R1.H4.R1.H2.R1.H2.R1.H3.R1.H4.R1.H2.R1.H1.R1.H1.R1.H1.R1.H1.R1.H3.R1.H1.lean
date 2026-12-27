import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16712081641) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 3178821) (lf 11208532131) (lf 11208532131)) (node (lf 101717107875993) (lf 17047224384) (lf 101717107875993) (lf 101717107875993)) (lf 14698602707)) (node (node (lf 1695903) (lf 132507192107185) (lf 1695903) (lf 1695903)) (node (lf 26940786663461) (lf 3506545) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 123709622509721)) (node (node (lf 118207768879251) (lf 141304358904001) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906349229) (lf 12885426183) (lf 15906349229) (lf 15906349229)) (lf 14161633475) (lf 123710025195727)) (node (node (lf 4093911069) (lf 3473689) (lf 4093911069) (lf 4093911069)) (node (lf 1387141674136010772) (lf 126454038577176) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 113813212455107) (lf 128108474425541))) (node (node (node (lf 73733) (lf 7315693613) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 3244369) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150418326558640242840) (lf 16913186902) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 121510330785941)) (node (node (lf 10403094675) (lf 9445818464106941382832) (lf 10403094675) (lf 10403094675)) (node (lf 101716705222823) (lf 1106053) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751548590) (lf 122610379350219)) (node (node (lf 18143619768329) (lf 9482761497348356702400) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040468655) (lf 16643981319) (lf 16040468655) (lf 16040468655)) (lf 14295867589) (lf 8265145767599913156766)) (node (node (lf 8117414157133615939732) (lf 3309861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846777897163456660) (lf 136350717116456) (lf 846777897163456660) (lf 846777897163456660)) (lf 100344827939109294114947140) (lf 61029808136231))) (node (node (node (lf 1630343) (lf 7584211047) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 3342685) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 855786745484361882) (lf 131956697071716) (lf 855786745484361882) (lf 855786745484361882)) (lf 1540279456911376406)) (node (node (lf 46732801155093) (lf 140754200363224) (lf 46732801155093) (lf 46732801155093)) (node (lf 8560118009301034107016) (lf 14227767301) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 53332555767885)) (node (node (lf 88520954912905) (lf 3383707) (lf 88520954912905) (lf 88520954912905)) (node (lf 91880723694654925561987088) (lf 12885426193) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15503843527) (lf 123710025212121)) (node (node (lf 14966579355) (lf 3457327) (lf 14966579355) (lf 14966579355)) (node (lf 855785096552530070) (lf 12483739702) (lf 855785096552530070) (lf 855785096552530070)) (lf 5302214727) (lf 1071984270166999206))) (node (node (node (lf 1417349) (lf 1080995317645164718) (lf 1417349) (lf 1417349)) (node (lf 88859811084653856798556166) (lf 3408231) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557138589) (lf 53332287348821)) (node (node (lf 7822230220957683957892) (lf 141304358887615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009387) (lf 2064389) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545760) (lf 139103322218701)) (node (node (lf 155033153011739) (lf 3293455) (lf 155033153011739) (lf 155033153011739)) (node (lf 8855301943827363070096) (lf 16643981329) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14564335813) (lf 9445746396616225063072)) (node (node (lf 106113677910169) (lf 3178813) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737953542169) (lf 15033909344) (lf 35737953542169) (lf 35737953542169)) (lf 1712209) (lf 132506789404901)))) (node (node (node (node (lf 9518817198302440767492) (lf 9150666052579048063144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3342661) (lf 11476983971) (lf 11476983971)) (node (lf 106115288703129) (lf 125358553464916) (lf 106115288703129) (lf 106115288703129)) (lf 14698569875)) (node (node (lf 139273) (lf 141303419363505) (lf 139273) (lf 139273)) (node (lf 57727112241161) (lf 3408249) (lf 57727112241161) (lf 57727112241161)) (lf 106115691372703) (lf 15101272277)) (node (node (lf 100615985488019) (lf 141304224751809) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719399) (lf 14362001415) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 140202833862871)) (node (node (lf 6241624093) (lf 3195163) (lf 6241624093) (lf 6241624093)) (node (lf 101716973740181) (lf 17046896664) (lf 101716973740181) (lf 101716973740181)) (lf 113263389532354) (lf 130307766132933))) (node (node (node (lf 1122437) (lf 132507057823949) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 3424597) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105016045559979) (lf 15436824678) (lf 105016045559979) (lf 105016045559979)) (lf 121510330671253)) (node (node (lf 12013723795) (lf 1728691) (lf 12013723795) (lf 12013723795)) (node (lf 101716705222821) (lf 10200743941) (lf 101716705222821) (lf 101716705222821)) (lf 9371806279240076607646) (lf 121510733373595)) (node (node (lf 84628054252200188107210772) (lf 3219847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226791) (lf 2080775) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 9371950412022486253726)) (node (node (lf 6375612447) (lf 3227943) (lf 6375612447) (lf 6375612447)) (node (lf 1396149973103861782) (lf 12483723316) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906480331) (lf 1612345848116068390))) (node (node (node (lf 11342651529) (lf 62129856897071) (lf 11342651529) (lf 11342651529)) (node (lf 8412526040113757855876) (lf 3375457) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1423172670715166748) (lf 131956831289446) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 122610110881991)) (node (node (lf 99516071190675) (lf 1153058409375531192) (lf 99516071190675) (lf 99516071190675)) (node (lf 1342097980676988962) (lf 1785861) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197744817) (lf 123709890978005)) (node (node (lf 119307280490633) (lf 3293449) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849709) (lf 14362001425) (lf 132503030849709) (lf 132503030849709)) (lf 127008023044291) (lf 141302345490649)) (node (node (lf 8191210140627843104918) (lf 3375413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515577) (lf 14631223350) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 1908841))) (node (node (node (lf 1679533) (lf 62129856946257) (lf 1679533) (lf 1679533)) (node (lf 100617059377319) (lf 3539303) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 53332287348761)) (node (node (lf 47830433718291) (lf 140754603065534) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094009381) (lf 1187847) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 9298167940976811344076)) (node (node (lf 102814874558611) (lf 3490067) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170899) (lf 2080785) (lf 12148170899) (lf 12148170899)) (lf 15637979273) (lf 15504007363)) (node (node (lf 123708011454621) (lf 3277119) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524279119897) (lf 16644522104) (lf 66524279119897) (lf 66524279119897)) (lf 12396716465226540220432) (lf 136905372803303)))) (node (node (node (node (lf 1204359) (lf 909387) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 3293511) (lf 15235113123) (lf 15235113123)) (node (lf 136901614280857) (lf 16913170516) (lf 136901614280857) (lf 136901614280857)) (lf 48933972254741)) (node (node (lf 1187977) (lf 141303419347153) (lf 1187977) (lf 1187977)) (node (lf 89464347826477860678582308) (lf 3506553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911309487) (lf 14564368537)) (node (node (lf 6715326495144419672198) (lf 141303956250849) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449468971) (lf 15033171975) (lf 7449468971) (lf 7449468971)) (lf 11953868503918561476612) (lf 122610245099727)) (node (node (lf 12684861595) (lf 3178785) (lf 12684861595) (lf 12684861595)) (node (lf 103916265447589) (lf 105564391079976) (lf 103916265447589) (lf 103916265447589)) (lf 5436448843) (lf 1062977070778040516))) (node (node (node (lf 1105927) (lf 139104127590605) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 3359063) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911276715) (lf 2080986) (lf 105015911276715) (lf 105015911276715)) (lf 972894631594852500)) (node (node (lf 7748434236364146507923) (lf 206716307046456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 128104447385737) (lf 12080021509) (lf 128104447385737) (lf 128104447385737)) (lf 35738356162593) (lf 120410684874907)) (node (node (lf 88520954929301) (lf 3318163) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 11274616849) (lf 1450033) (lf 1450033)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 6375858207) (lf 3424553) (lf 6375858207) (lf 6375858207)) (node (lf 105015777091763) (lf 14631206964) (lf 105015777091763) (lf 105015777091763)) (lf 14832738501) (lf 128108608643271))) (node (node (node (lf 368669) (lf 132507192058063) (lf 368669) (lf 368669)) (node (lf 30239724216359) (lf 3514795) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557187741) (lf 136355548954736) (lf 106115557187741) (lf 106115557187741)) (lf 118211661586583)) (node (node (lf 117110136283283) (lf 141304224522429) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816082649251) (lf 15301640197) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728441) (lf 121510733455565)) (node (node (lf 6789122479188201341064) (lf 3244301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751766697) (lf 15033171985) (lf 106114751766697) (lf 106114751766697)) (lf 15637995717) (lf 123709890961617)) (node (node (lf 53328528793625) (lf 3506485) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524279136309) (lf 131953610063926) (lf 66524279136309) (lf 66524279136309)) (lf 16040730831) (lf 66528037642343))) (node (node (node (lf 9961593105864873607174) (lf 13577312605488510992464) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005338427555) (lf 3441003) (lf 127005338427555) (lf 127005338427555)) (lf 9298010295745849426076) (lf 66526426865689)) (node (node (lf 30238650327059) (lf 141304359002361) (lf 30238650327059) (lf 30238650327059)) (node (lf 11611234469) (lf 10201653272) (lf 11611234469) (lf 11611234469)) (lf 1450199766641705027) (lf 9298154428528259072156)) (node (node (lf 120407194820755) (lf 3227925) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824099) (lf 100065759117336) (lf 12550824099) (lf 12550824099)) (lf 972891882010476680) (lf 57731139018789)) (node (node (lf 8265006124671624773776) (lf 3408193) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 66524279021593) (lf 117660629778496) (lf 66524279021593) (lf 66524279021593)) (lf 15101206733) (lf 136904835915945)))) (node (node (node (node (lf 1597587) (lf 7584194661) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 3342667) (lf 55528088969251) (lf 55528088969251)) (node (lf 136901614182553) (lf 125358687682646) (lf 136901614182553) (lf 136901614182553)) (lf 1531272257522401300)) (node (node (lf 1204243) (lf 9445818464107210014928) (lf 1204243) (lf 1204243)) (node (lf 97318121824421) (lf 3416479) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866527) (lf 136904298930329)) (node (node (lf 7896026205551422750854) (lf 9482770506747171700928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91277957943850287122169894) (lf 15435874311) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15369543875) (lf 140202699612319)) (node (node (lf 14832378013) (lf 3522851) (lf 14832378013) (lf 14832378013)) (node (lf 846777897163571364) (lf 123156577386536) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315529805) (lf 1062977070777794724))) (node (node (node (lf 581639) (lf 1080994217999302828) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 3490135) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295844221098) (lf 136354475212896) (lf 855787295844221098) (lf 855787295844221098)) (lf 48934106488855)) (node (node (lf 46731190509587) (lf 141303956185305) (lf 46731190509587) (lf 46731190509587)) (node (lf 8560118009301034123428) (lf 1523717) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238511067168) (lf 999920078253801626)) (node (node (lf 101715631349911) (lf 3449251) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737416605737) (lf 12214255633) (lf 35737416605737) (lf 35737416605737)) (lf 13893165251) (lf 12986944728738600517664)) (node (node (lf 12819112095) (lf 3195179) (lf 12819112095) (lf 12819112095)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (lf 1695823) (lf 128108608413863))) (node (node (node (lf 1286289) (lf 140203773452495) (lf 1286289) (lf 1286289)) (node (lf 56628003266595) (lf 3457381) (lf 56628003266595) (lf 56628003266595)) (node (lf 139100906021045) (lf 17047683192) (lf 139100906021045) (lf 139100906021045)) (lf 972895731106496662)) (node (node (lf 117110136348821) (lf 140754468700348) (lf 117110136348821) (lf 117110136348821)) (node (lf 102266259726498) (lf 16107044869) (lf 102266259726498) (lf 102266259726498)) (lf 141300197695649) (lf 139103053766813)) (node (node (lf 7969822190145161576584) (lf 3162383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7084346957107568115856) (lf 15435874321) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027382921) (lf 8302034753247350751392)) (node (node (lf 53330676293661) (lf 3424567) (lf 53330676293661) (lf 53330676293661)) (node (lf 31339772715033) (lf 12886425664) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 62129454227497))) (node (node (node (lf 1302663) (lf 13577312604388730732592) (lf 1302663) (lf 1302663)) (node (lf 8486285992611741450374) (lf 3408241) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356211743) (lf 136903762043093)) (node (node (lf 84022336846697872777953286) (lf 141304358969585) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685025453) (lf 12214255623) (lf 12685025453) (lf 12685025453)) (lf 15235326147) (lf 53332690001951)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661720085) (lf 117657945423896) (lf 33538661720085) (lf 33538661720085)) (lf 1044953874766004360) (lf 1603338648727093284)) (node (node (lf 2617548835) (lf 3522881) (lf 2617548835) (lf 2617548835)) (node (lf 136901614297269) (lf 126456722931776) (lf 136901614297269) (lf 136901614297269)) (lf 14430150867) (lf 132506789388457))))) (node (node (node (node (node (lf 286739) (lf 136905372803241) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 3195205) (lf 11476967587) (lf 11476967587)) (node (lf 136901614297257) (lf 117661971955796) (lf 136901614297257) (lf 136901614297257)) (lf 14430134467)) (node (node (lf 1695919) (lf 141303419363561) (lf 1695919) (lf 1695919)) (node (lf 31338833174565) (lf 3539313) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405471) (lf 16711885015)) (node (node (lf 100615985504407) (lf 141304358772929) (lf 100615985504407) (lf 100615985504407)) (node (lf 8707709976289488486564) (lf 12886007872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235375299) (lf 140202833862875)) (node (node (lf 6241394717) (lf 3490073) (lf 6241394717) (lf 6241394717)) (node (lf 11363464596172608667668) (lf 131951596797976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 128108474425509))) (node (node (node (lf 172037) (lf 62129722662989) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 3342673) (lf 55528357437477) (lf 55528357437477)) (node (lf 9150449853405433495704) (lf 17047404630) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 117112149942421)) (node (node (lf 12013707411) (lf 9445818463007429755056) (lf 12013707411) (lf 12013707411)) (node (lf 128104984289447) (lf 1187845) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548574) (lf 122610379350171)) (node (node (lf 48932092846103) (lf 3162371) (lf 48932092846103) (lf 48932092846103)) (node (lf 11745452199) (lf 16644104312) (lf 11745452199) (lf 11745452199)) (lf 15369609413) (lf 9371954918371161194654)) (node (node (lf 1302559) (lf 3326245) (lf 1302559) (lf 1302559)) (node (lf 1499191) (lf 16912810024) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 1612349146718330950))) (node (node (node (lf 1122313) (lf 7584211023) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 3277151) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548349) (lf 136354743648356) (lf 1548349) (lf 1548349)) (lf 12617996333166656798742)) (node (node (lf 46732801187861) (lf 140754200363192) (lf 46732801187861) (lf 46732801187861)) (node (lf 1400875) (lf 14228168788) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 53332555767837)) (node (node (lf 101715631349909) (lf 3178761) (lf 101715631349909) (lf 101715631349909)) (node (lf 91882494582086001678942224) (lf 12886089792) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15503909063) (lf 141302345490653)) (node (node (lf 12819095703) (lf 3178801) (lf 12819095703) (lf 12819095703)) (node (lf 828762948696850582) (lf 105565330604086) (lf 828762948696850582) (lf 828762948696850582)) (lf 6375989323) (lf 1044962122311188646))) (node (node (node (lf 1679493) (lf 1144046262788145326) (lf 1679493) (lf 1679493)) (node (lf 96218610196643) (lf 3424615) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472885) (lf 66526426882133)) (node (node (lf 7822230220957885309060) (lf 141304358756543) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703013) (lf 2064517) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595480224) (lf 139103322218653)) (node (node (lf 87421711769747) (lf 3326223) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282405043) (lf 16644186232) (lf 12282405043) (lf 12282405043)) (lf 15638077637) (lf 15504023779)) (node (node (lf 123705863954585) (lf 3195197) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524816023605) (lf 15302344804) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192783) (lf 136904835916005)))) (node (node (node (node (lf 1204357) (lf 909421) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 3162439) (lf 12013854883) (lf 12013854883)) (node (lf 136902151184565) (lf 126458065109076) (lf 136902151184565) (lf 136902151184565)) (lf 8043744303020015894674)) (node (node (lf 270353) (lf 132507191877809) (lf 270353) (lf 270353)) (node (lf 26940786647049) (lf 3424633) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117047) (lf 136904298930389)) (node (node (lf 118208171532435) (lf 141304224686305) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228259887) (lf 14362402902) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 123710025162911)) (node (node (lf 85837127663781805736280084) (lf 3277083) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103915996995749) (lf 98967321215016) (lf 103915996995749) (lf 103915996995749)) (lf 119860593524939) (lf 130307766132901))) (node (node (node (lf 1220741) (lf 132507057823917) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 3473749) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105016045559963) (lf 16107913328) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573217476)) (node (node (lf 14161207443) (lf 15168323762) (lf 14161207443) (lf 14161207443)) (node (lf 97318121808009) (lf 10201636888) (lf 97318121808009) (lf 97318121808009)) (lf 1581121) (lf 122610245066955)) (node (node (lf 84628054252196339615170568) (lf 3227907) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16040452263) (lf 2080903) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 1843297)) (node (node (lf 6375596059) (lf 3309863) (lf 6375596059) (lf 6375596059)) (node (lf 1396146674501730326) (lf 105565196386356) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14027432133) (lf 13208364209916567142438))) (node (node (node (lf 6198790635083801870468) (lf 7449927759) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 3408225) (lf 1368103) (lf 1368103)) (node (lf 1423171020843745308) (lf 136354877866086) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 122610110881943)) (node (node (lf 117108257235091) (lf 1153058409375531192) (lf 117108257235091) (lf 117108257235091)) (node (lf 96218878664867) (lf 1785989) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744801) (lf 123709890977997)) (node (node (lf 119309428007061) (lf 3326217) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751783081) (lf 14362484822) (lf 106114751783081) (lf 106114751783081)) (lf 127008023109831) (lf 123710025179297)) (node (node (lf 1318945) (lf 3391797) (lf 1318945) (lf 1318945)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (lf 14027448523) (lf 62129454243941))) (node (node (node (lf 918828892453732484) (lf 62129856946225) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005338443943) (lf 3309929) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 66526426882073)) (node (node (lf 30238650343447) (lf 140754602934462) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315234853) (lf 1105937) (lf 7315234853) (lf 7315234853)) (lf 4765294659) (lf 8265136760400524181660)) (node (node (lf 120407060603027) (lf 3522835) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550856883) (lf 2080913) (lf 12550856883) (lf 12550856883)) (lf 15638143185) (lf 15504007331)) (node (node (lf 123708011454617) (lf 3309887) (lf 123708011454617) (lf 123708011454617)) (node (lf 35737953443865) (lf 2064570) (lf 35737953443865) (lf 35737953443865)) (lf 14027448525) (lf 16175145191)))) (node (node (node (node (lf 1335431) (lf 909355) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 3342663) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115288604825) (lf 17047388244) (lf 106115288604825) (lf 106115288604825)) (lf 51132995510293)) (node (node (lf 1319057) (lf 132507057660081) (lf 1319057) (lf 1319057)) (node (lf 89464347826474012186542088) (lf 3539321) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309471) (lf 136903762026649)) (node (node (lf 7895918115861830975622) (lf 141303956250817) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243495) (lf 15033491552) (lf 4228243495) (lf 4228243495)) (lf 11953940561512599404548) (lf 140202699612375)) (node (node (lf 14832345243) (lf 3211553) (lf 14832345243) (lf 14832345243)) (node (lf 103916265447573) (lf 116559507521576) (lf 103916265447573) (lf 103916265447573)) (lf 5167996997) (lf 1062977070778040484))) (node (node (node (lf 73735) (lf 139104127590573) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 3408215) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911276699) (lf 125359358771296) (lf 105015911276699) (lf 105015911276699)) (lf 990909030104334484)) (node (node (lf 1220629) (lf 206716306915384) (lf 1220629) (lf 1220629)) (node (lf 101716705222793) (lf 12080685108) (lf 101716705222793) (lf 101716705222793)) (lf 35738221944865) (lf 999920078253867210)) (node (node (lf 84122774184073) (lf 3326211) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 11275477032) (lf 35737416622121) (lf 35737416622121)) (lf 56630687948871) (lf 53332555735073)) (node (node (lf 86441664369572614550798358) (lf 3457321) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107957927) (lf 123157382692916) (lf 101717107957927) (lf 101717107957927)) (lf 15906480325) (lf 128108608643239))) (node (node (node (lf 630813) (lf 132507192058031) (lf 630813) (lf 630813)) (node (lf 56628003282983) (lf 3375461) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472891) (lf 16913399920) (lf 139101174472891) (lf 139101174472891)) (lf 122609976533143)) (node (node (lf 99516339658901) (lf 139104127525053) (lf 99516339658901) (lf 99516339658901)) (node (lf 95669055742114) (lf 15301910628) (lf 95669055742114) (lf 95669055742114)) (lf 106115557105825) (lf 139103053766869)) (node (node (lf 7969714099905612644488) (lf 3260685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030833321) (lf 15033573472) (lf 132503030833321) (lf 132503030833321)) (lf 13356277897) (lf 141302345474265)) (node (node (lf 53330676293663) (lf 3522869) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953558569) (lf 136351656640566) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 62129454243881))) (node (node (node (lf 1302673) (lf 13577312605488510992432) (lf 1302673) (lf 1302673)) (node (lf 127005875298467) (lf 3506539) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808193998979228) (lf 66526963769369)) (node (node (lf 47830836371475) (lf 141304359002353) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992683) (lf 11275395112) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 9298167940976408625308)) (node (node (lf 120409073901723) (lf 3162391) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824083) (lf 12483493912) (lf 12550824083) (lf 12550824083)) (lf 1044949476048404616) (lf 59930162274341)) (node (node (lf 8265006124671624741008) (lf 3440961) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115288719541) (lf 14631305280) (lf 106115288719541) (lf 106115288719541)) (lf 16174948557) (lf 15638257833)))) (node (node (node (node (lf 1597603) (lf 7584194637) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 3440973) (lf 29140078338083) (lf 29140078338083)) (node (lf 7084382990303170461848) (lf 126458199326806) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 12544200349672429617172)) (node (node (lf 1543675923) (lf 9445818464107210014896) (lf 1543675923) (lf 1543675923)) (node (lf 101716168335525) (lf 3383707) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833775) (lf 16711884953)) (node (node (lf 1253401) (lf 9482770506747171569856) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 15436144742) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 12684861589) (lf 3178789) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163571348) (lf 125355600674856) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241755205) (lf 1892455))) (node (node (node (lf 1122439) (lf 1135039063399170220) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 3539287) (lf 125905692598437) (lf 125905692598437)) (node (lf 855787295844221082) (lf 16913268832) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232641372183)) (node (node (lf 46732801122323) (lf 141303956185273) (lf 46732801122323) (lf 46732801122323)) (node (lf 8560081976655523119240) (lf 1523845) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208974138999439392) (lf 990912328639266970)) (node (node (lf 119307817394327) (lf 3482023) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695672361) (lf 12215001142) (lf 62125695672361) (lf 62125695672361)) (lf 14430036163) (lf 12986944728738600452128)) (node (node (lf 14966595743) (lf 3309867) (lf 14966595743) (lf 14966595743)) (node (lf 105015642841239) (lf 136351522422836) (lf 105015642841239) (lf 105015642841239)) (lf 5436465223) (lf 131407143526599))) (node (node (node (lf 1417361) (lf 140203773452463) (lf 1417361) (lf 1417361)) (node (lf 56628540137507) (lf 3506533) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100906021037) (lf 2081020) (lf 139100906021037) (lf 139100906021037)) (lf 999917878962077846)) (node (node (lf 6641530511650192507012) (lf 1153060608667254972) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1417261) (lf 16107217008) (lf 1417261) (lf 1417261)) (lf 141300197630113) (lf 123709890928845)) (node (node (lf 7969822190145161560200) (lf 3211535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855234388183685070992) (lf 15436226662) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15638143175) (lf 9445746397716005191840)) (node (node (lf 53330676293657) (lf 3473719) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279136297) (lf 14228602964) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 66527500738601))) (node (node (node (lf 1433735) (lf 132507192107241) (lf 1433735) (lf 1433735)) (node (lf 8486322024707362447494) (lf 3441009) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1432179870104141854) (lf 119311441764505)) (node (node (lf 84023517438318590189256710) (lf 141304358969569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906250925) (lf 12214919222) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 1576312652513787934)) (node (node (lf 981886983818403986) (lf 3375385) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1387141674337476644) (lf 14630977560) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1663051) (lf 1603340847750348836)) (node (node (lf 2885984291) (lf 3547567) (lf 2885984291) (lf 2885984291)) (node (lf 106115288719529) (lf 131954281152576) (lf 106115288719529) (lf 106115288719529)) (lf 14698586323) (lf 16712016101))))) (node (node (node (node (node (lf 548883) (lf 16175145129) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 3227973) (lf 12013838499) (lf 12013838499)) (node (lf 136901614297241) (lf 14631469140) (lf 136901614297241) (lf 136901614297241)) (lf 14430134419)) (node (node (lf 927837191354318982) (lf 132507192074449) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 22542605918217) (lf 3252619) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117051) (lf 14564384921)) (node (node (lf 118208171548823) (lf 141304224751857) (lf 118208171548823) (lf 118208171548823)) (node (lf 1433647) (lf 14227767303) (lf 1433647) (lf 1433647)) (lf 8338874188302428700867) (lf 123710025195679)) (node (node (lf 4093878293) (lf 3522841) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447603) (lf 136349643374616) (lf 103916265447603) (lf 103916265447603)) (lf 120410282221763) (lf 130307497681093))) (node (node (node (lf 303109) (lf 62129722662957) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 3375445) (lf 55528894308389) (lf 55528894308389)) (node (lf 9150449853405299277976) (lf 15034171488) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 121510599237829)) (node (node (lf 14161191059) (lf 1859795) (lf 14161191059) (lf 14161191059)) (node (lf 101716168335497) (lf 1089553) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588751483038) (lf 121510733439179)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 2064391) (lf 12819226795) (lf 12819226795)) (lf 15369674949) (lf 9371954918371161129118)) (node (node (lf 2214846487) (lf 3162407) (lf 2214846487) (lf 2214846487)) (node (lf 34638307581975) (lf 17047027752) (lf 34638307581975) (lf 34638307581975)) (lf 13758980293) (lf 1612349146718330918))) (node (node (node (lf 9739988966106397196292) (lf 7584210991) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526037914533249156) (lf 3318163) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221977645) (lf 16913301604) (lf 35738221977645) (lf 35738221977645)) (lf 1540282755446259734)) (node (node (lf 83417800140907063963435012) (lf 140754200232120) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3020251171) (lf 14362001413) (lf 3020251171) (lf 3020251171)) (lf 141300197744825) (lf 1567305453124812828)) (node (node (lf 119307817394325) (lf 3211529) (lf 119307817394325) (lf 119307817394325)) (node (lf 97318524526761) (lf 14227767313) (lf 97318524526761) (lf 97318524526761)) (lf 118211393151171) (lf 123710025212065)) (node (node (lf 14966579351) (lf 3211569) (lf 14966579351) (lf 14966579351)) (node (lf 855785096552431766) (lf 116560447045686) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 1071984270166769830))) (node (node (node (lf 1417373) (lf 1144045712428351662) (lf 1417373) (lf 1417373)) (node (lf 100616656707747) (lf 3457383) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472877) (lf 48934106603545)) (node (node (lf 1237015) (lf 140203773386943) (lf 1237015) (lf 1237015)) (node (lf 4094042157) (lf 2080773) (lf 4094042157) (lf 4094042157)) (lf 9445602264933327044768) (lf 139103053717709)) (node (node (lf 102815008792731) (lf 3391763) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550840499) (lf 2064401) (lf 12550840499) (lf 12550840499)) (lf 14027366537) (lf 15369789635)) (node (node (lf 106113677893785) (lf 3277117) (lf 106113677893785) (lf 106113677893785)) (node (lf 31339638497305) (lf 15436562534) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192781) (lf 15638257893)))) (node (node (node (node (lf 1335429) (lf 7449976907) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 3211591) (lf 15235080355) (lf 15235080355)) (node (lf 101716973658265) (lf 131955623329876) (lf 101716973658265) (lf 101716973658265)) (lf 1744981)) (node (node (lf 401425) (lf 141303419347177) (lf 401425) (lf 401425)) (node (lf 57727112224777) (lf 3449251) (lf 57727112224777) (lf 57727112224777)) (lf 140200686117039) (lf 123709622493337)) (node (node (lf 118209782145171) (lf 141304224686273) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449485359) (lf 1785863) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 140202833862863)) (node (node (lf 10805813403) (lf 3490077) (lf 10805813403) (lf 10805813403)) (node (lf 103915996995733) (lf 100066832859176) (lf 103915996995733) (lf 103915996995733)) (lf 119860593516738) (lf 128108474179749))) (node (node (node (lf 1351813) (lf 139104396091597) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 3490133) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399648923) (lf 16644784248) (lf 103916399648923) (lf 103916399648923)) (lf 8117540287063797563540)) (node (node (lf 12013756563) (lf 2039929) (lf 12013756563) (lf 12013756563)) (node (lf 128104984289445) (lf 11274616837) (lf 128104984289445) (lf 128104984289445)) (lf 35738356260913) (lf 122610245066907)) (node (node (lf 84628054252200188107210760) (lf 3260675) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16040583343) (lf 10200743953) (lf 16040583343) (lf 16040583343)) (lf 47834057990211) (lf 53332690051153)) (node (node (lf 4228112407) (lf 3375401) (lf 4228112407) (lf 4228112407)) (node (lf 11437260579666835849238) (lf 116560312827956) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832771277) (lf 1612349146650951718))) (node (node (node (lf 630801) (lf 7449927727) (lf 630801) (lf 630801)) (node (lf 30239321546787) (lf 3440993) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557187765) (lf 16913317990) (lf 106115557187765) (lf 106115557187765)) (lf 119311441649815)) (node (node (lf 99516339626131) (lf 141304224653533) (lf 99516339626131) (lf 99516339626131)) (node (lf 102816082665643) (lf 15033171973) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171377) (lf 139103322218715)) (node (node (lf 101715631349897) (lf 3178765) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849705) (lf 1785873) (lf 132503030849705) (lf 132503030849705)) (lf 8486466157489704943750) (lf 141302345490641)) (node (node (lf 53328528793629) (lf 3424565) (lf 53328528793629) (lf 53328528793629)) (node (lf 31339772813353) (lf 125356540198966) (lf 31339772813353) (lf 31339772813353)) (lf 14027448519) (lf 66527500755045))) (node (node (node (lf 385055) (lf 62129856716849) (lf 385055) (lf 385055)) (node (lf 127005875314855) (lf 3359083) (lf 127005875314855) (lf 127005875314855)) (lf 7084401006900703232156) (lf 66526963769429)) (node (node (lf 47830836387863) (lf 1153061708313116862) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315365933) (lf 1187975) (lf 7315365933) (lf 7315365933)) (lf 5033730115) (lf 9298167940976811344028)) (node (node (lf 120409073885339) (lf 3178773) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282388643) (lf 92369177608216) (lf 12282388643) (lf 12282388643)) (lf 15638077577) (lf 1035953273856082082)) (node (node (lf 7084274890716363292816) (lf 3350935) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 66524816023593) (lf 2080954) (lf 66524816023593) (lf 66524816023593)) (lf 15101206735) (lf 132506789404841)))) (node (node (node (node (lf 1597575) (lf 1630363545496010794) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 3162443) (lf 1351717) (lf 1351717)) (node (lf 136902151184553) (lf 14631485526) (lf 136902151184553) (lf 136902151184553)) (lf 1531274456747122756)) (node (node (lf 1450129) (lf 141303419314385) (lf 1450129) (lf 1450129)) (node (lf 89464347826477860678582280) (lf 3187075) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866551) (lf 16711950553)) (node (node (lf 7896026202252887867526) (lf 141303956119745) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449468967) (lf 15301640199) (lf 7449468967) (lf 7449468967)) (lf 13758931139) (lf 122610245099679)) (node (node (lf 10805813397) (lf 3277089) (lf 10805813397) (lf 10805813397)) (node (lf 101716973625493) (lf 117659019165736) (lf 101716973625493) (lf 101716973625493)) (lf 5436448837) (lf 1044961022799544484))) (node (node (node (lf 188423) (lf 1135039063399366860) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 3424599) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573102740)) (node (node (lf 29138736029715) (lf 1693419987324829752) (lf 29138736029715) (lf 29138736029715)) (node (lf 128105521225897) (lf 12214255621) (lf 128105521225897) (lf 128105521225897)) (lf 11806208975238779568176) (lf 8191345281055680184474)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688745) (lf 12080021521) (lf 62125695688745) (lf 62125695688745)) (lf 12027664488512300269574) (lf 12986944728738600517712)) (node (node (lf 10805829787) (lf 3522857) (lf 10805829787) (lf 10805829787)) (node (lf 105015777091751) (lf 125356405981236) (lf 105015777091751) (lf 105015777091751)) (lf 15906611405) (lf 131407277777095))) (node (node (node (lf 630829) (lf 140203907735759) (lf 630829) (lf 630829)) (node (lf 56628540153895) (lf 3391845) (lf 56628540153895) (lf 56628540153895)) (node (lf 103916399665325) (lf 17047617648) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962176198)) (node (node (lf 117108525703317) (lf 140754468831452) (lf 117108525703317) (lf 117108525703317)) (node (lf 102266259734699) (lf 15435874309) (lf 102266259734699) (lf 102266259734699)) (lf 141300197728433) (lf 121510733455517)) (node (node (lf 7969822190145161576596) (lf 3293453) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607917) (lf 15301640209) (lf 132504104607917) (lf 132504104607917)) (lf 14564335815) (lf 141302345474209)) (node (node (lf 35736342732825) (lf 3359031) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953558553) (lf 16912924726) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 66527500754985))) (node (node (node (lf 1433745) (lf 13577312605488510795824) (lf 1433745) (lf 1433745)) (node (lf 127005875364007) (lf 3285391) (lf 127005875364007) (lf 127005875364007)) (lf 1564735) (lf 123709622509781)) (node (node (lf 47832446984211) (lf 141304359002337) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218155) (lf 12080021511) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 1826911)) (node (node (lf 120409073868947) (lf 3211543) (lf 120409073868947) (lf 120409073868947)) (node (lf 6863008549520194945170) (lf 105563317338136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1044953874094915720) (lf 1603340847951945796)) (node (node (lf 8265006124671490523280) (lf 3473729) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 101717107974313) (lf 123158187999296) (lf 101717107974313) (lf 101717107974313)) (lf 16175079633) (lf 136905372803301)))) (node (node (node (node (lf 873787397950718084) (lf 7584194605) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357404707) (lf 3178833) (lf 55528357404707) (lf 55528357404707)) (node (lf 9150449853405433594024) (lf 131955757547606) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 119311307530389)) (node (node (lf 1234000593027235859) (lf 8892402629997261095088) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 92919941079177) (lf 1105925) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833759) (lf 9150593986187843240088)) (node (node (lf 18143619768341) (lf 9482770506746634698944) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 16107044871) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 14832345237) (lf 3195173) (lf 14832345237) (lf 14832345237)) (node (lf 828761849185206420) (lf 126455112319016) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315497029) (lf 61029942616103))) (node (node (node (lf 1237127) (lf 1135037413527748780) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 3195229) (lf 125906229469349) (lf 125906229469349)) (node (lf 855787295844155546) (lf 17047486560) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540282755513507910)) (node (node (lf 29139004497941) (lf 141303956054201) (lf 29139004497941) (lf 29139004497941)) (node (lf 8560118005452542083208) (lf 12885426181) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421881) (lf 999919527894007962)) (node (node (lf 101715094462601) (lf 3514795) (lf 101715094462601) (lf 101715094462601)) (node (lf 62126769446957) (lf 1523729) (lf 62126769446957) (lf 62126769446957)) (lf 15503777987) (lf 12986944728738332016672)) (node (node (lf 10671579287) (lf 3326251) (lf 10671579287) (lf 10671579287)) (node (lf 105015642742935) (lf 16912908340) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 131407143297191))) (node (node (node (lf 1679505) (lf 1144046262788341966) (lf 1679505) (lf 1679505)) (node (lf 56628540203047) (lf 3539301) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021021) (lf 999917328870719638)) (node (node (lf 7822122132367603810436) (lf 139104060407996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288703019) (lf 16643981317) (lf 3288703019) (lf 3288703019)) (lf 7121298999747529801888) (lf 139103322218709)) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 16107044881) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14564253833) (lf 9445746397716005126304)) (node (node (lf 87045020344130017658339344) (lf 3506487) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 66524279136281) (lf 14362820694) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 66528037642281))) (node (node (node (lf 1695879) (lf 141303419363565) (lf 1695879) (lf 1695879)) (node (lf 8486322024707295297670) (lf 3457393) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1432179319744348190) (lf 15101272279)) (node (node (lf 87421443301523) (lf 141304358969537) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992677) (lf 1523719) (lf 12684992677) (lf 12684992677)) (lf 14161600707) (lf 1576312102153994270)) (node (node (lf 1286173) (lf 3408153) (lf 1286173) (lf 1286173)) (node (lf 1387141674337476628) (lf 123155503644696) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 5167996995) (lf 13134568226422339960868)) (node (node (lf 2886000675) (lf 3391811) (lf 2886000675) (lf 2886000675)) (node (lf 106115288719513) (lf 136352327729216) (lf 106115288719513) (lf 106115288719513)) (lf 14295916739) (lf 136904835899561))))) (node (node (node (node (node (lf 548899) (lf 16712016041) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 3293509) (lf 15235063971) (lf 15235063971)) (node (lf 106115288703145) (lf 123159530176596) (lf 106115288703145) (lf 106115288703145)) (lf 14698569923)) (node (node (lf 1187857) (lf 141303419363537) (lf 1187857) (lf 1187857)) (node (lf 26940786663433) (lf 3375481) (lf 26940786663433) (lf 26940786663433)) (lf 106115691372719) (lf 136903762043033)) (node (node (lf 118209782161559) (lf 141304224751841) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719403) (lf 14228185172) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 123710025162959)) (node (node (lf 6241361941) (lf 3162395) (lf 6241361941) (lf 6241361941)) (node (lf 101716973740197) (lf 16912678936) (lf 101716973740197) (lf 101716973740197)) (lf 120410416439491) (lf 125909316706469))) (node (node (node (lf 565253) (lf 139104396091621) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 3391829) (lf 55528894341157) (lf 55528894341157)) (node (lf 105016045559987) (lf 15302606948) (lf 105016045559987) (lf 105016045559987)) (lf 121510599237781)) (node (node (lf 10403111059) (lf 1859763) (lf 10403111059) (lf 10403111059)) (node (lf 128105521160359) (lf 1187973) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588483047582) (lf 121510733439131)) (node (node (lf 48930482233353) (lf 3195139) (lf 48930482233353) (lf 48930482233353)) (node (lf 16040452267) (lf 2064519) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 9371954918370892693662)) (node (node (lf 4228128799) (lf 3211559) (lf 4228128799) (lf 4228128799)) (node (lf 1396149973103861798) (lf 100067638165556) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14832738507) (lf 13208364209916567142438))) (node (node (node (lf 9740061023700435124228) (lf 62129856897103) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526040113556504708) (lf 3342687) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221977629) (lf 17047519332) (lf 35738221977629) (lf 35738221977629)) (lf 119311441748167)) (node (node (lf 86321931657363) (lf 136904768684216) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468899) (lf 14362386518) (lf 3154468899) (lf 3154468899)) (lf 106115691323553) (lf 1567303803253391388)) (node (node (lf 101715094446217) (lf 3227913) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783085) (lf 14228267092) (lf 106114751783085) (lf 106114751783085)) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 14966841503) (lf 3309873) (lf 14966841503) (lf 14966841503)) (node (lf 855784546461073558) (lf 117659958689846) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449731143) (lf 1071983720075411622))) (node (node (node (lf 1679517) (lf 1974385) (lf 1679517) (lf 1679517)) (node (lf 127004935774371) (lf 3506535) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472861) (lf 66526963769431)) (node (node (lf 30238247673875) (lf 140754603065566) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315267629) (lf 2080901) (lf 7315267629) (lf 7315267629)) (lf 9445602263833815416992) (lf 139103053717661)) (node (node (lf 120407194837147) (lf 3424531) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170915) (lf 2064529) (lf 12148170915) (lf 12148170915)) (lf 15638143173) (lf 15369789603)) (node (node (lf 123705863938201) (lf 3309885) (lf 123705863938201) (lf 123705863938201)) (node (lf 66524279119913) (lf 16107651184) (lf 66524279119913) (lf 66524279119913)) (lf 12396644407632502292496) (lf 128108608659625)))) (node (node (node (node (lf 1597573) (lf 892971) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 3227975) (lf 12013887651) (lf 12013887651)) (node (lf 136901614280873) (lf 136353669906516) (lf 136901614280873) (lf 136901614280873)) (lf 51133264076821)) (node (node (lf 663569) (lf 132507057856721) (lf 663569) (lf 663569)) (node (lf 57727649128457) (lf 3473785) (lf 57727649128457) (lf 57727649128457)) (lf 140200686117023) (lf 16711885013)) (node (node (lf 118209782210711) (lf 141304224555201) (lf 118209782210711) (lf 118209782210711)) (node (lf 3154468903) (lf 1785991) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 10537361557) (lf 3490079) (lf 10537361557) (lf 10537361557)) (node (lf 99517816152213) (lf 12483625000) (lf 99517816152213) (lf 99517816152213)) (lf 1679437) (lf 130307497435301))) (node (node (node (lf 1613957) (lf 139104396091565) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 3539285) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399583387) (lf 2064602) (lf 103916399583387) (lf 103916399583387)) (lf 990910679573217428)) (node (node (lf 14161240211) (lf 206716307046488) (lf 14161240211) (lf 14161240211)) (node (lf 128105521160357) (lf 11275378728) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260897) (lf 122610245001371)) (node (node (lf 84628054252200188107194376) (lf 3285391) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8781505959783715651750) (lf 10201735192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151012419) (lf 53332690051105)) (node (node (lf 6375596055) (lf 3408169) (lf 6375596055) (lf 6375596055)) (node (lf 1396149973036613654) (lf 117659824472116) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 15906513101) (lf 131407277777123))) (node (node (node (lf 368645) (lf 140203907735783) (lf 368645) (lf 368645)) (node (lf 56627600613411) (lf 3490145) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187757) (lf 17047535718) (lf 106115557187757) (lf 106115557187757)) (lf 122609976631447)) (node (node (lf 117108525670547) (lf 141304224653501) (lf 117108525670547) (lf 117108525670547)) (node (lf 102815948431523) (lf 15033475168) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 123709890977949)) (node (node (lf 119309428072601) (lf 3195149) (lf 119309428072601) (lf 119309428072601)) (node (lf 132504104607919) (lf 1786001) (lf 132504104607919) (lf 132504104607919)) (lf 14564253893) (lf 123710025113761)) (node (node (lf 35736342749209) (lf 3473717) (lf 35736342749209) (lf 35736342749209)) (node (lf 31339772813337) (lf 126456051843126) (lf 31339772813337) (lf 31339772813337)) (lf 14966989007) (lf 57731273498665))) (node (node (node (lf 647215) (lf 62129722499121) (lf 647215) (lf 647215)) (node (lf 100617059360931) (lf 3391851) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401632412) (lf 53332287332377)) (node (node (lf 47832447000599) (lf 140203706269886) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686315) (lf 10200743943) (lf 11879686315) (lf 11879686315)) (lf 5033746499) (lf 9298167940976811278492)) (node (node (lf 102815008776339) (lf 3195157) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388627) (lf 98966247473176) (lf 12282388627) (lf 12282388627)) (lf 1044953874766020804) (lf 1876069)) (node (node (lf 8264866511433774596240) (lf 3375425) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 66524816023577) (lf 116561118134336) (lf 66524816023577) (lf 66524816023577)) (lf 16174948559) (lf 16712016103)))) (node (node (node (node (lf 1335443) (lf 1941613) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 3195211) (lf 29139809902627) (lf 29139809902627)) (node (lf 136902151184537) (lf 123159664394326) (lf 136902151184537) (lf 136902151184537)) (lf 1531274456747122708)) (node (node (lf 1712273) (lf 141303419314353) (lf 1712273) (lf 1712273)) (node (lf 89464347826477860678565896) (lf 3219847) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866543) (lf 15101272217)) (node (node (lf 7896026205551489900678) (lf 141303419248833) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449600047) (lf 15301927012) (lf 7449600047) (lf 7449600047)) (lf 14295802051) (lf 140202699612367)) (node (node (lf 12684894365) (lf 3391779) (lf 12684894365) (lf 12684894365)) (node (lf 103915996881045) (lf 14631108648) (lf 103915996881045) (lf 103915996881045)) (lf 6241787981) (lf 1062975421309026468))) (node (node (node (lf 319495) (lf 1135039063399366828) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 3473751) (lf 125906229436579) (lf 125906229436579)) (node (lf 102816351084699) (lf 131956428636256) (lf 102816351084699) (lf 102816351084699)) (lf 1761367)) (node (node (lf 46730922074131) (lf 1693419987324829752) (lf 46730922074131) (lf 46730922074131)) (node (lf 6789194545579406164104) (lf 12214902838) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568160) (lf 999920078253867162)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446959) (lf 12080783412) (lf 62126769446959) (lf 62126769446959)) (lf 12027736546106338197510) (lf 106389051217826615441096736)) (node (node (lf 10805829783) (lf 3162411) (lf 10805829783) (lf 10805829783)) (node (lf 105015777091735) (lf 126455917625396) (lf 105015777091735) (lf 105015777091735)) (lf 8707854109071898132676) (lf 131407277777063))) (node (node (node (lf 9887797121271134814212) (lf 140203907735727) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 30239724199971) (lf 3424613) (lf 30239724199971) (lf 30239724199971)) (node (lf 103916399665309) (lf 16913465464) (lf 103916399665309) (lf 103916399665309)) (lf 999917878962176150)) (node (node (lf 117110136316053) (lf 140754468831420) (lf 117110136316053) (lf 117110136316053)) (node (lf 102266125508770) (lf 15436128358) (lf 102266125508770) (lf 102266125508770)) (lf 141300197728417) (lf 139103053766861)) (node (node (lf 7969822186296669536392) (lf 3326221) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607913) (lf 15302008932) (lf 132504104607913) (lf 132504104607913)) (lf 15638077639) (lf 9445746397716005191888)) (node (node (lf 53328528777241) (lf 3408183) (lf 53328528777241) (lf 53328528777241)) (node (lf 66524816023607) (lf 17047142454) (lf 66524816023607) (lf 66524816023607)) (lf 16040714443) (lf 66528037642341))) (node (node (node (lf 1695889) (lf 13577312605488242360368) (lf 1695889) (lf 1695889)) (node (lf 6715398561535624495238) (lf 3375473) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356211759) (lf 14564384981)) (node (node (lf 47832447049751) (lf 141304359002305) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686309) (lf 12080701492) (lf 11879686309) (lf 11879686309)) (lf 14161584323) (lf 53332690001999)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 116558433779736) (lf 1482805) (lf 1482805)) (lf 1044953874766020744) (lf 1603340847951945764)) (node (node (lf 1335331) (lf 3506497) (lf 1335331) (lf 1335331)) (node (lf 101717107974297) (lf 125357211287616) (lf 101717107974297) (lf 101717107974297)) (lf 8855446076609906966672) (lf 16175145189)))) (node (node (node (node (lf 1089541) (lf 7315693645) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 3211601) (lf 55528894275619) (lf 55528894275619)) (node (lf 9150449853405433594008) (lf 136353804124246) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 121510330785989)) (node (node (lf 10134659219) (lf 9445818464107209818288) (lf 10134659219) (lf 10134659219)) (node (lf 128104447402149) (lf 1089543) (lf 128104447402149) (lf 128104447402149)) (lf 7084410014100092207262) (lf 122610379350227)) (node (node (lf 31337759301653) (lf 9482770504547611443392) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819243183) (lf 16107233392) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 9371954918371161194702)) (node (node (lf 14832607389) (lf 3227941) (lf 14832607389) (lf 14832607389)) (node (lf 846776247694688404) (lf 131952670539816) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315628109) (lf 57731273252903))) (node (node (node (lf 1368199) (lf 1957999) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 3277149) (lf 125906229502117) (lf 125906229502117)) (node (lf 846779546229620890) (lf 126459138850916) (lf 846779546229620890) (lf 846779546229620890)) (lf 1540282755513507862)) (node (node (lf 46731190542357) (lf 136904835801273) (lf 46731190542357) (lf 46731190542357)) (node (lf 8560118009301034123400) (lf 12885991488) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 1810525)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (node (lf 62126769446953) (lf 1523857) (lf 62126769446953) (lf 62126769446953)) (lf 14430101703) (lf 12986944727638820388896)) (node (node (lf 12819095707) (lf 3440943) (lf 12819095707) (lf 12819095707)) (node (lf 855785096552530086) (lf 17047126068) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449747535) (lf 1071984270166999238))) (node (node (node (lf 1286277) (lf 1144046262788341934) (lf 1286277) (lf 1286277)) (node (lf 88858040197222780681601030) (lf 3359079) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138605) (lf 1777753)) (node (node (lf 7822230218758660702340) (lf 141304358887647) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3020251173) (lf 16644087928) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 123709890928797)) (node (node (lf 17044376608787) (lf 3260687) (lf 17044376608787) (lf 17044376608787)) (node (lf 8855301943827497287824) (lf 16107315312) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15637995657) (lf 9445746397715736690848)) (node (node (lf 87046200935750735069642768) (lf 3522871) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35737953542185) (lf 1786042) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297862) (lf 13282196226605860028456))) (node (node (node (lf 1433759) (lf 132507192107217) (lf 1433759) (lf 1433759)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (lf 106115691405495) (lf 136904298930391)) (node (node (lf 100615582834835) (lf 141304358904033) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218149) (lf 1523847) (lf 15906218149) (lf 15906218149)) (lf 15235342531) (lf 123710025195735)) (node (node (lf 2214830101) (lf 3424537) (lf 2214830101) (lf 2214830101)) (node (lf 1387139475112755220) (lf 125354526933016) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1486230763086635074) (lf 130307766132963)) (node (node (lf 1306066984232058915) (lf 3490115) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 136902151184567) (lf 16913006656) (lf 136902151184567) (lf 136902151184567)) (lf 14295916691) (lf 15638241449))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x295453d837b0eea08942838b990b6e17844388879107e21041988c3504d60cba66cccd30426092c22187d71876114c22c8bf517660f8c6458a871512250449b8a5f13960dec1128b9904ce335e61a8cd590821e92669c1f708861f5c5a98acf16a22c44566876b186a210440c8c3b08a6116c22c8bf500d62ecc2c786d707c6322c5438a891516250449b893914be272c52a8a7b0f460df43ba887109d602cc28385bb0bce18cc50e8c0719a3249405d8ccf92460022662c76f10ce0c0441b819116a62b3c180806b0b5216cc2da858f02ea10bc22187d716262d445888acd08a611645fa8bb307c622c45448937139633141bd837d003a087c11380b309d218cc60380bb199b030c665c0091993015c4918cc7952a2532662cc3d03ee1f5c456881716a22c4456689cb14aa1dd43bb8cc5042622943b5851b0d6630d4221845308b21bd4389884117ea2ecc60b83e319160df45438a8b0166250449c8633146229ec6038c5f0c7a21c428680bb0a66179c0048a1d152a248a662cb53187a05cc589824b198a146c35984590e2e2ecc042822504c62e62662cc3d115a180435685fb18be331421c88cf11d5331623a8495090a10ac5e58c69116a330e1d38cc1950e32fe54d89d4996f205c5a98acf042a0bfc0358831186626f63eb87768a37146c6038c3d02da05d40b9881716a62c4c56789bd010a16e438b86b30ba6161c2eb8583003a01ac1b882cf10660bfc4178439186630dc23a8495090a2f2c5fa8cb7187232ee47888e6996f2d4458887d707ae322c5438a891516250449b893913aa295453d83a707521dd412580e50a1e084c3b5865d186a305c420825d01ee21c465ac0710bce32ec4ac49bd8a36301c61e816d102e2d4c5678b51060a125c65a857b0b521abc03582db05ea20cc4178439186630dc1b588d911de2f2c47b88f1107e216c5fa8c39186a318c1eb8c8b150e2a245458941126e24e452f8a6d14aa29ec3d287a3102a1ddc3ba887103f20b2428785bb137932d661e84970a3605b40ba8b5316262b3c35986f50e26305c65a8439114e0dc41b288d9003a2ecc47b88f311e2237c5fa8c371872317c6448a871512250449b8a3114be295431e8cb70a5601ac2d98504996b125c40b8b5316262b3c16182cd064e0b44035801d0b1e20c42d9882d186630dc65a8c39197323c44744cb5982e301c45686630fae32d431e8a3112822a1c4574cb589d2305c5a8852b0a0a1da461a88410a6632c45438a8b128224e45368a7b102a32f4438451b987a05b40ba8173102e2d4c5898acf16a217ec653808511b2125c47b88f311e22fd461b8c39196a1acc37a871311be305c6448a8715122a2c4a08937127228c452f8a6d14aa29ec65c82c3059a10dc168806b115600742c7851b0ed23214274862b186a197c420863d102a21c42998cbd8afe179c50a8cbb952a287265ccb5316262b3c21c88a706e20d9400e8bb3196e01ac28d85050c5614ac32f863c996f205c41982fb18660cbc3eb87770eea092c112850717321414135852b0f5230d265acb53162605cc04284970bf605b40ba8acf0b5201ac2c482f509ea10e4315863306ca1a4406d4ca78bf62d4c5898acf16a216e465a857b0baa161c2c186b7187630f45f0817502da007403581f706e20b3c16d845b0872236446e8475092a23cc478881710660bfc5e588ab186e30e46198ca70ed632146458c35150e2a245458841128224dc49c89d514da295453d83a7102a1dd4438825d059216544dec9bd0bce24d45114cb58bf61acc38b8c3c99670d94226843a996330e462f8c7c995f229c6464cad8a861952655c5391953161c2824ca787920f44652c3991765328e0388927152e256a650c95b00e1327e05980b0993b22bc45987d107ae2fea64bc8f711ea23cc4788c37159e2c4c5fa8c89182e325c1e483d707da0fbc1f18bcb17322df45d9810706c60f0c1e0824b04ca09b44718c350fa2326464dc65d0a561ea264cc6030c0a007264bc8f511e223cc61b88f717ea322460b8b13159e324461a8c8f0c061814452801d11621f243ee8b990a86325613387c2991f23d44798c37192230d447888f717ea32246478c169927041c32c4c918fa222c2647c8b111661f24642865f0a86195446f87be991b09b43e14c8b8fae22c2644cb13159e18dc64488a51916320c2fe85ff003a22c43eb87dd18662e6411887c90a4a1e52645cb13159e0f241eb83ed07de0f8c5e58b9916fa2ecc6458c5f115e1f243e887d7186a30cc136823d00920af2645c8a90bfa17fc06b801d045e0e72644c63719120f241eb83ef07c62f2c5be8bb306c622ac64288af0cbe317c06b862f11a20e6a644c63711621f243eb8c85186622cc62f8c6d0a4a23343c84c8781ae18c2642c7d10fae30d43b18c329907317c4594c7f98fe2fe463e8bfa98ff31fc5e88c8187ae22ca63fc8b307ae2f3c63ec7d1115d31ee11e879498f32edc3e88bb898df31bc6334c7787c62f0a637cc6918de08f463acbc318e70fb45c64c7198161f446064c6f98d20f6c1eb823d172131b632f8c5f18d714943154c6987920e64633cc6517860f8c5d34c6587a20f5c5d54c6398c2310c62587cb18a131866308c3f0fa23102630c7cd0fae312262fcc5f18c2300c3338c0698c319b43318c1698bf303c60f8661187131760bb800b00d5) (ReplayFast.packedGroup 6 0x30d22c8cc8f187a30ec6128b53159e164446f88d908ba116c03588d50b52320c454842d0d75320e61e8b1316a630942c88cef10b630d442b8c371876323c46f88e5064e236422e8acf08b601ac46a883118661f2c2d9881708b22ecc2298bf508861c4c60b832b0e321bd441f844102ea1ab46418c3919622f2c1e58cdf173233c44a08a31194d33c64e48a5306fa1dd40598633180e184c68a4cdf87961f2c19f8255044a1e941488a5f19a72a6c4d64cb1878e0efc2028112994f201c46088c30cbe1a6c201863f16fa03bc5e54c83987a164461288e516262d4c677832708821ab44558c3b191e237c46c845d159e116c03588d5106230cc22c8857186e331466982468b23323c61e8c3b184a2d4c589859111c232942eb86b9085623622c8c83f191e30f461d8c2516a62c4c5678b51190616e465388590bae215461a86b30d7230dc45288a919ce18040b688eb182e23dc4788bf5187232c43e88a871282297c3d1853119be237421c82c305ea164403588311865337e61d844308b210bc66f8bb29907323c6128cf11a0e320a691c5a911a9341e454842d0d6d320e61e8c3b11d623dc5fa88f1187233c422c8bb307c6233c4798c371a0e2d4c567845d00d620fc6478c251626348c35b84410d72229467385fb0c020b0c2bd85a50406320c3cb8a871866250440c8d2594da2052691cc3b08b22ecc1f18443107e30f46128b5316262b3c2178173010a216c61a8c91151224dc4e5837b042a348c4528cdf19cd348e6128175191e2c4c56786b3115633142c28c331a131d9c00e4cf1984a2d4c5898c97087210ec1938cf09a0f30ec6128b531626116c64b843908760b34678c1730109325e6478c3b184a22a446e851b0d6d323e61e8c3b184a2d4c5898acf0dae1b64035845b192e329467888eb191e23ba678ccef0d4632f6166843c994b126424b8084991f309461d8ca5187a22a44788c3906d62f2c1b28bb311ee2fd41e58c8f150e250453688f3186e23341b98b13159e0dc400e88a70dae2d4c36c806b08b620fc47088df197a10f435e82c305e215ec27a88150f2e20646194cbd907e309461d8ca5187a22a44788c3906d62f2c1b28bb311ee2fd41e58c8f151224dc52a8a871282297c4798c37119a325c1b98b13159e0dc400e88a70dae2d4c36c806b08b610dc3548173010a0c8442d8303186a08543e887a30f4a14ac12a85051732141c11d87791865325e652837316262b3c1b8801d1152229c6128c3b0da6301c35f8c3d0e2e161c35e843311de23ac2ed88f1192e14142838cf0994b30ec61286d716a62b3c36c806b08b61b4c61e8b1316a2329421c843b05860bd416682cf0d4e05cc0ba86a3003a021427485b911ae23c44798c39186e23bc455883f10b2176c3b28c85186a30cc2c888af1962197c32a459190322a1c5458941127229b453d881510e2164465e4d058c2a14ac2838504994b341461d8c250dae2d4c56786d900d6116c61e8b13090a126424a849717ea02145e58cef1a0e10fc353817508ea2c4c5678d09003a329461a8d218ed622aa652cc3b1a3e30cc61e8d1d186e1f2c6524d1f8ece22aa652cc3b187a347461b88191949347642a8d0b91e6239a652cc3b184a1b5c5a98acf0db201ac61e8ca5119a23c44798c39186e22ac1eb8c8b1082081c545830312720cc453d8872994b16e461d8c250dae2d4c56786d900d61b4c60386bf187a239c41f85db10aa30dc46b8d0b05fe1434652877514a625044ea8a5f07521e8c07285310cba305a684c5b908ea30ec61286d716a62b3c36c806b0da6301c35f8c3d09d23424473883f10b2176c42a8c351a1630da68dca551a332a645444d0b91ae205c41982ff18661f2c6858ca51a32322c61c4ca587920f2c6524d1996a22c445668d1304aa2e6468a894113aa0ea4072865d182e345e07b80f51a19345651288071182230c32f869b081e185c5be80c11765344e1d387a51a23276c687ca7f14c9343612d825d1947328c0044d0b8f962a1c5448a8b128224dc49c89d514be295453d87a50eea097412a850f1732342c61c88071182230c341869b0792305c67a8b7c9a172d4458883d7075221c407285e70cba287460b892501ee25640384d0991c223c44798c39186e22ac64283d709fe1d943b488b10bbe30cc61a8a8b0bc22064420893914f621c2683c2cf086a339c35e4d059876309436b8b53159e1b64035845b0da6301c35f8c3d16261a9435086a9087e10ec16682cf08ea121424c849517ea02145e585d70ba6161c47388ab003a23c44798c97187230dc64283d711622a1c4a089d50752039432e80b118be340e05986169a030dec10a879699ff126438e88ee99fb02cc1bf4c97944e24dc5448a251282297c64b88f1187133ee0ba86b699f32a3c3ba8cf79276296267ac0ef075133ce31f861719d333a45184cf18c2a197c32a8c5e99df1c6438b808499db24dc4e5837c99d7249c0044ce992822892664c009044e3322673c6090c0e0072672c6d700d5338e1b883730039338647888ea99bf0f8c3e888b1150e2a244a0893714be272c3d2837b049608541094cdd92b6336e02b8cd99252253a662c42f032210ac0b98175198a110c3eb8b5316262b3c66c801d103230ec61e845308b611645fa806b17661b5c2c283e30d66322c38b8a891516021449b89391396)) (q (ReplayFast.packedGroup 6 0x36ea6d8c8c11366389c6ec8def1569369637a873c8247197c0918da501de19ac3348e37156936960728ac51b622b746d28ae49b632b14091865f01ca36c455e8d791c7a355455a89cb1bf624dc4d78e109b6303945628db915aa048c32f811b004a00842558df31182389c6d887c9100e1fec55a8aad15a20e941498e251c6936c646288c11c4e201c55a8db1083537ce6f98ae49c8705d42204df39be62b82720c82900d538fe23188d8936b24fc4da4e3d87fe23124d8ca8d136138ee2018e39900e231a71bcadd159a356c7134db99b722b926d8cdab155a00940108255074e27544a089ad052636c45724e35804e00943bc4e338a4a1e42704c82d1c1138c62458da69c5f0f241f58d951559377623f8ddc9c5b09b43e04e2b9a620fe41258dd9118538a61b584950875389e013802500422314460840307fe1f2440087fb155a2af456c8ad1067e0a5c3bc8e259c1626ba711c71b1c4321644734e1f8a861efa70ec0250046008409783831c3738344be4e198652021270bc939149938563f488c09c270fe446249e193c21122708c65f1182376601280210f92201c6ec4e0f881623126aac02500463552706ca99139537d637f86569aab35544624def8d0637d26dcc65f1b72197c6f74e0b95322952704c82f00d5381e5488e0594a2260a6dccac10cde36e45664e0390022302700c5210c5537fe4ea8dfd953627ba6fdc65f1beb23041258d2f1be937e649c8a8a930f2a544c34df795162a344f94df595aa201c12a8aac9b4b19c43398ac11b4a2b326f9c8f511e22b343398adc9be3071c2534def8bf237b62a1865893132a5c4c44deb89162b926f4c36b08a610ea6f3cdd5118a1a3c5604de587fe24244618aa3003e118c1b18d310732139c100829f05ee0d6c3fa82429bc70dac1e084d10875378622c843a9bbf100c6eec36b0781376e1cb87969bb30a4c5564dd787f2374a6eac027004618626e9c695118937465478d0f0f49373e1b183f90781373649d89b29b97121455c4dc98ff623026e3c83300d5371629d86589b871fc420a88c29b83213c4744dbf8dca23526dec5d30b1136ee33f88fb0e121d7c32d8557118136e63848db78a86196a6dac40b118536ce2fc86589b631f243e98ad911f236be34188c09b5b32fc4e44dab900e35ba6d4c8071181369e1b183f3078136962fc86750e12195a6d1c67d0cad36863ea8d9f804a00846a4cd490525367638a865c9ac71f346b14d9b86ae139a6c9c5fb1b2536666c6837a9b2f14f46574d95900e230a6c9c6c90d6d274e49f89d29b17362c5134d919562363e1bf8d8d9396362e49b8a8911653626232806a9b0f22d46c2ca891b072a644e5837e9b030d8c1fa83c29aff24f45164d7d8c3235ee52c8a7f145535e647e8ae49aef0dfc6baca2d1ae729444e84d719532289a6b7c40f118d35b667b89ce9ad717e433a86570e122b926b4c407047a0ae26b3c7a31acb34ac5434d63804e00943bc8d619a3622d26afca8b151a29ea6aec7130cb9356e47d8ae49ab30dbc1b6801c93532a144d44d5787fe230a6aac40b06fe2ac26a9c8f711a93546012802306fd353e2a18d389a9326cc49d8d489a9b14942bc4d4b8fc623026a4ca8f1169351e34788c09a8b14cc31e85c90f45350e2058913118535062a187c29a7f2574507ca85141d34f61f98d329a7714ac3d14d398bf219dc32c4d378fca1f0a69ac84f1141346668c89ca9a67118c2734d3186c60fe41e14d2f8a861fbc34187c3114a1962696c3cd04aa0dfc3d489c91a572a6c52f4d298b6201aa693c8fb0d322312692c45f00d5348e2d38d229a2b17e433c865699e304741d44307860e0b22677c4ed0b2615fc2898cc5942a2a545004cb78f2a1e4c2d9882b00d5325e2ed8c96994f216c2ed8084994b099c3f887c294db2a6c5364c97865a0212647c8f911cd32263b5801c8b2316a417a806a8a37309461d8c8f198a329428d8c25194a05b461d8c3d194e16446478cc511b223cc61b88f1187223dc5fa8c9716262b3c4528ce70c0223744778c1708ea125421a8c8917962a1c54483d7128224dc4ea8a55074e32dc1258212994b30ec61e8ca70b22323c66288d911e630dc4788c3911ee2fd464b8c2516a62c4c56786b70d7210ec21f88a519ce18042bd8ca50586082446e8c170ba6205c64487c7150e30d44a088411a4933166538591191e30f461d8c2516a62c4c567845d08b601ac66286b90b0632944774cc5994e164461e842b11dd325e6538c8f184a341c64b4ca7994e33142168cf0998b309461e8b1316a633bc24b859111d230ec67884591766110c6128ca70d5a05d461e8713182e2c4c56788f711e223cc5fa8c39186e22ac6448a89126e272c1f1837b042a33146198d098eca3422678cc25194e1ab46478c3b0a37146c46e4ca7987a2c4c5a98c2519de125c5678ca71152339c658c2d10881329e61d8c3d159e2d4c6128c8f0b222c4c677849711d223cc61b88f111ee2fd43898c1718723224544893713962a1c4a08a310dea1aec65388dd0886117422c845b176601ac1f185850b4a0df4059863318be18fc0728ce3088202c4168801c994f15ec61d8c3d11e630dc47888f717ea30943898c1718723224543894114da2c4c5a98cef092e1c5c2c88817119e16a421e843b0b120b0c19188a709f620543e38c839082) (ReplayFast.packedGroup 6 0x28c45ad87f31db1331e02b8cc713493b66283865f012e024476c4ed58f4e2d6c3f68ed49db31a5c33e8573165e2d2c2958ed781de190276ac76f1da72dac767c097012a017402d884f1a6a3b0e41e889c9d830ba417184ba926303bc1d547a78f4e2d7c40c88411261253e3478b4692631f2c13f8a55042a197c5748aa3012a024404387751d822d8c4578a8715162a444a08939127a297c53d89830f4a1e8c4388873049607e427585950b760b8c15b894f07922cdc114840d07ea266c4ce89a1165e2cec492892912623b0c4918945140e00240238511016e04aa760c5070f36025c04a809100ee01d45768683100e0aec160857308063b024a7c27f144e272c5748aa3012a024404388af150e2a2c4a0893913aa297c53d87a50f4621c4439824b09d616542dd82b707923b3c4948927129e280c00480570a2202e4768c37d0312185a767c30915d2021c4ad89a7138a2834038825f068214d4766c47901ee0ea23d3c7a716d63b2e4798b669d8f074c23c84b88f4f289c04b80951d8e1e9c40b880511453b2604a809307c60f4474d8b429d8f085432f809501221f243e6877105822d8c207868f0d362cdc5a38b2f1d8b030430c47a794aa08543ba85070f4d3b0e5748aa3010e039c0758d0c8f4f1e6c32f8097012a024403b807515da201445082bb0ae60b0441f824b0a560f243d38a5f12822a1c45a8b6308061a0c760c27d0036153275fc24b0f493af604b80910eee1de440c850716be20142b94ebb902e1dda69ac097012a23cc69a4eb991463ade4798b6a9d6b1fcc15d4eb38fe609b415d4eb184da0f1a757c453167d3ab64a680569d571bd43ae4ea9913a2d7a753c48509c53a9615f826d16753a8e32f869b165e3a8606086169d3f1fcc1f88b329d3b0fa44594d7d9afa1dd2667c925199d3a6e7498b3a9d2b3a545484e9991462d7a74bc7d716bd3a566bf86169d27122c2724e91890a2cfa747c0c106f9285654a8a149d1b13d42d28528877308041dc839c9d1717ec35b4dbf921a3a246c4882d1b7d3a2646c88d70dce3822743c0a902213a161fd8e8384da0afa6c4c4671b113a062d785ab0f2139fe13887c29cfb214c13887c09cf70fec1df4e779cee39e6370883111a939de6e388d511ae1b8c6c44e7591ce23ac2478c969c4f152c7134e738b6a01ac371883c9ce3006c2a487bf0f86214c13b4e6f8b6214a2736c853114139ae02d805d012e20f44514e639cbe20c44198e629cd32b5c5698e678ec61e52732ce5f105e20b4731cce500d6398623388d89cbf235446b846519c9397630086bd0d66197405386d902ed339636c8ce49cb721542f788a09cb3122c4754e57882607ac0ac4e5588c60e6a729c5410f7d36466c889ca9b6719ec6d94e518fd61f02727c5190f2939361f188b29c97346c4574e498cc63752723c93714961ce2722c22f1c6f098c15e4e2f84ca0f0a715c5411c4f21443df4e25809205626c2cd85116137ce3318df31ba938466fa88b69bf7092c1d34df59ae22a226f9ca2d116224f45484def85fa01aa6f5c04902ad379e20888c49bcb35c430d4dd784960f0a6e5c941146218f26dcc81710e936c63fd88c69b232a644d74d6b9536294a51aca8d1469355654d8a309a9b1a6c4624acd8d36231a4d9cd2b14a5048e07289b315ba35540778ab502460fa41f78ab1157a38c457241239aaa03bc55a89b315ba048c0728025004636444598ae50236008c0108a89152235ac49b893d157a289c4c18dd5025e2b040ed8acd1a9a125455c4d9f92be29d44f44d6b8916369c5588025004636124f1ca9713c535361b18aa3153a007c1e083c707ea092c556804b1b3e1f743ed87c915b22b4434485f51a9935564d98add01ca35541e483dd07de36c455a4d5593662b7409188b3158a039409189b315ba35ac55e8ae51b9600940118a89126e272c1bf8ab11b4e2ad44598ac51ad62af4013802500462a2449b89cb144e0dfc30c8ab1158236e46aa8d63155a2b44203823d1b422ae26b5c8b3004e008c0108a89152224dc49e8a27130618640978ac103b635ac5664db99b722b126cdc4071b3536ee2a1865c9b73353c56a4da186ca11341cc4d5584aa3682523c40706ae13724b1ca47126b01c449a89629367048c0728d5501de2ad44d98ab11b720f241f08db19b622af26dccab513662ac46dd8025004600841bf8db91396274449b893d12fa28b40978dd515821a2c56681db157a0ffc6f349b39b76373c57089b31c5e37ac55e49b39b9e34c419480230042375c56689b31276260409781cb03b6379455e49b3936638aa6ddcae111e22b926dcce27156936c66ee8ab89aab048c0728ac51aaa37bc6dd8d549ab705d435e4d559ab63554566867f1b722b926bcc6011be935563418d5b004600846bc812f03b6355455e4d79930224ec6d84d5b9af22af46f98d5b159937ce54e8027004a008c010801f03b604bc4be897f126e24e44e58a2714aa29341bf861915622b042fc86791a2a196437a87390d7e18ac31784f301a200741b388ab0ed61d9c56a8ad11c6a36ac3e78aac9bdf1a0c1e488c49b771a0c6dd4dd9944e2a645254dbb9b7635e455e4dbb95462a7400f83d507c20fac55a8ab1155a373c698826904ca326432c86570bb2071c0424d559b6224ec4e78d549b732a8c54e87090cb623ac4738c970372))) (q (q (ReplayFast.packedGroup 6 0x5c00c80a506d222ac771876c9e4309cc3e34f1f84e61f0a78ec6cd11b13c6e41c88dc9e3327e440b881916ce2d7c7898b6a9e2f162435e4f1391e6235a77ec8f311a93be66c683829dd71db445549f982363bac5b3493f927e27e2775c07700ba01645538b3f169e116407180db0c4e187400c80a10b121aea090c215024224dc5308eed16c63be477e8b33044a2cdc59f83651dd60e62788c69b165d3be659f8eed16c6048449b89d71e222d0c77c8b3708222cbc1fc8b3b079225f410a83651e262d2c0778f1701663bac1cf4f178cbe04a40ed8f158d2a2d4a789ceed0d062d8a77cc8bf0792085404a8091044a2ccc201841905762cec597824b075603bc77c4f119dda2d8c788841508162ccc1128b369e230854090893714c23bb45b18efd1666089459b8da1167d3c1e14088729dfb025404882b70582092c3e488030fe22d7c66a8b5a9df70254048840305813bb632f8121126e2a247764ef38f9a22ba777c7c9115d3bb610a809501220ebc59988af0f920b04774c3c911650ebe3ed88ae82430ebc5998eed1dde04843488b2e82430ebc5998225166e08540908edb073d04867748b630cbe3bf41d78b330fb63c1c1e488b5152224f44c18a87128227547778225166e02cc78880ef16760fcc5a18121025e076c7794121875e2ccc1128b371e0e3bf47748b631dde197c3ed83c9116a2a1c4a089d5152224f44c180b31e2203bc59d83f31686189c5458939149a27cc111876f051604843448b531df612e45b384751546021c78987390e7a06242cb892f80ae254c49789e508953c4e02e805b0dea2dac47588dd11e620e2788c3c90cbe04ac09482850d122d4c0ed8b4307e60eac59d4f0f87560a140954f0b92162352779c68916a53bbe7748b631dfa0ebc59987db044a2cdc52a8a27042a197c02c8aa7168e3c0476d8f0b16a63c3c779839d073202cc22186170d2e2cbc06e83f1013222d45458a9116ce24e449e846313e6260c7778b429e1f289c1d78b33044608641128b371dd229545b187db168e3b6c10a865f00ee017402c8aa716ce3c145978f110d7e3c3c1cf80dd0032029405085890d762d3a788cf010c2a185c2868ee49e1f0ebc5998eed844a3bb459b4eef8432088c5748aa3010e14343098009124624944a6805703aa3bba785c637042a1cac34e8edb16ce3c1476f83989e0b052c7734efd96961a145b38a55075e2ccc112822304323ba45a58f071e1e2d1c5b187db166e289c32f8059154e3c14059839301ba026477e8f0115d22a8c0438f0b0a1a00244918925129a015c786c6c30c2d3c2e3ba8615102e1afc46e4f0594aa3ba45b183af16661f6c10a8225044608645a58f071e1e2d1c7808b2f166e289c3b7865f00ba2a9c33e8b531e223c2c28385290c2a13a435f8ee51e0a3c32788c601169d3c2e77483af166608541128b4b1e0e3c3c59b876f1e163b7c786c05d00b60e7c1b188d911ba108c48688389e17197c1d78b33044a2cdc7748b630fb63c1c786872b14aa2d1c7808b2f0432088c513821500ee01cc576805d00b21afc3758f0b0c2a1a842c484fb0a1a3b94782839f06c63a1c32e4f0f8cee2d2a786c3c9116d3c2e5998a871282297c7738aed154e229c1b3836906c6007459d85050a5615245ad8f0984aa1ea2783cf0716cd330666083a89e0f0ebc5998225166e085476f8edb07313c1622184631df62d0a781c36706d20072780c81f1dff143c3ba4efd8cfa2d4a77dc3f103b622dc5458a91127224f44f989831ddf12ec145812e9dd30ebc5998225166e289c10a8ee91ddd3be63418b4a9def1fa448288c29deb275454d897a9de73b6c30c80b307393bbe3478eef168d3a6604b8095102e206474c4ef196b63b3c5af4eef8cbe186476d80b3073e3bb659f8eeb88b22d9a774c3af1666089459b82190446289c10a865f15d22a8c0438059154e1a3c34a869b168e2d4c597850f0a1a3b9430b86c316ce015c4a689251246002404c80dd1db63b9e76f839e9dcb2ba45518087016e02fc6654ee38fd23b3a76fc459167d3b760ed8b429db70d9459f4ed991e22352675cb6b0f4f125459f43af842a025404887a716b60ebc5b187f105760b04125826d0792103c20c8b3b166e2cbc67585070d062d2c597865f012e024407783ab13ba24f451c86411dab14ac2b94ceb944e197c3478ec5168d0ebe3d38b5b075e1dbc52a8ceb1b4a3b4c5af4eb3812e025440b88a3121a2d9a6d2c8190fae1dd2675c7c90fda1dd44adc81916bd0ebe3d38b5b042a1dbc04a809100ba016c76a8b5f10720ebc7598b3a817b075405e8128875f141c5ad8773075d24a600489a7124f2a5c4934773812e02443f985430ae50ebe76c8b5b042a025404883af04963ad21d7c215012a02441d783c91db50ebe5a582150ee6197c3b888af150e25044ea8a31075e03bc59780f501ee2d4c545893914f629344f98ae91546021c1d384751dba10342098b371686087c113847716d63b7c77184b11b4a21c42f180710d22256c5a389290a1a33aa6d2c83f10da36944774ee390e621e425d88430b2a3b860ec8cdd99ba01c276fc475088612b4257887316ce20fc46e88ef0d7e1bd439c4edd812a024476dc7f305810ebe5a5865f0c7e1bd45b583af07920eaa1d7c09501220adc16087b711de11d41d74ed98cbe1dc44578a871282) (ReplayFast.packedGroup 6 0x3d7e049809107920fbc0ac8b2e9ebb2284451884f104e3d665ad87cd16ad3ba67ac8b47169624ec5b186450dea1afc7ae8b2f1dd22d2c3318095012222bc45987c907920fa41f88b3716663a941608b5b047a3bcc5ab4ee98cc602540498a871512250449b8a31144e3d2430b8b3b01822cdc1f984e508fe2cfa74dcf59168e2d2c49d8b630cc6191437a86bf00ee01cc5a987271dd22d0c7ae8b2f1d3622cc5438a89128224dc5188a271e92185c59d80c11c622cda74dc09501260f241ee8e9a9ebb198c04b8093012205640a983c90166185c5128a27128224dc5188a890c7a22d429587c90aed3ba6331809301223ba27accb47169624ec5b186630c8a1bd435f8093012201dc039805d00b21d0c5a987270de623dc5a18ee99c2e2cbc0ac8153079202cc6c54e1787de076c459873914b3385c545493b80ee01cc02e805912761d0c39388f10de524ee462864516962d1c37a86bf0126024402c8aa71dd21d0c7ac893b165e054c07080191182025c048807715da017455387fb0a521fbc2a6857092773d6459b86650182185c5128a2b128224ec5188a591e922cec2018b33118218f43e4852b012e02443fd857116ae141c11287789eb3384c208840f16762cbc59980ef0cca18fc5188a37128224ec5128a651eb223027adc33f05293d663e4809701221fbc5ad82550c2a1ea47abc5071ea13ba63228f4d168e2d2c37a86bf00ee01cc02e805916a61c9c379866111e23ba459b8e130822102c59d8b2f1686292607781db0c7e28c44a08a490e713ba64608b470cc20f24049809100b22a9c1bb8ee9165e054c20c80b301c2028c5998617115628b449e89d106fe0df4112844316ae1dfc46b4ee98cc2030430b8a25144e250449b8a31149618fc0778b3b07fe2d0c679c1db0e7119165a58b470dea1afc03b807315da017402c80e51dd22d4c39386f30cc233cc5b188f11eae231459b864507922cbc08b80c107fe185c5a18a2703b624dc4be812899e72d2c33080e5012e024c0488cf30c7e02cc5188f5912822cdc5128a870182185459785071eb53ba60728b4716961bd435f809301221d0c7ab8b371eba2d8c331863f19e628c405980c112822cbc5438ee902b53d765a386bf0dea1d0c7ab8b3701ca2d2c3228b2f0cca030467946458126024402c8aa70c8a03fc20280e102b519160728b4b012e024c048807315da01745538b3b0232005c00c809f014e02a40ad83c91eba277449e8a390c8a14ac2bb87fb0a5215c27aec07500b60ea423a8f47167d3d5e049809100e62bb47ab8f5916c6384c08b841102b53d660728b4b012e024c048807315da198c31f8a311282289454386150a0e3d6408b8f5b9eb6056a7acc5071696198c7ac801901fe2cbc04b809100ee2bb42bc85710f92153474f88b49eb70f2445a87c90af13d66049809100e62bb4089811907ee056a7abc0e5169601cc57680b3013e04647098b630cc633ca7aacd55150d3d4e31e8f518a5615c26c5cd8b0c2d3d3e05980c107362cda7a6c69f169d3d2e05781789e9303bc31f4f4785a611027a2c093012201cc576815302b60edc05581189e87016455380a501c13d060778f3f928228c431f4f359e6a0df279ec8c5097a01d403984591c26127a796c121129e3cb43bb8a531282297c5b58d750ede025c04a809100ba2a9c47c8ecf11422d6c41f87a30a561a3c34d8573168e2cbc29484f7018213e459b8edb11553cb640c8f2d16bd3cee207840b16662d0c79cc33f10e5253e5b5894f16cd3c56381875c929f04844a78777103220045af494f90023c5445c805b0ede017441c88d50e56253c35f8a59127628ac45f88b913f21dbc03b807500ba016c02c8aa70c1a1bac3f788071d46218459b88e71db60e7434f82431d33081c4554d7582421dbc32f805d00b61a3c5a38d751d3222e44008b5f107220643bb8a59127628ac30b86bf11aa2d9a74ccb6b1e6e2dac6ba868f168e04843b7865f012e0254048805d00b63a643bb8a5314b2250449d8a5f1456185c30c86bf0a0e2d9c2b9852b11aa20e476788a116b620fc3d14d758d362cbc090876f0f922dac6ba86f51e7623e476788c311d62d6c1e484750f9e2ccc201840f16762cdc0778f389e771f245b58d750dea1a6c597812116be1f643e58b3316b63a0c59d80ef1e6e230c47583c9081e11d459b8f3986fe36b41d44f3791e22d9a741c0950122100c7414d758f922dac34d8b2f02421dbc32f8d7516be23e476788c316b60f243e78b330806103c59d8b3701de0dfc31f8f359aaa27226bac65f0d1e2d1c5b581210ede017402d886710722d9c59f88f111ae235422c84430d7e2cdc30b8d7507013cce30481769e6320fc4734f2f88060f0a796ce99120a2d9a4fcc9f9165e1a6c5b1812113f22cbc34880b316ce1dbc32f8f2d0f921f5c3e68b5f1da62d6a796cb47115e2a2449b8a2714aa185c3bb86bf102e20645af8f2b9dfa2daa794c44311b927e64fc8b669e4f103c4614f2383a21cf2752c09501220f241ee8ea49e331dbc7718ef18f921f5c3e68ef09dc7392c3bb49f99e3227e408d81210ede197c5b58ee316c63c8c47b88f316862d7c1f787d7116e3c9668d87769e47046c4fc807500b6016455388d90c4e038c06e801706d20284169843f167d3b8e02e805b00b22a9c47888d711b220e431380e301ba)) (q (ReplayFast.packedGroup 6 0x3a4e04980911ad62d0c70b8e9a9ad7025404988f71d2531861e48d6b18c13cee295854319a62d6a630c70916a6324c5af86bf0c8a016402e87130dde27bc5b186f5012e024c04886770af215dc28385250c5214ac329854316ae054c5ad8c6119162cbc5438a89151619cc4a089371272297c52a8a4d0f461dd443487349ad7191433b870919262d7c322805900ba1c4c37789ef16c60f243e488b1151224dc52a8097012235ac2b885070a4a36945ab4d6b96c60f243e488b1150e250452f852b0a862d6c3e48b5f19a721043d149ef91e219e44608f6511e219e4460870916a63db47b18b5b11e223043e488c507922d7c4f78b37044a3cec4748d6b16860cfc66987a7167535ae1e488f107fe12f459d88d704aa205c7c68d6b1d5d3cee03b807510c1334e12a829119a63e324f7c76f11e223043e488c507922d7c6f383f91c1e2cbc59d8b4303b6095419f8f3d11d220fc3d28a5f128227bc53b84bb1e76110c40b88d69e7b23c402e805b1e7a20e446b4f9190323aba7c7c4751f173e2c4394f8d93aa297c1d387a508ea3e2e41f88e89e3303441cf4e47812602441e483d707de2cec59781070cf60562649c05900ba1c2438986ef0c8a2d4c37a86bf012e02544798f191146227c41f884f1c8e324c5ad4f89820e36ca649cb43192620045b14c938f9217e470b8b2f0cf6201459983ed11622a1c4a08a5f0f4a1e8c12a852b19262cea7c0cb5b0fd634d27bfc0d7165d3c66322805900ba1c2438986ef102e209c5ab8f7f16c63c645a986f50d7e025c04980911c8e2d0c7c08e17165e3e1e0ac815b0ca618a42b84e178ce6385a78cc65f02423c627c0c3c91c8e016402e87090e261bbc4138b571efe2d8c479864516a6025c0488f811ef234d441f8b5b0f9a22c4543894114be1e8c7c2c52b0aed3e061e48b4316c6205c2fc87c910f622c44748a8715122a2c4a089371272297c52a89f30eee1dd428386311f0220147c1c41d01ae108a7c0c4750f920f241db83b10cb222ac29587b116b61ea44028b33044a0a0459b84b907ee076c5974f7f80b2017438487130dde23cc32286791c053df649e88aa9d5f08943bb4e4780ba1c4c02c87090dde23cc723871300b2017438486ef11e6025404988e51d5e138a322c05d00b219145b587090e261baa7bdc66d115d3de604b80951142233444e4f77812e02544828f758fd222827b9c8011b5d3dc640b87749edf150c5ad4d3f9a7e01c27b6c0970122150c3f786830aed3dae3368c7c9ed303041bf4f6784aa1e927b2c8071665276654689d89ec71fec5ab4a63951a298a7a6c7ef11813a5633880c11d2a22d2782c09501260f241eb8d3316853a6e5978d3d820e0562682c67107de22ca3d7c095012634f2322cb6b00ba016432286f30e061bc2322c07300ee191439086a1168e2d2c5a986611d363d3437a86bf15da2a9c3d788a71e0a2d8c34e8f631eca0d8c1b4801d02323414459836316760254049809107920f5c0a88b43071a23dc2734f6596c6229c33086f50d7e2bb45538b371eca2cec1b7801d1a0a39344598b43079223dc7644f65966e2d8c45386610dea1afc5768aa707a222cc6828ce3167d34165438a89128224dc5188a271a0a18f27b1c371167d3c1635f8f04929f253c5ab4f058d363c127acc05b154e08141204f05968e2d2c5a98661165e3c1476d8b369e0b3a8c512894114623d2459d8ee986d62cfa75eca3914a22772491c7fb11851ebe7a688ab00e601dc32287210d463a6c37a86bf012a024c5768aa7124623dc3d78ebd0eca1d9c00e8f050d3a3ba47abc14b027e02c2782c07315da01645538f05082e102c1ff811701c602c2782c8f7012a024c774ce9109c93af63228e9b16ae3af4774894f16c53ba65a38b4b0c8a2d4c3308ebd0f923a6c456869d16ae2d6c47b8093012227e4090893d1dd205441e4841307fa22cc5998b3b150e2a2412a8941126e297c52a87a510161dda774c095012601cc576813f1d26046249ec01700321db23d7c8f711561d8c49e87af1c8f3a44474493d91ee017402d8ecf10723abc46b492391562d2c5a3807315da2d0c4918b6311e224f43b1893b16ae27e46ba80b1129e230c09f8b2f022e03041fc8b36929f1f244a7493d968e2d2c5a9866100ee2bb449e87650a9a025c048869b0ff62cbc2b981db0a0e18544fbce47144d24f65a38b4b0cc21a6c75e8b2f117e201c40081db16662d7c1f5833f0e72292c5278937127a289c4fb86170976110c7a74ebd812e02444a68c8989fe13e42b9494d812e024403b8aed00ba2a9c2a685290ae5249647887c90f9e230c5998419081e35d459780c1166d248e5a18b4716962d4c3308095012222b434e89231c9a22cc4578b3707920fb41eb87c916662cec16082bf047a09b47ac4923968622b433080970126024403a8aed00b601645538a8715122a2c4a08937127228c45138a55149a18fc31e86170c2a1cd439c80e5013614ac059850709d616540ec80b10ae605443e4893b12460b4c00e876516ae3bb43bb8ebd102e090c4048f131e0a11b420e84950881248e5748aa3010e07dc3b3800916ae248c77689250eee2534410805692772bb45538769191119165a38b4b0dea1afc04b80910e82191449d8ee916c62d0c3318f5f11662a1c5448941126e28c4513863d1eae18527b0c5070ae1) (q (ReplayFast.packedGroup 6 0x253c03a807710c232ec5b5494f969e2d9c3698b47070e2d6c3268fb116ae3f144a78925924a3cb27e2cb67070e20047e7494f96ce20044a74fa7867e21e27bcc09701223d427a7c7cb0ee93c461b583c69e072a9c5768f029da71a3c7e24a29951a28a21c3c7ef070e253c5b34ce786d622aa4a7ca2d11810e1e3268b4f0c8a025c0488aa700ba0e1c45288a71ffa1da43b18b5713f2253c67386d3168e14a46ba8ed31e223de42b94ed3969e1b4c5a380930122234445e81511e9e2cba4a7c3870ec6253a673c05900ba339a52bca8d14ad0e1e02e838700b2339e34a868f0de50e1e7ff83871f623b4a1c3c387145b23c45b543878c8a19345a786d3168e3ffc7888b5711860f245538aed145a0fe42088b3b1f4e1e541c3823719ce22aa7d3cb2f0c9a03bc5a786d3168e197c03a80770d7e141c2a786150f7e28944318a9b1fee3a8e4ea83a8945b1afc322864d169e1b4c5a38fff1e222d5c46183c90cbe01d403b8b370d362cbc0608ea3145a29444e88ff90f2a153c3e187bf10c623ac23a83b51f4e2cea7fcc21506fd3c46461805b00ba1dbc6ba883911ae3fe459b80c11e213fe603a807307f211647d5849f1ff13ffe3f1894e9ffb01dc02e8fdd127519365a5864d16c61a0c03a8b670c9a2d8c5b588f1169e2d2c322860100ee239c32a88c10f6a2004430497f951a25fa7f7cfef1ab213ec35e4fed91fa23127f4c33f09713f1e33b8fc69f0f2d4c3648b468c9b2d2c3268b6a9a67025404983c907ae0f445a18b37121a34ca4efc9fb13bd3de63d887bb1ef119363268b5f169e1804322807300ee01745b386cd0da623cc7ae8fdb16a62d1c47588e716b620fc7bd8a8f14fe29943d1852b0caa19747ee8f87092a0eec72e88ab0a0616227c3c07315da1a140884f3b8f9a2d5c33b8fc29a132cbc0838b3a8c9b3cec33b864d169e3fa43668b53168e3cec32f88670c02191403a807300ee01747f68f8715122a6452a8ffd16d6342400c8f630b12127c72e88f711ce1eec4304d09954e2bb449d8b5b0fa234227fecf3b0cbe2d1c5a78fe90d9a2d4c7f68f8715122a6452a88670c8a2dac4778fb916ae3fee3eb8eec9f0f22bc7b587d71f0d3fde23a8ff5167d3fb65a786011fda3fdc4554ff991d62daa7fbc645169e180432e864d1e7601cc57686851d0d3fd6322893711d53fb62a18fec9fe701cc02c8ff1815a05da7f6c64d169e3fa43668b53168e3cec300864516b63dac5478a7f14ca22ac5ad87d10a5622b4342855b1676025404887a90f46092c12a883f16662dac15f82bb11ce23dc1c3841e8c9b1afc3228b4f0c023cec5a38fe90d9a2d4c7f68b5b1ed62a2454c8a55151e29fc5328a8b151a27cc5268feb16b61f445538aed0c9a19740868d099dda3422326c8a716b6197c295864d0f521e8c125868507860f1c5b58b2f079211d47cc8b4303b61cfc43684b89ab32a9c5768d589fdf01cc02c836b06de05da7f6cb4f0c0219142a1865d021a24ec7f5cee911553fa679d805900ba19f43794fe78ec63f8a7f2c0190a92044432e4fe386c622aa79dcf3b16cd3f865538aed1e0622aa7efc41309b93dbe053843a9e7719145a786010d9a2d4c3698b471ede3dec5478a7f14ca3cec32a4fdd8032029c78b4fdb91e6213c4734fd98c7a1e8c7ebcd0f146d3f5604b809115da01dc2bb85790a2e15327e9c5070af13f461ba88aa93eb3ef44fa4fcf80ea01dc4328f789f9b1fbc4634e858fe63a127e5c153165d3f2613387c09f8f17e46564fc58ff63eea7e1c7c91f753f063c188aa9edf025c04887c90fa23dbc2bb4fbf8a5618f27deca7f14f93eee2928097012215e27dcc07500ee1d8c4304fb7915e3ed66fa86149f671f943c84fb1904e025c04a89050fea228a7d7c5f90ca93eb63b1823d0fce1e526b9ca2d1ae60df27d5c0950126102c6994fa9802e006c3054fa781de030430b83a9197e28927d2c3a91a2e0e9a782c3c91d923c1459b495d92ba01c27d1c7e10f211ebe1f783dd07d22d0c59d87af166d3e8605980e502a13e7e45f84e49f3b209c7894f5d812e02543e48f5c9f371ffc5994a5983b61ce452c88b69d4b0fc47528b329f3323dc72c4f8d8e7e293e5288a4e9f0f3e1c5ad4d099a122d5a49bcf37126d3b2e28b8630926f3b2c49b4eed9dda3cf640c8776926f3e34322807500e6016c02c88ef126e10e421d8f3d02f2005c1694f3d8d4e05d479e88aa926f24dc7cbc8f516cd24de5b1837306e219144778f8d00ea01cc02d805916a62d9c466893702f23e4e169843c926f0d9459b836b16760f441b88aed154e338c45488a716be01dc03a805b0da62d1c33688b3151224dc52a886105a610f43548f9316ae36942838f958a7a14127c9c5190f221ed42824f8d91a22d9a7c3c76316ad3d8e00c81751e2d3cf603b80751276218274dc2d30871250604980910d1e10444a04e938d1e2312678c8fd012a024c24583ff09c924e6348815a8c8b2d9c49c864500ee01cc36986dd0e4129de54d8a7699270d9421d4c61887610f44f7c37105a5250606b815a92732dac649805900ba1c2438986ef16a6191437a86bf012a024c4f78b630cee31847498b3b1d362cbc70b867307ba2d0c47b84e709ca110c2318475166e22cc5438a891516250449b893913aa272c526873919e20df274dc6450cee025c04980911f0d) (ReplayFast.packedGroup 6 0x411e26f90630581280e54b8a02a08701245618c5f2086411a828c45311ad260e604903d05462f1482b906f16ee260c1988357181a4144607866b07ba424445a5051a07a36524c1c2a3178a415c8378b7701de40f426f84e5088611340e58bad079e3654607866b116a2a245438a9115322a6c52889cb13aa260c1bd83ab20ee0854828506f981240f482b863720de0cc41ab834b181a23246079045208e22bc848ca8f14fe29f460988e9107e419a822d03d160e2d1c8228c12a0871a5c0f5815b20861382464c8070d362322837c049207a0a8c5e290570c6e12ac5a28b0509be1394221844d089e07845d690912126303c82383d1115e2a245478a87153229fc54d89cb14ca27541bd821505820adc3f988050496302c60683ab074e03dc83787a4a127201c566509180922c1c5618119002e091c16082b70fe609f4195908f91d2304a846c203048d422e0248150a1130c8c169508785e20b4a7c2c24b21061ffc5838b45160a2b0c15e82311f0a302c3e1853d19c63a6a7c2d08710ee1e8c2f08f84a10f41bc3d081b10c85421610582090871420e45387671d354206024869b02b136b616082bf042a092c1bd8dad075541fe35f8738a0fb03bc5bb507b84d6175c431507988a6304283bc04300922ddc07783dd0259410e04f9042a0eb0bc421c507384b61e92838c5f10eb141be423884900e2367c23d506d8b5220ea835d049087541a61258cd4a0cf2064439506586ca10e281ed03d1825418e2219061842a0dea82fc683118d417628c8790a0b708f46d05057a0ae304a7b7c3731edd416629d8654a0af300c81e905591d61c4c60250538e2623ba828c24b056d413e30088aaa09b23f4609504b8a56326281fc5f503d240fa824c1b5031a07ba823cc0f1806197c62f866b16ee012472b4c998bc215c253bc7fd11850a8e5a38b0707f637741b583bf04d20a8c6078c991825297e53b8a5ea083201c4644c9991fa4112151c3fb06d60efc13282691bba2c1c5a38ac3115a410432f8c991806317c3358b7701fe012480781eb003a056c04285390bda15dc15184dd2087113422880e09933197c5838b4715863264083810f021a2ddc042801d0ce6151460387070ca941068208c03160e2d1c1fd836b077e09a46ee810f010a2b0c132810d003a151464c826d1816410c3e68c090eca146428285871809410e1fd836b077e09b46058b072082300c5a382691bba043c042824b115e2a3c53f8a6518261c6c821504591d223ac2ee81c50109410660983fb06d60efc13682691bba2c1c5a390410f9231c4480835709ca396c0db8084a083304c1fd836b077e09b4605824b1bba03944578a8f150e29fc54d8a6514624104821c8ef107e1e92820c6f50c7d40fe41b88a282d305a421d4f7d8a461e42720c44d09b920de4158e40906b20d40348836815f02bc7be503d91ee304281dc9c314172a54505503984da0efa81bc7d91e7140d613983c6a067019c0328838a06317ec36988d91d1640be35983010322348c035502d8ec640ae2a087c28947070c0e38d148943128c03f84a09bfb37f45184f1f8ed63c7a7a5c36b115610e421f84931e9540a62498c96a04f0c9c16950259a320dea811c6e70dca01aa810c6e10dc601aa80fc6f70e7a40762dd863ca037134425f83bea033019c034846ca02f23e446050158cc21852809c7cd116235943d45011873a0e640cd80dca01f122408183c0a01b00bc3ca500b91f23dca804c8031e4d401e11887929c3300fc70c500590ae125c4745003805600bc31850018fea1e627ffce1b06f93ff62fc86790c5d3fde1128ff71d5d3fe659180848a031adc35c85010b11256654a89589fef35b41bd4fe989ea16227e7c68f185933ae3d189b30ee92a2e015819b1c112956015802f0c65289e08e8b66823f23bc4738485124104761c38b6316ae19146758b5b023a1f5c776411d8c8a0e1c5b18b4f0d9a2d4c5ad864d0da62d1c31b8c5f012e024435f8f7b1f6e29545448a8b150e141c597869d15322a3454d85710af2289c4f98a310a561ed43f987eb0c2e19045998b5f023a03bc08f8b3b16d63e644778b4308ea3fa2776cb6b1fb62d7a52acb5b0c9a2d3c3698b470c6e0e1c3668c5f16a62d8c04b809301221afc7bd8fb715122a1c2838a99153629545138a310c2e02cc5b58eed0ae2054c2958fce9f8b0884782c44506f53bb61c38b630c8a3f6c7764ceb8c9a2d3c3698b470c6e0e1c3668c5f16a62d8c5ab864515d2021c55186bf0f9a3f1434e811b19d63bcc7db8a89151e2a1c2868a9914fe2a6c5138a651462185c3d18d450f52190431e83151a2e026c37c807101f2257c53a897899d719342958b4f0da60e1c31b86cd0d7e19145b18c5f1f8a2d5c3e68b47012e02540488ef31f6e2a245478507153229fc2b98a5514ca2dac78288f3100a04845998777102e227c41f87a504aa2cec67588ea9e0b1afc3268387169e1b34369863718be19145b18fc516ae1f347798a8915322954776ceed16bd35ae47b83c91e0a35ac59d4fef8c2a35ec3bc4fc596ae2d1c7e28b6a9f9f03943204fc58f9a1e6c31b8ae9012e0244043807300b22bb455180771de63edc5478a870a0e143453f8a9b1ef2299451885711a8a1ea4320854d0496039468b80190c0e13ec59d86bd1fde05dc4a7c495078d0e1e322838716ce))))) (q (q (q (ReplayFast.packedGroup 6 0x7251ecb23003928e6595801c94372bdc00e4a1795e20072508cb1b003927fe58b801c93fb2bcc00e49fb95fe00724f6cb0f00392706576801c937f2bac00e407b80f6007203cc07900390106020801c807f00fc00e403b80760072018c031003926e654e801c80fb01f400e403d807a007202bc9ed00ad00264f68008934727b44d1494b93da252a038ca4500e126de5228a10929329144a4495394ea254a499ca75126524b653a892c92572a14495499f950a267a4bbca8512ed25c65428970928f2a144a349a5952e28f24ceca97142d266654b89b8932f2a5c4ce496f952e25ba4c7ca95136d263654a89a492e72a544b94961951a2582278ca9909e107fe54c81fe813b2a6404e496593f625924afc9fb12bd26164fd898492d329444b441b394a206ca0c5ca510315255e528895692d7294451c431994fe0c622d0ca1b0b4113c64fe84f092d327fc278431993820c624b3c9bf063107fe4cb81fe92cb26640ff41b3931e06ca0c5c98d031502764b2809c92c3259c04e495f92d602724abc969013901c64b0807092a7257c038405792ae015a4a8c95100ad24ce4a98056801324cc004492d925a0022495c92b001133061ee8cc09ce300547384d17806a345a686c0371a1902be05680ae9fbb18247ee4e9587d23a527f2c0151fc93d8e3048f629ceb010473a4e65921a3992636c8ad18d902f61f080bc87730db41dc4e6b812a39aa6f1c4951bc5232620c88c8a0530104814502d8fca40b281ac36d2069420620c9080a01f0ff48074de186ca3782757c7cf1d5d3d764798f5c9cfb1dac73e4e7f8ed639fa764c3c91d9139363338e4c994f010465340fb806a03ea1a1c08d0685077604581dc83bf022c0ef4341811a0d02114c025045108ae012822a81f300d407c4261806e098212fc03704bd14d601c85348a6f00e429b4513804e144a677c02719dd144601385108bcf023c2f34ca58ed63292022c021008917a604785e8808f008402340c58046031282fc7fb20bd4236178908ca13b242482850978816368282dc095212d3eae203905a9d0f24247d54e838fe23a0a737c02f1cdd17de01e8e868a9b01042a64361812e17da06dc02b01b5037e01580de81bb00ac06e40e1805603821adc09506b50d6604a835886bf02541af4307812a0d820f6c09303d907ce04981f2809700ec02541f5812607d216ec2dd060d07be04981ee992f010464b4111807a0442089c03d0225045e01e8116822b00f408a427b807e09ea13bc03f04ed046601e811881c700ac071435d812a0d72124c02d049107c604981f084fb00fc13e4279807e09e2294c02f0a51091e0168246848700b41214245805a0912120c02d0481412604990489fd316947f44e8d805e3a32751c7fd118d330633580ef19812a6e54d8ea2a13708bc11c82d2a13319ac7a4509785de0d7284ac36b2071424e0ed83e1096d42460cf86f320f301a42394cc1998222ca826c5eb0ae140f62298f1c9f17152c3e34ce38bba173c450416982d212146094cd9809215da151c6010ca905a683c81688543176c431416995862d1c58382a30f92338c0b4903d2122413466c8dc3181e0d5c60687d718120a841a5902d10c533661a58859010a23ac66c81c11f160dc421d504d968e05a481e8ce3160e138c609885b209942465a38169207a338c58384df09c20d2c609904d90b202140dd88eaa07f0a742b94f858cfa1952532c04902b505a683c8a651816338c15187c9160e2d1c561904d181e31c43e683571812138c81f84df08263e1445384df0826138c8248f85087a0dc4193905702d1413620a84df06ae4242532c2a3209a303c5328c7082d31e443c981690a4608ec0355091981a0a8c6058c710f96303c604908f882a29da671d03d211d05a63c887930a3208c467181690039273654689cc94df2a6453750778a3214127c5c5410a7a3e2a837c5230f3141ae0e0843a92b32564038505785ea0b4a82ac70911d5411e2f0873ca0870c5c18a83a69f1702146718f8b0875255602b8a4512a93e2e0b7801c9b5b226c2d788a094630e9409442ab849603941d542a385462f1415583c9082a104c6078b77207a28c46094cd986960d4415087c3114e1dac74d4a3199b219ac45a8a87153628c46d64d9f9b3e01c2493c92700113e1683584e2940f29145034dad91d61bd47a44cd9a0aa300a53ec34100ae33644e24a659202304a502c0570a2225444e5ca851409260e1858309074d0aae6d68357181a0d4419882a3178a260c82d8bad20862ddc1e787ff207a415c5a38ac314ee303c33588b5151e29fc53e89cb0556411c0e584e108a201ac29187991826205c7c549d5907e21ca4e5d04316ee415c4c1903d14ee303c33582a3178a416c5d683cf116a03bc5448a9913961ffc5438a9b13aa0eac12582bd042a0dec22184e1075228c45478a7f14ca29f46d68357181a0d441a583310956304c5bb8a77181e19ac31b88eb1f0a1d2c34e4dad85462f144c1905b175a410c5bb83cf20ae03bc3ff903d09be139422181cb1b5a411c53b8c0ea0c701fc16950478cd622d47039076a08b110c21c5043958640f402482a3178a260c82d8bad0ffe415c31b8b07168e29dc607904307a222d45448a991396411c1a58351208a418c0f281e100d6021429185eb0ae6176c847506389c2422c22180b306f9) (ReplayFast.packedGroup 6 0x17942ce8870a3c707640c38738a3c314948ed51df816618ca8eec5071b49476e2fc86770c5533f610a8cfca3b317ec369862ea3af17ec3698c6aa3ab19dc3174995932a077a8e9c69b1b6147463fd8792a39f17ec61846b59a2a3ff404f86b4a39b023c86a51cb8d761adc89d862a9f9b1a6c7e651c98b9a0d828e3d0af0d75471640d8cda9b7b1a3c63546b58cf217ec7fe862b2366036c27986b500ce36f28ded1bd0d65470e304836f115547063f08763104e1e4a871c7390e6a06940ee85e521c546b63b191aca37f46cc35d51bd83821aea8ddc1dd132b254c4ca51b99fd21aea8dbc73d0b2e1ce28dac5b90b1146ce0c780a101b546c60c780a102ee46be27a85a5010216228d6c7e51c3d46ae756881b066946a6300911ea34f19cc4594cc38faa095466188b0a34b2cdc00880150026286a8d1c667184546862928e66a33f06640ad519d83621bdc650519b8f9e1de28ccc01313f9465e0098a3ca32b19cc74e519392e603e204dc09b0c7d048e0118021024604aa8c8c5250f31463e0838156a31b1fec3ca518b8c021a1c88f51898176185a8c3c5c70c79457e4ac915f194144f636988d511b217ec89e902ea30b143c66e5183817e04ba8c0c6bf088623628bfc8d911ae20cc672517d8cda256465091351b161854287850d1d5a02e4493517b8fd6387a8bcc66d12b2328489a8d8b017e02dc8afcead22be249a8bbd135225945d64ac8ca112ba24ac756913522bd45ce07a8ccea2e3030c05d8ead12a2333c4a3824f052700cc1494dc98d3637228b7cd730c2d45b61b6836f147145ae0838ded8d0a37b28b4c089011a0a5a8b3c30d062a0a428b1c66d11662a246b89162a2cb25646508ead226a143c30d516392b225746508ead226a457c49591618176362a8afc5090c294576300810722b71a1432b51598cda22ca8abc0bb0c31455636c8e60a2a72b1c5559137882e44da8a8c69b1e99453e3418578866b21cc438833521a945362e984fb0b11452e0e984b6a293030c1be51478376138a8a2c015002200fa88ac7c10f2a1e441009114a2871494319514190461794438513f9fd218ca89ec4671b12348c2d986bb227a18ca817c8d911aa40bc35b513b8baa3fa2818c6d311b2235418085fb14aa40c489d819b00d6348c35d913d814242ba89dc5fb0da61a3c31751398fca399a89bc687118944d636186c119b535b66b6837ea26703046bb912ca263080c3cb512f8fc6399a896c66f1d4144ae33c88c0a2532d6458c8cdca24f333c5008510a24b200462a51238d7e1cd2890c5f90cf6447e0838656a23b094c1278ca2a23725645005119842a1e6288bc7950f22445617f8240a227209c44c5111867e12d2887c107078144365058a00a2170cfc5784dcb9b962a1a884ca4f0e69441e30c837f0a0e08547335105833e1baa881c7630fc61efa880c5fd0a3e141287fc81d19b543f63b18e32a1f71fa446150f98d2643de20288c4a1db1a4c87650f5811e022c39e4d4d880a3532879cb4f002a004400989eca1e3144c004c009141143be4ef83a6a1db105c46250eb880a230a874c7cf21cf208457150e59a4614142d985b111a9438e4998994a1c300e42e085370012284a86fc6c10a1e185286ed0dd07da0f8c5c550dd97220f9c5d550dba1b60f6c1f38ba6a1b72e2c1e88b8ca1b31c6c38e8014a1af173c2ec8576a1ab17942f18cdca1a715842b3889ca1a30364230839aa19f03bc32150cda19a2e341f88b70a19b0f741ed8b6ca19707040bc50c9988e1f6c5d250c7837607ba862c83700d6430e2938796a1830c9c1958212a17f09c43e350bd8fee1e4285dc7eb0f7d42e603c807d0e4142de020803d0cb142d60e28116a167076c39d50b18bb21532857c1c102ed42b64fc8b56a1571dd44ff500d805a4032784cba5189e3c245eb50a980fe1c9a391c02d00560e7238fc72301021c7a853c07d00f21c9a852c1c50225428e31f8ebd9d7a0eaa850c5210ae1427e28b857096272c6c589508d838a046282dc7690f7d3fde3ec87dd18853f961b388ab040e0e6273bc39b07420d9c1214e719ce22e341ea8b6c9ce30fac1e98b709bff17ec317862b01b23fa40bb86ba9bd3002c0068374965730cc3398b7e964f2dec0778bc896372c6c60b866b16f92c8e318819d0c552c7e1b485ff11552c6e333867316f12c5e522866715192bee00b836915f52c4e61c8c1f0cd22e12587c375007a00fc1e24b0b80ce05da583c02d00560e82581c041007e1f1a576c20315d92bfe3ee88b095f7034457bc39d07360bf41214af38d1e3f32578c1db07d612ea576c2f104812bae6ff84b495c7088c3bb4acb8f9e3fda550c90f1ced2a763b48e709533180c7f2401d95b60072546cac715192a165618a8494ff2afc53f4a75956e29d2528cae314a129165678a44947b2b7c51e4a3995ce28e250dcab31435285e5558a1694232b5c50849ff95a627fa4fecaaf13f927ee55d89fa93db2b2c4f64a9788fe37a2042caa70109270655389c0937f2a944df403b805200ea018ca9f006126e600f89b8952b00b4846404b8636416a023c029009500ce0448032808b0224023403380660112023c033008d02165508084802b0054042401380260212008c0110109007658f801c951b2c2c00e4a85960e007253fcb03003929d657d801c94a32c9c00e4a459626)) (q (ReplayFast.packedGroup 6 0x347296ec02b0052078c0e18150a5b7126424e8de8a5274a3c94981f0a5b303940e58150a5af0d5c16052d5a4462b1a969c85710aa0212968c00f001a002c62e8cc114794ade48a8e0ea52f201c9674c5d98ba454e9548ab298bb3174007800d001629448a989051212241c94b8aab0d0e4adc966c05f005600a40ad8157020a07c294bcc5d0d06002c006800f14a2454c48389052566317494b8ac30182002c006800f14a2454c4848abf07c24b34482801d0ff6201c3f78ad313fa2844112833f06fe273c4fd8dcd06d60a4412a8ab6a59f0184014802d057a0b0418e835ca59b003c006800b14a2454c482890718ba1f2434192b2a2a731748a98daea5973e6457352c3883223128a9c7c9001600340078a5118ba1a0c3fd88070fde20044628ad313fa284400e83c9044a454c52e8eaf102e235c22192c306f62adc94c89cf04aa2afc6e692c9867e0a428a9c3c918ba4a5c5618637136a274c1bf80c11556454c2028abf156e0cfc12a8290a58b00ac014918ea5831a544604c5d801a002c0078c5d14a14aa61b28aba98bb31744838dd318ba241c96088d90886235440b88a914aa2b0c563800f001a002c1e4838514364b0c55b92c50dea4aa45698f3515561a6420c89fd15964b1e7a68ad69e6b19940608f351e91497e11287d9067e497c4f984b4a58b002c0068c5d120e4b0446c838525860dd40078d0713d94b0e1c2806100be0dac1ff846ca583317495fc00f001a002c36689eca57b056c0ab81b703e1317662e8ae6a56f22ec959c02f0052018c8e4c575239215e2958c66113ef076c4fb8ea0a53b29d41b18ab2a31b0d945594c5d958e2b3c005800d001e294462e929d0d7e017c0158029231a2aec1b2836b14362adc84692b125662b0c9528aab082e4a3c95052b391524ada958cac715760dac94e800b001a003c528918d211a23c462e88c50d1e0dac55b800d0016003c1b28a1b0d7e2b3c02f802b0052018c56186eb254a1c5c38c86a3155602140a8849703e223a422983270879463655d88f111d632ec19688a700c200bc031802d0932109c04288d710aa463441c4c5d9152003c006800b0dea2b9c4f688f1197623ac958832d18ba126421992bd0109317665d88f111d60cb44548aa700c2017c03192b3093a021462e92bd8bae1af2959c8f111d64ae465d832d2566127c95dc08110c14ae62428abaa56f1a3c80152b391f24aca95ac48511fa23aa958c8a9001e018c37a8ae711ce23ac42c885b25614ace454800f00c6323c475885710aa4ac62c48085037e1af294ec00f001a002c94e8a50a55f4624113821f255b030c955c50f0a1a332a954c8a7005e00b48c652a7867e27f2952c6611e9233a4896529da53a2b9a951c5d50d754a7e015802903c2040c0a8529d80c2017c47888d511b24a741b1836b08da3e641ff848b1aae38f4474887b0bba4a7c95181030276021419084e4a54700ac01483c502a20cac0f08084a53f0ffc030805f0016429486383c509ca201c195835aa53b23c446c8ac7159e22a452a8ac30cc2017c007800d00162adc94c8abf253e2aec21388eb211a4a3c9518a1701de076c7a4929d14754a8e015802925431a6c0a9529f91e2236494c88a9001e003400586f5197623ac4f68427065a1adc0df849ea53b0f54007800d0016261409480c125372acc1b289faa5330034005846308a60dd294bc8a90cf2400a94ac1f503da1d2c949c1b911d54a460a8928f837607c2946c3f111654a2e1138776a513019c032883ca50f19047eb87a8a50b20042bc528389fa17342a64ca38a6214cc651528188d211ac0354d2991ae2354234846b1a5137be46b88d50f26067c6f7527f88b61174811806b0b66235293ed0310da6236446a845b08ba16cc035527b8cca3b1293cc665018235cc30c527789e6153293ac193087d49ce3328ea0a4e30bd421f4ced99da275a937c43b05e61102936c8711abe22c20fec30f03fa0b22935cc93087e0c9482b5269847a1e4a933c33f0fba21da932d03724c7382c53c52618752491423c8958a4bf295c3bb525d837607b292dc495087149662c98510a4af2d4c00980111489332610f8cc8a4ab1274089525387f20efa928c03919b6491a927c4091b41493638d924b90b223ba924c1bd0221491e2e281b1194149161d483130755490e05a837c9a4b434469252418ffe48fe0248574a47b1f6c458523b8026005401e523983d6056a91bc02b005e18d291ac68b1c7948ce283862aa463149c7d1522f8bea1d82916c35509c548ae48588d8a4531b743648c2ea44f19c40608e9d244b34641be52238cc618fa910c7d71735487e31f8f55116548764c28a3aa3e3245471e460f8176183c8f84e8f87c23a3a90dc30108d948662fd86c90c5d485e3ec8f90a42b1b8c46c52138e161c1c8a252118a0e483e0598618a41b3ef4438520b811e023443b52078126025c326875c9b8f20c46e35169a2d208945aa5203a40e480a904c02b005e2b0c36e8634a40f024c04b86450ec148162fc862ea407024c04b875ea40300e401a8640a3ff1b3437f875aa3fb015c51151fb90321dd28fcc3e707be2ff28fbc81711b947d634486c90bf631aa656c67d195947ce330863ca3e303e431f51ef8d7e3ca28f6c3eb03b612e28f5c24f0f490cee19d91e9903a21ca87ec7e521f9479e4a38950a3cb) (ReplayFast.packedGroup 6 0x317451e8a5925b64c045618aa5003e37a489a8a87197e2c1c1d48a93127e4c3c80692a9003a2a7c0d7872f194212dc2e4844323ee49b283fc00f001a002c62e8a3d14b24b6c5488a4f26022b0c97b8de9150e32fc58383a901ca0e9c5448e0d1ae2255c80692a9003a229c5528a9f005e00ac014801f005a1cfc39a81cb0352076c0ec8aab02a24a744c1833f09662abc2068a1b06f607e48af85c90dee49b407d881720fe25d294ec00f001a002c52c92db150e32fc5478fbd201a4aa400e88a7154a2a7c017801f005a21dc43c90430b92205c650907f8f2e336c4118ad29bd32c1c007800d0016296496d8a93127e4aa400e833d263212d2583cb07261e003c006800b115200bc0158de9150a4bfc3194de995ce4c3c1d8847511d623dc55f8477154a2a7c23c800f001a002c954801d11ea2b3c2f18ca113f60d9450d92f711de20fc62e8a3d14b24b6c5478fbd1512383480688a7005e007c0168de910e6205c3cb8ad3104a435489a80c31b1537a6007800d00164aa400e8aa5153e007c19e84ad22924352583cae7261e0ec423a88eb11ea2b3c97b88f7157e23bc41f800f001a002c52c92db1522293c5478fbd201a4aa400e8877160e12c435f93070e792c1e5488a4f151e3ef443b84b10e7d0ec65738a59001e003400592a9003a229c017802d0762205c3cb881915a529661d1930f001e00340058c5d147a0f2494e83d114fe2acc94c8b068763003c006800b07464c3c80692a9003a2a9454f801f25b62a3c5438a931f7a32fc49f931120fe11d447283a907622afc6f4931310e621e425c84b50b7e069422181812632256446c91cd13221afc52c81de9bd30e8c47283b1157e003c006800b25b62a1c65f8475074e092c98792a9003a018402f8029005a0cc419f8aaf056e37a435f92d111b137a6014802d001e00340058c5d147a4b6c5438cbf08ea0e9c12583312552007419f8aaf056e0cf44c183a9038e2a4452786f507462964555840d1bd2125c042870d0e362b3c58b87390e6a076498b4a598dea4034007800d0016317451e92f501de29645468709159d0ec698792eb25320ec4583507fa622003c006800b25b62a445278a8f1f7a1bd41d1930f201a4aa400e88e9107e21cc438833125da2b3c97b92f3263a29fc94c931b11b2072c83f531d801e003400592db150e32fc4c192a9003a0cf498b531ba6364c3a979d30f001e003400592f30396076453f931ba532138a979c8a9001e003400592f725e54c46007800d00164b6c5488a4f0dea4c3c45488f711ea2afc56792f726220764979c7390d7e1b0c9795311801e003400592a9003a403496d8a8f1f7a2a1c65f930f11ee2afc98988f5159e4bdc02f928f152624fc6aa8a891c1a35c4988833d10f2178c98c84bb0e6627b400580550dea0e8c4ab8aa5153e00ac014801f0e321c4c56381191e9218fc31e8aab01ee054c650895d0d2225bc5018ac30c2e185406284eb06f624ac10e8512a633003c006800b088a4a6a988c00f001a002c98889eca62f003c006800b25b62a1c65f92a9003a2a9454f801f0bc617948e68ead24c203dc54693158e2627b2989c337208621ca988d30f11ea2b3c97b800f001a002c62e8a3d25b62a445278a871aaa1bd480692a9003a22a45528a9f003e1c6438b8713010a2b1c182863f0c7a03dc86a926d0e6a171c35f8ca114aa44d4561530f801600340078a50a61b0d2c197530b8e0623aa4abc00f001a002c4ab930994ea0dac55d530390b6021297dc90f11b14bd6007800d0016317451e88a9005e00ac32f867125e9454e13484870789255e007800d0016317451e895707a2454a4abc00f001a002c4ab80e7155603d454680e511522b9c4f6871322b5255e4ab8acf26064b6c007800d0016317451e8957159e4c145618a87197e0ea423a92fb0cc62a3482a8ae6a5f72a1c65f83a908ea35544ab8acf15ce23ac82a86f525f54c16007800d001622a4017802b0c661b244f6495792ae4036007800d00164aa400e8c5d147a229c3e487d720194c0e007800d00162b9c8c6c8f514a1255e9808ac3001e003400592db150e35545488ae711524bdc98293030c7e2a344f687130d6e05744ab89fb01764632981c00f001a002c62e8a3d25b62a1c65f83a926024c1497b8ac315ce4c0c983c4750dea23bc41f800f001a002c62e8a3d2552007439689ed14a249b440b88dd1a0e27ea982d2f71586003c006800b18ba28f435f9303a2c2454a980c00f001a002c454802f005618cc52892ff8da627b297eca8d15561a0432b52db801e003400592a9003a317451e88a71162322c96d52fb8c7e2b1a97cc409160d4aa69548ae69e0b089c782529d801e00340058c5d147a0f8c1eb929ca5ef003c006800b18ba28f4454802f0056197c33692f58c622a12979ca5515094aa695492f18016003400792ef91e62942976c00f001a002c38189eca5a30e14213846c8763003c006800b11ce23a40e3847507624bac2468ab70812021450b871b25a22b1a970c61306fd4b6e3e4900da01a2b4a954cae725524bb496d92e10016003c006885511ce1c5c4f652ed8016003c00688e911d6215c42a80850e3227b2975c485091637a2974c94500654b5e014802d25ad4b9e2fa8578a5cb1f6c1128f259e4a22c2971c1c7038210f2970c085200a126c6f452df8e1a))) (q (q (ReplayFast.packedGroup 6 0x2a7c0158029003e002c4598a89150e2a4c7068cbf1aaa24fc9878f5302a6039408c934b248a0eac31f86410346110c2e2837d06f6257405d81f91352328c1304f53801e003400589fb0c5a2aac0f181cb156e403455f83cb070a018402f800d00164d3422184b708ea2b9c47a930702f211047a9902711d93d4e01780290dea1d3c7a9530791ea1b3438186b30eae23b42e89306a69b18b455581e315ce0e14030805f001a002c47a8f1d02f210ec21f849705a54d2e31b8385001e00340058119037a070c9a4c43b13f54d1e81388eea5cf00bc014880525cd4ce64998a3f0d894afe3168aab001e0034005860d2413482452851b5805600a4005815702b606dc08c462d8016003c0068a510016003c006900d157e2adc1e592bf147a46d4567862d0d7e4ce422188d911ea2b9a99cc00f001a002c9138a850d1248da316c00b001a003c8068abf156e0f2c95f8a3d0c5a2b0c33880c11b1518b68da8acf001e0034005802f005627b42fd86c90d1218b2999c5d1010946d6007800d00164afc51e8ab706ee403408d841f157e0f2c014802d0ce6076c74e8a8715222a4c65f8e05127e29448da83a70972092c19882b713fa0a1c09780c1267146d6005800d001e294499c800f001a002c95f8a3d236a19cc74e8a89263335c489651b5801600340078a51156e403455f8ae708f211dc95f8a3d07962a9454f801f00c61afc9998ac32632489c36086c3151a11144f68cdb0e2618048da8ca0a667003c006800b26694afe007800d00162944005800f001a4afc5468683266623c45735333a01a046c9995345870a017c007800d001611d44fd8ae711e223a447587130e361c749a1d0cb010a4d061938440a67f19e480152bfa57e2b3c007800d00164c6499cca85266b4c944f65319956e03bc334900d157e076c1e58aa5003e0304094897d12f635c47068cbf1aaa3a841be83a9248a18fc32086c10d86111492852bf956e403455f83cb266a2b1c077930f120e4c640608665257e3cd46b9837d0dea1afc4e88e050d2a04a40e5875aa57f4c3c95f93389ae703043328d731d414cf64838a50a677231446087fd08354ce6007800d0016110c528890711b14cde30089eca66b002c006800f266a2942999c37726654cd633f811b201a0ddc4839333918a2304403841aa01b403457346ef80be00bc01580630c6248dc2fd86eea66309dc3e351b5a36a1aca984c02f005a1f243ea9308a65f104c91c532d91664cae7aa8640a65300bc01687f90f314c9e2f4873ea64b00bc01593238da64c862fd8632a63f112449989e4a63b198c45952098016003c0068a850d1a482298dc7e71ccd400e2fc9002a633003c006800b150a1a2c90452d5a5aa2b0a91cc02b005248e2806c00f001a002c8068a50a57313b42bf500da01a23dc95c88e88987130c3ad531781ee18fa988ccbf075539a63e4802f005a1f5c3e88e68a613399c56b5307801e018c2c453058bf627b2980c69102a54bde022812aa01b403403f800d00c20b4c97b52bb80fe4aea97ecd0f151e324297cc7fb15bd4036806832725ef0e14007800d0016294497a89faa5ab19c450b529984aa0f6c6e88afea01b0184006808510aa0b4c1c2806100c6403494c883b25ea2aea689c25525aa344a97ac48525e7114c21c52eb870a00ac01692db88c60e7a96ac38507920f34954c72315654a66007800d0016294482889faa01b003c006800b11ee29426d1c3c9056d2c1e5528a9f003e07640e990d494b3039408392d487630fa491343858016003c0069309001e00340058a5925b62a1c65f8b0707522a9c98783b1070a29fc07288a91b462a3432e8ae71bd323dc73a4da3a61e0e8c006800f00160e1453f929914b24b6c5438cbf160e0ea41d880ef15564be4573930f11ee4bac4754c5d8cc6185a4abc6911555109e25c818109690e16007800d00164aa400e900d18ba28f452c92db150e32fc6d183b1160e255c56783a704960e8c9878029005a37a4198833f155e0adc979926d102e2b9c47a88eb11ae109c1c28374a5e74c3c41f8ae720ff23d44734de99b46255c5678b07001e00340058a5925b62a4c49f8a8f1f7a4c3c80692a9003a21e425a881708862b9c47a88d69b47296425592db150e32fc58383a725523ad41d8800f001a002c52c92db150e32fc58383a912ae2b3c07288a91bd2368c5464de98762003c006800b18ba28f452c92db150e32fc58383a912ae2b3c83f9305158637a4549893f1aaa2a246b88aa5153e007c33192d10b2e3ab44ac85bd2039165e2ca85970c294b4694d84b7030605fc30b529b8312456e0c28616a0ff0394454800f001a002c07b80eb25f9255e6f484ab001e00340058a5925b62a1c65f8b07075203941d383b1255200744548a9f003e255c75a907f239a03dc0758a8d22b62aaa83fcb07001e00340058a5925b62a4c49f81d9096e111c94d4eb584960184014802d060a094412e835d155e3ad456b4957960e003c006800b14b24b6c549893f151e3ef4987900d2552007483f86bf12ae21e425a929d902e3ca24abd07f0016003c0068a5925b62a44527930115862a9400f8de9226a25d497b8a87197e2c1c1d3824b075235544ab92a9003a2a7c014802d0662260c19f8aaf05764a7439e81d303b6328407d863d0a661fcc56b529da0fe1afc007800d0016) (ReplayFast.packedGroup 6 0x344fd8ab7154e2b1c6898acf0c5a2aac8068abf07960ddc1c2806100be00ac0148a3d0cce22cc5438a93197e24fc0318eb508ea255c54292c702a607c40da931508754b1e031800b001e00344ab8a85246e403455f8d13159e28f455b8aa7158e199c1e588b3150e32fc549893f1d6a11d41bb806100be42349a5847311a223aa4abc00b001e00348068abf1a262b3c51e8ab7154e2b1c33383cb11662a1c65f8a93127e018c75a8957266a2a9c563800b001e00344fd900d157e344c5678a3d156e199c1e588b3150e32fc549893f00c63ad423a89571d9a2a445278d55151238343168aab070a2a9454f805f005600a400f80e5074a054c9a181cb03e206d480f873908763284221933322693ad655b8d130c5a2aac8068abf0796017c015802907520394963815292af2adc3168aab201a2afc1e5802b005211dc4c19245097203949a64063956e2a9c5638d13159e003c006800b147a199c8068abf079622cc5488a4f150e355465f862d15560ddc4ab8ac300c609fc20e8eb525b211dc12883a6a5b3403455f8ab707962a9c5638d13159e199c4598a891c1a3f148a48a87197e3b345488a4f1ae2002c007800d13f62a9454f801f1942458c89a8cdb049a165c1d383ab26861cd275ac667005600a437b901f25b2488a031caa71a262adc5638acf001e00340058a3d0cce403455f83cb11662a1c6aa8cbf13f62abc9a28477074e092c12e8eb515ae294403186f51fb54d16557900d157e2adc1e58aa7158e344c567800f001a002c51e866711662a247068957158645245438cbf1d9a2a4c49f8d5513f60e140308029005a4d141d483a701ea092c9a8935303f2096c1bd8ad708861fcc52882bb00c61bd47ed804b06ba4d5624b843880c71fcc31e852b00c61f1424c91b4a6a7199c4598a871aaa2a9454f801f22c61bdc31e8ca30a5a24a41305351888a0dec9a4c2e309694d165538d1312ae403455f8ab707962b1c567800f001a002c51e866711662b0c5438cbf1d9a35545478d0f13f62a9454f801f08ea4cd407a83a5268618f429580631422328c9a288e9005e00a4016883f20e61f243e887cd0ae62b6c569887f0f314d16567800f001a002c51e866711662a3c6878a51001e003400588f3003a1f4466a4063805e00a4007800d00c6002c3f9857314a227b49a287190e2e46d4042934784d61f129a2c8ef1fb621641b0534388ea199c4598a8f1a1e0e14030800f001a002c37a863b13da4d0c56b88ef236a216c0b98f46a6871eb499bc83f11dd4cd68068abf156e0f2c5538ac71a262b3c33388b3151238348a48a87197e3b34549893f1aaa35c45528a9f003e0eac31f8641233a1bdc4c4895d02c2283c4af93350c2a13ac6868536a66b2a9400f872f226a1114999cec106f5257e05d895e92af18b44ab5315a66a11ca963c1cb03e206e40da92c6a607199c22381d9257d2a9e3168aab0d0a2a9c3168aab020a00a4015815300be4034689928f0016003c00693370cad4bb61c28061001a3d1a963d00d157e2adc1e58385001e003400584b708864d22553caa715cd4a9e222837c954f003c006800b262a2a9a7a9c43b11e211ca553c62d15564c3c976900d1a26017c0f88aa700c64a9c2218f53258e2b7c34388f1197623ac46c8c9705461baa963c62d15564bb49638ac2a5db19ec80152c79a262b3c3168aab156e403455f83cb005600a433688b3150e32fc96383a8a5bb267c11552a7956e4c3c8068d1300be07c4567862d15562afc1e58a9f001e003400f800b254e11d423b8479268a3d4c47588ef147a2344479883f236a00745088e6919222a245478e0d1f7a343c1bd90730d0a48dc561914925ba21cc43b82eb23994b763368c911522293c5478d0f154a2a7c00f84b1067a43548b1873d0b8a1e8a953cd130c5a2aac55b900d157e0f2c95392dd07514a9e5678abf001e003400589d913be27cc54984b5254e28f4459865f0cda4b368018a84a54f2afc007800d00161a1c80592cd003a106495352dd8c5a2aac0158029258f03943428152a36b21649814f53870a0184007800d001611d44fd93470871344e005800f001a29446898ae69a4f0cb42534d138c5a2aac005800f001a3d4c5468681156e1c2447a88e711d64bb41968d13147a349c8da8139020a4ccc3af51b58d022a9c015802902a6196c0f18c969a4f2adc196862d1556002c007800d1ea62a34340900d157e0f2c015802902ae4b74072808525a60ea442c801d13be28445498c909a27003c006800b1a4e106468989fc9ea72adc3168aab1ea6003c006800b0c6e1a648da841913fa4b1c57352ed870a017c007800d001611d447588e913f61c34387870326854b1e47d92ed11d611d4689c69911f623043e488e7107e344c963534f85a610fa7a9c62d15561a5c7a94ecd87963b328a4c44722914c1e47f88e6a57f22cc6fb84b69ea74afc007800d001628f431b8f530c162b9c1bb900d070a018402f800f001a002c381930708ea23ac47789fb11ea11cc8138438a60f003c006800b231a4c1a9a6c1cb02a54c1e95f8ac30cc62adc3168aab201a2afc1e5802b0052003c006800b11662a1c5498cbf127e0ea40728153039612dc2218f1d14a13d4e1bb900d0c5a2aac31b91b5083a003c006800b147a09fc95f8ac30cc62adc31b862d1556403455f83cb154a)) (q (ReplayFast.packedGroup 6 0x1bbc51e8723143624e41f18abe9273003c006800b075e2a143778a3d07921c8c50d83e915561a444498ad3001e003400583af150a1bbc51e92cb14221f347798a8f1a1e0f243918a1b07ce2abc014802d07d22aac94f8939056e092c3d4852b1522293c8da8acf005e00ac0ad923703961afc64c873e927300ac01484db12714b2e1e4800f001a002c1d78a850dde28f43918a1b07ce2abc0318385259640e294fc00f001a002c1d78a850dde28f41e4872314360fa4555889315a63bcc5488a4f0d22002c007800d075e2a143778a3d07921c8c50d83e7155e0fa455591b5159e018c015802902b648dc0e586bf0e721bd472c8ae6a36b1a3499746ef8792018c007800d00161c8c50d8755142e0f8453f90f9246a1a3c37750f9801e0034005890914a11bbe0318e3d12121bba3aac06300be00ac01490f90d26056c0ab9237036e1d54377890903e12c1e031868725890ebe006800b001e0f241d78adf0e46286c031838515ce2c1c53f848b11fa0f048da8a1707ca2abc96b81c511d546d603183c9070a0034007800b160e29fc24583bf11fa4a7c96b88e91cd300348da8e68a5af018c1e48385001a003c0058b0714fe122c1df88fd04d223ac47480858bba0212583c00d0016003c1e4872314360f7c1f08aaf1556201c58388c89ddf24244614b0791f22c1a52cc6f511d51c8e1c28722875f29641e4889315a6018c014802d1de62b5c1d78aaf04da3bbc15e43af91260ebc5694a5987920e14015802d25d64b5c5558a871aaa0f240318a592597122c5734a59801e00340058a5100c64bc452c86f525954bc6031838507814b5e007800d00160fbc1f492d714fd4ace136903925660ada975cabf07c64b661ce8ab2a5af2acc9758a50a5ab175c2c452b3863e0d7289cc8ef110623aa6bcc1070d0235e2897c49b093a0212801c3c707fa044a65ac1ed0ebd224e017802d11262b7c9878cb515b6209c8004cb9927e28ba65ac00d0016003c4498adf197232d403189fb092a2b9a7a9c32904f132e6017802d225d32d67a98abf10ce4c3c4498adf00c600bc007800d001600b4508884120061e6440b8cb51972100c9674cb9801a09e41958cb915cd32d6433800d0016003c65a8a1b00c60e141df83c70792101420180e5142e27f419f87d310e629ec4bf91391182241c95951398cbe1a543478acf1586076c0608128a007224c97c4f53a61e018c4498adf070a017c006800b07fe24241df83c114ee231446187e304f201fc18e84e50276044c33f81ee9cd30cac13c4cb580c60e14015802d07f20e72583c8fd259d224e4498ad7005a00bc89c4893801e0034005889313fa39a498488ad00c60e14017802b005200b47a98abf2006007419f88b1151e2a4c7de8d0f127e4b54420881b103a21dc3d187a50bc216ec295824b04a615c45838443073e4aa41df83c7027e1092583caa5153e12ec25a8b07034e32d296ac00f001a002c44989fd261239a44588a8f1f7a3d4c55f9003003a0cfc949500391261e6c0318ae720064bc40318385001a23a447592d310ae0714966c279078d4b1e8018062a553018c5739003892a2aea7a9c02f005a400c56d8f530fee1e627a9c00f001a002c7a9522792024b1a801c00f001a002c44989fd1cd22bfc5478d0f2612018c1c28ae7091621043d2824b077e0f1c1fe8a5113da3e6438990a49cd30e141e483e72551224e031800f001a002c4498a7f07f6400c966801d1cd222bc5478fbd0ffe489a966c06307f61fe496b52c7891623a2913c00f001600349138a11005e00a401687990582205c1989293908221ca801c06307f6003c006800b0cbe344c962900325a9344e32f800f001a002c5638b170cd64cbc5554893801a002c00792c71436018c1f18d130cbe224c2008957942e19c4335895691270034005800f258e286c1f18d130cbe00bc014802d25264ca43fc82c1112615e2949c4ab25254b1e0318385005600b41fa839c9a27003c005800d244e28441c2802b005a22cc5448a8f1c1a343c6898443073e286c2228a51259a00747348841258e1e92966c82726514b1e125800f001600344fd876f25b24b340fc837f00c60e14007800d00164b1a966c27f00c60e8c96692ed934e097a96cc063070a0184006830505a6496c57352cd8496002c007800d13f609fc0318385132e08ac1bf92c795ce27b424a9325077e2b0c20080c1142d4036189900ca54307e41bd4cc7998e097a806c3090969344e255800f001600348068d1314a1489e017802d2635344e007800d0016018c4fd89ed1a264c9450d8ac3244e2aac20092938ffe4b3a806c00f001a002c9948f53904e29427a3c73f0b7a17a275acab31a262aea437c86f09753aae0e58eaa9a270e14015802d156f11641cf4aa78cca3d224abd2cd151918b64828e1480c7018c55983850056003c006800b005a0e7c52884591575018e5738aa71a2618b45558377201a00ac014800f001a002c4fd806312ae2adc24c8eb4956f3d1c80683771a26002c007800d13f6018c4ab862d155600ac0148f5302a62adc0a84f539e8e01fc005800f001a27ec0de92ec956f22f455b88ea9e8f40341bb8d130016003c00689fb00c6255c553862d155600ac0148eb582324a8255bc38500c2003403f81c11e8d255e1c2806100be07c40dc81b51ea64a4a031c00b001e) (q (ReplayFast.packedGroup 6 0x2b0c2ce8a17084a076c406839f0c76110c094812d15e202fc73449a592d2003c006800b134a29669828a84934b003c005800d11262b4c51e8ef3150e35540308ac70c7a14ac3958a91149e2a3c6e68a891c1621ac55f802f005218342ce8a170d3a076c823857092d30184563800f001a002c4fe886b157e224c569802f005225a45678d9f0c1a269452c8a3d1de62a245438a911c163554527859d142e1a740ed91710c7a412c39e5171801e002c006889315a627f40308d9f14b228f477989a51512382c2ce8a170c1a25a434e879b005e00a437a8ae7101a14ac2b885751012225444288e694b301845638d9f12d22b3c007800d001627f44358abf010a0ebc03183f9080a286c50b80c103b62aec5198a4b1ba6294457392c711e229626e9c085005e00a431e873d0a5617842b888bf0ae5367e005800f001a1bbe3778a8494ab367c23e4969801e0034005896913d926964498ad30f9e02141d78063001e003400589af1b9a2a3c45b8adf07f2101450d8a1701822aea2cec89315a6003c006800b13fa1f3c4358abf010a0ebc031840507ee28f450d8ef325ca0894544919b1c1a16724b4c89315a6003c006800b13fa1f3c4358abf010a0ebc0318a551586017c20283f7147a286c77992e5044a2a245478e0b1c1a37342ce919a80bf0184563889315a61cac007800d001627f43e7886b157e02141d78063142e017c1fc8a3d1de62a245478e0b1b9a343c40689a50f4a20fc6e9917112d208643bb8291102e0cc419f8adb0bea227c4858a50a2e320fc4248ae715b61c0c9834dd391262b4c007800d001627f43e7808500c6017c1fc8a3d1de62a3c3958a17134a01845638d0f0f4a20fc5438d551ba618fa897c33904460a42813c061158e224c569800f001a002c4fe87cf10d62afc1d78aa5153e007c094812d017e02dc73484b905220c5c10c8ca29cd3224c5698aa5153e007c19c8333051646143bc4dd38dea018c007800d00162b9c8da88ee934b20340308ac711262b4c007800d001627f43e78ef3151e343c5438d551a8a2a4c49f8a911c0a2a246b8886b157e0ebc129824f12d218fc4d281cf036204b414384b8934b094c127896911262b4c5528a9f003e328465189a5016e185c30c81290a1e07543624969954a2a7c00f8dd2901b0184563889315a6003c006800b13fa1f3c7798a8f1a1e2a1c6aa8d451512382c54883af154a2a7c00f864120261e8c07680e9223a14344b4880d0ee932d6449802f00524b6202fc86b010a109434a83af10d62afc007800d001627f450d8a1701822aec53c8085084a01844498ad30f9e1e6c734801d067e017c2f08877107e2b9c52887031975017e02f802f0052003c2bc8571117615348588081196939a601780290bea4a1252ac6c914a901860308ae68b3b16748b84dd78a7e197255dc89315a608946c140619bae2aec031889315a6003c006800b13fa1f3c4358abf0f360ebc1c28061092a1c4c89788eb11de39a41e38107142e463456792f925a6110c813925aa5f30ebc007800d001627cc6fc88b715be23c4528518d801e0034005918ca5e319f456752d3801e003400589fd03b62bc425b833f08ea2b6c89792d311dd4b662b885750bea2022966c47511d5375e005800f001a27b2435c00f001a002c4358a8d1bae2b9a897c063070a003403f810f259941a608783c69baf018c007800d001641a43898dd6a0d3003c006800b14a2018c02f800b1f32432c54b8aba90d7224c569800f001a002c042806307fe28f41f98a1b075e0fec4fe92e5044a3bcc5478d0f1b9a1f341fe863715ce27b4031800f001a002c43587191baf3e64528486b80c6122c007800d001627f41c28113078e092c73487a5052223a4435890115b5374e07680e9194502166e9800f001a002c5288ae700c60e142458f99010a07141e0408580c60e142458f9911ee0efc474832b0109374e55f800f001a002c6e98a3d20d24b6400e92cf13fa0ebc4498ad30fae22dc5478fbd150e3554031838515ce4bc456392f90a5619046eb80e515ae0f042a0912ea5f3003c006800b25f20072978c00f001a002c00e833f11262b4c3eb802f00524bc44498ad300c60e14007800d001614ac29f8543225e28441df824b20254be619f889315a61f5c017802925e315cc2f0881910f14b6696c8abaa25f44bc0314dd7875e224c5698063070a190480980e51bad4bae12582bca5b3018c1c2930f15ce125447983c111d223ac0e292d2a553076c0945069870a00ac01692d9075e003c006800b1ba628f43e488b7151e37345448e0d1c1624e45618abf20d22b6c9548805155d4ace6b88618a5531f244498ad3001e003400582250fd628448cd850f22e314344498ad3044a2a9454f801f06fe3f140609170a0d30ebc007800d0016374c51e87c9116e2a24705889315a641a47c889fca0d3219c1d7800f001a002c6e98a3d0f9222dc5478d0f00c60e149598a11255241a41df52b380c60e140308029005a4aca6e9c00f001a002c9758acf14a2241c6e952eb8e564bac573800d0016003c031838502364b1c1e08a5111e2231434190a511d54bae555869b00be00ac01492bca5af1fbc2b952cb888a4a7e19b91cca46f1a2c47d88c4a36b12544fd4c9991e623aa49cc00d0016003c377c9ed264a29421d7c00f001a002c1e483af150a) (ReplayFast.packedGroup 6 0x2c453803f00821f243e88956948b002c01e804103360e345528a1b01b638346d9868d15122a347268a4492d3002c45488a7007e0104317838d154a286c70683e3151232444b488b0954b110c059838d14360f8c1be4a9f8016118c25f84d108a62c3a52cd2ff1dfa28e24d7c3ef03b64afa4d2c19102ed1c8e0058722901b203447b8a3892d31f244abc7c314212036005880d08c601ec4ab8969080e0d6c17d88d692d3002c4ab880d08c601ec4e08e3f11ae0bec2da835b00d620e40ce823d0741255e4ab8a39090a27ea4abc46309be138c2048957033223624abc00b08c601e40f78f1d13d924e60ca84e2912706640f7486b832605e2406c00b138239944f6475587a24094458474f87360e7c20782428e47197c58b88a9216d1bbe47a88d4875f143c2868cc8805f018c0178385075d184632085c50c7d00be3bb8ae3005d0ebe88e8ca105220b9c66d438584a6459c3d2412781da18fc0d48128810b18fc755812880c7088c017c219199500b6112837e80570fec23f90948053087c1bf401f89160fec1e2400f81de04a2006cdf50c31002e031800f001a002c00f865f00522acc01583f907ee255c51e402b80521c8c5594029803e197c01683c900522b7c0158aab0eaa2b0c0428acf24722afc1ef8aaf25ce4a5a015c02b158e00a456f8063001e003400583e10cca19a453f8a85159e245491a402b80522b7c1e4865f001e0034005933f160e2b0c50b808507ca0f845678aaf14fe245482040298792197c031802b0052003c006800b07c60f9c1f48a7f155e2aac8c78d12805b007c32f8063005e00ac014800f001a002c6cf802d147a19c4336866315562b3c546810702a6049c56b85430cb61d3c2b8412791262b4c007800d001600b451e801f1b3e19c455580630cbe198c54692c5080227f43ed822511622a247058abb0c22466a016cd9f003e197c0318085159e00b4557840325ce201c96790f911950216031800f001a002c337866115562a342028b06805b007c32f802d001e0034005933d118900b64498ad3044a367c00f8063001e0034005840507fe285c55f866501822a341c28a1115761f3c4d789f11ada3abc40b802d14a2241c7b9801d067e0a5c09384ba805b003c006800b0886294448388d6803f2b9c005800f001a018c4fd802d15ae125400f8adb25de370200fc00b001e00344498ad300c6021400f8aab07ee286c20089fd080a28f41d787db116e18b65448e0b1f21182e47988e8803f003c006800b14a2007c75a459d837a044a00fc00b001e003400f86ee851f21fc3ae40618fae22da00fc89315a602141d78063001e003400580c1003e29fc1ff83fb147a27f43ed82251b0d007e060889315a60ddc08d802d15ae02141d7802f0052003c006800b0956007c222805f139e383467b89f1151201844fe842506722bc456786950fde15e42fa859d0039007e060889315a60ebc00f82251aee0ebc060889315a6007c1128d8313e225f4255808506ee046c13f8425001e0034005837f139e33dc75086bf0c161a5445e8acf03b6294409788d911aa110c40b84bb051e1dda305c0c111262b4c1d7801f044a00b456b84ab010a0ddc08d827f084a003c005800d06fe273c67b859d15b618b4528459d9126485c56943858fde00bc01485430d0615d200fc02d15ae0ebc557806115122a44702801e80c3003c006800b00c602142018a3d075e22ca00fcaaf0182224c5698aa5005e00a4007800d003e002c706837f2292087c959850f0a1a336c03089450fe62a340228543025e15d40ed92f0805b002c007800d00c6021401683f5143621ac55f8403147a100450b89391586224c56983af04fe3bcc5448a911c0a3834060805f2292362c959889315a62a9400f850f19b624cc4a28a3f008a04bc0ed86c480c32a9454f801f1d5a336c667894501d24bda02fc445044e0e0a016c00f001a002c4b48a59001e002c0068063010a00b42028a1707f2286c4b48061158e224c56989fd0f9e21ac55f83af0c1a03043058abb00be25f45198a4b14c22b3c0ed81291ba618ec37a87a315ce20fc96388ee805b25a40308ac70f36224c569800f001a002c51e8ef3150e35544068acf070a285c0168cb50c790e164068acf11262b4c007800d001628f47798a8f1b9a2a24705859d241100b64068acf001e00340058a3d12d201844358abf0f3602141c2802b005a046c212839f088626940e781d5204e32d62958cb50d122b0c02f860aa04f224c569800f001a002c4fe87cf00c22b1c7798a8f1a1e2a1c6aa8d45152624fc5448e0b10d62afc1d78063070a2a9454f801f20261904125825301ca03a465083c7223a11d425a83390502336c285919a934b0e14015802d010a21ac08d8425073e110c4498ad3001e00340058a3d1de62a4c49f8a871aaa01845638abf075e018c25b8475134a404c320824b1cd303941e349a591262b4c007800d001628f47798a93127e0ebc1c2802b005a0214435811b084a0e7c2218abf096e06c425d880d159e27f43e78061158e2a3c6878a871aaa35145488e051b9a2a24705879b0a5618ec0968cb5050e1a243d29027158520364b4889315a6003c006800b13fa1f3c0308ac7147a3bcc5478d0f150e35546a28a93127e2a447028dcd1512382c4358abf010a0ebc1c2802b005a269437c89ed0bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c2218b33079222dc5448a8f1ae23ef459f8365072a19145b349d581560462322cb6b1a6a24dc5af88d70c8a0cfc40b89d511cd0e5631b930f07922dac45684ab083a37ec5a98667116e2a246b8844306ca0e545b389378cce2dac04b809100b6017469a88dd0af220e428393050f1e2d1c907839e872b0d94513876316ce22ac49b88cd1e8a0e543c94dfb9f2e480a155cb6b16ce0aac3b8cb5311ea480a155cb6b00ee01d4039863707464c3c20691a508262d0c1e4877105562d9c69a8b3f088e111422188b1150e32fc7668a8f1f7a016c02e8fc31bf620e451388dc9bf734d45af844307921d8c6fd88170f26237414d893711c21f026fdc8b1150e32fc5478fbd15d22a8c98991cd24da21e441f84ad1bf61f027e1cd3516be2ba455188d911ae191440b88e7262620fc8e68870855722c45438cbf1512383404a809301221d541be821501660aec15581528ee301dc03a80730c6e0e8c987840d234a0f245b5809301224c24072815301661dc45a38b671cc63f0c5ab47718cc64c745448d711c1a3f2c1bf85070ee208547338b56a61f024c048807325f14c265b5809701220f249838b5f0fae2d5c7dd8577168e14ac331932b26394c1e69a8b66a60b1f947dd52ff812602441fb81589f97024c0488619016603047e552f982b6056404f8118a5ef0254049809100ea01cc03b83c91d4a2cbc0ac815b013e046406b89c104e6469415f83e716654bc606b862e9d0b18dc04a8093012201d40398077116222bc1e486630cd62d1c597815b02b2035c06591a502320f8c1f38b431d0a2cca977c57724ee15e2720c09501263902973c47f25ce063c65952e787e60e6a96cc80325a7100c461506588b24192149ca87197e0eac07a80ef074e06b45478d0f1b9a1e948218ca312b208644a18292a59f0f0c7a983c0a58f006406e5297873a0e640cd9296a58b0d941cc92af88aa115c03552a386ce1d9c1ce83990f261e540cd85b3252f0c0403552858fae22ba941c37106e629d2940cd2b0f4549fe2078411008d49f6228923b82da068291cc0470ae548d619f8aff1abe21ca906c5f92419484e3b38796a41b19e431552098b6a067c03551b586ca411a8c7c18d02f146368bf86e315be2b3c8c2c45b11ad45fe46c88d508ba2b3a8bbc5f50d121d5a8b8c7ed04d61f028b3c53d0f85451647b913d90b643e624688e8a18b23f46e150b99676004c008801514e942de3b2876714e9429e7e38d4f038a0442825c90d06ae228a823c0d7073541062fa89170ec140be01380250ef940963e090250f7d409e29e8040a04b14f41398040a047322c68d8da4a043034406c8178a02317ec9518e8a9bb319840618ea11bb2185a78ac0ab21493ad65978013002a004450b4eab87960e9a750c1d90d861ce274bc8a9077e0f0c0e181129d1315e49418574814b029406f4e738336036a732c8eb214a0f1a4b4c8f512d1398e7ae8e969cbf0cf466e4e098c6627e43154df589d618f26f7c07500e601dc6e9c5fb21e5371e5af80611a532a247058ffa8017002c6944dbf801649f26d9c00b24fd34960058d249b3f002c9404d898016484a6c3c00b2475360e0058dc69aef002c6f74d37801640ba689c00b22fd33960058e5e9993002c8a24cb7801644f265ac00b218901ee005807a961f002c8534079801601e201ec00b007901f6005807c807f002c01f4b07801642da020c00b00812c0e0058b0295cf002c8114837801620da56fc00b20412b6e005901095af002c7444ad3801639ca567c00b1c112b1e0058dbe9587002c7314aa180162a8255fc00b1b112aee0058e64953f002c67245918016164252cc00b196d01ae005806a948b3fec5af49ed8182076c02f812f22ee25140224969812e024c78a4891833e064c21e4729914e34da391d2af0c2d0e3600588a9114e00fc020803b138225a440b92ff0e5227fc391865f071a1f0c508868f147a1f344f6801d1de62a247058a9f0c6615cc545889111b127b6005872913fe00fc02088a7071a1f0c50887230d1e28f43e6865f12d2205c01d8a591de62a247058a9f0ae616bc4f6438d8e461a3c391872925fe25a445489c1148a23642b3863315160e32557d20d151d291651e872913fe25a44468aaf00391c8e005872913fe4bfc4b488a9008200ec4e0862b0a0e16cc55d8e09003a0e3446c89ed0aee1f245228a3d1b4a28e467b88f5151e1c8c4574abb801625a445492ff0c5616cc3948507216e2a3431789ff102e010401d80d50336285c46c89ed0aee1f2455d8cf7151e2afc5228a3c957f19ac4574abb8f921dd24f6c00b0e5227fc4b4807d112200741b08907155e28f2394c00b00fa25a441885891382371c97f88a9007a01044f687291a72149434486332172063c35d4729801601f44b488310b1227046e392ff115201e485b862f031e066c35d88d9217223d439449ed80164bfc4b4883100fa162445486b313d92ace2d48588955f1dbc454895710ce4bfc4b4881714b240cc51c88f50e4622bc5448e0b2156141c4fd862b0c660d94555c69101b52a7e283877494b31dbc43392ff12d223641c6c301115220e481985210c5618cc348838d01b525a697f88d512d229164788a3892d3237446a8a9f14fe296400e88a9147a25a432f8a450c66141c4ab88af1512382c6d2852513fd2a9617c835c92af) (ReplayFast.packedGroup 6 0x2d9c08e8b6b1c8e205c77e8a4490df21bc39e4e478ee22d5c4a68b630f9a382432f8e469d530e7404f8ada9c133adc7548e089d6f3824452865509fe2d9c3b8811d114a01d4039807700ba16247a24e0980ee1e6c759877116ae25345b187cd1b462d1c5a58663115e2a24705805d1f2e025c0488571148a1dc45ab894d16c61f346d18b470cc622bc5448e0b16ce047475b88d5102e3822759c4ff0a993a1676f88dc9c970b9c25a4e47915e2a247058e0982421dda701c8f511b137fe1e382a70781368e7cd87711c12141c4a68b6316ae025c0488e031696368c2bb852b0a862d6c3e68dff16be210440c8cea9bff1dc45ab894d16c638247cd8097012215dc2a18b5b0f9a14ac2838dff14c2343c7058a8f0eea22c47598e47168537fe3b88b57129a2d8c3e68b67012e02543d18b6b107e23cc4504da39c062d2c4528b670ee204747cd862f1c1213e4283894d16c61f242a88d390caa027c49d89c1040e08346d18805166637fc67b8a8f11620f9c1f88f7f166d37fe7cd8e090a0e1dc45ab8b67023a01cc03b87750ef2205c11288d511ba3bf459b890b0e4a11646ff4e039f36382427c8507129a2d8c3b88b5716ce04745b58e631f723a143b68207041a368c77e8e03102e2d4c3ba86671c95368e3b88b57129a2d8c04a809116be20246d190229d0b3ee43b88b57129a2d8c5b38f9b16d6398c70485071d0a1fac5448b5f1c1636927dcc94d16c63e6c5b586370ee2382427c850716ae2d9c7ea8d3525ee408c5af4f9b8ee23824283894d16c62d5c5b3865f02423d747318b6a9ebb22bc68d87789c132d9c3b8811d16ae22947044f2ba3b61532432c47521251e163698b4e8ee3017403b87650b12229403a80730ee21afc7a287710d7e3cac3b1876500ee3aa42a68b4b0dea3ee43b886bf129a2d8c5ad805d0b121d9c4e08b67114a025c0498091010e01cc02d805915463d744328b5f10822dac2b985770a4a1e1432f88dd0dde22bc390869d151e2a1c7ec86bb1a1e355429885330142029c0ba87a50c7e05442368d1707ee2cea754c07500e601dc7548b6a9e571dfc7958f9b16bd3ee63b3807500b60b4c5b388a71f722daa3b8c76700ea016c1698b67114e2dac3b88b431f734bd459f4771a4062dac5a5807500e601dc3b88ea98e2643ca3b8d20316961d8c5ad8b67264a21945af88411eba25345b187670eca270445287710caa195c29581010f463eec5978d0f168e2a3c68247719d522d9c3b1932510ca2d7c901864d0ee22d4c5b58fb911de11d45a58b5b10823d744f9894d16c6025c048865f0d0a22bc5978a8f07de076c68784b70f46110c29588dd0f0a15ca3b8cb6726361dc45b552038ec64c947ae894d16c61d9404b809100ee18dc2a6932916a64cbc901865f115e2a246b885730d12141c30a8b46a65f4c6c5b353298ec61d9403b86370a9a4c947ae894d16c6025c0488667115e2a246b885730a0e149480a8b4690cb025c04a807500ee209c44e88a311e62192992d3250fee2d7a795cf2b16cd4c964a68b630ec62d6c3e48ea9264a22bc5478d0f151235c453d87670eca270404c876f16ce2ba455188410f463e6c3268b4f0d9a14c43698b53168e40543ff91e50a262ccc50091eb199d3e6e7cd8b670efe237422188d50f921d8c5ad894d16c63aa499288af151e343c42087a504961e8c4f987670eca270404c88a715d2021c551929923d6094c59d901b16860cfc1f684bb096a069c23a8ca3078e04345a553258f021dfc4a68b6316ce229432f8f870c5623545a3866d16a64c6e47a8b6a9d5325345b1876316b6025c0488a631bf23aa43e48781115e197c3fb857116be3f0e2958cd29d5337e4531894d16c61d8c5ad8097012a02447ae88af0cbe15e42bb87850a561e8c41f88411d513d763b18b5b16ce25345b18097012a01d403b87d116be3d744138fc2a62b05d421f4f87969e193433386631f0d4c3e11e87ff05814c260a580e2a60f229c1fd83c0a60b18ac8568632a41f05fc8fed1fd0bd13dde50f85e89a5325345b1865f0fae34a44574e0391fe480a4a6c8a500e601dc02e83871c0625345ab87650ece16244e086830d2a3ddc39086bb02ea2cfa7bbc94d16ae1d9403b8387114a01742c4807500e63d12761c6f51e892536701868f1d86483c5af876f1c06025c048805d1f2e1a0c400894c9d87483c5af876f1c06025c048805d0fd23b0c34787bb26093b0e04b809500b601747bb8ec2929b253427f8572a60b3e5c2b9520f90ce1dbc1c3805b00ba20e45b592079db22d9a7e1c86511393e5e27c85289e8b1acc8794e039c062d9a753c1750d753a4613e82ba9c0728b446087fb070e016c02e8e0316ce37ee41c88d4926f02540498ea6924b24dc5ad900b16963ec44928b56926f213c7bb477196961c249034395a10a09da155c07700ea01cc31b83a3261e0e545a18409234a0aac59983c916d602540498d3511ee2d7c3ee8aff151238343b884431d22138a3b8c3a3261e0f24049809100e61d541be822501662d5c0a987630232191605580a911550e565b58b670ee20aac5998b6b16ce34d45af87dd067e22b431b83a3261e12ac20e83950792199c45b8a89152635c449f84b508ea2cfc22c83651fea24da1cac2ab16662dac1ca87dd260e2d7a1cacb6b115a18dc1d1930f055612ac20e8dfb16a6)) (q (ReplayFast.packedGroup 6 0x39aa6b0cd6116cd3a962078d949ac301845ad87cb16d61dbc08e8d6116c623c446a8ea5102e01845ad807500e601dc8d28eaf0eee1dd459982151b2a3d942018ece9ecb0254048880705753b3e2838061012e024403a807704fa0a9c00d88c10d063b0e2a685729d4b2dac3b7811d1d3f23c476f88d89d07005c7524cf191e20f244618cf116860fac7b24cf180ea01cc03b8cf108c62cec1e791a49aeb23dc71f4d6180c22d6c3e580970122358440c87750a0e3b3a6b0c93b16a601845ad86731de62a3c68787cb1f85289e295807500e601dc5a5854d0c7a13f427d8ec280c324ec5a98d6116c6289c3f987eb16662d7c1f880611512382c7418b5f16c635d47b64e8392762d4c6b08b63144e1fcc59983f10fd62d7c0308a87197e3a7c2a187b916963a0c4988b3a9edb2d8c04b80911d9f3fec2b84ea584022b6a6bad1dd16bd289e6b08b63144e2dac08d876f12762d4c04b80911d4a3b3c4278fd29ac342b45138d750166358459b876f1eda3a0c139836307f22bda7b6cf6d0fde289c3b78097012201d402e92070f7a09dc2b9801b0a513db65138b471eda2d2c3f78d61166e24ec5a9866f1d3e2dac3b78771012e024402e87bf0a7a14a42bc90ad234e2cec077935712d643144ee83aaa34f1fbc3b887bf0a7a3c0c3e0876f04e60fe44fc8af6a15b2dac6b08b370fde103c79b88c29d9f24ec3b88097012201743df8e1f0a7a1a7429485789ac3289c5a380c116d61dbc49d8b53012e02446ba8b6307d2358459987f31d9e3f4e5af87d700c220645448e0b0eea3fec7e94d758ede025c048805d1eda1fbc5a58d751e0f4cf42bc4d6187ca24ec5a98a27168e19bc3ed8d60944f1dbc5138b6b12762d4c03a807300ee4d645b18673234e3a0c783827304da2ccc3ed934d234a35866b0822516d6025c04a8f910eee2d7c40b884f21594d363b78771260a2c7c4e053058bfa145c98251a7a6b22d8c74f8b6b167643149a691a726222a1a8d3cb6b218a24ec8d38b52a6c7110c714536191ee127a9afc72111cd3bb647c8eeca6bb07e43bb49299252097a9adc48b1cf53c1e1e483f107de0fa45998b43166e122c1b190389d3f092c7838b3b1d073a0c5b18e9f12762d4c3b88b6b1ca22d7c7418b630ce601845448a871c1635548bc853d26ae356407287a7078d45e63b88b6b1ca22d7c04b80911ff63d846d24e838ee22dac7288b5f12762d4c03a807300ee33c474187ef16862ccc3e087c3067e1f6441f853d1ab220644398a7b1506295c49f91ed08ea0efc1fc8f9123493c1e3b88b6b049639445af893b16a64314783917913ba277c4b58a9300c22d8c7b687ef16961f0c334935680c319cc0304f0796d643143b8824b1ca22d7c49d8b5301de4d345a58b470a863db433787c30f8e2d8c3e487f3107e01845998a8f1032371c7de8f06a2f32dac8629178a6af14ac2a18641169543161ea83d907ba2d0c59990c516c545e63b88b6b049639445af879b12762d4c922935b168e19bc9038b6326ae1f5c0308a89151e2a1c6b88fbd1aaa45e45a585430f861f1c3f9883f16660a04833517983f224ec5a9866f15d2021c55192230c221be44ae91791352088c13052078ee22dac728876f144e016c02e8839240d4d6e3b88b6b1ca22d7c49d8b5326b22d8c33980611512382c3b78a271ff6408c2838def0c554d665b5868f0fde3cdc46053578ee22dac7288b5f12762d4c9a9c6731b8f1f5c6e34e51909e39429a6c0e501de353c5a5534b94121442720c3f31c814d1610a8ee2940f281c4e353439c161dd2707d0ed1c1e036a99fc01901b54cf62bb84f30a514cd67068382a6670b9c17684baa65f167c2cc873ea65312c4148532599b64ba298dc24904254bde1b19252a43f1804673477392762d4c45888af0cbe199c3b9520387da48f28c3cff3115542b63f5889c9fe7182430389c09f73025404882c104020afa7cdc60511553e3e3f8827d056d24ee49d8b669d3f3a7c7524f7f81660df406b8b369eeb06b431f4e4188fe39027afc093012201640ad8159013e03827a2cae9010e2a8c72fc3371cbd3c2e19e887283bf03140ef81a901353bb604b8095109e3dd275bc2090881391e2e4918699f7182467d4963846e0e7a37dc9630df5382627586409b471dc435b88ab06ca3fca699c0dd073d34a62de85c910e124ee49d8b6a991b1f9c6464d099f1e12d24b4c33f097524ee039807500ee24ec4b490f289ef13dc455494d81822cba49dc6cd169d1dce1eb8f5f07de34245a547718ee638245ad805d0ee2368c7cb8097012215e43d885708ee738245ad8b6712761dcc37a8d291dd924ee7048b5b0ee22d5c090865f00ba368c7cb894d16c62d9c04b8095012224ec77187c90fae15cc5af87bb1216228249dcb670ee204745ab881710323c2c5af47738cbe1dcc59787711c122d6c8568d2916be34cc49d88a51bda25345b187711c122d6c8568773165e34a45af8d330cbe22cc5438d5500ba368c7cb809701222d2c3f58ed50c7924ee7048b5b127625345b180e50202487c5a54d339c122d6c49d8b67129a2d8c0498091079234cc0a880ff167534a63b88d2916ad371e40c8ee28ee7197c7048b5b00ba1dc46d18f9716ae25345b180970122046c34e85430ee615cc59987eb07e2371a704ce09129a2d8c3b88b570f9a197c4578a891c16) (ReplayFast.packedGroup 6 0x23dc22989369d9324ec8ac8b529c7301843ff8b569bf703041e7837c9ba70dc428c89c0966f10148e949f980c22d5c04a80910462082c15d49d581ae256e206839c92833ff404f8d14924b1f943e047af841609da3b9c7e3118d047647e90ec80c32dac08e8f3700c1048620c8e3880c32d9c5b5811d00c22cbc6fd81211282379c4928b46824304745b58dfb20162d2c7768b5b02421dc44558061165e024c04880730f5e1dcc59987cf1e5a43dc4ea81528f5f04745b58dfb20160e1c46a81210ee222ac49d807300ee27e47a188c10bf621ec9af4773823a01844648b2e8c5b1a6c6f341219db62dac08e8061165e2d9c4788121168643b420b869b1ebd04865b3811d070e2dac47888d90886235440b807700ea01cc8d28ee916761dbc02d805900ba12ac1e5846d06e2091c0908b3315962d6c7768838824304740308b2f012a024403a84191f1e0b0208ecb6b12b62d8c3d7812116ce23dc5a187731512382c4798b5f00c22cbc0498091023a3fec0ad411d80ee01d4039811d0c5a2cec3b88ee91156374c7a1411d96d618b459d895b16c61ebc0908b6711ee2d0c3b98a871aaa2a246b88e0b11e62d7c0308b2f0ee201d403980771eda0d8c455811d073a02cc06b8b470c32141c8798601169629147fd92fe948b025c04880e5026e3d44320411d9de22d9c5b5862d16761dc41b188ab00c22cbc5b18f6d12b61ebc09088f716861dcc5438d551512382c479876f023a025c049809100ea01cc03b805d072e054407281071696190431f90f30a561bd42fd8ff30c0e3b2410085290ae645e4404462d92b62d9c3b7805b148a3c1c23a8b3f0c5a2cdc22c906506ca0e647b2c203048518b65b5812116ce23dc5a188f316be29145998b630f5e18b43b94f07948a2ccc5b5812116ce23dc5a18b6307ae256c3d78773150e32fc5448e0d00c22cbc049809100ea01cc03b8f07234a08941d48fa106fd3c1e5b5812116ce23dc5a18b6307ae1ebc3b98a93127e23cc5af8a4516660cfc25a8443097224ec5a9895b151e3ef45448d710ede04740308b2f00b63db473b88dd0166035c40b8b471f4e1ccc30b4a4596d604845b388f7168629141258b6307ae256c3d78773150e32fc5448e0b11e62d7c0308b2f012602441d580e51ff60562522cb3f12b62d8c3d7876f012a024403a807300b601dc15b8215148a11d478391a5048e2a543aa837120893c1e5b3807500b608bc75dc2d320c934ee22c88dc948b024404a895b056e085459f8b6b02422d9c47b8b4316c60f5c3d78773150e32fc5448e0d1c161dbc08e8061165e024c1d480e502a202cc1bf8b3708b23aec46e495b967e2d8c3d78b6b02422d9c47b8b430ee62a2470588f316be0184597807500e601dc4ad8b3b07ee10048d28f911665256e5b5812116ce23cc3b7811d00b601744ad8b3708b23c6a4adc3a316c61ebc5b5812116ce23dc5a18773151e343c5448e0b11e62d7c3b7809701220ddc20e8f65148a3c1c3f98b5b12b61dd428388411a7615c24adcb6b02422d9c479895a9e0f025c048805d1e0d29165b5812116ce23dc5a18b630f5e1dcc5448e0b11e629127b2cb6b02422d9c47b83a307922d8c3d78b430ee62a247068e0b11e62d7c3b7811d00c22cbc77884431efe3fec049809100e63d92778cb6716d60484479876f023a016c02e8f1a9cc71a4431747af96c62dac3b78ef082432d8c5b581210f921f5c73187ae824304845b34f6d92762d4c32f866d0cce3e1c5a38b4b01ae48126aec6011ab904860908b629ecb4c0431785ff0bf2046279dcd710c293b7e13283be9dbb029c35b4121824237ee3b7811d00b601746fd4ec986c6368c1ce822f1fe539ae206869101ae2992090cb6b1f022dac3b7811d12762d4c3b8807500e601dc3cd81210cbe19b43338b47169617e476e88d9260a22ac3178a5d08863c0c05989d3234a3b241be41218f361dbc08e8061165e025c04888af15122a3c5438e0b1a1e355446a88170eea1ddc28381210ae215e42958a27100a1ea45998eaf04aa2cdc59d810725fd36560e98cf188f212da3d7ce6b16bd01865b3876f023a3cec46c8edf1e762dac49d8b5300c22d6c3d78cf7151e3cac5b18a5d127e3d945a181db0ede047446c8cf1088612dc23a88eb0dea12ec18589d300ea01cc03b91a506f6089459987af14ba274c9218f3b14a635540308b5b12762d4c57480871546087c6ca8403167611e41be80b301822d1c7fe8b4b0cd2328c8674f6596d63cec3b7811d11aa23646788443102e01845ad807500e601dc23191a515962ccc20a8d949e771ebc67b8a8f00c22dac3b7893b16a62d9c47988f118c62d8c33988ae9e5719cc77947af8f5e2d9a772c4b709760c2c1a14d618a9a15c23d7c7af1ac22d7c0308edd96d623cc3b7811d11aa205c5ad8edd02421a3c5b187cd0eed3b7676e8b6b11e61dbc08e88d5102e2d6c04b8091202e15e47ea8b630a0e3cec3ba4edd8ede04745b5930511e6235440b8097012201dc3e487770eea04842838f2b0ae11ebe3b78b67023a24ec5a98b470cde35845af8b6b16ce23cc0308b5b1eca2d8c3d787cd116a2a447028a8f1a1e3c0404b80911eda1ddc3ba81210a0e14342bc8571100a14ac59987a91d5e2b8c10c8285166e3b940978d751db93db65b588171df93d965b589251d9f200480b4e6b8ede))) (q (q (ReplayFast.packedGroup 6 0x352e5168b2f00ba01845ab8ed30d363d7c20c87711676374c10a8793126e2d9c7d8807700ea01cc2558d4b11e2233c2538863167e0e543e04a2d8ee201845ab8b3b1ba608543ca85071ad601dc03a807300ba46947698b47126e0f2c49d8b530182076c5168683169603bc30c8e85825239064c28a2e945b046c0308b57126e2d9c02e84ab145a4cea6e9cd6b12762d4c49b806116ae2d9c03b807500e601748d28ed3168e0f2c3b88097012243cc7208b2f0182076c7b489d1167e381409480ef16961a0c827857906e6374a720ce8514f601845ab8ed300ba3902742c07700ea01cc02e91a5070e24dc4e68f91088628b446c4e418d363d7c20c8b331c822d6c5168d4a9c8301845ab8fb116be24dc19f87d31cd23dfc5b54d6b92762d4c0308b5716ce3b4c5a3866f165e28b46e44d6180c22cdc5ab4d3588a623625a1c5070f3129160308b570ffe02540488075057e3ee413e464d9bf2017435f87af0c9924de5b58b43126e2d9a323c06116ae025c04880770a4a368c3488d6080bb017474f8b63148a2ccc32383ed1685291602e83c900c22d5c04a8091261d191e74f8b6300ba2dac6b58b6680bb29145a1805d1d0e2d9a02ec05d00c22d5c3fb8b5f0fca2d6c4208a45168601745b187c900c22d5c3fb8b5f0fca2d6c3ff8b330c8e4a6459d46479c822cfa02ecb6b16c6191c5228b4300c22d5c49d8771012e0254049809100b6017469a85790f223b5441d8d7508c61e1447b869d0812139a69aca4516863c1c69a8d7516cd34d60308b570a4a141c49d805900ba3cb4379464780c22d5c3b886470a323c0c69a46478ee2025c04886469b4718dc326806123c22d5a5a7c0b307352916783806116ae3a7c5b18a450c9a2d9c5a787c90ffe1fdc3f288b716662d7c5ad8a8f067e3ef47348e84969f29145a58771012e02445a786478af215cc323853b1fc12d3e5228b4b00c22d5c28c8f031fa5291674f8f0700c22d5c3b88b67148a368c5a38525169e1e143ca88a9071e18ca6d1cb67148a3a7c5b18f0700c22d5c3b88097012222cc5478a871f7a355477387910f2a15cc40b8ed5047a08dc2958b5f166618f419f87dd0dea368c5b58873119a3cc2773ce9f16c63c1c4598a891ae22d9c0308b570ee201d403980770a0e146430c8f03016643cc4558ff3046e3b9a522c93b16a63a7c5b18a4516763c1c0308b570ee21f243ff87f70fca22dc5998b5f16b62a24547833f04aa35c47de8dcd052239a410a87970a0e14945a390150d7e3a1274fcb67070e3a7c5b54f0780c22d5c49d8b531e0e2d8c7698b470cc219bc5a58b2f0822417a522c06116ae291432f8f0716c60fe46d84f0792762d4c3398f6d165d29161b18fd5148a2d9c5a7c06116ae149449d8b5316c61dc43c28b4f0f221e5c3e487ff0fee3c1c45b8b3316be2cbc549833f03b624fc79484ba969f01845ab85250ee23b545af88ab163e17f44e082370f2a1f243ff87e5116e2ccc5ad8a8f067e3ef47344a4596ce3f545b18b4700c22d5c3b88b4f0f921ffc3fb87e5116e2ccc5af8b5b15122a3c549833f1ae23ef449f8e691ff629147d092110f2d39a640b9292948b2d2c7ea8b630f9222dc549893f150e35540308b570fca1ffc59987f716be0cfc1b180750f1a08dc13c8e6907ee4b3c52290449cd32d2c49d8b53165e1a748f68f7908ea39a4320504586c60e6c1df844308ea12d27fdc3631fa71dc469ac07500e601dc69a4fa186c624ec5a9839d073e0fdc2218af1165d2d3e1b1877100ea01cc03b8b4f169634d682790f2969f3f545b18b4712762d4c4598a871aaa2a3c7de8a891ae218dc1b1806116ae1dc404b809100ee2d3c1fb83f50d3a2ccc2bc85771f422dac283852b24ee08dc69a86150c7a1e4c5af872d102e1f747d34b4f968e2d8c4598a891ae22d3c5438d5500c22d5c04b809301223f4c7fd82371b4618f4911852b01ca15cc90881509ff701845ab87710f2a48441ce4b4f80c22d5c49d8b530ee21afc5a790150a0e22ac3ca82371fe53f4e0308fd316ad3f561b1806116ae3b4c1fc91d31fa73e847e1c017046e2b6a7d0c77100ea01cc03b918721e53e461e5837a9f1f1bd44774f8786e222aa7c0c93b11ba235c1c3891e9dc3074c7704f7f870e3b627a1c5f911553cde3df8b5a9e5b24ec5a986bf0c9a1e144598b47151235c480a4da380ea01cc03b86f521e63fcc6d14f0780c22d5c11b80d70c6617fc2fe89c09de30dac24a83be9ddb0d8c08383f707853ba600b80da9dab01845ab882716cd38e61b18adb1d52005c96747af80ee01d4039893b16a62a246b88a7b00c22d5c5b38771202a141c7748b5f16d624dc3d78b431daa38e43ca82311fe643ca76ac06116ae1dc459987dd067e21cc41f884116b61f9488a47af96ce3ba45af8a7b126e2d0c59f8ed500c22d5c3b8807516661f7419f8873107e21045ad88ab0fca1f041b587ae9dd32a246b8893b16a64054283806116ae1dc441390bc9db72a3c6e68a891ae224ec5a9866d010e2a8c3ee833f1f4e0a5c2cb93249dab2a246b8893b16a64054283806116ae3b6c4138ed516bd3b6e0308b570ee21ffc3c84ed5951235c449d8b53202a141c0308b570ee2025c0488e390f2a08c476a8b5b11560dcc4e0853d0ae53b565448d7112762d4c80a8507151e343c04b80910fa23b546694937967e) (ReplayFast.packedGroup 6 0x1cc3fd8b630f921fdc5af87e516b61ffc599833f00ba12ac86e8c91151e3ef47348a93127e01645978af10f4e110c5b38b3f1fea237202cc93700c22d5c03987fb16c61f243fb8b5f0fca2d6c3ff8b33067e017425590dd19222a3c7de8e690ee2016c02c8b470a4a191c3cb801b048101660308b5700e61fec5b18b6b126e1f243fb8b5f0fca2d6c3ff8b33067e017425590dd19222a3c7de8e690ee2016c02c85670f2e3d641208201167e125414683c680b301645a5860d12762d4c0308b5700e61fec5b1866716d624dc02e87f716be12ac3ff90dd0fca2d6c6488a871aaa2a3c7de8a891ae22ccc04980911ebe01d4059815301ca0edc91186411f1e3de441f850724ce1cb430a4075969624ec5a9806116ae1fec5b18667126e01743fb8b5f09561ffc86e87e516b632445438d55151235c404b80910c32185c28386bf144e15c202cc93b16a624dc0308b5700e61fec5b187c90fee2d7c3f28b5b0ffe2ccc19f805d095643746488a8f1f7a39a454487710126024402d80591b46041c3428b4702a619b405980e12566005c28382410f2d01ce49b807700ea01cc02e91a50556021c1f183e116c63584597408796d602545b18b6711e224ec5a9893700c22d5c5b3809516c63ec45af807700ea01cc02e91a51da62d1c1558d61165e03041c3808711862364201844316660e0c19f8e0d0f0902561558771012a2d1c6f78fea851b1dc403a807300ee04fc5b590f31de222ac1008ff2812b2d9c04b8095051a2d7c76a8eb8851b24ec5a9866d00ee01d4039805d234a021c6cc828d115a0aac49b84ab00ba01845ab877100b2110c59f836b1156193430780170462080c100811b1e9610948278e968c1f0aac59f836b08860a343b880590c9a080c3078f4b209e2d2a326c2ab00ea2cfc1b587711156110c02d80591fe60b4c7a5460f80ee01d4039805d234a24ec5a989371c9a2a3c7de82ab167e0dac5b38445088e110c433828d010e12ac0308b570462080c599925b1db6205c7c0428d927624dc03b807500e601748d288ad010e0aac5b384ab00c22d5c3b880950122016c3c987950c1e0a3440b8ed50a322a3c3268b5f1ab22cfc7de914906f63da4221844511b2247c92d82d304120aec76d8b32810f085430780868f0b27c4578460f80ee01d4039805d234a01845ab87710f2a14945a382ab0a0e24ec5a989d11c1a35fc544828d16c63584597866f1d890a360308b570ee21e542928ec9168d021e155806116ae1dc410a87950a4a2d1c3c98ed516be141c40b893700ee01d4039805d234a4524043860f16c5021e03b807500e601748d28937229224ec5a9821515d2021c5518d611df62cbc599866f03b603047e2833f256625f44f88a79025204bc8f681ad051a0cd47d3884521a9183e0308b570ee208543ca8525168e24ec5a985070cda22cc5448d710c2a01dc03a807300ba46940308b570ee208543ca8525168e24ec5a9866d11662a246b882ab0a32356428390f3209e2d2c30c83790ee201845ab82150f2a01dc03a807300ba46942928b4712762d4c49b87931daa2d7c33688b3076243cc3608a87152624fc6aa82ab0a3235640438aa311563fcc0fb860f1d8212ec4a8833f25b9183e0fb807700ea01cc02e91a501760e8c49b893b16a62ba455181d30e5e18f4307852b12ea3c7c493853116b50aae5b38937095601dc03a807300ba46940308b5712762d4c3b880950126024459d83cb145a2d8c155865f11662a245478a8715222a4c6b88e0d1f7a32fc6aa8a4f127e1e145a391491382046c3428b4b1d9a1ebc283854f0c32405405986bf0d8227e43c988171daa2d7c52283791a961cbc399922301ca054420e82bb04963aac258887910ea1f4441f8f369a9724dc49d8b53203e3d1425d4a4580ee01d4039805d234a24dc1e5893b16a622cc5438cbf1d9a2a2470691491522293c6aa8a8f1f7a2ba404a8091010e2a8c1bd84451db644d459982bb04963aac23b84af203e32824fcc07700ea01cc02e91a500c22d5c10a878f1e520dea3d7c07700ea01cc02e91a5167624dc1e58a2d16c624ec5a982ab0cbe22cc5438cbf0f0a2d1c4e0868516963b345448e0d22922a4c49f8d551bf201845ab877115d2025c048808715461e543c88573042a205c76a852b06f61ebc5af863d088a1b0489a86f70e5e3d14650847709711e1649b807700ea01cc02e91a516760f2c5168b630556197c4598a891c1a2d9c0308b570ee214943c28795042a37bc8ef837e938324dc02e8a2d165e01dc03a8073234a2cec1e58b630556197c4598a891c1a01845ab877101823da410a87950a0e4aca155c93b16a624dc5168b6300ee01d4039805d234a2cec1e58b6700c22d5c04b80910af215dc7dd8507168e19b44598a891ae227042a18b4b0556045c7e549c1945a01845ab8fbb012e02442bc8507129a2cec49b807700ea01cc02e91a507962d8c49d8b53168e19b44598a891c1a14642bb84ab012a024c02c9277148a107c4e08153016603841bf8017042a3a424e0c771020219444e089f91155253649b807700ea01cc02e91a516760f2c5b1893b16a62d1c33688b3151212ac20e92b31ebe2532516cb3b16ce24dc02e806116ae1dc404b80911da63ec45af8dd3042a1e4c5168b2f0d363d7c2bb84190a562ccc19f8d4b16b61f4c7348a5f19a5)) (q (ReplayFast.packedGroup 6 0x11a41cf535f90b623a2861d35f08d211ac861535f91520e7c9af86211b0623729b2c43f037e05e29afc8a901b20e7a9acc8ef0fca21829abc451089e01aa9a6c7e500ed187e45287970a4e187c9a4c8dd267b117422d806aa677236446a932588ba360a861c8a500d6360c861530f88b62b9a986c0f124c14c16479917ea5ff125477888ef078e100485252e587323e0c1cf518d9216463296ec8a510b223bc2ec87c6a4971c3492552c5976e302c5ce8e6b1701392e1768e4aa5670ba49a452af82f201ac0df845b25470b3c21c529991d223ac19385dd00214a5e0658e62a5274a4c5cd87d5187d4a4e3e687db1739482662287db1745016602c9208a4ff016493f528d80b24a5a93bc059258948e602c9238a31b01648c6517f80b245fa92fc059254537a602c8de8801701640054dbf80b236fa6d9c0591b65367e02c8d9e9b1301646c44d8780b2361a6c1c0591b0535de02c8d769a6f016469b4d1380b2344a818c0592061339602c8ce4996f016465b4cb580b232d2009c0590025004602c8010802b016400a50d980b24362573c05915cd20de02c8836a05301648144adf80b22b7a545c05915152b5e02c8ad695a701645694acf80b22b3a563c059158d2b0e02c8ac2954301645504e7580b239d255fc059157d2aee02c8aba953f016454f4ca780b2329a2c8c0590b21296602c8a58808f01640234c9780b2325a035c05900d521ae21f8439037e21aa92dc7cd044e1ddc176837aa4b31fac42892498a821f12923c05900b6004400a801300821f12918c84f1ca21efc2a0805ca4231f343ba4d3d880234f2188c337062221d2903c0590daa1b4403552058bf219ec31851fd915217f42ff839d045e00f28efc3e31921477633188ae88df035c23751bb8802443a8d3c3e1248546663b587691479465e3b287671479461e02c8d9f11ae45e617f839ea2e3016400a91969ff3016438b87191ff1454e3d78cdaa26723a457183c6a2530164573883aa23b22942d985b50c65445602c823d24d21e542d99296a2030164384905511ce126464b86550cb618140884d2580b24aba237c059208e0e7469282fd033e11ba876c30105fe0e8273bc0d3081239da871c73523c647f2870c0590fde15cc2b7869b008d435623a88eea18b195432e8685022142fe02c860700d62a7c2c286b2851f21f414750bd80b200548cc4b3f80b20f0c3e18b3f0f8142b62eb906b8c021af46ae86b3208b064c7294ffb979e2f2c5e98f6b17a1278604f8110895b125c21c832711dd0e160e3906a830b0f3412a87cf044a1de45298a5d1a5632fc4da89d30f4a1ea41d383ab070a0a441bd837f0b8e06b417284ad030a25644f04ff5914e1f0c82d8ff3865609da7f5c0590db61b7c03549ad867e47b45c384110fb212d4221825517d60d941cc8215052226b465f83a69fc318243038a509e4b1f5c7924fd5822a07227e9c0590026004400a89fa9f970f5c7d24fc580b2149463587910f2a2c8c2da82ff00d53eee3c887990af21d9c02482409a831fcc6a04fb9821a0f1a7d8c85b11dd394e0de8e529f4306540f64f8f8fc21f027c0c16d087d3dfe29f86549ef320145744f6d87ba2e9a7afc5e310e13d66114825f131a266a7a5c49d093646927a2c25504b608a279bcead2626256279ac1eb0ebd3cc6024869c9e5b21544734f29809215c2783c349113d0ace02c82b3008d3c0e20c8a649df703f403c4eb9882a2e2c3ec8eb89dcf074c8e64edb84ce0af276ac099199d3b4e100930d04913b2617e84389d730ffc20b8415174e2dbc5c582550cca3d247eb87a49d3f2f8c1128b8e9d230f2c1ef8b8c9d0f1af4359819302ed39a603286f29ca7029c0bb4e1980b223ac59f88e69bdf01640088d869bd721844774dd3977221045db4da38b4e16226b5c2d1087135866a586bd0d66064c6acc5ad0de5352e2e585a306c133b674686bd0d66064c2d886f293ef19bc4fb4cc984d20efa651c0c107c24aa25b5c1f103e606546f54b6788061104104827896b72d6c5a94b63865a21825afc3cb0cc203bc06081db19ea3bd4094408581de030433283cf19ea275c4ee8d711c0a25ac30b86bf01092d6e24c8bea96af33b467a4b5380b2004c00a801114a12d2e2a68b478aea15dc2d58528967f070c64b4b3b844a44ca599c5070ae92cbe02482c095d3012415f4ae38656016e02c805a9547016438e90d90026004485c803f007a0f1a522c3cf19e9217e410928a90bb01640c7806a8ddb2174041885e8dd31ba403386ec945b43d4871406387be497a012c02500c50ebe01283ae944f1f5494c49f98072328a4e8c037223927061f392e4929b0f3c79a493b811646ea49bcad522511ebe1ef8fc48f4f20a491847858cd64a323b8c7cf15c5193627790e08c8f214c8b8460f8072491a2cec76b217d13b61fd9152870f13b492c42ab86d6496a146c7652201025e0539248812b15d42e68578812701640098011002a2842048c5d90fde1efa043c0590026004400a8a7e80ef394c030407580b22164653805d0f8501ce053859c80c30164008801500262c0a02ec0591c31016e0098cc880b324dc255805d00c22d5c3b880730f921fec3ff87f70fca2d8c59990dd16be2d6c19f8c91151e3ef46e68e6900b22cec12a8291042a1e5c28385250ace253202ccb6b12762d4c49b806116ae) (q (ReplayFast.packedGroup 6 0x1e1471087ff04f6084c21a94670d711e163c687670e2e121424a8371010611d449088ab0c02159c2b187e50ffe148c3ac827b0396084c21482cf00d606540f3839f0f0a2ffc62b8bd5189a2e8c6fbc3e319851e165d38bab16de2ebc5dd8bb917160f6c19f84b91bee1e123dcc7b904253e8638b8fa108561ae48088e8c9f431c5c24284951f423884404856328d2159c3ab946128c951a638b85fb0d66519e2eb88e6a8cb141ca2e546393ae2a244578bd3170a291460f5459a8b22eeaa30c22f06e23a3467686b9114a10d41cc82a704253e8638b801b11c23e84a2fc6b30bf614a42d585510bbd3e8624289210e2e125404085070b963a3434492190eb23e8406b945d98ae5164a2dcc5317fe31141f19022a8b32e9c5dc8bb518ca408a48cc5fb0a521fec9a48918a307460c3ab88e10dd9515e1e483d1078642e2a2acd0d074d514e54283b11d693e066928f80a8a3070c0de8440a89f06f40538118a89b245c79a544b8f9a1e946b288b0a89319b43318c3d0dfe308a90ac23d080e0e82550c90f242a2a82129c253288f21343d254458e161c1c9f0c01327c1510e1a5848709c934fe1ab87ed057d2ade234882f11ad171e1b28ab6852709545478d0f0f4a171c5438cbf05260eac1d390430a6a06b469f5125988e14a42d58577103244928dcc5fb202246e2a20d39d073d50fe319862b0166197c6c6837ca27f1b4c2fd8d1311aa360c0c8819b202244fc35d543d8a2a15cc2d18504a87708bc76d54398b624e2aa1bc6890f7950d6455836706d20102a19c8a7073950c63b187bf0f8e1f9c13b4a6d94da25eaa17d36d0cf64bc2a16c67b240a035c31785b115ce367ca15c239074150a632a86570a9604146f7542793d611f2902c0d724093b9e77384b8a84b2f3440c8bd0a8471d8c3f387c0a8430fb488853b38a864ecaa0fc32904ed50767468572a74f1c749d3541b8f8e4ee46ae53f18fd61f12657c8f3195d4e9e38d805aa69b1d8c9a64aa381fe10923dec7630fca3f121c2d21710324992179c1c106d611041c282f305a515162a2871d0e361ef447188df21b22a8c4538060a1b31c7438d8f8b04ea4364453836d27ee1f1a86cc275078e4fc4329859c9f170dbc00882751f711ef62a2871b0e3a1ef4086836f0022126c89947bd8a8a1c6c38e87bd11d212544abc49b1fa51ef62a2871b0e3a216c42788e5194e2b8c86c8aa31f16469485e801d114e22a44ab83e70f862c1c32f88b71512382c90b87e513fd15163de854528351ef600b93df0f7a126c24e93cc8f7b4f7c1b788ef0f7a3ee22a2c54511de3ec49fa903527ee19749d388a90f6300fc1e34545893612744708f8b279a1ec403e87690a8a0ef43e347b19b0e1ec2a0dce2311d6506624a849b282f12747e95415888e12eaa08d4110881504e6a988d908ce360aa08c323078d182e42b860aa81f145c3154f7f8cee3dfa772c9c71dc9503613483c6a817087c66754098936127400a54078c622c8c06d540584d20f12a01c7492805365e3f98d96a7f310049fc54038e8618aaa00c7f324914ffe386907ea7fb1fcc15c53fb86960ada9f9d3df0e3a4fca2a2c0150a8a4e9a924c85924914fe624e810307894fde2a48040a7eb043c9d553f3a7be1c6c00853f1a0d20f1c7dc93ab27724fb401e5069893a41a29f1d18327c532363b18c8ca7df283c4a853ed8a921f1a9f5c3fb27214fa623f843aa7cf431c27153e5863e227a9f1c1c70bba0cb49f0c011002a28e28c1c5dd038e0cb40094339a5660ce414b41d583aa460a9efc10d0c0a19729eec5d10ae14f6e244805d06c60fcc2438def07854f6605b8024a7af21444298deea7ab267c4a853d38e3a043c24e807f206a1ef49d3865d0c0a01e29e8c84f120223b29e7c36307ea40e29e6c5490a9600440204f8b84e61dac00988591f154f2e0cb81eca7930054008801315194f1e1b183f527211ec692380610f62229432e53c592b24f0e4a18044a74719cc3ee93a323d94f060ce80dca77f37bc24d8ae311dd4ef615f82bd05ee0d729ddc36307ea33229dcc76b0ed200f29dbc7c104ea01da9dac2f706b54ece3f987c4a7631a347f5862ea75f08dc1ce53ad84ea126c1df53ab90b2216c6f753a99242239a9d3d0d90c0619729d2c53f0cb54e8e6fb88b6a7431254477539f869a22729cec36906ce28e298fd2a501de3da44a686c30d82328c113931ea7371f341e888b493df16d448489ef09c6137c0cc841700d60bd421e8439209206d41b986cd02f127be2da82fb00d6064c448843b063627ba9ccc41509be13841a8819900d54cae331932b23b94e5e80288e910aa37ba9c9c8d327254e5622c8d3b27270e6c0698acea72309b41e1538f810601ac9c6835f106a0c0a9c6c897111a0c0a9c5c46108be01aa9c4c6070c1228429c3c4050806011a7d7c6791f5d380e36e8e02a70b23d482a5383900e1a3c20188c6a7030fd41b1928ca6ff4dfc5ba83d716e14dfe1f783dd178549763b0925d0ead3b3e74b8265007d32be56b936f195d39ee3478ece995f235c46a86e51b3d007e136848b003e39ec08188a7195e329c716537d84260e649bdc2f305a94de60f1849d020607229bbcec723994dd61188794a3db0cfc8f65373845e0e629b8c8d911aa4dbe4168d9ea6db17e42fd8c14a6d7011c2b853698dba1bba9b3c8a90466) (ReplayFast.packedGroup 6 0x3e8446a88e32952241c46e842b299a181c35d54a9a96a3a34a358fa111aa238c28387c9299e304ca54845311b952a67d088d511c652a4a5c54cfa96a3a34a358fa111aa238c69d827b112e242ca6686070d7610d4215816d0a2a20140358245060553367468567299a18043048b0ea99b1aec0ba94cb960e2c3a998c7f126615326008801ca98f00f4967546b84f651ac62d8e8d293a5316a608b52a977095466a546ba96a3a3413d849728d251aa63bcc7717a60f2c5fe4c7798ca31daa5ac27b29762faca5a8beca9870d8c72a54b59d1a5274a608b0b296a1ae2a60c717297f1acca5ec6070c1201f2585c01500222c2c29454bb9d1a09eca348beb0d6652d45f654b998463164a5b8d1b23b952de6238c551b4a3162a5ac8e311a952ce62c94ad177d1e160508784a8d3181c304807aa56f31148fd8c529c2730448ee8c2084f74adc13d8e13295e004c24b946923714ade13d94af256e004aa57c1c7037e52baa58c33f17ed52b66238c5517ae52ae1e89022a91352b462252b780fe384c2fd8017291246e2709c27b1c264adc3b3878d2956004c0b981c7295f3fa435c54ab86e20ca4a51c2d104254c6e24b849900254ade709837104f6006c28385291d1a01a495b81c70026017416884972956201c62d8d3b29464c6aa56c81918a552ae0e380130922125c24082d100ba0dc462d8d3b2946084c1248805294d52a630086ff0d76247c21588daa94f528462c54a3914a237421586baa943311c6008c5517ae0f5c81152b79f421ae40b98013092e316a8e3cba524063002709c01b002e384c45287810a523a3403391c70d65384e13d8e130f1a1f943ff87fb0fee3fa495b546398be518c6b88e0d2942303c7628b84a94343741be8be5294203045e28cc3172552865b68cc316e1526e5f48bdb07622dca95bd49b256e071c009805d064a084c454836d0d76064446e9498a56f1ae40b3801300ba0c9410988a90d65384e13d85510ace006c2948e8d293a019ca4d8069002e004c0bb832d0d72528435d86010b3a1c9ca51880704924adc2508e13294b241c62d54a398b6237446a890b121e20241179018a893512460954a1802e05dc35c88e311aa2faaa4dd49b293b071c0df86b8a937005c009805d02ee0c9435d88a90425524e24e849b00251e160c781768d6b1ad47d7427b84f617ec3c28081002e4044a44c177031e4dee2b3862e894b31146d28c5284171f1c10588aa84f71e1404180810f9252243b3878d04f6160c2e985d70baa47442b387e50ffe1fdc9bd949309494dee151937b0dde2faa006c00d115d4dee62f949b11ba367c6a9849f06da4dec109824b2939527e0ab8159032a0382a4ecbe7293a51dc5f4549d951e343c66a8be4a9374ea4a4ccc5718a62e8c5ea8c4d292f21045135495981a2ee47628b82a753122c9d4427b8f0a5224040808304f61294291949398b6524655f88dca91f4e2ca46c3f30731522e2b385510ca909eea44878d0ece1e140418081002e11d438b8e990d6605dc4548065031e06440c688dd23a20e7c2b385690ac61f943ff87f70eb20b54109827b077a0ed4245815918ae314c61d8ba317fe2e1c86e93a2a9131e1404180811d1a005c00d852900ce05dc74c84a518b6519646e84bf11a93a6638b86b88f0b0dc474c85fb1a3e1e144009464a90f436c45854798812411aa32c7851d3240442159465202205b42fd808100361c5ca2f85830ba6172c2b38569100a1954a3c948591fe1d5aa3cc49500d612140f8862f1f064be48d9823324ed3a663c288010f0a1fdc74c5477a1ba22daa30c8af18953a663c283710106006c28387c90a523a3403380690b561fac4028e99114a1804a2f94610e02177435694770492080c69d843f089a51e2a3bc5dd06e2020c00b948511ba51dca3c847f28fd521662f83710852084c13d847f28f234eca41d483177d518600d87851d1a5184a2fc71710aa517a74cc6bb0d6610ac38087170bba3a62a41cc59174a311ca3ec2251eb93a661b88083002e2374a3c847f28fe3a64a3b547986b2246c44f5477810602041cc839f01ba493c1fb84a68f0b0dc4a3c87850bf64044215816d086a005ca3b87110ace15a440385210c5e51f40355373881e4dcaa40c40f073151f674c947ca8ff31145928b65189a2e8c5ea8185177951f6041808106060d7c26084c708fe425c97c80da8f0b51e43fd8784a24b09ec1094785a8f21e1400d84750ace15a42a8880718b6427469d88dd088631545d28c47224a2efc0318c00a8f730f46098661184551e63c2947328ef1e14a30d46118b551d65cf8c4118a227045dc51a3987a468c62c54738e02316ca38c8dd11aa114c48f546f98a6315ca36cdc7188951ae35d94698856519646e8c5aa71f0e641cf840d01b9460e69d8c5a935b307c60c8da518391e1638b94610f0a1fec38b94610f0a12141b889ad202217ec21a842b02da1acc45585830bae081c4738807271d26b600d871728c21e14242849506e2020c23a85070f9214a474680690b561acc35c945f0ace1fbc40388a5086a23848c1827b118a084c1e4824918a62ffc5ea8c4d188a2e8c61d88190eea51944d65467a8ce51a45bb8669180d51a6330866516f9519e60b8c030cde2de2a32c93f14b951867d0858326913e8635c842b11b91e167d0878d0ece1c5c24a83710106))))) (q (q (q (ReplayFast.packedGroup 6 0x440bb44318d6646bc7d043b78eda0844009820d10ae23a444b832e84f7550428c83b72a82181ca8384f909ea10c413d88070c0e551caa5954d18b5553e38085deaa9b339c84e845b094e5524a9c88aaaa972a7c62d55478c0e551caa54d5b9ab601f2aa0c4310ff609ec2d88431076e141c29485fb0c521b4c90388070fde550462d849528fd55061b294e904663baaa9cc3652a7110c621885192a815526192831f06054d3e248836b269d5506218851704f6159c2b19541086213e427984f50c0e0edc35f85070f92541caa486cd2a9a553c37694ff2aa6120400a87110bbd554e54f845b0d9a247c46b554f854653fe62f91fba9fe47ec6048c0f1b4a3032aa6c7c92a9a553c62f8c1323f753fc4d6950129f647ec628555198be520aaa7c60728c61952aa6c497002a1c5c42c85deaa930edc21886072a0e13e427a95490c0e552e35e84331155552662d9547892e1c5c00a55418862145caa05543979a0f445da5541aa860edc13d8a9f0d9a158c21884f909e613d430385072a0e2aec22d95410c0e1f24aa38ce7094d551e192831f0606085462c8c47187a304c3368f5caa8b177c00a5543876e10c427a84f30ac6316caa0c4970932005438b88550bbd54fe455837306e22c1aa7bc07b094d10c613d94f7086254f63698c5aaa77129ca83c1c72a0d54e61b88244a9ef10c429294f6aa6f1c4c1518c9711cd54d66108bbd17aa29145c354f784f610c436483b7090a1b5424c81f1092a481c36986290ace16c428385510ad20a8ca9a82fd05e253dca2e82f105fa0d9411c9536a9ef2014a7b83652a6f0e6c21f8423289e4c02a9ad4e9090a1254a2e94f78fd62014a3f42a38e260a8aa74c36529ed10c613d83b70f9239bc3c687e50ffe1fdc21894e90d9a316aa74ce6f0a0e54d4a745533838637baa74c6bf2a663164a438a8f1a1e53a4609866d1f6d54d62d883652a5249dc379800b098a247aa99c47f123e316c63fca9f08b6344a218c27b1cde1fdc3ff87e50ad21e343c08567076e1f24a9784310d9a31faa98ca8d147a5466a7d8a8498ff1254a4c4431892a125c242835f09321afc23a850718be10c430486a7023231fc20e9499293e2a7ca8c845b06060b3c51e4c7f9152317c2d886bf0a0e3494a94843f00d60b3c63f8a3c8863125c242835f092a526454f845b060610c4455552f8e265412a96c39907420da406e4cc387b6330aa82c5670aa20a8a1dbd5050a320edaa90c90915855426367806aa8c7071c388805d002a0cb43e343b7aa0a1494a84827b2a0a1e343c087c90ace47442b487e50ffe0edc5f654538e22004a7a5c36706d22c1a1dbc1c70d3e1afc23a85070e261c0c47187171156548436c951b1a26002c9478443076e0dbc05480a3083a2ea40a89462876f11d407083b7023210745d4949f28c50ede24d9493076e3d2ca299170aa431c4c3818c5f2a42315aa84d5050a325422a95c39f07320fdc06e5529833a067c1cf5509aa0a1494a84552787ea535aa92cbdd01de2dcaa84d5050f1a1e0413d87c90ace15a42a887e50ffe1fdca848becaa47317c5f495219f6e2f6aa47c363291d547e338866316f154268e886bf05462fac36695092a36317c2838be918ff31fc7db8a8f181a302c5c98bc51a1e52eaa8dc8f7158554263668c5f0db216c435f8507093a122c24d81f12a1222a4304951b01c203746cf951d87ee0e62a8dc475076e2fa4a8ccfb7181a301c5c98b7717de4e8e1f793a29e6b240c79a551787ee535aa84d5092a1a22aaa8acc45187630843338f5caa2743747388bfcaa234e2c1cd53e5865a4f92a82c27b2a0a543e3698beaaa1b0db41b7807caa1730ec3338c20aa13541c7f4801129f21af2a83c081037e3fa435e550584f616c47468e6f1f2e006430394f917d61af45f686070036006447187172812235ca81cd9f1fa154066048fb7188553fe52d8cf71afe2a3c4578615181d53f66088c2118ae53ee3318fb6a9f3064c0df8176a9ef34941cf54cd87ae22c27d0c5fb299a1ada4abcbcd07ba2dfa13dcfa112ae09eca7ac8dd28cb116c22e852300d509ee13d895728ca316aa79ccfb29ba1acaa57c0110baa3a9e3048ea6a8cb52bc24b9465298b1c5c5a95465892e52bc67d94dd2989255e4ab946517d553c662c94d311613c661b48f18a9df197432a8687012d53b643180608987131426154eb9aca3352a74cc37186a2f2ca5d8b98a9cf4e2c1cf495792ae2fb2a72d0dd116153460918aa892af53447d08781295e1c5c7f488e311aa09ec7f088ab0d7602b4a72895706e953963c08fe329be127aa71cbdd21322dcaa70c60914a1537e28c807a876f054c1db815aa9a309eca6894df0c0e1824a348079093d537e35b86b3037e3fa4a6dc083093d53467d0878d0f0209ec24e94d11152181c304803f007600f4a6e83c30d721e140bb8191031a47441cf85670ffe054c21254d191561adc35980ad29b93e867d094db237210ac46e94d1090a316aa68cfa129b609ec8dc817529ba10ac46e94af29be5384a6884a6a9c3125ca6254df892a316aa6ecfe909ea01f2a6dcfa1295e2fac8dc878529b3159c8ec54d786c60e72a6ace9f1751534e5eb83d1177d534628b807aa95f0204a5754cf9fd21acaa66c78526f552d60538112a9532f8c5f4902317cd51ae206839a9f4309ec74694b528d6) (ReplayFast.packedGroup 6 0x56d61b2876b045e099ca5155318bf618bc06880d906ca1484692806b08720b3c528477dab860d9413d85070f921df435f85b10ace39bc692878d0aa21fec21c8c93073e0e64a9481750d46217406e8135059e196ca985591a9f62a323bec5670ef956361cf814b0731492e009826329451df6ae1827b2b8e3a9c69d85070f92572429480670efa200440387ef14a2492c226945fa91231143ba8e0b14f22e8c6268c532b7a2ffa925c3650872080cadb495b82e61c64ac8477dab8634ec62d95c912b61facae18d3b249614a4033827b2b8e3a9c1b285070f9256d462f8c57291255d445788a5188a2a24ae88d331c1608543be524b92b6570c69d827b2b8e492c62d495bab8634ec62d95c904f6570cae38d3b12b60d94a2f958d2b960edcaec55db988a317c7ae8c56abb30d94455495b92b6572429480672b8634ec2a8827b2b8e3a9c3e4880914a2316c1178ea706ca0a8caba8d33271e2484ae788eb2baf1ab4220495bab8634ec4ad8563290a316a4add5c304f6571cae485690a5201a40338d3b0ac6141c3e4880912b6316aa30c1730e0a1ae24add5ad1a760d9438186b30d721d643ab8173120623bc0f6895b045e51a4a60886092b75224206883f114a561c4ad835d01660adc12595d70eea294c67b8d2b151e1e94a308c4b1816198c60d55d79886302460c95d58cc60032ae4c7fb2b91573e21782d12b223a64ae755c98fca5722a51d4a30025574e030958729d95746455924b124223a4475935f1fc22164ae7c7190025492e381924b0d723ec4ae6c17316a557263fb95c89a670d94226924f1a65572e7f091390e2e1ab46588b52a90b1c0ca4255c9ab8609ecae38ea70f1a0d943ff85231a4a53a421c8c9302da2174a9582cf147a27f4508801d292e29d2ae3c3650b4a3a34692878d0872324ca74817510ba0b3ca6e50a9810642a2ae2c275077d570e2188becab83560c96751b18bf6558c8d891b8a3a302043c2443197d610c4478903111aa235c7378a9f05fa1e048e855bf86c60fe4a6b88ab040e2bdaadec841206d56ee1af83029fdf08943308feeab731fec21855b7873e0e6420880dcaa5f22a435d91bd1fe14c2e47d930a88632fb42188beb0a0e1f24a9795b717d156c623495b0ab6f1b4c35f95b2ab6b0a8c3da90528c7318e430a55b397b653ec5ee43fd87fa431c72c5311a6222892ad8c3631fc61824a9555af972a47745c9443188622fb2ad6c6010dfe1acaad5c1ad194156a61df8135078d569e02d8def078956969c584070731568e3ff95a198aa31646278ba5292e2f5aacfd50d078d56263049588ab3b029c01e4d9d8c023672acdc1c5037a1ae2accc7050d7206d43ae4347868e0c0aacbcbbf07c63002acac36307ea0e62a71c1911fe14d6657183c4886310c43c0827b17d6237477e94e326b2547c0c88ff11155547e35b86bb0e2e3fa2a71c43117d61bbc46e951b04f617ec30086092a3e2694ac886f50e2e538aac9cc1b1e922e02a71c7c90ace15a43ff85231b3e2fa462f9477150e3554ac98119083a527ca715593ab12039431f8bdcab1322a41e3805b2b1200faac8c8ef2ad21ae2a8fc43117d63bf413d935885cf21dc17388708ccb547c60f8c0f0cca2e12a8fd51f180619ac5bb496997f225a45ce558f972a30744b48bf0a6b31c6403f808126b1563638c827b227135466a88ab0ab17454c6505589915209bc1e3558791524304a344939833624e2ac2d0f516a155367f495690e2e23b2a4dd49b17514f569ea82289bff00340c38fb688632facaa584310c1217ec2948dff00f222a4452954d17da01fc03482d5010215a42b388dd1d1a09ec28387191aa61ae44779019036a06f443087b7206a084c1c8839702b62fa4a5cd37f295152c6a588b9a9bff2fac21885fb1d1a552c304852900ce05dc35c9581086217ec300954d0a0e1f24a5c8beb086217ec746954b0c1214a403381770d721bd42b4856711ba23542a8860111522294aa6827b0a0e1c5c6a988df03e240640308be91bfe03741c9955f25f137fe4048c5f0f9222bc5448a871c1635544d6863f01ca054c6ff94e280c301842ce8b0288632facaa5843101023fa48de5225a44a22c2a71d4e31781560e04f803cab031c0c5f654b9a972304a218cbeb2a96555c21885672aba14a474680670d7602bc0bb54d9929a2e12585d023181110c65f5954b08622c2c5f5954b2a9a141c3e485291d1a154460980670ace1aec729865929712c2e5f5954b2aae553413d87171fd21aecab194d90aa214a4585806700d21fcc8a2885b1fe20c1c2ce82d7065e1ecc455557f87a20fa45b8557d979a2ed41e8837c9d8b30445de8ec5170d08b61168212aaf74c040ab841303e1361e6c3957984d20efc1e38401296955de47795690d6555d62838e8d0d661c0c62f8c572ae722bc54495719c161292218c567086155be11c8398aadb0d2c26f556b98ee5162218c4312372556c31755698bae3fa2ab3cb870c7e03bc5ea556589c6137c204889295470f1c1df8aa30079558e359955b0d7555863c2839eaa9b55345f6555f87820efc01e826f1bdd55768dc91d92ab707043c255598a6218f2aabc6b308623a326c3c0111b0e016c1e34c6598ca31dc5d3555597c653543bc5553844a2ef2aa6cbeb1dfa552e3698e6e913f0d3c44f55478e2e550638c8b52912f)) (q (ReplayFast.packedGroup 6 0x29fa1d8c0e100c207a4ae1877d04f644ec75386bb085a0ec446a88f1117222ec48388ab1ad6532c3f7820d077e141c4038cca8763570c07081e922761aec216816d1d4e01843be827b0a0e0ec43f78c5b1ad622ac10692a30a5201a42b3880708e623f471e947ea547141c2b388070c5e39cc892d5a928fd35ae3c088aa961723e48024a7f99ce44921d8d13b1d4e2942070c1e92b8609ec46e80e129e651cc1b892a281c344ec75391bd18b61c5c52883711ad6004a030c061100a0ec4ae181e901c244ec35d816d1616515c3be87c911ba141c22d806b0a423164a24948287632c2c62d40e19616570ca2d837103d209ec53f40619616316c46e95c303d209ec3be806128ae516c58592f522761aec0b691bd18b6116c035852108a610bc22185690ace1bb440483710a0e51c400b80e10dea1f2438086ff0026361c131944f065e0ad4a4f866503da0ec297ac37114ff29fca394b0b9616201458595c303d2516ca2b80610efa09ec2b192f51dfa547c0b683710a0e551c42b82d10872227c2398349065e09bca3f489f90ae240444f52f583d209ecabb4b0bab8607a4a8f816d02e6516c1b8801728ae01843be827b0a0e1f2440485670ad2154415195770dea1c5c381801305a210e4221945d08b64bd403581f10a42038462f8d870763513ca2c956b02a60ec46078bd329b2307a1d8c8b1151235c4a4a8b0b0762408c5bf545d86e2547c0b995770e2e004c168843902da141caba852100d6113c6c3945ca8b707a4ae194f322763a9c51c95c303d2515c13d94f322763a9c51e877d1436516ca3e807b1dfa551aa3ed4f322763a9c51e89ff0a0e408c00e5457ab8607a43c08f8728ad51ce35986b70b4a05b40355457ab8607a4a79913b1d4e515c51c545b807a00fc1e483d1078a29d2a2bc1e92b86547c0ba816d0a462944925d24b00d549e60b98440a497116c46e40618fd60182860ca8d1eb90a9e112875480c31f940f495c30efa09ec15391b902e605d40308a3906e246e40b6852100d629fe167843908b6316a030c5072aee1c5c2a88a7f0ed6004c42d806094ff1c5c03d8a7f071a551a153c7e503d2570c3be85070a523a342a880690fe63a9c35d91bd0d6609241538a3928e63b661b8876b294609c400942a78e2e3b6445382a69db329fc3b594a30f6e018253fca3d143600fc01e807b14fe27fa581c2cf04251ee61b88e84854f22ac216837111ba29420f4c7b90bf614a43be81e9100e15a42b380671d1a1fbc30486011152570c13d8507054e2c0c84e88d51176241c860959b1db1430607081f102b6044c76cc3c11997313c5b48b29188e2e945df818517ad2c0e62d82a783d217ec3dc8807100214a403480670fde570c3be827b0a0e3b6412486091152229452882a7117623f423990851de251fa3dcc7fb03d10a9e47588e90e2e430443041e98c0217ecae1877d0a0e1f240f487b9054e3bf4402918d2aa1256e2988cca8d5728f450d89ff28fa27f2153c6ab03d22024ae187b90bf6154474685630c1222a43be827b0a0e2c0c15394710dda5184aa784d700262a5415682af853e0cba153c5070efa22a430481e90c021aacae187b91606202446e8453088617ec294806701c2159c74688a504f61f2437795cf12b6317c0f884410d5a23bc41f82a7042608541578ef114ca516463b92791eba1d545e642a790121f2412582a704ca2994a2c8c77249649e66078c1f24f22e12925c8af15122a3c6b88d0f292a1e948118c3e960728f450d803f007a01ec4ff807d00f229fe00e945720451ee613d95c30f7229fc62d4a8daaa62e8a53fc609115244e452886ad1962551a3dcc6ab03d215a42b385630efa570c13d87c91012316c2fd852900d2019c283895b29c218042fd87b909ae020c38b88eb18ae522453f8c5f188a33e44574a7f8eb2240c0f6847306ba421415b840128b651623dcc6010bf622a410a8a952bb610e4381847312061d5a355c5fb03d214a403485511d1a158cae1877d0fd61fcc1248a8d11ba114c355947128c218244528e852ba61c043dc46ab8bf614a4034877d0fe609243f58e8d0c122294ae1827b0d56286c4ff8b03003a27f453f883f07092a365468c5aa0eb31145d189c117793a1603d807d00f253b2546c1e90efa17ec29480690fe6092474686092b8609ec3558a5083d3159c0f44a179be62b020f4c7e503d124660778e848f73246445488a50d72177c21787b8923322a445287b70bba084c21786b88d5722a4452895b0d56421496e94a28d5722a445295cf0882084c35687b711dd135e45488a5249507a62fd95c30a464d2430086092b8609ec28387c90a461fdc35581e909ae28f45428a8d01665752355c60914a2316c45489190d561ab421d95cf0881246645488eb023e2484ab486b902da01ac22792a289af1ffc2b486010c1222a43be827b0a0e1f240f48a3d150a286c01f803d151a198c1e3800d0182285c0a981eb083a527a0f4c7f70a4622a43c687812b8609ec3e4907503d21c0438286ad1962004a0f4c5631152570c13d87590eae246426b81e92b7941d630088a90e0623bcab486b902da01ac16782130496315c6088c4d18a6308433194eb18f91df6ae1827b06ca1df4a9885b10c52481c692907529d154c62b39530ab8f0d942269478ab7b4a8c035553184f6570c3be8d3b2a61) (q (ReplayFast.packedGroup 6 0x161c03e548b8b0e0052734c0691cd1420e3b2876700f6420a71ec27b0cb937de35e85a71a4a3386649843f064a0b4a665d0851c7927f66268ba318ae2ffc5ea8df7177910c617e8472868b29d45088a3d198627f2157c2fd087909ee3b28767007901860ad87ef0862018435f827b0a0e1f241a2913919961b3436982af2a96181ca4594fe999709ec0ad8431068a23bcab488591f6201841578beb068e39bc2fd8563ab9a1af21a3c607002a05cc35e434580c2316c36986cd068a570c27986d90c0e10c427a86bd1ca600640bb8d9d0d7e141c3e49522868b018462d86d30d9a2a7c0ad84310d7e09ec28387c91ad60abc2a885670fd61954a7f42af8fca056e218827b296a0abc6708bed02b601842d883470a52181c15788071f2e141c67388ab06ca332a157c15b068e018421894b50d9a159c2a886bf04f6141c3e482af0546317c89c91fa855f2fb40ad83471d1a01842d885290c0e10c4a5a86bd153e158c2a8827b08b605cca4a88090dda177c00a8345055d52560ad83471d1a01842d885290c0e10c4a5a86bd02e62a7c22d85630aa209ec40288d71106525453f54b580c216c40ad83470a52181c218827b296a316c9858ceca96b09ec03085b102b60d1c2948607086233b42a88c5b0ad2536271ece3d04f10d1e1a385192b7148b66cf952a9f5f367cac64f07a45a01aa352cb9518363d9c5e343478ff609ec03086a5153e35ac218869f0d520d1a6b5c8a90d4e49ba1a3c3470a321fdc218827b0d7a05d46b5837111de01f43c6c07b10c11a961a3815b00c2141c3e485670aa20a8c35f94fc8ad341543a982a2868f1fec1a344379a4a0d94adb43478fee1e340ad843100c216c435f827b18b62a7c36c86cd08b6344c48f83470aa2158c37685690a32141c3e48f632a0a10da2b4c5df0d4a1aa434f4437886e05cca3e8078886f45c40099519279110b65c982551789056e783954f29c210c403085b12a8a15447d78f0704f623ac47e88bb22721b2436992070c521b5431285071a0e15a428b88072aa205d40b981f102b652d421683c128fd10b6a9c8371085a10dc03d95baaaa3554493755458ff65382683d4e906ca0bc468354e180c21b2436992070bf610c42d8827b1e0e538428b95c30d3e05d45288371059e10e49ab953d924223aaa70cf0704f610c489c5495859a5512a2cc041007a196a783d53d00c11a7e35e947d24de0dcca6e44319e0e0184351869f0b6209ec28384310dfe1c4c388871528b2159c2a887fb100e1fbc32c8def17da525465e8a9ea92b1bcc0cf9552a8b310c438986ff00c21a8c34f827b0c4a481c28b95c324de51f41b994caa24b4d5c21e4431a24a3c1c030869f0b621afc13d85070f9253849859459153e1b4ca7588f10016235c474844308b620fc2188019003613e4a4a95030ff6159c40388c521ee0f24a339561183a30645ca8c1b175e206456555619fde551c30a8a2b19ee5552aa3cb9318122fbc1c28bac9fdf2e7c6068c41186e3fbc5dc5459a9c209ec783930b00c21a8c2d885072a8e1bcc0cf9459100e1fbc5f5955388760d94aa8c36b28fd551ea708061240e09ec35195472a9f145c2185547a4de51f41b9851714a1538678380610d4609ec2838c5b153e516440387ef29c22fb2a75c90919c953869378de106d6332aa2cc7fb1e0d44964008f079e0e1c4c13d80610d46538454f94592249528e19383230f8d525638b871926be0052783c06129c21b34a4a8c5f1e0e1afc28387c9294647ea71ec3231c793c1e783827b00c21a8ca708a9f224a53aca2cd45917da32f622d8cbca9d73c1c03094e10d9a2a7ca4a91250d4609eca754f0780c2538454f91250e2e1c644798563002a215c78354eb98be141c3e48519100a53ac5f6553186c654aaa75c45b1926520aa70d4e10e26316aa70c061292a536635f85070f9253f2a51c5192249525628b912580c21a8c34f86bf04f6141c3e495c30ace4494aa58a9f0da635aca3e8373150a28f45839590a24b16c434f91250a5235ac1b9837114a1449635185670d3e481c364947d24de0dcc892547d86e20b3c220512580f6551ca65406180c2006430384f509f2517c89286b2a8bf237435d91bd115610b44d25125a24a2faaa2cc7110e2a0052a2bc5dd10c544960309457224a516428c88070a0e1f243f7945ea8b3018427a86070d7605b48de912504f6316c38b88fd002a516c40394590036091428a8346a8bb303460e8bd1129a2e0aa2dc365089a102c21c831b09bd51663c6851d068f4d5c1a3806aa8af20048924e0f9272383a892c06109ea181c89286b2a71b2694ab052a3884a0f02892c06109ea181c00c912525461aec8de89a511b94bd65e2893116ed4a8e5f5912580c21454892524b975a08945c9512580c213d430386bb02da492c03086070f92316c3898519224a145caba512580c2181c27a86bb02da316c3898703237a1c5c892801494ff29fc9c651258a3213e428387c90a2e576c10a851500d60b341a48303085a22aa71ec31d0605341e692843898eb14540354a7faa7210e23bec44f068f0b341a343b184d20cba157c2cd055e0c0a0f4cc7501c30f5c1ed8b9080c301840f495c30efa09ec28380e1076233ec35986b729e651cc6838fe9085e1fbc22d82fd010638f47468567100e18bc53f8e73041a449271ec7810ffa) (ReplayFast.packedGroup 6 0x2a7c11c83512c3e523c1cc836704fa0ca419184df119a0c0aa96c40708c61b4c54f86d9047254b2b18c90f1e3958be9c7801702ea49aab16c5830b0a1532b08c47520c950e61b08570a7f708e403552e1a1da481a902d617240d446e34292052236145c7a5511ba40a520ca1c94789483098c9fd46c594821b12767c6070c123b3a681c3d1075120b6729853b1e2d16fe82c8f4a850f05b49c7418b900a316c55d956b18b220b462d9611187a2e9437a8c47189e2ca45b487c918020fb44588a89151e2a1c5488a931c16343c6aa8e05149e24fc7b8818b0c1a17ec36986332bf6476c31580b30886308c8d186911712076c4d78af1236e1cf40978129035a0c2c14582870ef21e946fa85bf223614420c5cbed180255ac62c882d18b6584461e94491826313c0c58c59174a1f241f688b1151238349708d028317316c22c818b22b52a2e54588d4ac23242cb088becabf3243446d84e703ca2b3a416cc5b157620b2a41c69125e120b65f695f918b655ac627948318b657e422e845b153e33ec99e882d00c21164a8c548398b21164acb8c012906463461e55f9abf22fb2afdd5fb11b14c9e7568cdb12b2287c0e99326abf3316cafc8c3d18023164627956b0316456cacb948315ae57ee44688dca9071f2462c88b115123834609866d1a062014970cbbf188e2e94a41822525c1340e62c866d0f9222c45448e0b188e3c045df885f1522293c5478d0f1b9a38346b88b2915ca2da443391891a0557e64858f1ca2b734ec446917e83173004ab58c47189e31645948ae516d2219c3e486bf0da61b5c54f86cd18260b6c61e8f7b0cda2a245478a911c1638346e68d0f149e3c040c58bbf2b2e4584681c805174a520c11282530a1a58acafc873b9d5a336c0178a0b199e287c39d86f92bf5062e3e48c1318b23dec5448d710cda0d940c5843f05e2340ca74418b989e55ac6238c1305b6316433687c91ef62a246b88e0b1e020ddc8ad815d06ee1f247bd8a93127e2a445278a8f1a1e19b416d8b2915ca2da44338805174a0fb4129962b2c5a07640c584b7016611d4683562d9d5a336c8a58959143e06c439d562b90961e8c2e2960ea2b72b945b4915b125d2c0e1b88b02ac231b348bf488f911e58445675147838e451a192c325087558a603085b69e671acc79986b8ac4f35ec7575625859a10e2b11c6d315ae23545678a8b032246e49905335a66a2a2292bc01524ad588600b80dc9bcb3794544561f880e08e415b561d927a586e1b988aaac3317ec3154edf86da3b7ab0bc45504720d941cc561580fa1622b09c41303d6139ab08c1970eb93e061b28f8100d5583e750960d8e6a336c2dd8a1f0e75582e05f8128aa470dcca914f2380ae336c5118ca10bd23c8a39dcca10bd2074c39d5609975227045c7537ba40e17ecaa780d926f5581e045808d097142f600890bcac0b16ec3d1520f8d7e2a7c30b87390e6a0b6c90756039b3e23725a8d585168a19b45a8532f9522293c5448e0b03b619cc997873f0b2a48428aecbcb22ba2df2b00cc110a1e53f42cfc59f0ee91b2e36585b6abff00e401b87a8a9b317ec34494d89ee31f242838f7102b5452e66d892f229632827b2c2f11ec957f6072865aabf7001c12785350f51170e2e192b889df13bc2bf55f98186111c1c155f7831a07b2afad3210d2246ca9a5c0571bea4d2aaf9c6c922ed57c65cd8f67179957be08695eb8a760102ad1c3ed07de2db2ab5cbed18b657ac55d956b1b0605b454b95a2abd71ffcaf555ed81a24c82af5c7f718aa313c4208c01174a0cfcaf58bed0fee31546008c5918b657343e4956b102e360c418878b106621ccaa794e914f6304c0698df91a0a2e22af5cc010fee31545d2833f18b2313c42087c9177e477c5478fbd10e6205cab58becabd31ffc5d055e7847e2a7c46e55e597a22e34a108bc2abc702043828500abc31a4464355df81fe00f2aeec65f18be321c58955c186c61e5c1ce87650ece5702643c5fb190d576e5f28be7171e289c5e055d58cba156c32b55d38c023f8aaa7c5fb01b2553aae8c1b113a1573e3008e3d1fc557363c4815aa7d34d5c9f4444f889e0bd421c55cb9a1e33529f4c36b27d157269038e8aaa570194937845502ea54aa8b8c499092a125c0089170ab87162475355bd82da11ca8b8c475092e12648b855bba92a53028b8d0b9012645c466190bcab731c5c79655a18866161c35e4c7f98fe2352abac45b153d55ae3ff95b90ece1d9451c8175114e1fdc62d95bb11aa51c469d88dd19f6243c22d87010e0a5684ab59574ab772a7c366845b1a26247c54b95a0ab731ffc62c8c5b00c21e5caa887f7174a2bb4ad0836b243e308cadc9471153e0bf4689843908fe247aadcd551177e0f9c10a86cd23ea237460984430cc63662ac8c4930922004aabac44121122a8aab5c49127c155861b88441065e554e0b98012a62b0dcc98a55519a7608fc54f554fa40e18ca6fbc36502ea37dc67d55458c0e1adc359816d0b0a01aaa9cccd318a5548e0ba8cfb24de10ec35e920729c2067c2d386f2aa3317ec9038633155618aa655ccab00f954263ae856b0eb50abe57682af048154160089170a9ff22a4220528386d64a0aa70c6cb2a113b267648240a9b31b2431553df86ca17ec00b817519f603446fb86d1047e53a271ed3df1c7952d69379206a92b)))) (q (q (ReplayFast.packedGroup 6 0xf5c12a87a90a620a4ab27d3a10c0233fc82995d5092e37bc29f90c5002e33ec7348df6ac5f0d9440288832742223403088ff11e617ecb1795e11522108c8668e0515f6593caee839d873a594605991a8873b4c8457b839d0466481ab27d3a119fe0444aea564d82be21ec4798883100a1f24ab549fd88ea27f2b22d61d218955ae9d09555a9ca2a3c6878c45189a2ef45ea8ba31ece202c4e0550997ee30cc60c8bcd05622dfa8d4cbff18762f5461082b1170d21ee0af91a917d6542438186cd10f554260af91a917d6588cb1e88052c8a1bd438987c92c46219cb26950921ba22bc5488a4f16a22a1c6aa8a8f1a1e2a247068e0b17c62ae457e8be517b22f845ee8bdb2ad62e3c5d495551d423c046a2882104a600b43099326ac9b588c43386bf153e0b6c55b90dd115e2a445278b51150e35545478d0f1b9a2a246b88e0b17c62ae457e8be517b22f845ee95b317b62e3c5d48ea10a1e14348c48d4504a61ceab22c15f23522fac68e95fb10f62a7c55b82db100a588c3e4963d11ce44e441f885708ea43744578a93127e2a1c6aa8a8f1a1e2a246b88ab915fa2f9459e8bd917c22f747e98bdb171e2ea496881a31a8a094c8f59162abf718048ae95d52b7244e442b9532aa133bf49b795fa9e2f225c00a8f1690f7239c43d8efca90b522c2c452958bea1c0ca8494850d2e56e494a8067031a1402b20c49b11d158f632f8c5f054618043898e190cad58ee24e8b52ac6b1c4c0e195d4a353057c4798bea9cc71f244578b1b100a5784a7242b183b6003a070c8ff0f9222bc4588e630cbe58ec62f8805056246a40708bc4ac5f17ec446806111fe1f2445788b10cbe577464382a30c6257549bf853f0a7644e4a499582ac13104c272556bac122f8aaa7c5fb0d6e1e1431954ad80ca553a9bdd37b00d547fe65f83aca2bb1c4c4734f4b891e1c644764e63ac7a22ba516c10100790ac645788b11ef6317c070871322b9062e221837c82bf062c62a956b188e31646278c5b101209fc3e491ff187a057c2558a2d182617ec36982b1177e3d2c8198e6317120fa481185070c6646cc06d90110d7600645594e638bf61a44731862b0a0e16cc8d894ad10720dac23f844e9e97316c3e4956b0316202413f8c4f23fe30f40af84ab145a304c369947117d90ac662d87c92ad6062c404827f189e47fc61e815f095628b460986d3188e316423184071e96237481982b12c6a36845f64a2d98aa2104623881918b22ca45728b691ef619b45448a8f1b8e382c6b88fbd1a1e0c24a5b887319aa1434171834103f2270c4e28ccf132e44d48c482288613343c7de88490f4a0c2443941b3945a18fa0afd1ff187a55ac6238c4f0316315462c8b2916d2316c404827f0f92300448f88191082057c5df959723be408c792944b24da2a245478a871522141c10a821f044e092c2f085e50bc635c47068fbd1a1e32fc702887319a60cc419b852b09d606cc60985110da6476c5008c23299726344ac8ecd04bd06ce5948ae516d209fc336917d13da2e2402482b70ae210043428bd71d9a308a0afcc551082311c40c8c5916522b945b483772c92304c7bd866d15122a3c5488dc71c163ef468794b71e0221cc4388cd319aa143419b833d0bc607e4114899b134226345058ccf12b2255412f853502be073423c86f901ee06ca921c0bb075d47feab58c47189e062c62a8c5916522b945b48c5b10121f2439586cd299647fc4878e3f171259145df8c2307d219ac4588a89151e2a1c5488e0b1ae238347de8d0f1aaa38147b894d9182603049398127005220644208cd319aa590443981890612490c4fc54cb8e5655ac6238c4f0316315462c8b2916d2316c404827f0f92300440c88412c9a532c5df959723be3c94811944b24da2a3c543821f0b2a3ef46878cbf10e6334c19b84eb2c9d532e60086cd18aa311c62c94cb0bf65364a41850717120fbc81154cb980231645f68c132066311c62a88190d9a11641b294cb17120fbc79282152c5d532e62a8c470d2e10341cc94cb042a308c3318dc6ac9b210440c8c010e562ca45b487c900c25364609964d177e565c8ef8f252046512c9368a8f150e087c287850d1f7a343c65f887319a60cdcb27c5bb0bce28744c68a0b12b2097c7668534ac9b1b3469d8becac8b1bfcb22564b9a6a32dab24c6d30bf6236446a84591b3e16cc2d495632641591e2bd86baac8b1b343008d36a34f469c36183aeac871ddc1d78774ac830fa433886c591622a246b88e0b1e4a1dd411386c4ac7f252c50446c58a1e0ebc02b86c5231158f6b1d8b771ef62df2b1dc6730ce2301ab1cc6010d6e575405389a4a3ff104c02486cd121e07ac34b8e572a1247fc380870525f2510c6f756378d2218aab18c265056d398e2fd8e62aa5f2fe41f18bb69d9f180476754cb8c0256b437f85a90b7e55bc41c42b1880e0ac46d0839907420da4a97836701ba53748ed42b1902e1f2410a82b12996197c7714f4b88c658c420380492c6623748198f4b2c6a493caca839907420da4a97836701ae20346a58e8d0b5213ec41c857106a2587c0a2827d06521372b1ac817042a08e4771806b0b6657727a5d0330092101c31b86010d0a50bca65924f073254bc7a58d4b1d1a13ec2b854cb8c0208e4117806b0b5e16cc2d485710d761acc29d80af299558ce20384630dae) (ReplayFast.packedGroup 6 0x414c62f91fb116257ee5448d71004e2f8c57e8be7167a2f6c5d487231b8d57d604080190b0e05dc35e50678f9200bc404827f0d7e2fac36983a312513cee5da8dd320ce2ee2494cbe315722bf45f28be717c22f6c5d48bd91082477c33688191b8e0f8c5448a8f06123cec10f944b22c2143449455f3abea58622cfc59b0b3d5526aa4849eabb735142868fcaab932a7c46895c784725652ad5c3f70225562e30488a90bae52f435c8237271955aeab588ab0f2e0db47f88065048155ae45387650ece2a8aaaad38d2b0e1ae42eb8860aa47176c2eb850500f954563408110a15b176c8565511814e3f7435e85a70d6d4dae34e936aaa03576c5f2884117cd53f67f288ab06d232aa19acb8d15f22ce44208334a7534ea447742d98f2e0b6418153e7a7ce23aaa5ac8eb065a58eaa36c5311a2d4f9e19686012c6a575464b90ad1bdd4e5e203822f07414dee2039510905b575441682a2a6970d4426e4fa19f42553a794c65f1e5219927a8c0491ea14bd6a368c52a52b019c2da8f32a33730446109273177900be3fb802ea2b7215c24688ec98ff209c63f5139893201e4871c6092a4531fe4798c7ea18320ac41b816d2b91225e0da818d112d2c6e2d386bc94ff302c21692f48e773a2c99081bf0f090b663b382d8805f057c39d8e63005d225624b860a910b2a7c4179184805f00bc62b487b889a571c9f3473b805e2fa20adc6f91a19038647f815a8137127424d95b92a0900be017809b1576311204dc09b02be00bc4808a7f0f921cec3818abb17d612144768885100a21ec5478d0f01c121ee457865f1e6a199239dc02f157600bc0af873b090a026c3e489012c7a22bc5488a4f150e35545478d0f14fe308440280e10dea1c5c38c8b5115c22c946268ba316a6215c31e92270a622f541ed829281c324043e48c4d01c22e8a39dc02f15762faa1dbc48f1fa50e761b583b68137057c017890102b600bc0af809b090a2014480962314fe1f246268c3b18422e8c33388af151e343c07087170e322252070ce5911da2f5441f8f668137057c01789012c462faa017c87b01c200bc58d8c4502be21ec1ce870321c603840178b1b013629fc3e48805252a1afc39d8f719822198c610473b915e2a3c6878ae1164a2d946268bff18222e8c5ea94fd07ae095428682930f510e760af887b01c200bc58d809b06ca29fc3e4963d115e2a245478a871522382c6878d55149e20141ce87170e320edc62286f50e752c6e55b8a9f22b51ceeac28c2115c22c946268bff182230ec5d1960117aa18fc750825321d2351407b8cdc873b201404d815f01c200bc1bb887b073a31140af90e30f9258f453f88af152624fc5438d55151e343c5448d711c1630845708b2516ca31345ff8c1118762e8cb008bd507da094c8748f671a8a20fc476847525a2452a1ced305156e2a7a04dc0e102be026c0adc7032be5026e0af80e12c4621ec017836514fe0e7438b8719100a056c04d83b7892a4e5c899439d82be0384b11887b005e0d9453f880521c6056c04dc09b1889056e2fd8b1b2bba520c06b815b0b66481c17f94e881371f244578a891522382c7028f712bc2108c866839c805f057c0708a7f10f6219c3e483b721821bd4381963d115e2a245478a87152238346878d55149e2d44402873b005e30fc5cd8bf7186630645da82530c7e351404d9138a2e3004c00a89fea27330247508b1515a2540439c8735034a1654ac5402f90ce1c0cb1e86f50e761c6438b802f01371afc982402fa1ba22bc5488a4f16a22a1c6aa8a8f1a1e2a247059139142e00bc58c8bb718162fe461a809310be3c04182960f0c7900be86e8a17115e2a445278b51150e35545478d0f1b9a2a246b88e0b2bfe45c4780863f18ba53ec6a2809b0a1a146c39c873502fe06942f4802f143e2e2c42f8cdaa2e32fbc6038bad24962e4c39c873510be466c0ec8595269544e660d8c03182e2b145848bf1172a3c04750825321d258ac99350c182be21ec3e4880521825554871c49522711cee39d8c44a183057c731d305153e20bc22d8f128e7753945488a4f150e35545478d0f1b9a2a247068e0b21ba43045708b2516ca31345ff8c1118762ef46108ba32c02143442f8253005a351405d861301861cea53fc7132bf50ede0af83b70e321c5c070962310f622568028b52876f1f24402815f01c2588c43d956b10aa45c489c438386d644ca070c87b02be1f2447988ff01c21bd4389838306ee0edc62f88af15122a3c5438a911526382c6878d55149e24fc5a8880515c22c946268c4517fe304461d8c212c022e8c750863f07da094c6a290e919b656ac8a543b786ca057c47187190e2e223403088950bf622ac1db8503002a207c2db880526f634941668a7e903f1a8ca5a438382be038438986f511e623fc43387c90706317c4578a89151e2a1c5488e0b1c1a343c6aa8a4f16a2201486e8ae1189a31145ff8c1118762ef4610960117464304016885f1a8a184c871438382be038438988f3111a018447f87c91cc62a245438a911c1638346aa8a4f100a183462290dd0e261bd45708b6517fe30ec5de8c2117462a3442f86671382545440f8df50a22282402b844723c60e0a070c15f11e6220c47f887b2c9a58bc070964f188a057c5478d0f100a220c9d088f30f922b845928b65189a2ffc6108bd51746)) (q (ReplayFast.packedGroup 6 0xc0a16cc2d917d1419e89a91888f0b030c92142df934608a216cc02f02be2fac49482df2b9a0b64452878525761e347ee8a9f20ce562c11b958710c1419e5f5815f005e24a416f95cd05b222943c2878d1fba2a7c41f85fb0c02317c303951b0f9222bc5478fbd0776019c96a86b90322237440b87ff10593f7641982350f2d256e54f88cd047e1e5a3c2c15f05b223bc23a88e70bf600bc5f589290c02317c16f951b2b9a1f244578a8f15263ef449f8fdd0f0a419c40b878b97ca2f9c420882c8f0b182430388a5153e23343cb8235297a51a403c8fd285b32fac0af802f12520b7c16c92bb1fba1e1469b86b70d6623842eb8ae312b64df43c583632a014df6a7181911ca60f1ca80495b805e0b6495d815f0f0a1acc2eb8ae317d624a416f8d3711c21adc7ee95cd107e546c3e494e5151e3ef4a80956b102e20b65f38b8f1e722f623c2c02f1fba54045f586d7153e00bc16c92bb02be24a416f882d1fc60d8c11f84690eca0e7c96a87850d7920b60af8beb005e24a416f95cd05b24aec632951b1fba1b5c36c8a9f05b620b462f86bf107e1f24a3b8a89151e35c47de8d0f17b62ea48c48ab915fa2f945f38b3d171e2f845ed8ba917ba56ccb078cd323d64794061895a905b4aec3e490ad2baa20b4aab80e5020e197c2ad8e3d2ba651dc8beca911c0a3f065f08bdb17522f646518b7285b300bc7ee82d92a011e2e46e8d830f163f026edd321295a360c6ed88dc8777360c46e879705fa11b216ccfdd17d60b6435b815f005e24a416f83bb18da1acca8d87c92c0258ec477948b08ea4df468f88ab0efe23744d280a7259e0f2445b8a93127e45f29becff12a1a019c2c4517d8efe419e46e844317ce2e3ca108bd89fbb057c5f5802f12521ffc16f4fc1831e0e7a7d0c23d2a4d0b660af802f17d624a416f95cd0ffe540454f88330db21b5ca8d96012c76239c78b835f11a257d416c950d1f810eee0af951b20a658bc7d086b70d6657541dd94db2c793e860af962f20a6546c36b86d92baa394c35e83bb29b63f721ddd0532c7604341dd948b1a3e00f2632c6d32a9d24a647a86cd20fe4aec49486091e3a23ac4d2906716c524a636688f51a6d0b7e017880917d6057c3e482df0bf6180462f8c6511ee455447388eb257624a45b185d71e65319630486010bf622a44528fa126fa4aec632878d045e5552833c5d70d711e363048607297a1e32632cc5f20ce319462f88af1512382c5f18ba92952217c8be506784fe419a9bec5fb0c02182462f860704fe23bc23a93e726fa22bc549893f1512382c5f18be717b22f04b158da507ae4acc8be537dac764df401e803f1b014df61fa88a9114a08bc132937ca7cf317c4578a891c1a4f9c6328d51115e2a1c6aa8cbf151e343c5f18afd17ca2cf45ed8bd917822f74aed94a8a7cf317c833c3a32b8d3e8635f8a9f0db23e8411c8469271d3e8662f963485bf00bc4048beb02be1f2483382df11ee32dc9f38c5f1a6e24a647b8cb70d7e47ec494952d009258ca494d5fb115d0b7e017906725761f2449494fd0d6e1acc2bd85d72c7a3e8416f54fd925200bc83392bb10122fac0af87c90d7e1b4c54f86d70db20b6caab8c5f23f6141cb1a8469047245f41e4937f0732012445394fd10c22b8c19082b6aaaf42b47ee4929805e419c95d880904fe2fac0af89290d6e1acc2eb8b6310c24eecaab957929c645747f855578d661adcaab83a30f92476caea8e5300ce162429d82a30cbe571eb1c8ba892530e8c017880904fe2fac3e486bf0da62a7c49484692b8d594e61b8c0d17f62ee46518b8285bf317c16f563dabaa394c0538067218a14ec2c45639915e2a3c6878a891c162f8c55c8be517ce2cf45f08bdb1252206442f8dc719aa44d4184821f25d958ae5f195499b8e2f9a833c02f17d6057c3e490672c565524aab86b70d6658e4b1e857b2bba22bc5488e052ca60b7e4578a8914de382c5f18be517ce2f645e088191b4a371c42083d722fa0b7c40a5653aaae4c84a4180b326fe5932b27cc1b10823072b26cbe117b22f045ee82b116e558ae47b88e6aa93419c017880917d62a7c23482392b2a0b6c36986bf02be1f24aa48c5f23f622bc5448d7122fa0f241d080b32c1f185c5ed517d915e2a1c6aa8a8f1a1e2a246b8802717c62bf45f28be7167a2f845ed8bc117ba2064286884120e60c2466a8d4522fa345c37c863eaa932a7c47390532c5e2334aa45067805e2fac0af87c920ce555c69b86b711ee0574af9963d18ca58e4b15844311ba205c4588a891c1a382c5f18be717522f045ee960f1e4a0de407a809cac5731944588a891c1a35c47058bdb175252a4b1586132449583e5f18afd17ce2cf45ed8ba917b22064b0756398d6e5754b178e532c724572b1ed601015e26940bb915da0662372833c02f17d6057c3e486bf0da6419c466963d22ba58d645795fb23f53e966058b05168a300c7d28bc4a9b70204a6d506797d6057c83388f719c9419e5f586d30d7e00bc0af87c920ce58ec63296349fbb575441686851fba0442b1dc49b11dd419e5f586d90dae00bc0af87c920ce3c5cb008c650d7e1b4cb1ac8b11512382c6b88e0d2c5558beb1a9052ac572f8c57e8be7167a2f845ed8ba917b2206433691892c1f4524b215601893a23ba833cbeb0da61afc017815f0f9202048338c65093e) (q (ReplayFast.packedGroup 6 0x1524a3155b18fa652eaa16c40d28593ee61b78fb8a5cf115c9734e7992162adc56f93709543243c5508e79157d51561d480f701ea515279bd02f1e6d27b61f089eca297581c8a541b38cc206ca791d0f51e454c7e1e7931e8e47009c391506d8eca41b27d2cac11f49540e99e9502ab170194ad84eb988163ae2abdc0812b1555e6348957a95d70f2c575478380761e0a957d2af02f53b4e54a8ed2a46b1f6491a516f8cc245baaaec6d32be50c263e583088f73229c3dc4ce186ca33829cac07f2af11366aae85c287fb13641fe49af8cce26ba86cc85b21b1082e3b5820a85e701fc17949ef86ca4e52469c8d313dd461e03491869cef019473b4dd98d863762935c36524d5256e4ad8fc2a8b71204a2d4caba97a32aa683c0691a0d46c631491b0a8c71da4a3155898c0e5622a16c5f92859328e3378ca29feb006c7fa506b8e2641aa918c7eb24614c0e1f193028b7f22a42df511b8bf2446ab0fc3512c3d38f64528e3ca95f52bc67d537386ce4dca9bcc70f26f14a5e2ff92969e431dac79049258ec62492a21c3fb288558663e688b4a85f18dca1751298b6a44a2973c36325cd561e255966aa2b724048ad4fdd8ece3f72a61c70320fd170e36996188b27164c2e14c7786ee31daa22c8a52b0d4f8e1f994c2a5731c24a22518f8b264ae23d3c7630f4d3c5647293e2836b06d48c7464f8c9e3c5202cc30100b1597666d8ead19425974667568388262cbaaaccead22c6333c37c9558ad034794289567f8e6212e2b3ec2e305d63b043988878acf745944ae821d125559e606186c318b9022e045808d097545be06186c322dd59d637c81d30e71597642482590f495806424900d0f4957ee4238ca0abeb31445b08b2118c6310c40c9642a4b71f3486f925b1a8a3ab44ac95ef909a566612e87a4ab27141c30a409b91e6026c64c53af8fa62e9294ac8cf20de367a876d593179d064687588dd032211b2875c5a910713cce20888d1153e57241b188c707320e6c1198137259d39d61fc83631a6e22ac1cd893d01b932e634186572bde1952343c687118d2b0e36690ed1e3a23541808f3320324ebc236488fac022efa25ec9051a26209c46a84bd153d0a3e1478bec897b0be417e88a30ac24002147cbeb029223c4461828f097a102c1fc95fa897b2fac47888eb197612f424e8c970292230c9c390eb1f320a3c23a892916c617442b98ac31a26223c22186bf17b62f845ec8ba916e644b465c9092958732ec2eb95990db257d225ecbeb029223c414788c311d632ecafd8b6325762b0ca758415082e39d425e85d10bae4a5402388d90ae65974a7c954b0c0e1af2147cbeb197623c4475832d2b722aeca0b849f2cea06e4366828f1df959d65f58abb2c7a402c0a488f1118223ac23a869b2ce959dea8088271aed59d65ed8be117ba2f645d48b7316be2f0283ed07d180541b63c8906d0a0959ce92f823d05820af41a5827cace316a43c8566f847a565292fc23724bd4e7611e91150f2a14649ce566d91fa230a5abc0c1079e2d5a781c69b1e0557de3ae95f70d7159aeab583d516dd59a620891d2accf536c47756658eca1e42b31c41923a5232e48a8699082e232a975c21525d555ae1e583cf16e93a5e24e93c89a6f0d8c30486071d2e555c56d48bf812e1ada45cc0a1031e037216cc5b50b5a228a0a4c2d917d605242fd90310da622e431791b10c55223e47895011a2623ac65d8d3711aa181c6c192d516c6064474c414985b21fec16c8beb17da23c40a486cd1e3a1bbc447892882930b644038bed17d60b64ab58cbb029222fc41f8be717c62e3c5d4838517b1598660c8baf17e20e145ca565f90322ed2b2ec0af2c65596e5da8b8b206e2eaa45fd56b17da2fac16c88f111d632eca758e7522aa123c5b185d70ba2566454f88d305f6596445f8417008e15c4aface6f0c0e57d2b2cc8c509ce595e34d81eeac67006430492d50d7905265f68beb05b223c44758cbb2c7a2d8c2eb95990dae531c6cf963302925654afd563397d60b645f688f12c7a32ec4758b630bae5664a63862d2caa57ecae0c3f91c71566647888eb11aa40ccb2b54c78dae2a7c6cf82ff11ad4ebe0c881970a021ae42e5875c9f87344ca808d9e8eff1ff4ae683f906c61dfc3048607298e0d8c11b8fc3275e57040698d82aa5b406441c4f339e3a1b348aa8abf1a4616bcacc8f32a1db241c3668f1d11aa367c2d485af2b324a520a4c40f29d6242471f952d2c662a7c6f3814921d9595ea4e8f32acab53ac484840b22aa118c71f8a9f0c5a58e617f90ed2c720e62931c819206e498c3bb5377a6ee3e9ab1ec905156e2a7c9b8536fa6de23623bfc7fd07f21dfc7f1563981460372b1aca7b10ed0f961e683e516e12bae5758eaaac5f20d4030560f865209f28cdd19b170d58066098c231ae62e22afdc8eb11ce536c5b155db88163fb23c1c04100fa50e23bfc7830efe5702aeac363115657d42819409208a373aaafc5fb0d921a2c315525386c60fe4a498dcf24a6557c10081031c7145c60089170ab8f23f472c55b3842a535e05994d6aad7200416c50f78d3243daaabc201007d55560ed812e9c23198c7088c5caa1b17ec3698d36a6fb239c9be88eaaa0320c436b88d4a9fb3474a8254e3893a021aa3bd2bb1e954f9e1e68bbaa6fb42b45b150458d66411435e52438476) (ReplayFast.packedGroup 6 0x2f0c5ba83c901de03048c08d7d0dea141c65d88eb2576325c23a8b63075217444ee85731c0a010c095408b8a3641f4478808b158a2d245848c1b183a1f2cb279661070a201c96988c911862f1c5bc94670792076c0c289f3149a29ec4398871067a0cdc2f183350d7e1b0c46c91cd088633c219ac1db01824c6439c897d194604bc0d793c4830b28a44bf89cd13d9022e83e88f10cc255ac4f98a4d14e229ec39b808b030a2e741ef833f070a1f647d38d09108a210c2f28443088a111c46c89370d7e59d20c2c8f125a623245e78b81011f2d7c3e79180811723c450f808b0f962aa42f185e5011e1984596872d0d8621041c288731fb22ab419e853100ae255450c89bb0afe20540fe87a514c2382c19b82c90006590a045c7cb1552023c3308b2d2cea21946a68e91011611142238185066a4734989830913b506160138ab5030a2ab2554c84110e1022e3e5808b1a120cf419b833f155a2bba50fc6610f962cb44788a1f0d7e1b0436188d908862aa26cac33710e52aa613f87cb100e4b4c46488c30792342419e833715512cb601c8035006e4a1a554c08b0cc22aa406081db2126387466d8945233a011439e812f2d7625ec0768f3e95532dc45548d951659287e46488658cc259d43e58a1f144a28ac6958cf7061257fc71a928b165a076c432873e965b1f2c5968aef90825aec4384a1f8f9619846ea9273165a2bbc420887310e20cf419b96ba8e6f23c462487370d7e23642218a1f173e0f7c5654a1fa5a623245e88b8328ba2d7c3e7c6f525991cde33095f3173e3abc5298a5b14ba34ac6aa8d7f13a63c343e78b9f16ba2c7456c86611fde143c6a2825322a6328450f81d30df217a439b55f3ad7a4b4c4648a2f17a22e0c4c280ef194555ae33088f114ae28a44bf89cd146a3754ab596bf16b2485c5ce89ed2be55afe3308f0d1baa23c47578f4f0f9648043bb96bf0d7e184c46c84431d5e5b0459889ed16da0df46a68e90ad83201c46183c906f95afe9399189075e2cc44648b2caad719845148dd5139a25fc52b8c4916ba3abc5cf89ed2ad55af6939956b91922e0a83ec8f11806302c5608b05180e2fbc60687cb10825af4aa389f3149a29ec4398871067a0cdc96988c9178a2ddca33956b20fa219435f88d90886424c23c91cd030e3ffc05e486583b659d439c91cd0dea111c43288eaaaeb2354aba88d6ad7b298c4ec897f18062fbc6038b45158221046698cd52a8e14cc29892d311922f145bb94672ad63b3468681db016a003a91fcbbd2d66308461d8c4d18222ffc5708b2516ca311462986610f96522491f884114e229ec8a089b390e621c419e83370bc65aec37c8dd91fb2255402b8531137628642bf8815059207f400187a51366590ab5dc5e310821f2c3308ca1239a26644ce80c31bb23c346be8593144a205469581fd19a948fe53189cd12fe28a452b8c45189a314c3e58c3b0cc22d9457092b7242e334c2838ba313da14ac4038b870d3648fab5cc4970932021ab5bc69b0241532e3e587a30f4a5ad429994cb14015ad63e587a3228214c428856b3915a1e2cb598885920a22148bf4b6786d60f045b383c6ad675acc62d4acd90022b32b59c8ad0f165ac658588f92b72550447c8b0b11d612645a956af89ce0c7c2705581ab020a3a3c5c78b17d15aa611e925f26dd5a96206925f00924dbe16082bd063a09f255bc8f3156e2a7c9b78efc8f171e2cb5496a49d7b2f5c5d28b892d2609541ec80ef1d795aa6b548ba8ad5b1f4c5d156a9acaa2faab52cbe50f162ea4b528bed051e1c5c38c8fd309364bdc19596a711d15a965f696a517ce2f045ec96a9171e5aac5f18beb11e23f0ab55c84110325a5ab54cea52d4f23c45f556a5ac7a2faab51cb912b622f0ab50c49b27755a7e68b8cd4ab9718fcae58a36ad3b201c9698403118e238cad3869b04d20f141df836f02255a5e3e5903714be3d9a3c5c78b17d150162009404abe723245c0478babe656043c540098a2603a4004478b97ca57cc3c58bed0e321c5c7e9969d082e5a5ab4ec8fd06ee2facb4e915503dd5a76a75952111fa1234474832109ca138c20a8abf08ca016412485a9288a5a6e35d80af13495a6675a918121715a5e34d8fecad2b49cc5c4569397123d245eb5691891a5a22b45c011002a5a2ab44c8f910ae23a23c5d5f32d122f643c58bed17d62f9c47896911a9a2f02b48d6911b922f8ab48c8c9171e210466f478b97d62fb45f08be717b22f6c37a8b7313ee1afc5ee88f12302235446c8bc1102e110c9698b8f0fa60cfc3c589f515e15a3e9508380a54b1a6c024880721ae1c9c0e281bb210146064a6918125495a361f08b70ad17004c54252d3900e4b4ab44d5f317ba2f6c5f08bd917da2fac38b87191fa6182c23a849b17822d7c80b8b72897b24143fa84bd1181405e400869b202d5a1e2d78360999b1afca70861723120b6c666568586a208ecb41566b8d2e078c3ad43819d5a2544667899f01760df41c083df045557ce1478be89e1b030c7865579a1be4a2c66d91350186185a945c82525154c7e330931e85271f3c14953bf8cc61c8a957c0492af148d608793bea45b0d8c91650d9802e4aba769ced3048d376e1f692349a6f180469b495b92b6376a3dcc3730f71136636984d89cef126c86c42f3838e0bca469c8d3213911862308e76a8c7))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x328c093812f01ca022402289431292256453587df066e12e423a8ddf17ad2aa60ed83e101821984077800f143e25ec65f8d55155219024c6d2730d7e09fc3b789450dea33ec5eb836b08063b3c5998d1f0eca28e24a2d2730d8249ec3308f0d1baa076c1f080c121ea2634097907d128a3f5c6fa498d92fa25ec7068d551bea144c50492a700ad2516022907d128625140038531131a336c3d68445201a097a59cd66301152aa63cf863b07552a064c58160824722b43c5808b16c600245268a7b2cc6048a4bcc36b077d24b659b8bd49233397c43b412384fe19844968b8901820f840ed8919144a28bc6958d55130a274c74892010246328c09780e9008a250c66787a503f23da248ccb8903b60f84060827f0cc21dbc48c8a371476343c4c29152923319846ea827f0ede2e2406083e103b649cc93d86bf0d8235ec48c8a671c0a04bc044804520fa25146fa91350e5a0b9c62a491983b60f84060827f0cc21dbc748907d0a2604bc504897d134638344bc8bd706d6100c59987a5049624641df827b09222aa24bcc3e120e63a3c7b48445045524b63308aef125a25e451d492d95de198449689cd945e25e64c28fee925b2bbc330892d14ce38147f7492d95de5ac433092010ede3a447328b8707c2076c93d8c531fde2d945ea901f2d0225ec0778a01197e49823d5d5b9025b34245a94009811622b43c58009009b30045778bfe801300245df88ad0f16146c5b3804d0fa600245d2808b2cc604b214acb3717ad04b65b1866116ce01343e9800914c625fc514808b0ede22b43c5812d171203041f081db24e6328c93d812f0d82039483e85311c3a1eb2096ca350cc248045b4812d171101360048c3d16c62d9c004808b23361dbc75f8b89146a19849008a291baa3c345318e9113621eac797804d052a0f7c19f91eb0d8224b44b08cd10c3125864a18ead0066088414b492d94c627343b78e910a2628243d78056852b2cdc59c404d94c63cbc8f5833f07be28d43309201145237544d8876f0c2a46247488f3f1502333c496804d03a6250c4bc803301f20a5430889d08f5728d433092011452375478689d90ede3b3490e86c112c2186405d8ba516d21eaa90ec76f1d7e2e2451a8661240228a46ea8a630c2a46247488f3f009a1eac5d24ebf946a19849008a291baa298c4bf80c107c2076c9398ca324f604bc36080e91d223afc83e519b81162d8c00496632335258653190731d22184c28990f1140203d44b0898702c1466e13f866114c625fc514876f171203041f081db22a749cc93d812f0d823a4483ec0452c7e144a004c08b115a1e2c0048f8c825b076c3308a3513b225fcac380ef154e1904308812d0df21e7c02283ad128611dc4ac4f8d95de2ef2540cccf140243c4b4085e51f1a2a02762d3c302590026456878b01162bbc5b3897f16c630ec33080090fa641f45d1400998762d9457089d90ede454c5d183df00122cdc5ea87ab04aa03d41d5400994c647ac3308b2515c225fc5148b8723363b1465186c11d2200228a9cc3b0cc225fc83ed6631fdf30ec5c380c107c2328c8d480e506d6125420183c09e7f1dbc87891eb20e63cbe59b8b8c9d7f47ac8784e918a621e8a732c4031d7e3bc270ecbd7049624626a6c7c918a62c2c47c95b911862d4c80b8719083652d46474b679c3a22b43c58d4d115a1e2c0458aef16ce405c62947ab94c647ac4ec82551d9a1eac755847713f12d9e456878b01162bbc5b1946718762bbc4bf8c53170e2c2c47c80c107c2328cadc91a901ca2d4c24a817316cd38d625e8c549c3b022c62a8d7b897a316a6a6cbb9161623e4adc91a51a131c64678c49911d52d8e04588ad0f16304c5778c1093eb21cc4fa84ba9667339c2018ece95df23c44d9cd13050b540499e408b81162efc0458c4701160a1460047718d86075c39c4285850a022c611428581160a14627473783a61cf2142c8ad0f16146c39b828501161dc44d94ab59baa35ec71a49b395ca2da45d283df067e26cc11287cb0cc2295c51489b1139a00b4abc829701824ba23b8c2850e6e022c3b889b2955b382c6b895789553124ca574a1f8cc2328c90e863e93671f2c53d8841241645045388661165a2b9440c89b292330dac797486596d206145c4477194c61f2c33088410f4614ac3e58a571c6a201c13f8b69030a20645c48f4f00921a6c5994737ad66022c62a42858116304a141c1d9282907569328eae811748fcb5988ad0f1623c4aba8817011630fc6048c1917ee30cc5da8c41108207545cd87d31e7229ec53187a50e6e57c20eac8f125a623245e6808f16fd022e91f88ad0f1623c4aba88172d66022c6e98b3515622edc5d78bad17662eac5dc87cb0cc221945c5965b067e5a5c53d8a83174e295c4bf8a63127e35343bb8f010ee21e945b7828505062bc40ea892e90cb2edc6e98bb90f962ac457a8b35100e4b4c46488c3174e2dbc1e481db02b627cc5268a7b1e764504438833d066e178c19a86c322961f3e23c91cc866b076c3309675239a02fc48c861682b703bc3308a5712fe28d45318775001e2a9c30887a50a1a02dc0ad408ba47e22b43c588f12aea205cb59907d01162fe45f88bf517f61f2c42083351722485c5298d2b0f4a5a8c39bc24b06d612546a68e650aff24f48e1433597f22fec33087cb11e2201c96988c91186) (ReplayFast.packedGroup 6 0x314c3e795cb18991f3e330851a866b10dc00488ad0f16103c4fa87cf26e60cd424a8ede93eb00244c688ad0f1610dc5998c108f9f002420788ad0f1610dc1b28b67066a52041cd823914d633840338173289e22e40f89080866b22b43c5851b115a1e2c004898d086e2ccca448443188a1f3c6298c4d1b561a6c42086610f962cb455a8bff16ca2f545c383d503b627d40ad8337067a293419a873e8f9f313462987cb108236ac32f869b156a2cb428d87cb0d862ffc5b28bd5170e0f540ed89f502b60cdc19e89f314f612dc3e7887096cf22b43c58365092a4eec5b382d305e254aa5b3c8ad0f1612546e7836508825adc0394b3386ca116447888d711b240cc54f94c705ea4c54adb443798b610dc4c688ad0f1600241b2845926e62ccc6238b671a76205c6278c0118aa2f5c5d28ccb90825a5a5b3c0170db22a7c11995b6966710dc00488ad0f161164376836507f23f941cc839b1a6e08cc1018201153e3e04832843f1a6234ec2d495910d5a039409b85af118e177ca3d87c90a56190451b8d0f189e334c62a443798b62634456878b00120d9422c8b33127a1db427f8ccb086e05cc0b695b71eca090c832806905fe34ec46b86bf182651ec67b84a701060d845b3927f117a22ec2bb4cf7931a332c456878b00120d94599893d08b210dc0b695b71826090c17f8d3b0d7e235c10a88a52b7e39d40598f330f9251ec62a8617145633dc79e8c4699972634599876d115a1e2c004845906ca103ca40839b04722a7c6709545254a22e2599c8ad0f1600241b28b330c1222aa599c8ad0f16002422c898d06ca2ccc21b816d2b6e090c17f8d3b0d4e57625b3caf70166185c62a8a25189e2f5c5d28d2b2b6110de1b28ce1087e01a40328f65086d2cce456878b08b20d942079481073608e467096b7117129de7b2824305fa4c524c6c8ad0f160024045898d14ee1fd458588f92b722ccc3b28767166e00446a64b378e3244e2599c36511562bbc3038a5f14d601ac2c48237002654a40b687190d7129de4c68b3716ce332c3fd87670eca2294456878b0012022c6a68a771ae6104459980691cd23a9c67d85d50b1135ce3b38765114a22b43c5836528660e6493b80c908aa37dc29190b10f3216bc91c4a7782ea0d94a40840f14ee11546fb87170e32238c008844106360c8c15c4ccb96ce1d9c4528b37115a1e2c004898d0116332c6a6c76719a31d945284ccb847e22b43c5836502ea37dc6708719072e02c4b34811696cf22b43c5800901160d9445586091fc208dc3fd8b629673019c59c4b638f261e542d984371673019441d4b37915a1e2c004898d06ca0fe424a8ef11b9e2cdc3b2876704f6560c0ba8d072112110259bc009115a1e2c1fc8ce7166e34da599c3651bee05d485a8ce1072602c2577c065047e2962535cd2500d605b46704a5f90523df24e6c5f30ae52636456878b0012022c62d4967ab62297c79c492d86ca349493b839b047e034c035408b86ca3f0c22c8aef01161dfc46686d70db22a7caa895b724ee18240ba931511763784166953b0f311dfe22c8d3b1b0620c4419816d1f02378493582d1094e071c0408500811711641b283f90efe497c1cc95511b0605b49354009915a1e2c0458009125a2bbc610492d9846002604588ad0f1600246278aef1899048e35f84b50972110c3998db911b90026456878b01160024026892d0245253e02d80151bde42e4941894e925b20fc4208c53161623e464795b92a8112f607a8640852b11148e64123915a1e2c045800918b6013625e8aef10823152004c08b115a1e2c0268009115a146c3c54089a4de0b4a004c8ad0f16022c14a8aef177a22b43c5808b052a2bbc044800916c624b44c683a315c22e8c5b28b250ff6048c62988f9202e106c4614123879629ec4f98f39067e3b1c43b89cd12ce35cc0914967867e09542228447239a11dc40789668247178c2f283cb067e3b1c8b784b508ee256409191cc939b1b0c39993330fbe4732496c8ad0f16022c14a8aef0112002453d89f3125a2636b568d4c925b22b43c58aef17462f5449687fb092a2e1c4c68c5311f256e447587190739263624a836b067e3ce45788817088638a4155817500e62bb41e387931996420a14acbbf18b602240048b63011622b43c58e35052a2e943e98ba5067e2ca457283cb0746198453d8a4d13e63ce443b898d17123af40ed872d0fbe4ccc19a498d94f60cfc43b85e11e72205c4f983cb1d8e1fec08d869b128a141c291933d11ba2a7c4c682db0e621f7c25d84472399263653d833f10ee179479c920b04aa0f2c3308dd9128640545128a2b1a5632fc6e68e9120e60eac8b98960928b3eec3c887990af20bf41788fdd0eca4c5401d4943902e29344f986bf0e662374221886e852b4ebc53d89f3052a2e945eb8b8923da3ce419f8af106d611d440b8443087610e446e807315da2a7c66583c682471ebc6c889608113022404588ad0f163e3409147df88ee0cdc25c4123977e02260918b63001229344f9808b115a1e2c044966315de1f7c5548b868fbf2bbc33089cd12862bbc13f876f0fbe1bd49398bd50d7e12542018ef1166633ec76f8765007d250e5778b868fbf25145c340898246002452689f316c6022c456878b16722e2455481db07c2030413f86610ede22b44c68a25145e35544c29201203e)) (q (ReplayFast.packedGroup 6 0xf1c03984409c770bfc1234ab58f9e53fc35b497985ea2ad421f49459826308c5eb8bbf129a2e223e7ccfb05a20b34aa2807a84f7438c13d81132b111ec620a956c8e9724548f8847f07fe1d2c2728979063a569a142c907050a23623aec6990f2216a4035427b9c5e0dac673876504f61ec234cc79505fe1e42205c9070d9a3c74aba8d3508ba4cf42d78d230eba1d5ca30869903d900260048601009a1c4c14792b50d060a8c32b853f0a76386447888f91ac23af46f7849720a6438c57188d306e238bc6769489081604444a28c45189a1f3c629440b8d06102c71d8ef1008e22ec8a74ebf890a23aa75ed2bb19fd01360268bec88cb236423290eb2d3539d62688324809b013462d4dc586e605d400880b1064a066c9844db98b6a20ea469c041007a1972026ce75009a002430089092a42234c89b961d090612043418dc528a636e275cc3cf1ed13a8e20a89131006230a747c08100fe05cc03c834705a6169c8924e75809a11fc732cc5b11a72424469440b820e1014205910e9c730d3471ac269057d38be3b38f86864b0c9421f4e1d8cae1954080853b04f63e1c5834e1b914622641908358950b1d943b38a84809b01340048f73120a316a6e2cb07022237126efc60129de1af26b9c21505752cb630086550cae2cb429f8d728d0f10643434da38aee15d42d583609af72fbc0718bac809b01345f64d73812e248e35e8da30d6d013662d80090c020134b0e8683009a002430089231af636e438a81110cb214ac6b9827f189e304c6008c47187a2b945b48c55171221043e58dab0f462efc5308a671ae2383470289ec9b9f2b545ac8c3517f22e045db89ed8cde27b26dcc6010cae2cb404b81110d7a1adc0408da29af7248c0268e3b1af53646aa38c0c9af7313c6008c4718aa2e9442087cb070a498c5df82152b8133262ba84f9168d2d9e1b584911991248e026800916ce248c6b9cc47189e300462a8bd72d562e9269bc819206d33de1e583d317152d9e00489458832201c34347fd91ba16dc99e40e387960ea206fc4a70871013606f804d1825037e3418008811708ec3cc404d809a1d9c3b288a7011600243008b0702ea037c388871500221ff407189450eca18043b38b0702ea037c38887150022229c08080b120be1fec6e4814719ee3a9c7f48d4b229d038e0ba86011246043424880b10876066c07147fd801201343b286010ece2c1c0ba80df0e221c5400888a701161ff475188c10806106467b8ea715662d9a67bca9f11a20b3498a4b6782ea3a9c46e8fe9088611743cc80e3042a02c40728bbf180230f45eb8b891f22386c6514967974e2f0c5e58ca316e1037e30086550cae54442e986bc809b002434180df00121804673808b009a251620d8db0809b002406f808b0c02339c455837106e62d9c388804d0db2360c36b8361160e1fec28c8944809b1804455837306e22c1c673808b19ee205c6c1816d0d763fa488b87c9189e300462a8bd7174a01344b34cf7a8be23742c2933c96cf18045838655165a13cc27d91170d661b5ca818d131176474a06fc00901161a0c06f4b3b8f22237428e933c83e71b6454f8d8304761e4a06fc7fd0c0222ac1b9837119ce3a8c4608b070832037c596871503e6044432c84f30f22360c46788cd24752cb630086550cae13ec04b86bc956b0c042394a7f820e38ba491c36b2316041c202910f0e225644967440b80ba0f0a19ac03d007e0f0a004c8ad0f16002419a840b13ea3082228c51d0f21102e19a8c22879b426c7b2433580120cd455d8913115a1e2c1e68009066a2aec62d4335801222b43c58335212e1134205845111fa1214b36945b09be0ab49da445180120cd4b2a8c5a866b0cd400488ad0f16248c47e848511d651dc474871715c62184596832113ea304461d88fd090a23ac37a8c4d11fa1214474883f08a2314c20b8661188a3ae43e58ab516ca2f541f28b8688a323f42428fed09be1394228965693eb121447e88d391a634d2491cc5b187a304c00488ad0f16242469a86bf066a2efc62389230792105420b8ba516762e22491c9091a6a53ac54f82fb08a6455426f84832cb10f965538a33147638344c2931e866b002419a840b13ea23f4491433580125484456878b066a244c4fa83cdad221eaa19ac009115a1e2c4fa88fd090a51dc84788eb11d21c5c5718b2d07ca2f146058bad181a2e4c1e695b1066a29a44ef8a7e87cb0024a908c4d115a1e2c28d80092a4227d447e88ad0f16121447586f50cc20f92596c3ff1de10f968478bbd17461fec19a8d57170e0f945ea80ef04aa428a4fac0092a42316a4c6c59521e10cd620b91d2801322b43c58009066a27d4596898d16663082596cb0b11f256e468493c893eb0cd46114437847a520219ac009066a58f4456878b2d62002419a963d18b50cd64c688ad0f16002421b8b3318222634456878b001210dc599833518a50ee66268c53188a52243e7433587720cd44c688ad0f16002421b8b332912311462687cf97aa21045ff969717450ee619a898d115a1e2c0048437166620d41b283f9092a3bc46e787cf002e006c1048201041a0ee492988ab088249dc71c87170b061a9c09b93a1118e1744b1447cf801222b43c58437092a373c07283f91de2092c19a898d16660d9457b8279013e01fc1958113274204dc37a88c70f92) (ReplayFast.packedGroup 6 0x20c04084a704e635826efcb1b0d712d8e2eb85d31e412c6e1b886d7153e4cf456dc2cf087d105e116831d297a105c45595a100f92b3658d8f62863b0c7462d4ab5980244445d249458c0e182482745298d9e017464b87c0863b05343f7814d063a1d8c3b587690a521b5c7378944863b05343f7822d029a133c3e0805d090605cc18e44cf865a218a18ec14d045a0c741b8959108ea092c1338209087e110c22c8c5518022efc5eb8ab517490c7620b831d0c0e3a1218ec417063a22ac67384330d7a3a1427d8b63065a0ca43e344178c12586a18ed04f0c0e22ac21986bd09f60922116c14d045a1fa444290e3082e18041ca8e2704f62b3418e4417845a2214871814d0fd211cc715841688e71da43b58a38882f2214871814d0fd211cc4898acd06e239f400981730876355c4618417099e3f52566c88521c605343f4904f0c0e39947348e8f0a7a1b3a239c88521c605343f4831d06e239f4009817324de10ec2208203041211cc033819f0a0111ce23992f7159a10440fac11503ea0722566cacd15b50c7644290e3029a1fa482786071cca377c27d83470d7a214c0b687c10de60c742da85ad1139413e01f80410f85399635986b702e61b3c27d80409bbf2214734814d0fd21f0c3df803f10a62b8c30382d302e65764848843c9ac31fbc8154ca98a8e32a2116ce65045914a60a688a50ed21dac83d87f1111d0e464848d3484f70dc4690422d829a08b4300839121c60e5413d8ced0a523e1c7348e8527ee14142d386f31122528c1694aeb802a004c4694391829a08b429486010722152c341865487231b5c30083911ec60e521c8ca9f0dae1804673904f1ec60dc43dc839127ee1a7c6ef82488a53180467d86b707220e563b4876b11a50e464558ce706e24fdca77422d829a08b41c888a70ed21dac03e817521c633ec9378a9e872308b4041808104f605343f7854100ee17441c8839521c614a400d8ca51cde4382294d4bd19da32aa1cac3910d7e0534116808301021fbc815824b1fde150436c8a9f072a07c46b5903d194a22ac35e944f06e60d948408cab28ce141c6098c2318022f5c5c486152b0e03bc9884391845a053404180810fde01dc2e8883f0a8209ec67d891d00fa329487085290b66460c62a839118012ad619f8aea923b020c040860729161aca1c8cbbf174a0e14623422d84f6053411690e3072222943b4876b19da3584020803b25ad0e4611690e3029a0e443f782490a7a1ee474288ab15d21a9c9a08862872308b4871891d029a1fbc46182490a7a1ee474288ab15d2218ca228ab50f9e05b421c8391086109263e187bf0656218a116c27b029a08b412487690ed641ec36b954b06c23d8c02090e0a0f705343b58769114a33ec35994f30082352c8704249845a05341248a9f1ad6339c45587b90fde417e29e8ff49bbf2a7c6b585050d5232f45b1c86326610926116827b029a33ec3f78b631152181c7428ae910c61f3ca22843908b641941244ae98f8209c41049279248d08b613d814d0fe208b445287690ed6223c36b954b128b0d847b18041007615ca447ccfb0d6653cc020803b10cb352c2b9422d829a1fc41168a9f1ad622ac3dc853d1bbe1f0c1358346845b053481e87f104fe09ec67d8b631152181c7428ca504ce1f04431807f156a1f3c19095b502da10e41168ae900d6110c2c7855d07923154600888f188e304ca338c3d18461b0c5728b2916d225145df86f90dee1cbc4328e5f13e612ea2aec8c70aba0afa5b1c8ab0d661adc5b187b8a07b100c84a4ddf953e13ec35487bf197a218a5b1c4fb02e61b3e3e18ae30f7d09ee0a687630fc609ec300921f1c5e22ac1b988d327ee1f0c3df8ddf20f63fd213dc14d0fc61d8c367891d21c6230c13d902b0a8237247978ca504e608045b1841a84f705343f186cf123a230c87187631b9240f413d841b06ca22ac30387e30ec62d8c11b8e8484f7438c3f1876304f6409403f8862a07b1b3c0a690e30fc61d8c81e8e691b721e4c3c882310a323a1281ed0e3029a1f8c3b1828502e62d4c26b826b1c5e1acc3e184fb00f51b3e0a687e30ec61b3c040808320563fbc2a0934d0ba240f41ca90e119f6148c797933d210940f63b181f304ce52fa7f7c5d70ba61efa1cac6d7153e4cf46b58ce707293b3e76793250f211b3e0a687e30ec60a3c54f86991ad614643dc88aa851f0a140b68d8329ea1e42142c6b90a021694b38414d850a0024381828f2616126447d88e7192e4ad42058695118223143fd88011f1a17b43ab875f106a1b3c03081ed029a15c27f0d5872d193f5e35e817508663cf44554fbb8bae38bc35e81751e7a548a7c6c499092e2d4a574c80708322ba25b3c40316cd3e062e9856e9ee70dc4ab0843908820be4ade4285801256040048285122a40f462d428580120a1462d89070d9a116446c4cf78fa63ce2565c325262a0dc403d44d780fe020ca34823109ad07566268c4518a62ffc5de81d517450a160048f8118b63dcc1428009120e1b3446c88d51192110c40b8c4f1802311c5eb8bbf174a33dc5654f7380123dcc7c0cc5b0d2a241c36688d908ba4cf42f8925c9ee7529487b428580120a1462d4f3f8eca1d9c03d4f3d8eca1d9c03e4f33a00e3cbe655851900f9390e1b98e429dbf537c88b42858d9a0a12767c795222e2bb41b884389d7b))) (q (q (ReplayFast.packedGroup 6 0x47489e868b12262d4a20ac1491a8d047608e841511fa0ffe49e83d98ff6351a08ec91311fa17ec08e8717256a2c2a08ec4150d16130c73d8913023a23f41ff83d9091a1ec447588e9008e1c4c1908eb30d1e368c7078ac287b3004c1ec468b91fa27d465b43d991fa00543b6908f07b1130e364868b0e064c2c2619236882b244c47e85fb1156105400b837115d2004c38b8b0b91ce175c7434ae991fa244c20a85fb11560dc48188367002e39ec08e848d261623a41908ae9127324e406d44158bf622ac47e8415015a2c2c38b901111ce1b44b194b0b8bf623f44898415115602b41b990310146006473d811d0022248c246870311d20c84574cd47158717ec56195cd2c5d2b0e319863111263e7a20ac9130bf6105438b807d0b0e4ad47434415823a10541ffc91311fa571c24583ff0e2623a48529358882b2b0c20a868f1fd91ec620a88fd091a1ec41a588eb09ca065c8634ac38bf639ec489811d11fa0f6403d811d0a2e1a3caed940687b342f400a8eb50126218485c801d2b6223a412a83d914d211d4877491391fa1c6424788ea910b241c56147479fde13ec367464b97ba2f6c5e08aa716e508b60a68091045a020438c849902e6342495a930b11e2438c2ae83711a4210ec22086011c4e082422b92f715e207d22aec17309321c6403f8081166e022430383650d6e389c7348f92845b02440a6822d0fd223e458595b9109e491a116c091029a1d1c116855d07460dac24a89130c9600640ba88851c8610ec38b9299129e23c49d683f91195244e24a876b206a09cc9d58ef10f8222ec474464b9cca1d1c2ae83a3012205343258717129e216c03d82750ed21f023a3c091029a23f424289f5256a4d7ca62455d829a1fbc04887470e2e1c4c37a822d029a286c489801906e605d4008832510b6125c9af84431c8623c418d832311961f14295855d15d22bc62088fcc95d3519c6298bff18422e8c61d8bd5170e0cfc5788dfd219d1576207855c94371dac1b880132636216c574491381221d1c38b814d12261d8c82789450d9e576400a8ca709e61f0448ac26b222d244e04887470e2e1c4c37a822d029a24449e4801524ae5a2c923904f008200ec46f8cc916a61a6c59996991435244642d807b0a7a416a3a3c22d012205343a588850fde1d1a442c14d01221d2c00b860902ea33ec00886bd10b2160c65d8d608e97125c7d84747829a192c3b580910026216403b464b845a02440a6840b114a1da43b18041007601f44478e6f0ae611ce2d683608817413c18e85291f62005218ec8590a8e1efa116c0912616053438188fb1c42125c2058b528123053411680910ed21dac18e8173038e425218ec14d063a1fa432584731226355a239c74b0c960c74442814d0fd202443b58769114e08b43a3871108e600442488f8a8e8f1c9c8548b0f0bb2173c2ee8175295e1f140448e6904da0d649a780591139192e0a6831d0fd202443b588a5045a1d2c3a389131d46350c46188c112222454388864b1b89245639390a904ee4962488c76b0ed24ee4587803f1a5d1d1e3a5831d110a05343f480910ed61da445388a5045a11cc0ba87470106214c8548325119624443e2805d0e812446329864901620e4c46348cb882e4244ae1474b829a0c743f48910863b0534048876b0ed2229c18e874b08fe0ffcae2833502ea02223a5c14d0fde0c740a680910ed61da4453822d0e961c4434a80410c924f340ba88c11cea231a3a5c74b063a0534048876b0ed2229c116872721522c3c2ec85dd02ea52bc3e2808904ee10546e18eef097e39a483d474b829a1fbc048822d0e020c743a589150dfe05343b58769114a232c34a88c3118236d408b8dc500810c760a687ef06392c6e54f90908e8f129c044431d829a08b418e87470bb2409a3a3c14d01221d8c3b58769114e08b434a80830b9e177403e8175295e02247378b1b094d1a5634a805d099e1f1234ac695248e1f1403d87418646390a34ad457064e390c03d431d829a08b404887470e821c043b1876b0ed2229c34a88c1118e241c18e87bb0082491c0ba8ea7064a44ec2c4857924fe105a18ec5770ade00ec7468ea681230c74048509580fe01e41b98088a04f150c3934091845a409c0e3814d012201fc040886306e24252813c14d0fde409a87ac6af0b0a4492813c22d029a425ca76852920fa409c45495d6a04f053413d814d045a409c84bc5d90bba1efa84ac7ef15d1422631e8c1c812305343f78090a1031abc2824091a1020244116814d0492422403f90a920fa14a472193f6a1130534048822d29da05cc0e3853d0f7202260448440a1030534048822d0e0a409e29486cf29da41f472190268e8f1d1c3a688c0a0fb0c8c19387c08e831d043a188c08123053411685dd012141ee169931492232444960507998462efc5eb8a4517113f566b594e09ec7598460e4e658fde0532715cc132d2a308a116c22d0816316a566c175159a33ea713d0910a02105e0339078845b08b418ec88518b508b60a6831d0106105c45287690ed601f40ba8cfb0d7a169c1168d619cd21bcc169819f262908b618e8417114a05343b5876900fa05d435e85d30bae352c3b18cfb1cde169c0418081045a4cf498a9057213a129c3f78b1b8f8a09b4870441798b6105c1b888ab1ac20e443538b1a9ac308b420b814d063a) (ReplayFast.packedGroup 6 0x17ecb0e95189da7045c1588497124223a2555c5fb0c562aac99049a38562125c38c8717022e23a449089a31da616249ab90269da72484a4480691da63b6403d837302ea390c1928323063613449fe90749aa702cc91249a38bf6145c29e87690f8e141419190f48563252c24b87130bf6354c69d88dd08864cf422d845d0a4254647f6862b2646005c1b992971c86197c059958306460f1c9bf8e0f15122a447068e0506fa2ecc5d78b6f17560ac45d3494b892e1c4c08b85fb0c1a205c41a903320620ddca4183651aea419422c8de11626412403982cd05a20c8c0ba806b078e01ec455858f26fe13a43b4911d18c602cc45b8a911c0a5424771894b042a09fc972494ba6fe22dc5488e05211e4dfc45b8a911c0a2a3c6878fbd1512382c3ba8ee30a2228244a589a3008a43bc7a29091183943be5e58b712aaa2f0a848cf45186e2e0c1588bfa9e8b210466a887305c63d12847cc35258a306c83dcbcf05622fe2818c4970e321c5c7f690110b124cf4813cea71d2601ea808c5fb0a4216a4aae86ba9fdb006428b95192aba32f27f0c5fb0d6e46cc9904fdf87ee0f027e8c5fb0da61acc35b816d085e4e8424a90652ad246cc9914f93892a3e4a7e6c35304720b025a1c23f16853e7e0ba8acd2c661af42e5889d05de0be498a4f9387460dac9d0926f10ae21540b9894e9f1b1d9c11a87929f17360c03588dd05fa1e4a217c42f0b2223727a9c36b20360aaa777c8f72a193af67798d1b9a364842751c71702da066c35d832514b61622749c37100260b4498d84389cf7103488a4e7591aa2364b2490332435399605789a522ba42ba729c30121d532de47b8cb69b6736cc46c417182e2248a70ec7631fde3fa43c88b390eb9383e9bf88b2963f020458f4de798a61f5c6224dc58ed21dac03c4dc3a1ba48926dfcc431b7b2e845fe8385177536c66298ba31e722ffa3c4c78900c136ae47a950c9b53240489e4d6191e6588a6abc5a911b92abe40c8aaf115d35360688b329a8f2f546228bbd151a1d52654c76919520052643c497190e01ea1c6c3710719350e90386d10da61a8c166912512410c763b4831c9a5f17ec3b18e2f0f221a6445591292a8a0dcc82748fb9fde1dacadd427b83c23f7a096c117023e21643a58921025904861359422823b295c6fc8777290e08945dd4117823a045c3898fc6822f047434787ef118223c45f5868f023a1fbc46088fb1cf62bcc2fd827b1a5e1d2c698808110b2150492480772742416c13b88a7111e01f409082a502ea045c2ba8629016134c62fd8acd1a62145c01d80411b4534c62fd862b0da21e0c1b0853d0add34be2fd811d04f61a3c3f788c10e2e1c6447188df248e24441b98175103e472a695d0450b12248c0338e529973076425b4c8786e6207a599c36529d21154178843e963f23bc0df89230d7a13ec82d47fb90b2599a3d8c8f921f510d63b4807c882b17ec00c837302ea44e408b8cfb0c4e02c2202c499077305cc0fa43898f624be2122c5fb0b8618aca03881f21c5075624d935e823b04742fd824511e223e41c483b90e2634547bf8cb92706524c91a84f920a64bdca44883f03a90ee61c4824511f223ec1dc868f1b621fec2929387012a10521dcc389048a23c42fd8435080a0ee428b8beb092a339c1b5876d0422083475e4b0f80e60f1a21ac24511f223c441a948907124e0c347811d118e01841dc8435189a314c42081d487730e242bf868f0bf60ee4a034ae986d6207a27cc36d1a3d0ffe38b871911c6569c13483c5077e0dbc85243b9871217ec1b183f9115624f41dc820d007e140c1ff826909f252b452d95d5240a1aca52dc7170e3200521ffc27906563d4c96790a511dd0ee61fc83631a6249541df4389848a23e4478811d0bf60ffc1c487130cf22cb40908e1d07710e2612288f107fe23e447d811d0bf61a3c574868f1842314c626884117aa30ec5ff8b6515c25224b0e8c4507721f2c1c48121177a3f84a038b870a0e19a495b8ceb14a6296c29885331a5632fc70287a51d9a46a405a8d0c95d31fec2928fc5082a1c5c79e81750d7a352c7c048c58022005401d47b183e206540cc862e8d27004400a801c886717ec21944358d2617ec97880d708224b843498411190e01844634433aac618ba20ac5fb0d1e36f42928fc50da23acc1b0856e87ff5a9c12243898d1e36aa122c11d0bf60e2404080830e2e56e447588e7192e17442eb86b30d7a481c20a8fd7086610ac21a88ab048a18b41ff869325850ffe8d983fe8c5b103cb0b4245aa1a20d41af8303040e09143b6862d008e1a3c84f441587121c5c20a4389871239ec43088e711d21c647e987b10d2623147c647b180221ec47c644c3893e23940df86bd1246006400d85031fa10e262618e7b0711130e2fd86c92abe1c0ca674389871223a424b903117d50ffe34783fe8713047441f83890d26130c462cdbf0b85130e3498de725863724a4481d487ff23042fd91d90c62130cb1743898bf60ffc3d88ae911561a3c1ec88c1118a20d40309407071218c2585ce7308792ba619683ff0f6223ac3898ac31d6617ec0238d4d106a1a3c6d180610ae211cc31547b18bf61b4cb2488d91b7e39cc31943ff823a0ffc58f91c30f622b0e3478da88f63106c74944c38bf62304ae68630823b23f408e84c30d171c5c71044c391fa)) (q (ReplayFast.packedGroup 6 0x108629295ed295a1c6438b895b1b063cfc69d8fd286eb0dd45f582b10bf614949908c6b0d2246cc35d907b0e260dd46e89153022e02cc63687190e2e125c7f8819506e6027c19284430842378c899442188422ee4abf943e88433b4c54488af18fa22cc63c83d1179d0656292891506360b4416693210bf631ac34891b31556252c739807b032a4fa426e906d0ffe10827f8c11712423fc283dc7190e2e296c008894b0b113fc62928497122a0c9c4744dd18fca38721bac5fb056214949908c6b0d2246cc35d871318da1c6438b81172a3644fc47188df1fe221ec84185890032006c3b288ab06ea2f945f38a5b20f609a43e88841049643746e888b6a10720c487d507b8bf614949908c6b0d2246cc35d88a701460eec4a590a500ca162400d837505ae0f14197842520230ad4154879490f71f947338925040221ea7f8c2b1227e238c29293210bf631ac34891b30e321c5c7178ff114b600441c680889fe30ac489f88e30a4a2454a8d9321016617ec63586910e2631b41918ff11fff30dc60e8bb917062fec74e83e903b62a44702800f02522f440728f109fe30ac489f88e30a4a245418d83230e2617ec9908c6b0d2246cc35d871911be38bc43d91532a36352c0598c6d0dea045c28d907b06e6027c19283c70886319c20f8e0f15122a3c5438a911fe238346878d551c0a011c2b987c91ffe4044352837d21322e9a7f8c525264202cc2fd8c6b0d2231b47f8507b8bf60ac43898c6d18d61a44292932123661aec2bd8719227e237c717887b11c62454161851b06360c8c65e951b0166045c739908311ba38a440b841f20f61f2476f91739fe2383a83dcc67116e2a245478a9114de343c7028ff11ffe2054808d64f108241ea7ffcb8116e252ec5b64ff1952238145448e0d18ce1ffc15c82bf042a010c877837f175e2dbc585c0ef025524567218b0a90f71f943b18925122a4d32158c11705623ffc808887a9e83580c81988391fe239fa43dc11705623ffc43d82b1022e1c4caee8c3917d2045c99080b30e265784af690a5170a315c1b281171ff2125c3898c1f0dea41946ba832317fa0f1c0ed8bd307aa003c7a0897a90f7045c1588fff10f6404689d85210a2e045c1588be90e321c5c7538a3d1d264cf462b487b822e0ac443d8fff8da6315a43dc117056221ec5f44cc589360f1a43dc117056230e462b81171ff2125c5dd8713183e17ec2e18e652646557432f869111ee02cc35d8cbd170a2ff487583e103b623742218e731c860dcc04f8323078e2f4c7ff800e85631c6438b82b111be399443d8b52870f0e1c662918e90f70ac446f8e6511ca1c6438b85fb10b6404443d85170a4244ec8cd91730d75466e057807b06ce22ac103938d23173494749487ba0220ac446f8e6511ca21ec8b9cbeb20630d9440f487ba0221c4c08b82b111be399442d8719295a578419088e50e2e4c84af680b3214a2fac1b2887b2061404608b82b110b60c9c46f8e6511ca20fc80891730a2e2fac8c1c6a3240e51f4643517398c639945f586a10d461b4490385fb1c86207c574912528fa229c633807b11621414547852b1a1e43d63d18c4ca0230ac419388df1cca23948088e4317d5404608b82b110b6318c46f8e6511ca1c6438b87132022141c28b8521237201ec5f583711d264d5cab88a89116253946c38c66a0230ac446f8e6520222faa2e0c5c1231d4046158832711ca2c2e2fd862b26421a448d98b0a9ccb1b4cb2488d511b240441808838996f321c5f542b185621b4c38c871716a60ac43698cb717d5350e7f68f94996f045c24b8d4311d10ac638c871705623f4c15887190e2e1c4c08b85fb21ea520c65b83692bda03442838521237218bc0b580a70a9e159c0358e7f1cca2c4c8b98c632ae545ce3e2826b219a52a273fd6031b3e45e2732c49b1c6224848994cb785622fac158871909b232dc28b91b90ace153c03d8e7f1cc932de2fd811721ea59248c188e329060ac465b8713214a4c84ab1917306c60f1c455826f0a0600fa8c1c7c918c624447f68367115545cea41937f01662c4c45b916f95223814b26515389f642c28a7c59b0b2a1cd289cc7f304d624443b587c0a26f1cd461d50f5856243d494b91370a0e46e40568beb0e2601cc08b8cb72972126c1e09395084944de00c87170bf64c84ab185890b5243ec5f5511d97721f5c5da5111a5ea2c94622940b177943ee65b90f7a032237287ac2b10e3243dc8dc90af134a43d287bc2b126422aac0cd90f5a06642ae46e8bea9347202491c494b80ce148455542b18e321c5c38986f50bf60ac452d801100264f248b8894f003a2c5c3eb8819115e2a245438e0b1aaa42ac4a5948321323ad24a5c5070e321c5c0088a5b0bf62d4c1c693231556019c75142b18e321c5c24b89a306ca0ac46928e9308720b3453542b1822e1c4c2fd948316260d94158894b092e1c6438b85212bda4c8485280b3204e318c8188cb30d5e16dc2f0909198a631346228841155d40c65898c63115e2a44702892122664dfc8d4502791563fb63b4876b00f53b4e70690271779268e76989a30bf63fb4b0e87170e324d5c749807b0a2e045c63182b12912125c38986f50bf618ac555865f0d2205b445786bb27d244945448a870af60b0c5378d55102a559cb274fed93463fb2813d57f06f93fb6290806900ce) (q (ReplayFast.packedGroup 6 0x57740598bd307aa0a3421c897b08ea32fc67a4095824e065408b80950a2e148415988352912018415a92070c4a18a40968b3329d2318c0ba8215046651644ff8b171dc50ad62908517022e17ec4a486b28567049c04a85211a4a145c283836506ee065408b85fb0c1a1b4c35b8eef1a761acca4194f328e6412440b82ff0b12175c2e98fd11cfe4b946348f7f041602cc13f8b1318c622dc5448a911c16381484792112a11025609383652bc20dd441a886f240e1b4413c8095084205d46a6409586ca11544bf82cf0466004c21c830324ee53a4242835f0566189c15a80948843049c1b2886f240e11544bf82790da2045c1ba81950842318caf085fb16a63dfc655807d2bba13fc457811f1522174470289a30472585cad294e92b2a0f24b28497f892e5892437c375022e065409383650bf61acc35b817310de01a422a87cf2916252696a811e8f9f1f3c9aa486f8bf61adc0b986b3264257b408b885d0b0621bc98d8e93089a54f2437d54514a10dd608b8195024e108463195e10bf60d941bb860d0da61adc77784591a76476c9918fd10d6605cc824937f102e43ac17a82ff2bba02cc2bd88b705b610e49728a89151e2a4424b827f14de3814a45908f2a120dd477181f70452266c4d0898f129201148778729183a2c2c5c1472990820c24164881488430d9408b85fb0e9622ac3b5876906ea047c59b885916a50dd62fd86d31a761accaf685a92c29049e0ca8117024e14941ba86d30842315a2afc2ef0a4a045c2fd93a906d612544558fbb10c2438c79f44158cee1a4400b8414895b14942fd8f3d1f0e32aa210c195024e14941ba82ef0da6481c29285fb18a6313442084211746289c5ea836b092a13e445590e319a1108611d87ff0d321e643b3876500b20bd498a8a5085df14943f28d2e824f065408b812705de315a1bac5fb0d6e33ec0b68aaa85df045c6218bbb18a220645b08add0bf61b4c35b8eef2aba1acc67d894b02da141c28b94f31fd255a4217933d071a16e47bf85d3274210e460f820b17a631dc23a8c6318961dd44208a5319d632fc298945484f312640b9926e824f0dd43698835240e065408b85fb024e141c28b862500c204b4122836b092a22ac475876d041a24841678f52848b314c6228bbd29562f52096c1170bf61d2c08f956910b21af4aa98d30824f0dd436986d1240e065408b85fb05de04b409393a906d612542bf88eb257622ac12289210cee4d5c08984ad05560f1c98382cf04f1049e08b82ef025a318c1ba86d30c1a52246298ae116ca2c9461d8c45177a2e1c6268bd5108255fc3398e9d289649b48118a8f150e2a4412e85e30bca343c6aa8e052a7213ac2888a01141644444ac8535016a049a096c195022e3f1c5898195022e0dd4369811f10b220fc3a594890da217ec6f38b53115e12640b98a89025a1af453791250af60e26161881485df0dd40ca85fb0d2218c41778421022e06541ba86d30d22318ca44907500920e249d488610bb64f721c4cc53189a21045de948907122f542f083d124d910860ca837505de1b4c08b849708424ea41b5832b2b5110861ba86d10da61a4408b8c6301060d841c4cc53177a2f54626838907a24bf21c4d48920ea31347a8953885df1a4436986d1240e045c2fd811f10b20d841c4849902e6342435e8923124213ec84f912526ae07840a382ef09b90e263a58ca7002623142b843758bf6065435b816d0d6633ec08b8aab2ad2047c08b85fb0d6633ec35b816d155655a4a798fe90ba6082c631837127423dfc2dc9473059e141c4a58eef267a319c21c88dd116211d440b8a89151e2a1c7058d0f197e1dd44d68c4115a22d5458a8bcd187e2fdc158cfcb10823a420cac11706ea2fa408b8375056214940ca8c6d0842315a146c1db07aa003a0cac11706ea3fe424b82b10a4a17ec0ca92070da21a8c574881f059a0dcc892828d0712501a0cac11706ea2eec7fc84971872314415885250bf631ac99089150cbe1a4405991b305860c8c5c286bb0af606541b9809f1ba20c9462584431082315c08b8713183e1bd4a8d8bfd07c2076c1e38bd3001e25f44bf8a6f13e629344378814832b17ec63586910a4a4c848d986bb0af6045c5c28ff9092e245419182d1058602cc32f8bbb0e26307c61c8c511556252c51e8e731d4613ec714872917a6312c1e788410abe06547f8455faa3623745fe881703b62054536800e86eb0ac429283750da6157c5f58c6d8d461b4490383651666353422a83250c4e31b27c1ce1717fd157e2af950f06e931b638c871714b6004c3c1455f86ea1a8c3689207056214942af8485224a207c17882f5114e1e5a2afc3750da6481c15885250e321c5c2fd855f16a6125c1668e43280e0a3635092070a4a125c79f91830d32156c146455f86ea157c574c49515d1157e1ba86d305621c6438b8b53071314942fd86910c62032c35087190e26045c24b8f3f23063f1414687ff0abe3e0c1c4437585620dd42108beb056217ec1ba87190a4a57b438b83651ba231b42268fab1d2641b452d894f012642f4a4b801ca0db3cfc4554c6d8bf60ac41ba83651ba21c4c636842118d61a4429295ed214a4c8405987190e2e045c490906d24ae4f2475a8087129e024c1ee81db193a381c007506d86ca125c8998ed3a6fe378e7078a911c0a46a26e8c7631155) (ReplayFast.packedGroup 6 0x55634881f116a617bc2bc856f009214ac2a0881f1efe1074059811902a9207e62b8c4525262ef46268a8d174634b45ea45038bf61acc35b8cfb02e6522c23780130b12010446285f3214111be2f78f80869302546b0834917d510ce33b8b2c886307c43488914869302540a788570597125c4774159824e053e08b809504de1c5c38c814f0022215c0ac913b05960da40688433240e10c41a4886f1202226a218c117012a053c38b87190022056442b913b059610cc21886bf0dea35842378502886714848dc8ea7086605ac03583491292434a237c14f059603441b48117012a35840ac85210e2e1c6400888570e261bd413785fb29061afc9038431069221bc237889d0792178440f950b17d124e6135889f80920aea137c7eb005d05660a7809504de1fdc0ac83692bda0344903886f161505660a7826f012a1c5c38c80110032005c6b08cb702b1159686e88b282b302543fb88570032005c2fd81592642033cab188370b121e6403485f3273e0902137c0950e2e1c640a7801110ae1c4c2fd82cb06d257b406895e1240e1a8c31880b110de0d2485a857f0fd609d413781ee8597053c16580170e2e1c640088019190e29d220bc49b15550b2e38b814f0e3200440ac8a7484df155444e4159803202546b081751d4e0dcc24b843b0b1217cc2d4889f082d053e38c8717012a35845a981590a42145c0a787190e2e1c4c37a80951ac2045c42b807b06ce462c8d889390d7e1b54903834904660b2c43794e704de018444e928f211a1594980850292731c5c38c85210a2e01ec8c591b106ce44ec2928713012a358408b85fb2372520c85282d1215e2694219938d25120e6c2b0822f113e108a0acc15912712c2e11f879892731c5c38c80951ac22d4a0f7c84f27e105660a794ad0e3257840f781170dea02546b081590d7e481c1a484310a062404246845f09c5207e40f88b318ad207e5488a4f226d140e5f48b731f0630ea218c497206105660a794ad0e3257840f7809526420564480834f091a13941c984e282b3053c99095e10e26429408b95dd012a35845f580b3092e0d940ac83c1078e0e4c191843882b33b4c62b414f8e321c5c04a8d6116a6053c28b80951ac201ec0ac92070d462fac24b947c84df126c137832e82b3025442b8159120243e20acc14f0a2e01ec04a8d6102b22faa168c49b04de0db41e34159a372025442b85250a0e1c6438b8d61092e3a4c0b682d108623dcc76c826f04c651fa0a7c7190e2e02546b08b530e2e02542fd814f0fee3cfc7e2879514be1a6432f8691240e4c848d98e730d76162400d8241069a0564480848d127105669039321012a35845f58095069a46cc05981171ac21c4c24b8e29087a107c191917318ad053e04a8857022e17ec28186d5240e1a841a4881f005e0564480848d1136016426f84e3218e053c0a1863082b3025428186d51ac24a3c0ac8bea95d310040248e38922b4abc20e8154903f3fb448a4159812a140c90383490d421a8c42b87131ac2045c2fd849715d20b3440f9183211a10f419788a71a86141402c824b005e14ac44e85550ab2501c0ac83c9188a315c8098c4c955706549514a75812a29b66b08bea94230ae454a832e93ff4a4c6a3494b966a45a459849159f2a3944138807a8a07025438b87131ac217ec3158aab12964c8434880651ce6063c35d85890036140c27d8247122a2faa1d8c34d076124562fd9321016618ac348865f012a215c08b8d61092e245471488e906360c8c48090bb083e00bc15c95131337378c62b494986020bfc78c49318fb62e7a447cd1b115d21be02c91788f0730845c38bbd17aa0fa44984625883e0ae22afcc7718ce2eea159c7ff26e9065624d940c831b55fc7b68b6e82ef44fc73240958bf6025436487030d12364c8fa8dab0d6620d40bb8fe900c202042f685d30eae1d642bb8903031a07b40a092188323012413b4177a9b2025608b809517d206442928195012a05dc29082b317d512b635995772ad23fa4a83849f11ce23ec9c584c506bf0da41cd42b3a36217ec36986b70d6646bc7a0419186be05dc04a81950bf61b4c35b8c6505de17ec36993230166045c8ed95dd2bda319477795e11b8a22ac1b1937f22de22ca0bbc117012a2fa404a8beb0566149404a81950bf61b4c35b8eef0d663fa40c8808100ca05dc05782b30bf6065436986b31fd255a404a91b123b2159c2a78eef0a4a141c08b87c50ff609b486e94a888431f943b1869885670254a8782b286eb174c27d892286bf02545f542efa57606fc47742b3812a17ec0ca86b72aba2faa096c4131c49049e2fd96371fc102560ca8117024e025429293df295a04b417782b318ad0bbe2928365240e1b4411f845504f225fc25694e91d26005431387828567065404a81270a4a52b4096855f05de4f7c1b285fb0d661adc9908173056601a422a897f095a5212159c17310ba160c2d482b3056b08dc90942b3aa8a29d403d8a11003a223c42087ff144e42f2096c6d31b0634ea04ac127032a045c04a812d18ae148428381171886314440c8c390bf60d943698eef0d66520ca79947317fa55a47f48b851fa239fc7bf85d317a602cc60f8b1304160a34631934312f904b608b8095024e065462b81172bc22e1461c83650bf61b4c77784591a76476c9918fd10d662ff487582f5183e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4404a8c0d163a2b6461b8bfb1772310484490df1e1a0f8c42f852b2c1a00b41038b9e805b089401686131eb9025603986f50e26317c4578a91149e2d4424b885b11d2248404a817105ed081e3f9934682e301cc37a871302e21b0c4578a871aaa2a24705849710b61c6438b82071436244404c8e4306461f1429583450c7a26b21a2c63d0689081e03986f50e2605c436186c1092e038442d87f3040e43744578a871aaa2a3c6e68a891ae2382c4d68da5142e18fc31e8b15176a2e6ca58861901ca14ac93d8961016602ec1a4817506e602c21a4c59d1fda1aac3e384e90496333c10b8290840f1fcc03986f50e2605c44578a8f1f7a125c070885b0a0e184c1038349204e05d419284431b86597c5d58fa717150d26309802721ba1b0c4578a93127e2a1c6aa8a891c1a35c424b80e1060a1c4c37a87330bc6409c4558017003202640ba87b315460c94221958f240218fc6fa92252afa2e9c6e380f72cf50bde5438d551512382c60b81f10fe609ac0bfc63d0a561f120b8c8af150e35545448e0b10b62b045828c0317de2eb460483e32046485c2cf8dc7043e37d45c9851122723b54500409580e61bd43898c5f115e2a445278b51150e35545448d71092e216c38c871723f6025450d89110132390c19187c50a5605c417b87390c2e18f40bf834596122ebc60c83af1b8d0bde5888c33182e2ecc9df8dc682e32a1c6aa863d1805025642d849711d22484389807318be47ec28382070dea22bc5488a4f16a22a1c6aa8a891c161fcc86e817103e21ce48a78073092e038438986f5204e02640ba83250886025417b817f15ea2ed45c58dc70a1a009217bc0951b3202cc05880e50c7e2c243c28c18840f0384453837306e201ec29e8d430f8e1abc2c28323267a10f20f8cc331766485c5cc4171915e2a445278c071b223024925873510d23b8a0aac2f505ad053e40a85c10ee9045e54f86a31979038645486ad196251a204ace0d1ae2185c1be8bac80e702540708072815f138c0a184de80e702546b081170bf609bc0a7815500e6456c48080af0a4a145c29084052716105435986bd0daa481c1aa8e5b02e2225ca7c84e2815f0254039890102aa3584af080af240e0d545f5845f06ca121413c889309c502be0a7809500e6240472c81552bc210cca56915b022e09bc2fd86b30d6e412405783450e76213c0f8938b1e0d07c62f985a92c5a228c2b98357008d02beaf080951202456c242844d02e6291c9e888ed09c6522c023885511163b0a039c14f02aa01cc36a92070da202bc28b862914ea025408b83651a4a3e4ca748b3304f20e6c11c823302ea07c4211803b007a4c02057c0951ac22fac0aa95e100e61b44903814f022e02541378d6106ca34947c9827912fe10cc5a9885506ca34944bf8b530bde02bca74886f05ee2272057cb130166189c237857880e705540a78117012a09bc2fd86b30d6e0d242928fe90102020c21891b100e655dc057849f29ba26941b18fe3040e0e7a039d1b10bf61adca4186b31fd23dfc03985d3010655a42908525095a3c849e392492aee0d8c1da8af68863045c2fd81552906053c35983491fd23dfc58980951ac255a4290836529e651cc9d08d2504660e7c1cc80b308610d262fd81552906053c35b80951ac218ac99091db0cbe02cc1a4885710aa2fac08b8173129e3ad4043950524ae4f241468e0719010d2604a8d6117d605548ed94ad2bda17ec0a786b70d66045c04a826f06ca05cc1a4875d1e7a37443b387651e7e3acc46289cd2c290d260a793a102aa0d9499080b30bf618ac32f91db295a520c3598117012a09bc6b083490bde160c2e9857300d63494237c0472ade10c61e4899a86934e842fd86b702e64c84059862b0cbe476ca41811711de125c9238eb5010e45c4a829257279242e40498f2b1c0e0a320aac14f012a35840aa8349080a2faa20ac9012ad23fa42f78e5b11320d5441e4405812a24048ad8d610bf61214476954d08090d2653a8155029e02546b085fb069255a442b840590aa158a1a4c1550a42045c04a8d61029e09bc9d083490daa481c314881f080a10c42198b13082a23ba202d3a1012a35842fd8405092e37bc7bf944f02320dcc4bc8f9e880b4e84871905302310d260a793a102aa14942838117012a358413785fb0d661adc67d8fe90ba623ec2f78f7f06922c4c8d98405082b11d462b8e0f150e32fca9a44058bf651cca7982cf06e2025421c830105f2434c31743498d2215dc024947e868b025448085fb1e96553c36a92070da20d5472d8f1682e305c478b415986ea1af20aac09514da053c04a815902aa240475f4159822e025413785fb2182049c87e87991c66481c36882f104760bf411a88a70eca3e4c7cf843908ea0d120aac349029e045c04a826f1ac205540ac86d5240e3e4c219841508de21542028b5288df045c04a826f029e05649038f93082a055421983491ac2207c2814415812a35842fd841508dd140e589841f240e09bc5a985ef0f060d4c44e82ff0a060ae23c1c0470ae6150429c804106e20b3c62b89ff088627f421c45038496315c7078a87197e1e0a0aac14f022e025413785fb0d2211bc0aa81730932207c35e88eb06ea221c2b7446f959a05d423786bc82ab053c04a811704de0d243488503240e3e4c36a8d610bf6055240fc49911dd) (ReplayFast.packedGroup 6 0x3554527863d24462f9c29980e5092e0384219879f07762f4476680f505af086c4fc8ca1058a0b5a219c49701c203943898c1d0a6214cc0398ad9163a2d7460683050dea0eec5e88d170436204c3d243bb86d610cc455421b8a6635c46ec8ecd01ea27e465081ff04360b5e89a8cdb0b2e1cd2078c71301e22f7402580f105ae0c1e3e88be485af03c402580730e262f6c37a843118be22bc5448a8f150e2a446b88fbd1a1e35545278dd50c7a2d4437a8d552446039429580730e321c5c5f2884119aa14cc298824b1a2e2f0424d83c5078e0b44ac48beb114e0dbc4fd85190a0a1a841dd806505ae0c1c19788df1a2623542218817293650144164307a0220c1a078c0730dea1c4c025843118be125c07080f10f9231c463c87d10fba2b545ac8c1b163230d45fc952f173a39346ec8a89151e2a1c5488a931ae238347de8cbf1aaa293c49f863d2446313407281171c5e11bc25685e31086407c39a81db0d822e04a028bcf01ea12bc9a883a702463ab425992a1199d12be25784b11f2221d410a881729ea1e62078c49700e61c4c0258c5f0dea22bc5478a871522343c6aa8a4f16a203c45d68ab11ba62edc5d78e9125021e9429992230496345c0728f11174d10ce79f8741078d03c603986f50e26317c4578a91149e2d447028a8f1a1e3ef45448e0d1ae237e424b80e1009610c43b783050866140c60d8ac51612305cb278bf119aa334c1f18ea11842045c71780f119462de436886ab0bc61cd42b1873c8da314ac4578a8f1a1e2a246b8849709d212b403d80a71ede02a407f951f08862f1c35292410eaa1ffc0248f57042a4dba355c535141a284c50189352d02074c30a873d226a250c78540f1915e2a247068a6f151e3ef41f18a91149e1bd475080e11c5e14ac6b8876f01ca12b407886ab0bc6096c39a873d10ee0b9c36084b3070112b627484eb095903c6072852b060a14d43558a0d1426096c49a80f1124d140e039871318be012c37a8431086622bc5488a4f16a22a1c6aa8a8f1a1e2a246b884971baa18f4911851b0a061ab60728bf919aa14cc298824b1a2e3c445e1450380e61c4c62f8433115e2a246b88a871aaa1bd491180e50c7a14ac6ea8a91149e2d445478d0f14de125c38c871707c6140c4208cd50a6614c468b86ab070724841c18bd48d5703842e088ab1e7e05d419280b10886354a2e0c11701c2229c94185190a0a15ec3578585267a4d2421e88170711140e4578a8907c635c4b3c8a871aaa1bd4911863d240237540398a91149e2d44549893f151e3ef4706849701c21dbc23785030bc6210c80f852d0e6a158e43b82e709661b04b474503915e2a241f18a871aaa488c0728a93127e2a445278cbf151e3ef47068d7108de178c421901f24ce21dc0ed84b1173a2e041d39405179d11be072863d240237541828e2f08de14dc2748df5095b01ec30c817506e6327a237ca0d142624d4b3a81ad26a244d2219c0730dea22bc5488a4f16a22a1c6aa8a8f1a1e125c3898ac11806302c4208cd519a614cc748824b0c7e039468b8f11178910c662f830518c610145f38415975222bc5488a4f16a22a1c65f8a8f1a1e3ef45448e0b02e22f8c4578a8f1a1e2a246b88e0b150e20646e38da5242e217c8178bdd043e35549009223277e2f847869135075e2f944d380f504be3352202c8af1522293c5a88a871aaa32fc5478d0f151238346b88e0b060a125c1aa8c0d163a2b6461b8c1d17f62ee46208c49211259e486f863f1a8a0f8c42f960d1e460394756802d170625645cf94051d9a2f421aac8af1522293c5a88a871aaa2a3c6878fbd1512382c1aa8bad15ea2ac45d98dd32cbe2eac5db8bb5175e3cec3d291411d224a04750853324460cf472f935d1d5a03cc6674355915e2a445278b51150e355465f8a8f1a1e3ef45448e0b02e20d245688c19187e18f49118cd50a6614c40728d1704963c445e64349915e2a445278a8f1a1e2a2470588191b4a217c780902f0a1a0d1460d8c172c9e2fc46698aaf1d42178c7568a0b0a690d166e3821f115e2a247058819205e3c0442f8da5150e35545378d71240218f491187850a3659e41d78ead01e6263c50a91650592210c0a74171960a301c6018bef1812302c1f188191d5e371c8118841043e532a025c04b17d2012c42d80730e26317c38c87170dea05c43f289250ec609d413582710d9e10742b2946912222a1c6aa887b1156154c2a780a30152055c325417182e22f9c17bc7d717c505c65f386f518be216c5d488af150e355404a87f304d61f14295863d17b902565f18e9f1b8d012e42d80730e26317c37a849711d2248408b8171012a314461c8bbb183e2ff4621804b1fee0bda025cc51188620640398c0f17fa2eec5b08add092e216c5d087f3227209ac0ba83731c863a9c19282c300962a542bd8443142224e41e48b85030a076c4f98a4d14e21cf425d886d10290bde90b822507be0cfc5298a5d1aaa26d44e98291049618f431f852b01ca1f1c4538fed078e05d45e9832508863e420b8c49701c21c6438b87e5143624441b98dd0812b125c42d80730e26317c38c87170dea02543e4911d14362444721907d06461f142958171186e30745fd90891eaa39320b8c7d7190a30645fb8dcb1c990256039885b0e26317c18286f5115e2a245438a911c1635c47068d55149e)) (q (ReplayFast.packedGroup 6 0x28cc51d8a3503b62924705893f149a12ec8db86c30eee21ee174892e90d3012c039814d0fde08b43c1d6a71e4d1a868e68fa682ff05fc5f0866117b905fe3f7885b0dea2f845ec8bdd17522f8c40c83e51d3e2e3c3bb83df067e294c52e8d55136a0a44125817e87cb2f7459e8ab90dea5a745e083e52d6e2dca2b1c073009608b45ed450395e2519a1c1c073029a216c28140f187f20d8c9d6404b8e321c4c039804b01e20e0c3c5849701c2158c31c8c628ac703c4389807307061e2c24b80e100961c642b1863986ca22ac3c191968ac71bd462580730e26317c60f8c5110823f64295878b092e11bc7058c4310323d3c3bb8c570a0e158a1c1c71301e2012c0398c5f0dea0e0c31c8c1b1806305c60e964f17e23dac3e88a8f1bf23ef46878cd519a6092c6108fc311c61a841b193bb077e2e541e483f71e72499c5bc89431c2d1a8660d8f6b1522293c5478d0f0fa22c24562876f178e1a94839823d0ffe1a84283914f09d61e5487880991e7d1a8600680b30b8e2f7231cc3830e2603c4025807318be0c1437a86390f921a8462487d5173e08f4b508c4915b22d745e88c9d150e355431f863d1e9203dc07a8b8313f2103402481f726dd1a863e487d10fba2fe45ce96a1047a2f3c1eb88b3150e3554b5290ec8c730e0c3b7871301e2012c1bb807318be0c1438c87170dea18e46068b5d163a30dc5fd8c4923ba2a3c5438a911a1e35545278d450c7e18f475080e50a6220f45e886a117cd20f68ee8a91149e2a1c6aa8f4901ee03d4650896f14060314006914f0a2518e638980f1009601cc62f86f50c7220f4432d1dd150e355431f80e5152624fc5488a4f151e343c6e6830506c6126c1e083c7032a0f241fb824b19aa335c5fc8b81173a3a8470b81db01da0cfc14886c1203e25a41748936907b1c4c078863900e6317c37a91dd1522293c5a8838300960c1439d8bc1092e1c641b280e1115642dc3c1c1751c86378449092988e7747745438d550c7a18fc5448d711baa2a3c68786d123ba2a445278a871aaa2a3c7de8377186a2fe48768ea10daa178c421926710ee2e74198823d0ffe103459746d5a3ba2a1c6aa863f01ea03dc7a492010c7a32844ae896f141e031429b8df500191b466a2946d19a918e638980f1009601cc62f86f51816210435585330a6231f45a28ac118be2a3c5438d0f1aaa3354125863f01ca345c31c8bc48d574a045438c7c87071c4c078807318be1bd463188af15122a3c5488e0b1f7a343c5278b510706306c5628c03182e3074b278bf1183226b47508cd3155e450440c850d0bc621cc29a833d27dd1a8624b836522660f1c490832320c9087610e8ee2870703c463180730e26317c4578a871aaa1bd4025837705be18f42958a891ae237545488a4f16a22a3c6878e0b070630dc6248c411a8a3c04629920f17ce310438c8717092e0d9422c8de11a763a4c4bf8175102e29ac00e8ee30a2a158e10a8562870703c463180730e26317c4578a871aaa1bd4025837705be488c072863d151235c46ea8a91149e2d445478d0f070630fc6a2853119aa345c1258bcd0c730d8c662438381e2318c039871318be22bc5438d550dea012c1bb82df2446039431e852b151235c46ea8a91149e2d445478d0f1c16371c6d282150a0e14341c185c106c6126c1e0819507ee202434e80470ae917065f285c117810e0e0788c630e26012c0398c5f0e321c5c24b856301ca31341c185c19a8a5a7a2b1c49701c20d9438b807308b2378408b85c72c3a0e6446e816d01ba052c0a396870ae10b7e4578a8f1a1e3ef45448e0b180e2fbc6068c0b181220646e38da510823354b5a8f3910e64d74504833d05bd12c619e8cc681e3012c07884b117d1140e38c8717058912c602580f109622f9c42d87190e2e1f5c1628be28963012c0788be7009603c43898bdd009603c45ec804b01e2105c039871318be22bc37a885b1522293c5a887190e2e0b144578a871aaa488c31e852b24022a246b88dd51522293c5478fbd1c16216c5f08ea1095f0c145f1962b10323694780850d040e2e3c0128fa7044603cc8e6441780e62f6a162c763124a1f9413886cf28d214f4a1a40f190b6125c1b288e901c224846f08175204d012e039871318be012c0788c3917762ff43c582c5189631443e98ba118c61f2438980730f16125c0708c0f17fa307c5dd8c390dea315c08b84af00922e145548a1f17a603941b58416895f1c4c039878b1c5e1c5c25785190eca2cecb438d830ae605b48a986ba895f1c4c039878b216228f40ba8ea72a3e2192162c49701c23144625884100e6303c37a8713183e37645b08b2115ba0c147ec852b08de35c453784330ede315c1628a1f0c7e2e1451b8a3b1f7a343c4ef8cd5095a2f4c2e083bb115603fc79f44ad8a6214cc1e5926104b63b3450089f92d02455a162c76f1ae221047ec85310a662d845908add060a03941dd8bd31a2e03dc07a8cd513f232845338a6914c6280c52789df14f65a0410d8639058a44d2237c8411fb214c42998b6115ba28cc530863f19aa03941258d171e222f4a219cc5118862064625884116c22b747058a6f2bea217c780800300ae255450c89bb0592053a078c713009601cc62f83050dea10c40788c0d16ba2c7456c8c37183a2fec5dc8c491bb239345448a8f150e2a446b88d0f197e) (q (ReplayFast.packedGroup 6 0x2a1c6aa863d0a56488c5488a4f1d4248045478fbd1512382c257427580761d2c5f042638c0e13ec743404b80761d2c20b403b8e321c5c025803b00e608b47e940f18fc61d8c367403b8e321c5c0258b5300961c5c38c803b01263fe492b80f100e61c5c38c968b0e264f24330801314b600444df89b900621bd485c8263003a2adc8d283d111662a1c6aa922300e65a2c33090b9156e46941e888b3150e03dc5448d711e1a35545478d0f1c1a382c7e98c7f24b645c2131ca5b0e321c5c00880130fa201ccb458f6b151e343c4df89b90e264f2437a8a871aaa488c07a86610c7a14cc29880f702ab343466a403b80961c5c38c925716a61c6438b803b01e30e8c4a78fd280771c6438b803b1fa50186221942080771c6438b90b914b6004400980411ff200ec078801d00c2021c47b951b101a12148b891a511d21f5c40c83d1107e49b44e09023022f178485e85070fe615ca078c05b0026004402081ee80c31c6438b8713279242e4039968b0dea19841eb88b3150e355491180f71522293c7508cbf151e3ef45448e0b14b600440098041137e00c4030883f11be26cc8b887d710323c0455788730bc60cf479b4061a172488c07a8013248e50c43e491711b8e3c046d28df50fe6009485e404b80e6012c030814d11fa44f2030c04b0e2601cc03080f10f16045c62b40f18e2603c40258c21022e2f72078c71300c201cc62f804b091a0c1437a80f11576215c480834f005e489c6d6889b11421784608821d07920554459421d89be13949ab938b0602065c238415589562a1c5488d55149e488c900863d189a30ec5ea85330e6a1cf47a480f70d8624ea078c71300c201cc62f804b091a0c1437a80f102aa314c10e82478fa2313210ed1dd15122a3c5438a911a1e355452792230c7a2d445f5819581ca35c46ea8c4d19aa05fc1258f1082ff31343688bd482ab012c08b8be70096018437a830500e61c4c62f80f12a36318c4578a871aaa488c5488a4f16a218f45448d711baa2a3c687804b00c203940aa81172a36318c389807318be054a0aac1172a3623dc24687190e2e5904ac48ae306420f14672915507fa119402c84e282a735545f285310b81045e47b848d08a6045c46c40f1895601cc6038c0d181631c4070951b182103864208c09115e20646e38a89151e382c7de8d0f1b4a21cc66a96b505c60a04503834080c31c4c02591451842012c8a2806117d502b6203834b04d64ff2030c04b228a315c056804b091a216c38c871700c24c748ee83c90f92286c4888e4306e605d4191831b275a32cc4928a1121b50186039804b228a216c6d4871318be123437a8a871aaa18f4295859d00c224443a087c480c31bd45438d550c7a14ac10387e5106a522403090750b3a0d94659817502a502b6039804b228a3042025c0730096215c056814d2d1223e43f48329063e38543e285551cd902b638980ad17ba03840568bea81c303c43898073015a1e2c0258c5f10ae23cc55b964118ce22cc03986f50096215c3898c5f01e200bc056878b11e62adc5ed886715122a1c5488a4f16a22f945f08bd901c2355431e8533240235c46ea8e0b060a2ea4750827517c5038688988270bc2448c46a40ad8096225462b804b112a1c4c61080730096225424b871301e200bc62f885710ce1c6437a80ad06ca05540708c11032a4c748ee83c925260d340bf8e0f023201247bc8fcd05820c8c1318a6b0872019c1cb9290832b125c1b28c1115122a3c5438a911c1635c46e68d55149e375431e922324022d44072830517fe313461d8c451d4214cc3e68f01043a2f540ca83c1078e2e8c1e483f7049644bc7918b86843b1f3429980f501ee32844fc8cdb10420872070c1550e321c5c79f8a5f15de462c53540ad80e6012c44a871301e200bc62f87190e2e30440568565263a0f24633839d15d20ffa056c0f10e26012c44a80730dea219c62f8c11151235c46ea8a871aaa18f49008a91149e2d4428d922301ca14ac65f8e0b060a2ef45ff8c4d1bb214cc2988275188a02b45ea80f501ee345c16b40ad8e2e091c24b80e106d60b4405683c700f60c8c28c9081088109d63e68f0110be015c66d8a23194217a439b4247815a3cfa0bfc36b04d24bfa078c04b10ae1c6438b80f10fc21d8c73e85290c160b1448880ad17d503c602580f1156e09bc73e891117d6055642b849702ea390c649831b1a4a17cc44e80590b523a9a0a9d4691fda01ec3e3850506461abc22040f180961c5c1378e7d1222006405680f102a609d424d836f1545054e5f48ba917c62f04a6a8b8f0fb627043aa881717d6110c78940f19cfa215c1a6826b040e03c449c82bb27fa107c2ac849b0762055444e40f190ae2a54123832f05fe238c44d40ad803201cc24b817506e6182c4658324809701cc025822d17ce1c4c38b804b00e602b4078822d0e32054c3e48be30fb21e0c5c7415397b62f845d48be307ca1f645c740f1809602b4039822d01e22f9a056c073029a216c38c87170fc61d8c88183830a521f049af827504d609c4478911728d2154c2a788ab1222148c3b980a9015a028c20d951f02a6066437940f18ac601cc025822d029a1c6438b871302fe140c0258073029a1c4c38b8719045a158c0bf80f106ee1bd4578886917c22ae459e8bd917ba2f8c5c78bc10c962dcc7388819067e) (ReplayFast.packedGroup 6 0x2a3c6878fbd10823354748920b08622fdc173863f1f32550c5e683a528a910c64578a8f1f7a482c5448d711c16371c40c8f0103f221cc14082e3068229f44e29679132e08a21cec8af150e35549008a891ae237547058b59187e2edc1ce834485a3215c68542c5858a2f9c02582c508622f842558be500e618dc62f804b00c21e2c63e8a871aaa48045448d711baa2a3c6878fbd0fa21dbc01d8149060a2cf44208cd519a63514748824b0a560b9c31f80e50b82219424d963b00fe020c03982d1078e5624453836f1d0e3b7c6a59569280a1a742b74431858a10c45f3446586c60efcad583c688630184039863718be012c162878b18c622bc5478d0f150e35542558be51a8a48045448fbd1c160c144208cd524162f84218837708ca1be403889a113562f8cb15881926ba376c7a2825e88cb22bc5478fbd1082482c6878cd30a622a246b88dd5150e3554255863f10ca1702218c63718be318c4578a8f1f7a21049058d0f150e35546a29201151235c46ea830508621be46508be3155a2ea2162c061009601cc31b8c5f060a01fc041803b092e0b1461c8c4b18a210cc5dd83bb05962b8c1938e431e7e11943e9831b1741119624b8e431e7e10cc5dd8c4b10822d8459084ab060a020c23286f90dee01c44ac89eb06362e8419f91f908de27c45308a792b6221dc23e967e88df2eec2558ba123f20cfc5b08b2115ba35c47068f0d08de2f4c23e8ef105561094221933d023612d42c789f313622582237c33f108256c43d78a63239a58d2232c4971c863cfc2198bbb10822d845908add09560c140418fd908de37642998e0d06362e8419f91f908ca01c465089eb095e2f4c23e836b05560f1c22180e508e212d2257d5b10f5e299c8e691352211119625591f9067e074c2328bd306d60aac1e3844301ca12ec238cdfd0c7d11967668d112b610eee6258c5110822d845908add18c6310c40c83bb0df21bdc6508aad14f245044388873067a397cb5d8f0d1afe29ca1ddcc63189631444208fd9077611ba219c36508b20e0a1ddcd7118c63c3421942c5892e012c041803b058a0b2c1938e431e7e0eec23287d10faa0c6c5cf446598921f7418d8b9c87770b1424b803b05960c9c7218f3f20ca20fc0308637009601cc62f8305010622bc5448a8f150e2a4c6b88fbd1a1e35546ea920107761194748847116ba30dc5dc86f90dee1e94b3c89530f46262c31d831b02c2257c4e88b9e88e322bc5478fbd2416343c7488a871aaa48045448d711baa1dbc1828d450a360b9e37c893519422824b4094fb0e5a0b9c89a4465860a020c61a8c49176e1be4b3c831b173a107e79c8405a4ce20748e643bb80e618dc62f804b00c222bc5438d5524022a246b88dd51522293c5478d0f058a125c01d82cb064e390c79f9065107e18fc31e958501ca0eec20287a5083e0b045e8441f80e618dc62f8061115e2a44527804b092e2a245478d0f1ae237545438d550c7e18f4ac2851b1d4200ec16284ab059620fc041832720ca390c79f920101ca0eec2028c671f7a37e418287a505820c6c5c68cf724ce20744a19675239910164578a87197e30d46248bb7179e3b3420243bb80fe020cac483ba880b22bc5488a4f1d422a246b88dd5151e3ef4706830501060c6c5ce83fd8f5e473493342c580c2125c2558637009601cc62f830500fe020c63188af15122a3c5438e0b1ae2343c6aa8dd524020ff441f8ae3064e419472182c5073a1e8c29583e506d63bc41e384410226361c09f813d1012368a1f2c4ab18ce22bc5478d0f1512382c6b88dd5150e3554900839d0f4a1e8c6a28e0d0a361be42028b5d07c9101637c84ab18ce22bc5438d5524022a246b88dd5151e3ef4705920b00e232844d08405179a55e45d34405915e2a3c7de920b0c76343c5438d5524022a246b88dd5197e56c483983ff095a2ed21ffc8af152624fc5478fbd151235c47058dc72af259f4114439d96b230fc780839c87fb125c01d88ee87cb2f446208bb9076359e492d439d986a30fc5db86f90dee217cb3c8cdc858b18dc20240618c6e012c0398c5f060a303c6038c0b00c22fbc55d951b18e20384606406180e601845ed42759a965072030c30500e62c145a28c07058a1bdc37c807113d6012c6058c0f0c6e317c01d849704ea31c403082d687071f3c4bf8a9e80c301cc24b8275181a21041828083115e2a3c5498d0f127e1e9416583271c863cfc18d8b93085a56c4155847d00c10c6e3ff81f3051d0b5e6058c0d1082303c63884ab180e2c145a2863718be302445782df1b8e20645478a87070a087c4478fbd1a1e32fca6542c5882e012c0398c0b0c6e317c607803b092e09d46388c0d10821aac24b8275181a2d145608c0f0c6e317c4578a8f150e343c6aa8cd504960b045e2836b078e039431f42c18a6214cc15dcd170c7d09d642b88f311d9012e01d874b228a2f64039863700763ec43a5804b1fb6317c13a82bb17d2216c1948925093611d41828bc10dee1be41eb915915122a1c5498d711aaa24fc6ea920125a2581c6509159152624fc5478fbd151235c45f38be30fae437c66d967d104a3b8a131c0190ed2098c3e342bb84ea012c01d8fb109360ca47ed885b0e9601cc4928be90c6e317c5e0885b07ae45645448a87152235c46aa8a4f1baa18f4ac2852b0f8a1f245f383d722b2)))) (q (q (ReplayFast.packedGroup 6 0xb6c16181950f921fcc08b91fb1b222d7458e8ad918a22f446208b9f1772319c4578d8b0a1e1e148b080c315123ab4667824d03fd06561318ff4822f317c3e487f323f63d8c6c88dbf004e319c4578d8b15122a3c5438e0b1ae23ef46aa81f12416479490080872312030c02b8ead1412333c289821f1b8d021eb2f965a803b216441f9505010e329c00a8013129e45c446283d7003a20648118ddb0fae045c936404b80e6012c0a6885b007608b465d8bea8097065462b819500962fa21c1c0190da1012e0ca803b05a231440258c1f0c0201cc6078c3916c22c8403f80830e96125c566843308fa23bc5dd8bfd15c60c9c1c1836b05560f1c22180e5020e487c5c291971946310c631897d1032382c70693190eea469c3bb438380e60654607803b08662eec025847d17fa307c3008083159a0b4461c807f18ee0e0c5158981139e45242028e2f0da228f2202c74b17a601cc6078c51189621043008083159a2d845908add00fe310c6318819070a27b436890c5170a248c03d852b0d0a05747498cd319d6195c2218a6901ca3e444af83ae870700ec3a5819517a6012c24b88ef06420c9c6258c1f0c02020c56682d118a2343c35295b1174238bc51e871308b620cc921425f8ec63e3a0cac19517d600ec168825e84c73a346a582751e6215ba12fc19517ce020c03f803b032a097c1c1849b2c762b8c7dc82a304c64df447b8405115e31f44598c632a5e3cfcae94405810601fc01d819504be18041c1849b2c762b8c7dc8e871fd2352c41f82a304c64df447b814900e62a3c5488d0f1c0a2f943e887a30a56357407281070ae6011c9dd8fc0870706545f3803b0106065412f82a304c64df447b841707063fec63e88b307ae2fe21c1c19504be098c183803b151e343c300807f01062f94669852b1aba544486242a38c02197c15186570a7634aa131c25f0c02065403f808300763ec442d832904c60b2e69585431ab9097e0ca804b17b906560258497032a097c42b90531841097e0ca8497009601fc041803b1842414c4758ae3064e24847a9819518a6146c0ca803b092e01cc025825f184223ac490905300fe20fc30090e305963dac5478d0f0fa21c62165cbc502d2289c5c9425f807606543a58c4c832b125c01d874b00960c1403f808300e610cc23e82d1032a12c416583a327420dac475883f15c60c9c1c184411de20f1c721844311a2117422d83c901ca42fc03d81f70a3619b44598a89151e2a445498e0b1ae229bc7de8d0f1c0a24fc2028601020e1acc71794d12ca610942bd8c630f4a482c13f825f134e1c5c5fb8aad17551c5e4cc8717194655e45bf47179f7a2ed4b2f8f3b067a1ca2202c30500fe020c5628b0917e230746c3958f172a07640e9840519ed0b2e2588195007610cc168847d009601fc0418c670e6e19b44598a8f1a1e0b2c3008acd0e2e1a9624b9053107e020c01d8601159a1d2c03f8c630e310b2e01d843308fa319c0ca804b0e960b4425887370cda22cc5478d0f1512383424b830501062d245848baf17e23074b2787d10d4a452416583271c860d2460c8f3f06350d263e8866d11662a247058819155e590c1a4872d22c11cde633803b0e9601fc0418c17186e1674641860119222b345478d0f0e331e8c29590c48963065401d84330e960b4423e8497009601fc0418c1b186a2fe45db952f20a619b4459883f15c62a245478a871522382c7068fbd197e3814258836b078e03940838ca3170112c60418601159a0c1403f8bcf229212c438bce2f0da201ea389ca9f2a891b4629d90c4896319b46248b1916b22b546318c3f1b8e369442f8aaf22820ebc75685e3261a47320cac073007610cc3a582d108fa125c025830500fe020c5608b45180e300c6058bad17de3034638860120a60f8c8ef8841159a2b8c1938a89151e2a445498e0d1a1e381449f87a30f4a14ac6ae865501ca197c0ca83a3020e3bc41558b77084a110c99e81db017a09fc950858f096212ea0cac84123be2a3c68787a30a5601fc862404b8096065462b464b9cf62e1a2e0d32b0f420eaa0cac19500962faa0cac03b092e065442b88ee85db3c0442f967919b50b164578a891ae2375494d8ead05da0ba4771419580960b140ca8c4d0fa2314a2cecc350fa230da0cac0730076012c16284970b3a17043b7863718be0c1428d8c4d18a622bc5438d55151e343c6a2884119a63a440ca45e985ce0b020cac8af150e35549008a891ae237545478d0f1f7a482c17381950c7d170631b8c5f060a318c626851b0b8212ac62988af151235c46ea8a8f1a1e210466a84311889170624b953c8b3b012c2b1c0731821154e52c823b00d512be37c9316858b012c01d81538e962faa030c3d718e5012e01d82d1058a12bc025951b17b1012e257803b05a22f9c039863718be012c03084af00760b4463182c50c6e01cc3c588af150e35549008a891ae237545478d0f1f7a0c1401d8be117ca35144208cd319aa482c748843105ce2fdc31f8f9902a512be01d804b05a20b14030863700e6317c1828497086611f45fc8bf516822c0455e8bfd17f612bc7b587d110821dbc5478a871f7a343c6aa8d4519a63a44356850385ce488a257c63718be318c238447d892e23dc4754471915e2a3c5438d0f1aaa0e746a2851b08df22bc5438d5524022a246b88dd5197e) (ReplayFast.packedGroup 6 0x2a4c49f8dc725662a2470587d7103240bc7809607150e35545478fbd1ae24b440ca8cdb108a391c650408780e600ec3fd8c5f0096319c4598a891c1a35445ed8087107e3f4c0d18ba917b222cc549893f151e3ef45448e0d1c1645240c2935117c20bdc5478fbd012a2f8c0cac819155e4a7c439418597c22f8c3eb808d012b00e401a932b1611023640c8aaf10be21cc18591cc810f01cc62f804b007623bc24f8087012a2ea2043c7f3163e22947e48944805b00ec7ed807318be012c01683a3274212541b5883f10b223ac4a781731bc238a42208089267a233c161820304121dac81a8ddf0b4a3bc407281030f2e0f242128087181a31445dc8b8301823ffa043c27f0af6317c3f982630a56021c56e8b611872303c5fe8c4317762e1440c818514e22052043c8b315122a1c5488d711c1a3554702864129a22d246018c1717e230645d789ed16f100b60258087093200b44d988e1269900b6043849900763f6c025802d10b2018e008801c805b01cc025803b1fb6021c23a8499032a317c18e806316ba2c7456c8c3718a22fec5e88c41173e10cc03092030fb616e45448a931c1635c449f8f0125a212c43ed92031512382c7808a91149e2a1c65f8e0d10be3aac0168251264d018e031803b1fb6021c24c831d00e6012c23a819518be07fc046837703e2310c5aa8bcd15a22fdc5cd88af07ae2a245478a931ae23ef449f92d11e725084199c81b103a24ba0f8c377093211d462f81f115ba2c845b08c392a0a2ff45e98ba10b7220641e9903714f62a0c52b8a29127e3c043bb92d125660cca0f8c37718be22bc5448a931c1635c449f856b0a8211641b28c5f1b8e2abc6d282150bc2141c2e3839926d6051c0a58570811b00ec7ed808709320c740ff806300e611d462f8f6303e2310c58a8bcd18662b445fb8b9b176a22bc9818a89151e2a1c7068fbd197e1ebc9338eab1d9a02320f8c06300763f6c0438499063a36f4031803b1fb6021c24c831d00e6012c23a8195083a07fc62f88af15122a3c7058fbd03e210149058434811b09448e6406380763f6c0438499063a01cc0258475032a317c0318b5d163a2b6461b8c1d18a22fec6208b9f00c2480c3ed8a89150e2a4c7058d711aaa24fc78092d11c8e02341bb84b1866611f641092b31dc50cce8a5892f066612d2219c49926361a4a046c80b28e9018e01d8fdb010e126418e8073009611d40ca8c5f03fe023456e8b21187254145fe8bd318862e84422881907a60cfc031836508b210cc8cc876b14ee171c1cc80c9084510ce22c836506ee15042dc87c7115609dc104820108fa10fc2e385df016617842f58d7d10f221742878a7b15060b6c514893f023b4b448a5406397420cfc5e983d316422b745dd811d00c627cc53d8445088e4dda046c03b1fb6021c24c831d03fe01cc0258475032a1e6c62f88af151e2a1c5498fbd1aaa24fc2588377011a45c460c8b55162a2f346198bf7173652c42dc84af07ae2114a10842709721b54038873113ce21e440e844a811b12c41bb803b1fb6021c24c831d03fe01cc62f804b08ea06544578a93127e2a246b8856b0a8211641b2837700e6317c4578a93127e2a1c65f8a8f1f7a2a24705803b1fb620646e38da51e0240bc10a850718d2171c1cc80b30846563406481470ae210cc2f0876b10f21f1c04682e30496362c2b686c3125e0e9caf2456d952624fc5448d7117ea4b4499c456b893211d4b5c931b0022495c00a90bd00c226e496889bf2842437c43d8dc6896300ec7ed808709320c740ff807318be012c23a8195115e2a4c49f8a87197e2a3c6e68a891c1a35c47058c67129607c4258917118322c545e68ad117ee2e6c5da85b925a23b3442287af074e09348b144b183fe22bc5478dcd18ce252c20e8a891c16126423a8405086b319c4578a87197e2a246b888191b8e408c28384b1086610d43b580768963182467d837302ea1afc6c580b3016203941d48bc715f24efc5d344358a822a1c65f8a8f1f7a01cc08c843306e21dac3e3824b0412082c23e85df086a0e9c5e1447d8d62160c99e843e886b17842b5856d1f4e527c5ca8b8d17162d7c5b64433886a32aa202c499234a485c85e431d809600ec03987f3248e01dc18e8541051e22941318d5a832b317c6078ac1168a301cb458bef181a2f1460483d71032371c64587d7151e2a1c5498fbd197e24fc959840506ee06545c9833f28423e9c21385e5125d10165d6924b1d56092ca0043b98166171a147c76b04ce40aa0cac45906ca317c6078c0718062fbc6068bc5181222bc6e38a91042a381408bc5c7073202cc206828d16ed021e01d88ef10b2045c45280870fca0a3c6b58a9e810f045c3048607115200ec477883f1fb601cc62f804b003a068c0b9909504f2377c6f0844108760d742bd82c304060824221845d0772065444f8f631b22021c153c1ff18a224c462041ff9fee48845d0419598be1f243f98f631b22021e0438c5117a231045cf82a71771021e6df8c67115e37cc5448a8f150e2a4c7058d7114de3ef46aa893f03e220540439201284a207440c8f0d17ee2e6ca10926708ee473208bc03b11de216456681171c5e1f943b195d90636413c28c8ece822f00ec4778859159a20fc4758fdb00e6317c025801d02e6371435b86bd1bc2248c1ba86bf11a22a7c45584e9087a)) (q (ReplayFast.packedGroup 6 0x205440b88dd0f3208ec54f440596b222cc5488a4f151e3ef45448e0d1942458c49b91cd226a4a8440d887509661cfa1f2c8ef0bae0bdc35f8a9f0c2a35ac2838fba85ef33ec35c8f3d05ed0c6e2dc8b9d16b23754433803b107e21144778ca112ba11d44d48b5f1d564d445c08261226a01240fb86152712141c7eb8d4b0ba615ca16bc861103e024a05cc02d18ce00ec0398c5f11662a3c6878a87197e0ac416a851b1aaa00e45448d711baa1dbc7de804b05ae16e418d920b01720f945db8ba719a63a4466a825d0bd10f964598a891ae22a4c49f92d1151e3ef490585b91baa2a1c6aa8d0f1c1a05545e78e9107ca0d1440d881d07fb397cb2e812322c10f964598a891ae22a4c49f92d10b7237545488a4f150e355403686f903a659d491191b709721afc079833d19f655640fb95ba82ab4b449058dd5095e0d149a8881b1cbe015c43b84b90246282439886151bea5a0205cd20b1baa0edc257839d0d863c3462e8bb701723a440aa43b7a4162f3c7488cd506260b9c91181ad14a90e769058dd5095e11dc1aacca1068a206c87f4345a416375443988710b2e397a18dc03b009601cc62f802d18ce22cc5448d71151e3ef46878a87197e3554158876f05aa00e428d82d70b723754549893f1522293c7068867107e21044228dd316b22f3c7669679194225744d4880b063623bc23a8eab26a2098489a91cd25421cfc259887886371ebc35042f79e6605b46c142d79baa219c430881f2172004c0088015012646944df884119a63a4466a8d4504ba0e7216ac9b318ce219c0398ac1168a302c5f78bc5175a31c44208cd31d2256c466a8ecd0a663e945c98d0d08ea1ffc04c8a8506363cbc79983711b06233c0b6843a856301cc62f8c6711662a3c6878867005a00ec63182d705622fe423882d517850ac60398c6711662a1c6aa80390a36285c65f8a8f1a1e3ef45448d711c16012c01d82f70b720ac423a834524160d5461f8bcd176a334c7488cd508ee0e7668b84ac86ab319c4598a8f1f7a219c40c8873066e0f941aa4345862e21041ce42b191662a4c49f8a87197e2a3c6879607030a30fc1588bcc830b22cc549893f2c0e2a246b892d11c16371c7808185256601b437c834522950bde4338861103e42e48b88093234a12bc42f88412cf2065216bc86718c6302c5f78bc505ae0b564209598805b012c01d802d11ee021e4758e21090a0eda016c03b1fb600b40438be684c71274a4994092991021e016808717d107fe1b1841c810f00b40438bd882cf2a445278a871aaa1be491181a50e79021e04381ff05aa059c1f783e321ba098c5b742d5810e1d8c8e1802d0076012c7f3860705aa52f403c830a85ab0d8c3b1807304e608dc109958b05a9098e646826d04c64fe4653416780e6317c0ff8087005a00ec02582f70102068c24e816711de20fc5ed83fd175222cc549893f2c0e2a1c6aa803903462a3c7de8a891ae20e8c5c787dd067e2f74933833b0972109c6ea8be10e621ccc0ed91ab244645848c943fd975222cc5438d5500722a3c7de8b8f0fba499c19d8a8f1f7a3ce440b833f1b9a2a246b8876317c22ae478691cd0fca0c4c3c9821505210bde18588592699098e136942283ff021c0398c5f009600ec13183ef07c60fb4202849d079201cc1fe836305ee07fc85e8b9b2b5e1a2c6e38a89042a382c1cc8da51b3e234446785070b0617ac2db42f7a78e0bdc6f743fda1ba0ff48d24405879223bc42c95a7080a0d8c9e783c102062db2202d0dd08162dba131c073010e00b401d8fdb18be012c4598a89151e382c6b88fbd04c63f4c0d1849d11de20fc202441d82063f7a205c26d27f100e601c80350c822c22202cbdb17c22ae457e8b3d17c61f5c40c8f01155e20b443985e3279e397c7868ba884c701cc016803b1fb61e6c2dc885911de11d413142f78d163f6c03993c72b920bdc48e822f00fa52f476e43fd84da500217bc363278e09b4a93959507ea3aa40998aa5056d098e62f88b3152624fcb038a871aaa2a246b88bdb17c22ae457e8bdd17c652a4b1590df25a2061428692b300ae1be450985370c79021e016803b1fb62f9c043802d17d1021e01d804b005a1fec043830b04c6319c17b81e8863b256466780f50c21098e016826317b10c2e3b1801100261f942054263809600b401d87fb1fa6068c5e08bdd15fa2ae45f0807304c6317c4598a93127e2a1c65f8a8f1f7a2a246b88087063a4b441d3824b06160bdc5c787dd04a2249441f841e861722cc5438cbf074e2a246b88a93127e4b440d18b3d15fa2ae46aa8e0d1752059c9a88b8f04a209341858e4722c50c760d18afd15722a3c7de876308ea11dc477883f06160bdc5c787dd1e72499c40b881d0fca1e448e685071bfd0bde3b187e703e649a417b82848617068c57e8ab9151e3ef45448e0d1ae22ea4b3c816707fa2e3a0b3c7630fce07cc14281671b0643dc7c542f782ce360a131c073005a2f6a043c02d00763f6c5f3802d010e2fa20f8c6f70c79021e039802d17b62f6404383d71781021e025803b0ff601cc7e981a3010e0ddc62f81f1107e2f8c4598a8f1f7a2a2453787d71032371c8118aaf241602545f08873206e178c171833712ba24d44cf8a190452463c0fd881483e301cc62f804b00761fec7e988ef17c611d40d187d7012a2f845ee81859166) (q (ReplayFast.packedGroup 6 0x2ff460f8073181e30e45b08b2115ba317c04e8a3714763ef468789df0172334caf790731d9a27e48338ca0813b307c0398c0f1ae2317c61c8f0d0b72312c420878b17fa2d845908add007612bc04e876f05be2e84af483e508ea05544ed8fbd1a1e02e41a295ef239a206c48c41559c1a35c442094551d2229a4531893f14f6055216fc2552b623444786884119aa3aac5318a7b07390276705886716c22b7462195f525163c0407a80bb12662a0404e428790c2207ca82406d80da0a1c60e8e6317b90a1e036802d00e6317c1438bc10076052416f804b17c22f94187931d15122a3c5438e0b1ae238346878d551baa00e42578be7156e2cf45d4831b17b2452492d8be28637347455b88f32cee229464c84c311cd0a1e03682871cc62f42143c06d050e0c3e63383d7156e2fea143c03b009600b4036830700e6317c16f851b263a2a245438d71197e355401c82870faa398c5fd8b9f18c60ce44d9830f08ea238412e83ad01de0c6a187c04b060e1f543e4931d150e35540f884af151235c46ea8a93127e32fc7068b5d173e0ce423a92d1074e092c12d879f0c8203bc5c18049277a10341878bb88673318c3e4804b00760f946f5431b8f922e7c6318b83009223bc23a8eab17721034b544287a63a2a1c6aa81f1095e2a246b88dd5151e343c70595ef050e2fec5a08ab718fe32845d582ed17ed0a1e98e8a871aaa07c42578a891ae237545498cbf151e343c039831b0f4a3a447b38e631ae22d745cf8ca11a2e34344c483a9013211d41998bb906ca11648328de121360a1a199d67902c2257a18dce6316ba086c5dc836508b22d7410d8bb9263a2a1c6aa81f1095e2a246b88dd51522293c65f8a8f1a1e2a4c2e08813102203bc5c1831b04aa1e8468b8b9f09e210342868399047a310218dc0f501de25644b68dd50f5214c431d89f91d422594062967b1079086e98e8a871aaa07c42578a891ae23754549893f1522293c65f8a8f1a1e3834b3c85c11026086c12d83a5061f4d448b1421b9ae237543d4863b04350c1e7318c4885bf01cc6068e6317b507c629981f080db00b40398c5f00da2f740c2cbdb060e02545f08be51782045e4578a8f1f7a21049058a871aaa343c6a28e9119aa2a246b88dd5095e097468b8ca12446265c17388191b8e2ab47a2406d90ce00b40398c5f009600ec0368ac516922c246018c17178e2fc4b278c1b07ae1f447b58a89151e2a445138e0b1f7a343c7028b9519aa092c12e80b9030a16e408b8baf06ca116416f823d0b8e0e64059840d16f2076c09480eb194244d46c542df8fa2334c4338c19135a20646e3850d1e8a14d416ac9b71341045e5f888672c9e306c3e88c1700e6300c7b58a8f1f7a02e46879073144e2e545448e0d07ae2c245a48ac5009600ec8a4834922c6045c60c418590c2207c9e4411780e6300c7b58a93127e2a445278a87197e0f5c0d181d308f23b1c9e48d03066203ac0d78b790e721afc3ff889f19f608c4add40b9867a47a2036c867005a01cc62f80b906ca11640368c630fa21f74638859d18de2fe45e78b9d263a08f454885c707323814059840d051a2e02036c0b908b20d94016807318be06143b78c6f116e285c5478a8715223ef46878d551c0a045c04a851b00da2fe45a08bc310823a4466a8d4504ba0b9c39d406d88b20d946378073142e22dc5448a8f1a1e2a1c6aa8a911c0a045c28d8a93127e3ef46b8876f06ee0b544208e911a8a482c18783b725a20b7c036960106660d1216fc8b7151235c4549893f25a22a3c7de920b1522293c17382d703a60d5216bd1b709720cf48a542d588b20d946378073142e22dc5448a8f1a1e2a1c6aa8a911c0a045c28d8a93127e3ef46b8837710ce012c01d8b59179e0b5c25785b905aa0b7c9688345103620744978e5f09690b7e22c836508ea0e746f0817d03b24a6c0ba8969047a4e3a16ac8b7150e35542578b59152624fc65f8a8f1b9a2a246b8845906ca0ddc01d883f108a32844ae89e3128e23bc23a92d105aa50849d1844b00660ce216acb9d047a0e6467a840d1701045e22c8365180e302c5f78bc519aa10b411e8116830b02e41bb8867005a01cc62f82df115e146c04a8a89151e35c46878dd5030a2fe45e18bf71082335412e8430830b01cc1bb886705be11641b282d50b7206141eb8c69284a4d145e64185915e2a246b88dd5150e35545478d0f1f7a382c433851b06ee06144208cd5061e50945e68f25061233dc439935d067a3d62187c841241633547488cd3095e56c4839825d0582328415882e6830b22bc5448d711baa2a1c6aa851b08b20d945ac8bcf187e12bc6e38185042a11d423b85c71bc23284059818f02ea362c9c7913504462e7216ac8af151235c46ea8a871aaa2a3c6878fbd10ce146c025803b10c20b5c40f884119a633546a290b922e2482c16083d71ece41cc12e8185233a0ac64cb83fe817300b40398c5f0076319c4598a89151e2a1c6b88fbd1a1e32fc6aa82b10ede0b546ea80390a3602e45fc8b4117861f444208e9119aa351412e8d170a0502e60168c67007601cc62f88b3151e343c5438cbf05620b5428d8d5500722a246b88dd50ede2a4c49f8fbd14de3834433804b01721f243e887dd18f22f3c5ce9679095e0b5c2dc831b07ca11d47559351080a0cdc806830f0246110c30a850719de) (ReplayFast.packedGroup 6 0x1e941258ef1078e0394b298401027a04fc2bb85710f122022131c03b0096059c13194171931098e1318dea82cf4e8424a8c9910c105566068c991a3a1274b4540ed860e2f9204ec09d01da2f7208ec4271dcd03b604e8bd900e6317c016806d013a2f9401d804b05ae0b7c2dc8be11ed62a246b88dd5152624fc5478d0f1f7a382c3e8809500760524433884119a6335405c852b049603b41bb81671f86055415888ef171e20b423a83ed04a6206c08e416790ce01cc5f1962b0afe20646d28aaf042a20b428385e12b2a549c6c0856f08d604dc06e40ed975201cc2dc8be11ed62a3c68787d119aa092c4208e911f7a02e49058a891ae23754549893f012a00ec1f1967905ce0c6c188847501da0d1440d83fc81db2a445278a871aaa2a3c7de8df910ce1be4b3a816724460b1c07280ed105a0f0c2008b7286233dac5478d0f0fa233541258841151235c46ea8a91149e2a1c6aa85b906320f1c07283108637229c1b6836f1e5d0c6637c967524461afc072891d2b3d0b9e3e88fbd108202e45f18819032a0c2437c841485bf01cc04e8bda82ab3f0c1b1807302aa2a7c36c86d711a208fc916839f014258ca16bc86710c2505c47742b1847a4a54aca41719f861afc54f88cd168653ea0aac5d72af61aca04ec86700da00b4025803b00e64e8424a836b107e4aec43085db0ba20c3c04e8baf1806305c5f88c1b23be1f445478a911a1e38143d2824b1de20f1c0728ca316f2100409e813f05be598204ec073009601b424a802d10ce00ec9d092bb061e21842dc883f18be0b5c3e88c7d15122a3c5438d711f7a343c6aa920b1d22146c04e8bef16022af466986ad244605c43b7815505ce094c5c8417198fa2a3c3e8846f06322fda04ec07318be00b4036804b092a219c01d93a125760c3c28d82d7107e1f4463e8a8f1a1e3a447de920b150e35545448d7110c216e42e885db0bae0dac66a95ff04963bc41e383c901ca285c0b8809d24460c44158876f02aa0b9c1298b8a85631f4463e8a8f1a1e57fc66a8fbd24162a24705965f176a33dc184935d05623282188c7d118fa2a3c68795ff1f7a02e4748920b151235c45499679068a206cb2e8ead130e0cca0b8c07318fa2a1c65f8a8f1512382c01d8bad02e2056c30483110225056e455815b0d7905c66878fbd02e2302418cc81906110c4609e813f05bf15dc3c4857085af219c025803b274221842dc85d7107e12541d18073181630d45fc952f176e4c7404e82d7151235c416f430f88b241946f0816d02ea1194a988209210d0b7e0398c0b10ce1f74631815517390b5e98e8a891ae259e45438d55151e3ef46fc8b1916b22b5405c8345032a206c66d89511cbe25d44e58877058e458493994fb01f23824b4042c78e5a250a0aac7ff07c9027698e8a93127e2a445278a871aaa0dac24a86f903a659d491186bf01ca06b4a6083c7096e110c842406d805a01cc036878b013a398c62841239a1253f204ec02d00e601b43c58bd317fa012c01d8867050e02741e48c7707aa0f4c5dd8b8517420d9422c946b01920e6411c822f153e56ea04ec03b009600b403680730f16219c14385b9183e312c5e98bfd18722d845908add18be02744be89d713e228cc5308a79095e56c45d0812317760d9422c82c708b20d944208cd32bde41cc748815513f205f404c938f28aa426cb084123989656c45d08c3900e6303c257803b0096219c14385b917fa2d845908add024628bc51489d3229205543e48c6315522e1402482d708ea3aaca2a935104ba4734650913519b6206c284857d0b410b5e47785d70bb6174417b8573153e07cc6b5869f02b705d479e4155908202e4af791cd194247144384123895e16e4433803b1e1a048c3e48c6307ca11d475580e304ba096c07a9175067a111425a41239e1a12bc420839d02b502762dc808110ce01cc3c58c4b17fa307c61c8c5f1c1635c404e8bbb06ca11640aa8a37147628d46878985127e2934ad88ba102460b1e631823d0b8e0e64059840d051a2e12091cbfd00e6303c61c8b2115ba048caf786f903a611e475082d682ab2eec22c836510ce01cc6258bfd187212bc09187d318c62e8411e85c7073202cc2068b85117203bc1468de10c8225ec23a879f23fd048e5dd884117fa01cc6078c3916c22c8456e815513b63ef468780b92bde3a444ae8ca1139644d409196810c2907ee11e840d073105565dd886717fa01cc6078c3916c22c8456e81231886055423a815b02fa1b0c6c186171a7602cc54f823f0b8d056e4209455074e00140038e9104ba45d45318a7b017105566f0816d1b0618e43538d3a824711641b2884116c22c8456e88192d2e1ddc5d082150b8e0e64059840d0c2e2e1436181db02b629ec1a2409d9ae216e443380730f16312c5fe8c1f181e30e45b08b2115ba317c025803b013a1f243e98c6315522e845c283e5009211d40918a3b13be3b340aa41238f961f246b88f0d1c1a219c257815513b627744ec8a4f13e64d44091825d04b61e7c25e9174824738349a88d0f1f7a35c442087ad0a6207ec19b83190246203c18882c72312263430a41fb9ae23c345378e0d108232848e68cdb226a206c8c486150e7e21d44fc8cef096620540fd837a82ab35c47868e0d1d565154125825d04b600148ba82db088a0d746b9837a813b35c42dc8c4b1082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bac0b9855d0036248a01cc02d0076012c3008acd011a414c039806d007205cc49186b7003639a4747408d89324c6c00a88d2805f00b4300804b0076414c64c8861007205cc35e83751b3a043c01d804b005a414c64c8861007205cc47586010d6e233456683950d7a55a4491871311a210f4178879705860dd432a865f1b3a0414072857b00e6378441f809b1c1e00bc5448a9114de381428d9653102a2064b2f8bf719462dfa01ccdef194e3572017c03b005a1804566804b20a632644308395107e23ac04d8073178a5a2c5f78c0d07ae05cc4598de112461af435b8375150e1c4cab488d1119a367465f843d01ca0bc41d5879704963504aa3402d805a315c0168beb005e023401c803b1cb2240424588ef257600b487180ed0496012c430883f00e6317c08f8f3d189a06444578c7d0faa3cbc1328b9e832300ec477824b107e2a3c687813f98a61f443d2411f98c622bc5478d0f0f4a3132076c36b0916400c778408d811a00b45f540e1ad06080413e408d805a30840398c5f005a00bc01c8c11090a00ec5928c3b189a0234629890111d502363e880e0807300ec01780ed005a012c0468e59275221645a98beb09160dac0b98039011209cc80d408d827e00b4610802f00e6317c046811f17d505564a88ead12560c7407a9244823f00ec076804b023e11341b2885900722d4a046cbeb18762f540398bbd07a222cc5438d55095e2a246b89679197e2a3c7de8e0b007603b40258485023e438c41f885916a605cc6e2808d030a1afc7348db90c2a3a3c283837102a9061635b82850d72140445487890b5202240aad131088102365de8bd518a62c945708b65188a379c12292f5075e023407a8d02827f01cc0168c1081db213c48088e6805f00b40178c5680db23bc475884f124100be016802f17d5018e3b58af6805f00bc1d18073005a012c01d93a1092a0dac47589211106213c42a894f0aba05cc01c801b0882389c22b854d0406082410881ff14b23bc434e83f5008e2d1a017c02d17d600b40178c20807305cc24c843a805f00b45ea807318be00b4036806318a600bc2b18bff01da314c1eb931d150e355401c8cbf00762d9461d8c4d027e06143ea8ba302aa11d410d86bf19f656ec79e81f706e2064412e8eab075a2ef4077864a83230f5c98e8a871aaa00e45b28c3b04361f545d184af03e22a246b88dd5152624fc5488e05197e29bc65081f51332267489a91a90c32463c72581911cf620545de879d1d55086e1eb931d150e32fc6c581f504ba0e9a0fac3d7263a2a246b88a93127e4b445438d55095e07c46ea8cbf1c1a32844b78fcb19ea001400380c526a245d20c2c3d7263a2a1c6aa8c3b095e07c45b28039151235c46ea8a93127e2a447028a8f1a1e29bc01d95ef194226644ce815508ea06148d48c5d001a1afc89a918f19f656ec7258f3d03ee0dc40c8881504362ef46618e7b1745064616e82e1096906161eb931d151235c4549893f25a22a1c6aa81f1095e2a3c68795ef194225bc6ea8cbf1f9633d40028e91043603120aac85511dd04fe025803b00e62d4c2ae817309320dc43b3844108760a14101819f14b103b65ff8bd507ae4c745438d5500722a246b88dd5152624fc5478d0f1c163134629803b16ca30ec62281f1095e1f3478095ef1942256417682c5177a03b442a88ef08ea4b4425a914b05c6208477140ed86ca31143e6804b007601cc5a9855d02e6126400b843b0882115c1e6820903ea23bc475883f11123d9c44f8ba280c700b45f5802d184200ec031884f11de1264016804b01da4d34025884f007623bc24c87c9248e1f2401d884f11de11d40398bd5241233041478b87297a01242a085ef19da15ca076c07318be00b40318563012a2ffc2b1803b109e23bc24c804b269a00ec42788ef0932012c28d88af151235c46ea8a93127e2a1c6aa8cbf1c1611d45b28bd5188a2d4c1eb84af1e0216e496880ed1f6e3d743ba800d05d644d44998ca113ca260c25a8379089503b65a98bd508ea141c137923124b215042f78cc10ed615cc0c88b8680db01cc0168c5f00da091c0768185184103b60168c2100e6317c016806d1822313404a851b01c3045c5ea406d805a219c5f58063805a248401d88e71c42012c684830b00c500b601d806d013600b455d8be6805b00ec036809b17ba01cc62f802d007601b47cc951b10ce318c04d878b09562f944578a8f1a1e57fc5448d7110ce210466a8be1013a375408b9425179a0c24218409d915e2a3c6878bc52bde038204dc8f71d7d01b6016804b007601cc036809d18961e2c04d93a106d60a1c62885d701da1f243e98c631742056c17b88a503e503b604e8073009601b4016878b00764e8404d92bb092a0c3c5dd82870ba2175c41f836b181e2ff462f80ed02b61e346ef816d0d4e360ca7a87fc81db314424a8c4b183e30e45b08add18860eec40c8385066e0c245d08873145626044e78a7b13da298c5c28cd50802092c778409d80da012c01d809d027e03b460e8c991a3a3a5a09fcbfb19323474a7140ed805a01b404e803b04c634740768be6827b0fd4ae495bb045e0994aca8aa5057103b604e806d007600b41318d1d186e020407680730096055462f93a1092a20fc2ed85d1061e2ee47268a89151e2a446b88d0f1c0a04f43ea8339173d04f61b5849500e6) (ReplayFast.packedGroup 6 0x53346b28cd281e3180401687031aba545432a4095805a23d45f5802d0e060254b1d832b064e20fc24d80f111ea240c47f807f06d6438c1558ef1078e11042328443079203940ae939518ae01cc6088b6518422b846268bff18a63dc45de8ba3263a1f445478a87152601b46878d55127e257c2998531027e18fcae89420812b00b447a8c57005a23d45f5802d11ea308401688f517aa00b447a8703092e438c39588ff120601cc078813d107e304404a8f3f0cc60c145b28ae1164a31345ff8c5329321f4464e806d09ae2a3c54385332bb2343c65f8d55177a04fc76686fb05810256631809517aa198c4578a891ae239245438d55197e2a3c6878e0b16ca31345ff8c53188a424487a8d4507ae3c040bf811e827b00b424b870311dd047e2f39261143903c601688f50e06054a025c1e12c1100be42b9640805b00b4039802f045a2faa01dd5292b6d00be039802d029a00ec47888eb1c4203c40df802f0fc61d8c6899501050a01646bb402f81e200bc039802d029a00ec4788e2111d63f6c02586070c1201e4652811f0dae552c1b090e0809700ec01688f111d603c40df849d122600bc039814d197638847ed822d0096541c26186bd1a963a9487040f1805e01cc016814d007623c47108fdb045a012c008805b0026231407887ef04ea1f0c4528e86805f01cc016814d007632ec4788e2111d61eec65387b5037e23042a7802f08422a7c142402f80e600b4116852b007637a447888eb029a32ec653808d093a1ed4460865f22a22f6c23a883f1fb600ba08fc8d511b2394ca4e402f97c22f745f38bd917822f8c5b9881901de2d7c3208ba9146e3a947de9037171d00b60178be9005e30e4016804b0076047c62b8495274201cc607860101362ff409e85d70bb61acc35e8d5d0d7e2a7c0728107170a22e46838bbb19464c644be413d86d64e84a82816702474f4c834411f805e315c0178bd300e6303c61c802d0c02012c01d809b17fa048c08f8e2f02b604f46ae80e503ea160c2c385d7267a5854ac19053262a05d4080847505a62e145998bbb01c63bd465141f58c0204f404086bd02ea43120adc02d0c0238bc01d804b005e048ca828acd050e05cc51e86bd0e263fa4210412391e6048a08fcc430c02314440c811f1aba056cb22950501ca026c5fe8bd300e6303c300924d03ea11d45c2809713c20f5435e86b70b062a7c5998bbb19462a6c4bd415b81ca026c5fe8073181e180424c8cff02e63424082883f0d7a1adc6f08b850af623445dd843d19460b0c4be814f94de205208fc11f0a7e0a1a08fc6010a961524a828173124503b6415889c805f00bc0768bea805f01cc076802f005a180401d814f092a4e84475924d10aa175c2ed85d112421acc35e8d5d0caa1afc0b681070cbe1bcc2d8811f2b9e30440ad8b83177203041f48d8a82b701cc6088c4d0fa22e1c74a8bbc823f4e8441f836b1346047c125935a829f03b40178081005a180401d81ff041600b401d815b01da00bc0a7905311d62154490414f8c0200ec7eb8e2f0b0e053a10dc7630fc21efa105c48521c643120adc02d007618040ff815b005e0204b22415b80e600b430080ed007633b40178081009649342a5885919521214105814f809600ec039807d19f639a41698df716364c52076c03b005a00bc076814f02b6180427c8081009607fc72e93f3292907fe016853f005d056e30093a106d6175c0ad414f81da546c017802d0076053c0c8d0ad29b6414a0a7c0ed2a3600bc016803b0102180402580731c5e04f46ae865501ca197c1c18685218a560c9bf80970bee33ec0448a9f0dae11d45998e0f150e2a4465f8e0503fd04f630085db0ba63f5c82940ed80e600bc016803b1a3a0204300804b0436318c1228f9901da05249be814f0ba6172c7468d5d0caa4fcc07281070cbe268c457813d22f9053e2bf8e8681db00ec1228f99043600bc0168d1d18c601cc2dc86010c6e012c24a93a111d620fc2eb85db0ba21acc6ae865527e61afc54f86d90dae234407281070cbe0b6c06e82ab243e341c45782c3059e3e5c5448a8f15221db44d18e0b1ae238345378fbd1c0a13a413f9653241603b40c8806d0a6a2834501899d0a361854b408819029d03b65488e05151e343c5608c0718162fbc6048b7701da2eb49978535017a4fba122c21b005e00b401d8d1d0102012c12290ad26fa4d848294245843600bc040802d0c0200ec29f9644843700bc016804b249a152c42c8d5d04364fcc1de941a843700b401d8601005e152c32a865f1aba039434588f7249a11d403980810ff607d4088937f012e27847078cfb150e2a4454f86d7197e381459981ff83fe0ea44b341ff9af62f120fac6010a961a1432a41958a0e186a0c8cdcf187d03b63d18c0a80db359c457402f805e00ec016804b0c0200e4046806d17d5023630081c3037e05646ae406d8076012c01686010072414c64c886100da4fd49e98d5d206a3ee49fb406d809600b4829803b193221840178601059601b4025802d20a600ec64c886111d623dc41f802f0546180401c81a30a9241ac6ce95690b0a039408281bd0a024dfc7078a9f08422a3c54882db1f7a3814a688be115fa2f9c5ec8b7317c6076c3eb960b032901b6017841680730044575402f805a1804025803b00e62b34046905311d600bc01c88611202)) (q (ReplayFast.packedGroup 6 0x141c2e18c23150e35548d180738d225a4a00ec01118b2004462a80730022007462d8011023e1f44627411f823e1bfc3958011189e2b945948b6917ae30046118841027a53348fa8a8f150e51246878cbf1aaa053a08fc011123e26cc5f640738022316400e801118aa316c631801100e61bfc08f8c470dea00446278ae516d22f5c600944918463bcc420813d07ae2a1ca258d550581047e00880730bf6047cb0e814d0a0e529a0a6c5fb0b864c8ca01868d2c9239cc78e4073802201cc5eb8c630022053431b86f50022313c6098ae516d230046238c3d294251247b5884100da2abc287850d151e2a442f18fbd149e14d405c8ea127dd053662f8c4f18262ca461e8117184500760088c550022316c008801d17d904e638885430491026e3b187e70d9d007604d8763027200444d9891f0e921d343a1872b0dfe1c04382877f003a31643e48c670fba1bd4008944918462e944598a871aaa18f4b49852b19b100760088c590136319c4588a871aaa32fc5478fbd151238346b8876f0dea00446098ae516d22f5c600944918462efc7669149003a206c40e805726722824a7d8df50a2500760088b29029a00741a2414d8dea18f4295801127c20c145b48b290f3620fc723895d141e14dc3f284e90f8a09c434a4139802217ec89f86d3123e1d24a0184d90a4e46e43c4816d1f15026e0088c550022316c0088c47029a04fc0088c470022316404d81390d9a1c1438086ff0e561bd40088c1315ca2ca45b48bd718025284a248c2327c253342838dc7150e08546aa8ed92d2651a40a98bbf0b8e116469d80c924d63fb451c86af1f29054ea668a891c1a0f5c40c8166827304e409fc01117d904e6008891f0dea55d440b813911b2116409f414d8fae316209fc91f11b2110ca538c4718b2319c6458f2515122a447068a4f16a2304c5948bbf0f0a0df209cc0110d462a7c02c82f5087e4b8c21e87b9094e518c854409b8022026c5f6411f8022136408f8749123d047e3698e748137026c0088c5b0d9217ec08f96491b6623642e19323267a1a3469191be823f1c1438086c90bf60044a018749227646e490c8ea70a2e14843dc933d10ba237417a82ff08723b64a7b40f1888650fa04dc01118b601ce008891f02ed00b66e38c58802300b4008870300e608b44428bea812b0f545c2409385f60c04271408d847e1e4a008c08d0126004404a95b918a102560088093011a219c62b868b005a1c0c09f89288127004404a9505011a34245f4408d802200b447a8c5680731254475403197220fc45ba401d9a5240744384011812a00b438180f10022180482a88e7011a00e464b85d72a6e42b46ae86bd0d02125404b401181e200445f5809501e200443d5801d005a1c0c75f8138803b00b4381868b16b623aa008c095005a1c0ca6186cd11d6047c64b80111aba56b42eb8dee8023047c04a802d0e06004400e892925be3f4a00ec011023e00b438188eb08ea530c41f86cd012a026c4d994af003a04fc04993c9002a004cb5c894f22e2198c4df89b900621f34779806d150e14cc2988cbf1f9504fe016870311d61b34a6185d71d3210ac78e401d805a1c0c04d811f0d9a530c039968b0bae1744afb86970ead004608f802d0d9a0254381868b003a004478e89a50d72348c280411f805a1c0c47586cd037e527469195e2803b00b43818fdb0d9a530c04a8d09013626cca57801c81e30254016870311fe240c47a8c5301e231344208139027e0bbc5a9811f029a064208fc02d0e060bbc0ba811f092a4e842eb85db0ad256b209ccbeb18a6313442087d100e6384c5478d0f0f4a092c5ff8fbd150e355465f8a891ae230846088f7100da14c45928ae116ca00b4381872b029e2f5424a93a106d63bc4871886125760f1c2e8846502262ef4200869702722e8c6d8875923d6206c666414f8f4a14c429995ef05823f2c23c86fa81e303c401688f517d503c601688f5012a053c0a9813f02e605d45a9854b01e1053e01688f500e630444818bff11fe1c0c24a93a106d6438c41f885916a605cc13c8dc526f21104a708b870586061435c8d05291215ec0a78a8882a701cc01688f5182230847b888ff18a62c945708b6512062ffc04a87030e562f541eb931d15122a3c7058e0d14de3ef40a9883f11c221648718b531b8a05cc0ad815d291220d46f38c45094a49b428385e102ce2ef41b28c930882349416186cb0af620520b3d1490d890576016870311ea23fc0c28e1d1faa1af20adc02d11ea240c47f87c902b652243f98db082b71f24016870311ea2d4c0b990e31b8a240c47f87e70f1206146d894e11faa205ca3e95d9055e1e5a0a9c073005a23d46088c2112062ffc5ea83d7263a2a4c49f8a87197e2a246b88f7111fe314c5928b65012a1c0c39588ef08ea12649688b530b720ea41d38cf501ee092c0a994011745054e19f8251132a12e204ac09502a62faa0acc85b11cd054e016870329860b4442d8928812b02540168703092e23aa04ac02d11ea025462b413f8c0200b438186b702b21d4c32a4095827e126c04a802d0e0658ec41f8fb111ea23fc0a6c02d1af2180438180731822314c5c38c4d0ce21f44036852b1f0904fe01688f517d600b447f890311ea1c0c3a5807f012a125c871811f81e214ac08f413d8f463594a66411f97aa31345ff8c530fa2) (ReplayFast.packedGroup 6 0x7c0bf426f84d60d2c15f41ff8a8205c62f58572803f04dc209801f02e20e8200fc01f02e3118c09dc44d17d5007e05587f3003e04dc2098049287604ec342824702e20a6426e848f06be04620b8d2491bde03f403c93b922cd02ae05584130cbe1a6c09b8685027601240b881ff04de23dc0bb426f84de0e8410a84e1091e122c08c83691caa51ba137c9011b3507fe23180ab02ef004461740ab882604dc05583a108c6316a0b8cfa10ffe59ca055c413026e1a140b8817718b64e2c72a93e306d204640e1827b055a07fc0554171914e05c20bbcc5b045e05dc01e8685026e104c02484631caa4f8c4548119038609ec15681ff287905de09b817681571a14a27822f047208f434d813702761a4434b865f082601249c5806b04c606841ab86bf18c609d405585730a0e47ea055c13b0d0a1a4434b841306c202042e7826f289e04640d083690156395435e86e884df0d8c9bd4263848e0afc26e83bd04f9091e041807f06960afc02e84dc848b104c0248a650aee15d40f285ab04174e2ca15806a83ff104c02481ff020214fc29d8105007a39146f741ff882601240ff82bf2d0608041058191201e03fc1348def0a7207d20c8c27d010601fc0c8420b86d20d8c13e807f023107fe29580e508260d5c10584d509b60e8490a93971e06299410a81ff0cbe22a41b4836306ca423402084fb208a309caa48c588417039420980491e4e07fc1b4836306ce4dbc08c838b0386078427041ff86ae39ec6318c5918464cac609947909a639aa0fac03d023208bc13282bc832315340c2c019023105fe20980490fe650ec0bb8a390ed214f43df87c3065609b40b88413009222a41b2943d27160e8411c829900d607940a884dd038612a20bbc41306d205c672a8c5a82bb1d8c7d9415b91aa16bc3b041538ba217743af4139986202445f6413386ca0e6c93b80d905fe01aa08fc01117bd045e46f88e10391037e70186ef0336360a056c90b22ed01ce0088c5b02ba00740088073015a2f5a039c5fb0da61acca868e8b00e6004432f85c323b2141c2d28517236251cc0509491071a0bfc22784c524ee52ca056c01d2a1a1b4c74585fb0d6601cc099801116522da46238c3d0fae20649428dc715122a3c5488e0b1f7a3814a5b85070b864c8c05980ad1a52476c3488c2317121be41ee80ef001e04ac3988aaf10f2211414593c4815b004462392851512382ca5b85070fae0074a8686d31d1617ec35980730266476c08f40738022247c36980110d1253648ec8fe90b4a145c8d8818f01420204041933d071a10bc06f401d802231640ae80ad003a00440398aa118b501ce0088c5b00e602b400e81170fba1f443e48011189e2e943b18139080e4e7209cc0110272308c60994d3263a2a1c6aa817e822f004408b8bd682731d8c3f28138822f054c23186f500222ca461e8c1328923dec5478d0f02b605c40af8c4f144e1e9408b8ba50496308c6b487150e220d2c9f04171802230f46098f7b150e35540bb415b80222da41bb883f1082210c4228c4f0fca46b461181710daa23740be8d8282a71bd42558011165230f4609944929a62efca788a89151e2a1c5488a6f1a1e32fc6aa8a4f02b605fc3768c4f144e1e94af78117174a092c61186010e2a1c449f0834b030a1cd439c85e31d2a054a0c2c0110d7e2fb42409471065e205c6c182c302da591c40a417f802205dea2486f50ec61f9409c90a91846515c31e852b0f7d04e6008813882cf12bc611415382a624ec06181812449056e6aa8cbf16d22ca441f88411086211462787e5235a308c257863d12a614ac4f487c5049611ec1d34153834e06941d44073802201cc62d414d87ba22ca039c0ad0dea05340a98011189e31f45438d5500e5054e32f91d680e701cc33b91d680e70044611807323ad053600885fb015a00743b1815329a62efc3de814d0cbe36320a9c6d30bf60044231895b11ba147c89d91b91b061e3ca20816d2ac505363b187e50a4a1e5467e9322815b004462c801118b600740088153015a31540088c47029a12ac6318011189e2ca45eb8c3d182651244208a2710323dec03681171b8e2abc5448a8f0bc6382c7de8309296e21cc28682e3068240ec29a414d802231543698c630dea00446278bd7188e05344208b6915ca308c8d18c7d0d562a3c54385330a62343c6aa82bb0f49054e0088c55003a04cc366890f1c7e1cac0088ae516522da46238c132892534c5df94b310321f5c9428dc70d8a2a243c28d7125364892099c90f0d9a592a056c01d0022054c62a801102b600440b387110e2a180437a8c47187a304ca2493e11b8e3dec10a8a89151e2a447058fbd149e52dc78085070a1a150c0bb8bbf08c602b45d2813311ba2a7c3be8bec8267311c6e38215182630f45b48b2920665a1c0998b890ee2009404c8d3317d904ce2a186851bda10242b88133074105de780830510322da457284ab10be485c5d287f30696081cb41883f171221cc3b88a7c82cf1bd462f88af15122a1c5488e0b1ae235545278b5118be2ca45eb8c47187a304c61194b71b8e18fcb49821501ea059c5df924f17d9059eb3c83ae82a7054c0aec01118a9054e008815302b71f5c62341538da61bd40088bd7188e047c0a6c14d29a60f740a7d42f1711053636990230a0e476a08fc011234622bc5448e0b1b4a))) (q (q (ReplayFast.packedGroup 6 0x587c0c880ab2b2a583a00ac4630826005472a939706d220340bf85a71aad0056231865f0826051400a834b09ba0ca4240848d056e08540b8401581920644406814502d2118c32f841301fa09f400a815f0e3e06d46d08399056e05ec45388a90392132487241b582be085415684dd090605c662c9549188d00560648191101a05140348463082600540bc858102fe5634156817109b905fe45388a90a0905c62318413055a139c47b8ce1095103f6a98829f1b01026e026809d00261a44209804901360d441a5806b01c203240c8880d026e1454644857309fa03f4455415f91ee123c27040fd86c60e3c9b740e188c6007c20980491caa422c9cb836903c203f4406409b809a007c2098049057e026c72a908b06ca07840708bec81370274b41823900d608bc2098049057e0134231801301920514aab8247013603f209bc4630b5a16bc46e411988c6027400986910d2e104c1ab880515762b3cafc904b0b5a1baa07ec515002a14e40b840e180261a1434b801f1c6200fc041832b065202bc477409b8532026c13e409d803e104c06981e52115026e244827a809b30bc020c01118b500fe209804901c20afa01ec41300923f34035841300920d5c2f98f790ae6145401f4013803e104c02481571cae046409680d70192078401e809d01fa004c09b8041013630bc008804d02d2057a04dc04101fa007c09681e10092104c0ab80d70fe6026c1378015168d057e97785751b4616ac7e6806a8083007c09680490826055c0648e570232035c01e809d01fa07840098137008214f427e84fb185e004402681690d66356497741378cb614eca2c40fd813a007c9d2815f0092104c00f81570192035c05981191cae04dc008804d02d2317c07e817f06a201ac2f585790a0e148c62c8c63001a304a0bfc15f003e012472b841302ae035c008804d02d2032408c82bf2d06080401f823d047252f429c8cc9287a01aa0afc11900921fcc2a085770bd601ac0a4c23906a25a0a09bc03d185d03f6209804906ae17bc15f96830aee080429c803e813b00f4024809d21ae1fcc13c409d803e04b40f080490826055c0648e57015e004caf580490826007c09681e10026395c04e80fc802708bc520801281fb00f40248413003e055c0648a50813b02bc3018658807b007c09681e10092104c0ab80c901ae046472b84630322203404e80fd007a01ac11c83512d0648b49c787f3100e0a3c4548169015e0a1c39240fd8a7614e4057c72100221c9a04ec0490826007c0ab80c901ae04640c8880d025a078472b809d0a7a14e400a84ed015e004402690bf02be08e49b740af803e012420981570192035c08c8191101a04b40f08539002a02bc246848117d902be0248413003e055c06480d702320644406812d03c214e400a834b08c602bc47b81b5048902760248413003e055c06480d70232064440684631cae196c01e806b0472587c9278351291e5a0c3f9827d064605244028303009209f404196871ec202cc25596830f921ffc4038c5f013a0034616403d8a2a15d42b888050bd65a1c2d688dc803f007c07e911b0202041c0828119050a064401e853b0c06431400f813702fe201c0b480fd223604641428101032200f429d8603050e118c082810700920a3c6f787250696243cb09428f8106173c13e85712c3e31d2143c46311ee35d432a88d70e1209c62da86ea8233104c06981e514c903f60248413003e05fc07e80ff06c6046413880d302620a1423181912a62560c11c82ad00d6137428a93db0a724132142c13702fe09e64038169185d09c607e813702fe201c0b493e3185d046600f841301ae47f4318937b0b62520a07ec01f082603f473580d723fa07843189483023216c41b4937a81fb04dc0bf880702d2007c209804901fa4be408c813106d2098e72a8c2e83eb3d5491141698022057a07ec17f100e1ffca2788050f9204dc00f80e508260124040807f01fa070c0f081c514ca02cc06981f50a5615442ab854d09f6098c0b48f35182631649958c2282d305a413883471bc21ba2138cc5f0d7e1f240a486e908c6185c2708d7111ee2a244578c5882d305a40a48c0484c7070c055944f0b6e20d46ba82459bc22fb204ecc5f1806303c6058c0d013a301a0fac1c3015607d4ac185150ae216b42d785a32b3630bc23188dc83eb070c05581c50ffe201400d819103ea09142b88d4b0b5a566c617424580363a34737959b032230ba0fac5f10ae239bc3ac4191845e0d9c231938e82ff04dc00f8413009205fc040810502060784b398e6b0322006c5a54191803e104c0bf81e114ca034c08281370206012404092ef037a070c9b7838f04720e5c03585ad0b5e10ec855417f826e007c209804902fe299412281911bde14fc86b85390bb607d400b836901fe395413e82bf09b6131c4768c5a8323007c1228137082601241a59683057e08bc1348191020214ec328865311a505fe09b801f0826012406b80c901a604c4131958302fe15d429c853b1bde04641a58e3484c7006c117925f1c6e004c0fa853f168d05feac18515271601ac1a88262826f007c20980490fe650ec13781371bde150412285770aea035c06495830ba214646648e2d1c3e046209bc7f308260124a1d801f01fa070c0f0807914ca14f406985770aea16ac055d38b269601aa00fc1370156) (ReplayFast.packedGroup 6 0x1994623802d18a90ae6453836706d23a12135c7f106a90876203821d04d616cc2d485b506960ae4231834707310d564848db4868b309c6e38c2a8573087413585b30b6a0d2c7d68407068a099c11788350fda0d5c15c434b81a217fc3194345843a09ac2d985a906890d269ed93ce868f08bc1a2c0790ed217f47ca426b880e43449c58190843b229c1b383690fe6413c28b87f306d20d9c453904f11520d1413587f31f5a20d41ab836906ce229c82788a9080e4e2c29e8f950f7e1d1c43e821c84d71fcc1b48367114e413c4548407158e145c7d6834710720bfc13543479152229c1a2c5a91f2909ae41c8351057209ac29e8f950f7e3fbc43180110b15087627381b904390cf62d986328673214c42882d0866b202423985788667227c312432f87ee443a191c68918d50c76903948286370fd4b0b8ae71a750c3e20680490ffe08f473d925f2d520c3c73343198092447c0838d3d03762daa187c3690a32413a01bc71d0e360b4201ac035006e0eac57c430b8dba2362183c6670e7103f607e8d830dc6117446c43038b6235da17bc49d05a10baea6d88e90bba23aa099c03b17d9037604184a681230d9422c843f19c2019403482f50dd634ea01dc30711e230c401d830711e202441888cfb1d4e44ecaf6407da066037201dc03b045a0c1c03dc8f1186100ee01d8d3b060e116403d8d831062036409985c7117a1e3c31a407b80f600ec69d8307120a1a3c41c830700fa16cc2d785c305d6011c17b88bb0af10bc6315862f0b66217203dc03b1a76205c183890511e224241b2845900d2019417a88330c5a04cc832843f05da0c0c1fc81730bf6129c4558fed188e2f5c62a8ba51996313a01dc307120a23c4484890700fa0d9422c88cd062221ac01d8ae70dce18b437282f1059e011c1cc839f04ea01e41fc88bd0c4201ec455808109fe50e201dc03b04060bc403c830f033a0c2c1cd8765117613dc3c8430f80f20374035839b0e9e16c445d9664860f116446c830f060e0044188c6d301210c3e22c88d711b216d41738365002e0c2c035926b0142461a185c065033a1d3a183c45911ae23642da82e706ca21ac17a8ae700d600ec0ce82030e9d01f61b28459082246d41cc839b045a034c06482ed05e201ac03e88d70b6a236203ec36508b210441cd80c9073246d411680d305da080c178890911e20c1c831807b86ca05e419284a7192501e603e807b00f20b42176c36508b20bb2183c36508b210441cd80d3073246d411680c906160bc410183071eca2d9c169430b86ca1164832843f092605e2183c36508b210441cd80c901a646d41168399125a10dc11b823f1b060cd43b2851d0f221f8c967810302f24d3c64943058406421a181c8f11212300217bc36508b20e641cd8afb1eca0364176d36520c90bae1b28459081e4dccab7839b01a20364935817900fe06fc75d42e786ca116446b88d91b0620cc0c99529046e3382170c46911ad0b7e4208cf685bb1f9c3b187c285af360c419845d1d350b469f0801121e50b2e23a8eaa858f380c36e83010ddd0b162f890a085771b7431742b7904e3bf2158c6890dba31aa14acec70fbe0a5425d41f583ea4c72157c67d1b6d0ab636d9070854b0f5c8ac42a386c6445214fc47523d90a3e32981c50d9d0a1e05f8616850b3fcc3e1427d808e15e213dcded22f604149eb427988c6209c48688d684eb16c41cf95290c521baa123c0b301ae185c6094245a6da18ba0ffcb4d00222da20bfcbd702f700445e4414f845a30c2085cef70f62316a054c43f087206fc69340a3964e305204bcb79182e33cc5f8408b8cf22b0c4788907100e231c34384030216025c29288071586483457388cd0115025e33c88071ade1a1c2fc80970c62501c00b801901463baa04bc8070d0e19e46b78ac311e2241c28b8521012e34e468a853f01521c9425181c117da036e99e814f087502a633c85f9227605fa04bc679100e231c2018d6f0d0e025c8ec86d30d6a07144f04097900e1a1c33c8d6f118e100c561817b03fe025c3738ffd128239cc373915c812f148428b806b0152025c47886790bf22c1c06d862f11a206d45f640a98bf2005c0548eea83ff23c448389090cf217e40e289e102221c94317808311a2129c7b78bec836b0dc456d4191aade01aa0bfd1d90da646fa0bdc803120a44aa085d0a71a9e3f1c04f810b23b21c9486b85dd054a4eca0b8cbd7189e09541d5414f86e60e320a4c4eb0a6905163bb887326ba0b8c14093d4827730f4339814f234504de38393a48233241c07ec8d711aa116c56f40e1948a19a477a828c81571fc4461409dab66186204dc4fb1fde162202dc1c5015d00f630c8c12803f14f428c8572802b01ac6c18f7c8027104c024801f013a00543f9826f2876026c035801306ae34fcb4180ab00b607840a880c9007a14f4aab40ab8be607fc42885b31139004e055813b0826004c064835e802702ac04e809b00d6005420980490fe650ec07080130a7a2942070c51514a1004e0558015082601243f9943b14a2004c02480150fe61a4434b8fad04ea1da47ca8607185e02ae04e809b00d6005420980490fe650ec137813701c20324406853d0a2a15ca04dc0150fe6052200ac09d00261a1434886970d36007c2098049009a118c08c809b0ffe159c2ad8015041601ac06481450472)) (q (ReplayFast.packedGroup 6 0x1ea1b9d33b15ce20cc8c2407b97be30c41b9837511e200ec6158c2917622fcc03d8b97063e337c602838b87b2309a1bac8f11a6a4274242837480f730c4478807b1586301203dcbdf00762ec461888f10c1a0d6449e807b182a201c464838b16f6146c1ad847516bd0d6607e80352675029e1b58495007223a42ee92bb10c244cc19382ab088211740538178863f2e5c4208c2f00762ec466f95b1184e298407e933b1ae2146c35f912d1b922dea17bc71b1e590bb61338d4085d723c41c7413f900204fa16cc6e1157d0aa60e289e10c61084656b86dd15160aea0cfc11f17d900be96f819f005e0bda058c0b100f104fe482813f22fe2fb4482813f22fe047a0cfc60b021e326209fc13f105e0aa44828ad315ce067c44082d9201623a447382111186130418f80af06b200d496c82ea85b304fc4178a9f1861067e09f882f153e2b9c1548ad3033e00d45ef421191d2071c473419f833e241446182a9027e20bc569821120160b6480b82ed05a202bc42b8c8e85db20bc567819903262a7c02c82ed08360be67148bde85db123c27142d999c63472108c13f0422067c1548905118220bc57386bf102e1a0c34d8bbf174a311c62796271c55084609f882f00b22b3c0c9890511860b641088a9f17bd08461b5843b092610fc9a783b5067208443e042d9833e241446188c1027e2b3c0cc882f153e01648a8841b09c60b64450855521761f143b5941e85b30ce42418bde833f04fc4178a9f00762f7a09fc90511aa235c0cf88c105b201ac99e82f911461d44347813f08090b6648288c3033e01a416c86e10dca16b42668e1b006a402423642a9920a1fd441382ed1186235446b819f05f2133403585b10b5a40041548e1a86070c0c46a42ed904e1fd448288a31182235446b82d9033e01ac2b082fd200102861b284590b8e10fc050818f05d9107e0f5891709cd0dd62da805906e910765cb80111749105e47b8f99201e10561a488e8882307ac34b8760850b0a143df427191b209c446b43ad88d60eb2207cbb100222efa205c0d3233d101646a910511ad100e3b3824087ff1d8c7d1436986ce0da403c43fd87fe11a42358d8307f90ffe47a83cc87f3034c1fc43fd95be1bba1fcc3f7073509d613a88dc87cb004447a86ea879b235c46c883315bd0236419808c821f1c3408743bd9f5238ba1dbc8c322a2106a1adc8f111d60d361db88e886931774057420f89c2139c18f835a821f1c3c168410b95960c94107810986e601e207fc5d9038a0b4204fc26d0fda0ef48b6810b078e027c07f83c9080610045c4810f277204249eb87c50a5631640868c230cd60394996410fa2da0f1c0728c590f861f042958339021e308c335932c821709b492c810b05a212445f6410b89262fb207fc26d0fda40e49c881c3167e4f5c3b5826d0fda1f1492c82d1069a38e49fe85591c76227204fc3bd22da09b43f683f5278e4f3c085847503862cfc62c93d727721f1408680ff013e308c5c4839b08860f342a08348879b30044d78c3d1cf2316a1dec7ed04da1da48b343bb8f0e18ca150c0171e3e0a84812439d826637420dbc1b9036e0f1a1cac7cb108e581443840dd81020372199c805066504e61b2843e82671814301807881c3071c16840db964e1902045c8070272304c34788c702662efc09c8c1327062f5c403868f11822424600808b18460e2c61e841917122fb461885c323b2148428b80b32366038423a80da8273183409c438b920e4b020a2c7cb251620940a2407b86e63e6a01ac22d0dd201ec01a414f887e10e40df84a6806b0e341ca803525a62f2a01ac395029e00d41c5822d0dd200ec35f88c925a62dc45e18ba725622f1a1cac8c9071a053c01a838b045a1ba401d86bf28ce0e541ce8b7a876f177495d80ae873b0e745d789f717e10eb681988d6873b46045248baa872b2ecc60b8b7d24e633a4553438f9c460e3c24c849705a10e3e711838e829f00d41c5814f17dd0e3e475935f0e3a0b420a7cc070d7e2324969838d16ee519c5e28a49180500d61168c050dea0e2c11686e900761afc0a788e7007223ac196847509320b4468e8c25176200d44648b7a806b046c337880711860f24060912d17e628945178d7103b632fc4c2893f149630ac094803529a206bc849873f0972111c965438d900e36ba1c5c22d0dd2114c84e89090b6a4e641c1c48518610dd621d844f032601aa067c0cf00f10b2e12582ca86bf17fc2fe8079114a0d7629282b286af1da42a486550e0e0a3e32c828f0ca90d562ff85fd00f208dc8d0424385fe090a15cd0970d9d09ae1aa8c268493120c21c40cd89060b42016c01308c6101c016824906d239541cc80cd05fe01ac2da8e3e849300b423184070492485471f85b5041606646cd9032849300b410e93c11c7d00b63f9802c80fb18243038078805b243447b8463043a101c016807d1fca09ac453836306d20ae49fb82490102425c54c426b88c6101c7f2890d11ee09ac40b8e55073222ac6e882150ed2560c9f5835686972cac1a54357988e315462c8b8917ae0f74792407d880e22944548605222a01f472a43558fae30aa1a5c957116500b6016890d11ee118c10e8407068e0d2c3b1911486973eb428c82b8868f40ccb1c8838805b087413588310b5e16cc487869d11ee243423184070ade14f415c8399042a) (q (ReplayFast.packedGroup 6 0x14421acc5e310860d62244cbed0303247c62c8181188e26cc61843ad914e34020c0cc0118aa1dbc3eb8489177e0d9422c83ad11ae23642da806b05fe21bc17a92770142419421f83c92c9211d4458902311722a4c0c0840d127e2ad2244c8190fae2da459483e31162408c7928a890a0e3834618818106fa02cc991878518250606221818118261b4c46c4487819618c217ec2fd033601aa241c3ad04e111ee1b1905f06d111ce3e18209050902a621c80a9029e0ca43e044718872124c24882d088df308c0088c1487d7020c03f80af0e950cd63b4876b00f102767058d71013a1de2170c841189d07563c0863083030044287881909562da45948181177e565c222844708de3c942bd83af07d611c20c0c0110ede183428387d710ce12ac456844317da0d940c086bf0d9a2a7c36b8c3d123e0b847bd9187298e4a3417a8a89016610fc6b88c5d0d461a9c45c8c231f5e10340a381351bda075419a446f8022143c40c8b691652111422383e319163c945448379075e35c42378471987a19b48b086bf030111be0088b6915ca1cac36695ad2672317461141818022143c3eb8867095622b42218b6915ca2ca446c891f0e560604ad68c2323ba198c5448dc71ae20ba494d892f26724efa0c0c76f10ce110c46e9033002212ac45688d9123e183440c87d717da15ec2d4859121d60b6c17f83eb177e49dc2e38365027241941e488b92b1a1abc23a8c8b081a06045d243eb8e5620643eb801116d22b9422383e31d5a4ce46458f25131e2a241bc846f1ae2384430b8c4f1846197c1f5446f9032322c5448a6f1082512c0fe881488cb22a4315445790e221e4171830d14f90f660848dd086e72b9c234837287771d9c1ec43738dce2b9c6c1823f06e60e7c45383690a3e1e5a1b9cae7047e1b9c6c1862908ad09d61b9836507762b9c36988cd047e09d41cf84578f2e3f741ec43bb86ca0e4469d8d8310620364a7483bb1155113e197826888972124afd40198032042221bc32d2a6510d647488e7092e043a219cb7b0182301203dc40d00f50c563d483150f4510c61fb904687bb0f7409741a5834a4afa217c7150e220b4215cc48f27a104162168658811710b432c8655020a022c15c442d914a3254099442b890e122416843f3a5ce0fcc23f8ddd1966005e21581bd002d10aeace81bd0031109e39a87390b323b8220ccb3f077d101662e861523124ab20e1c1c30225100e3478f4c8483080412043f98c32390409543eb8a86180437f865487bf1494b4383611c661e64034840287b31d9403c43cb81863b421dec5c9061a25621dbc369073d09a60998eed06de09a46c443b59f7a0b7a1c8d0c3046e05e2157c70b020a0aba1c7c825044e26f218cc4010d0a0c621c6c0bb06fd0e2e5e687d717a10e163b4876b2b050dd633b8fc486e3240c208436f8d02447a1adc7b304e605e4455414580aa0512053c011014d04ee09d8c5885df070417743598fae2aba1abc3a30a8907c633081f0851b19a4146432f86da29fa0b7c16f21290c7e3e5928a863b0d8c1fc43118c060d5a181c5fb063902b636e80ac81bf1b7406f42eb8bf23dfa14fc363065d08366cb80d082f317f410640d186da05e203cc0d100f1058e0b1807882df05bc03c410d821a01e2063c0c700f1032e06580788193032403c417582ea01e2106c5ff00f105e61b780788133026403c4019803205e200bc01702f1044600b81108227005c08941dd87d64b2202ec363065e041c776849d093601749d381d58a7e1a1432d411f8782125408f41cb802230b20e3c671018200320c0ca93127e2a3c7de833f1f4e12e42f081cb0eb105ae06a86df0a4a18d208ac645022905660b5807882a7198c6e5931c827f198c7da931c82130dc408441378cfa04da08cc47f08a634d446b85b509c2137c0cc82fb00d500b6231802d11ad0406333863d202a0c1c39a8df503ba16ec4c88a0b0a6d02ae45383c3041a4b3a047c18103120c1a045c101277102160e3852880f7035c95e403b86721f1201ac03500222fb4116868f006a004462d8bed06220e44600803b045a17ec09f862b23b2141c8dc80b302da01ec0458bbf174a315462383df103208943ec8d6d0ee901ee2938d83269100d64568bdf186230bc09f803b11e227d401a8c2b05d6023c08c935f021e146c5d88bf3182a01ec3f8903d015623045e48b7b010a3f3c60240ab883202aa08ccbdf186230bc4788035011e125c087851b09320b442ec88e5092a1bd4175813f185627d401d8bb117e630545e4807b079602ac3f8841911821f14051865f0496428a047c8eb1c42056424c82d0810b23c4047407b972e00ec5d8807b184e485c52e893f13ea2fcc478915116f60e1441f829f11d101ee17589f511e200ec3f183730ec60ef41db911706d6075424a82d7060500d601a8bdf00762ec4618813f11e2029c5e489f517e630ac614884100f62e5c66f838a80f723c4561403597be30c44fa8bf3027e23c40538bc900762ec46148c2b00f6301418f8359010a00d446c8443071a232460a835b16f611d45ab4085827e23c40538bc900762ec44fa81192d6e40cc5bd808511d623a49c286f5021e432c60a8327129a110c21e408596f600ec5d888f108ea126424b81ed05a24ffc2e88153010a19fc60a407b827e2f7c61888f1014e30ac6148bc91082) (ReplayFast.packedGroup 6 0x317c0098409187a316c55d84a7151235c40cf8365007e091c72a4279921a09e42308270895b1a4425244a998b611964878464894f129c5ca8aff1839129e98e88b117261f7460644a588ae51e2232c463002610240f58464883b10741ed8bc9083a0f6c0088bd68947360caf344659cf2235c107c4e705f6083a22bc3691152035c76540e981d2083a1dec1eb08121d6c1de84110e0e17c4168938b2d5d03ce2fa944d01e64ae220ec013083910b635f8d3a883f0ce49db43dd8a861fcc2168cac81171fcc2a1868501150cbe200832e877b1c2cb3543b7880e0b8c3fc823d271620a4837422f9f1208bc29d80d083c7078c586400b847a002c3cc43a3a32208ec57341e380222ca20c2c0d71cd60824024840d03c60da41b1818502ad0a3e3f287630a86387c3e1856f1cce08042e88133051d0e8660a91f318090d3e3e4879118c5053e03f808108e2053a022c037285100860ff802123ce01121a3c7d1108249b21a0c6770a4a0d7c591430986e618cc293851f1b3e0eda183c7d7103249b2178c35f18d50b8e3ff823d0732229c7278368850b4cf4701428185ea0bc2117c107237634e489085d9085508261138208845b1ffc151422793aa08bc0bc420981ae275411c93b083e7034428b846483af0d8c231948c83ab1f943c941d18ec600520e6c5210c6906767a38738830730f43368c128303481c252416980d63fac700411191d2239c246810e810b425c042410b914a0752079c34f122e07ac20f84e500b24f92074c06900ca1bc2058c23b232102964258f668133150c14240098022316c36c80091b060572039c035174a0f9c62c4055806a3162004c5b10a0e1afc00886cd0da630f46098073114e1d8c3c38c4f00123164336808d177e015461194fb027e1f44acb8abb18a902366cf8399073e0f240598de51165015636680110da601cc3b1800918b230f4609866d189e141c35f837700aa186c6b88a891ed631544598abb2b2d01560398789153e20cc7c680110da6304c05980c100aa2e22039c789153e00443698c130d9a30f40f9808d006a2e945df8c5907ce19b44598a891ae2004461e8c590da6304c33686bf2b25015603e88a70eca28b434280b10d46195a01fc22d18b2316c39583a30d7e060402a8453188e344c00e94711b0620cc418816d2a8a140435b86b9021604242eb85d3114a01f421d843f08ea131426484cb0406082493e92770f8e02946278169198600fc5d2405598aa2064029cc5918aa1f5c4578a891c161dbc62d8489187a26f43ba821500aa03cc0298099177e03a40398c3081d3316462a87d7115e122462d8a891ae2118c0748b89050e304a04ccc590fae22bc5448d7116d22ca439183770a0e1f5c4578a91149e30f46098c310da6170c09391db0d221bd46118b8903ae0c1a029cc5502fa014c283821518b21f5c4578a871aaa1dbc5728b290d7e1cb43618c3118264c8c2e1807323b61a445df933f18463ba410f8df50132449a079c05118b231543eb88af1512382c3ba8507137a08545488a4f151e3ef43b784ab16d22ca42518871061a03cc35f81830d861cf46188c130dea170c0398bbf1fc2089433d83411846270c37c83bc80e7118c10e807281e71f5c4578a8f1f7a21c4251830d00a22a2470589bd042a2a445278d7109562da4594873f0e6a075c0e68d29171201c44e3834113822efc23180e98812091c1d0405598aa31643eb88af1512382c4de82150eea2a445278a87197e2a3c7de8489095630f45b48ae5165203a402a858f0b36142c2ca9141229e1cfc2518d2903520c3449d895d00e2271c1a089c104320fc41408bbf1256523c5eb80e7075503a662c8c550fae22bc5448e0b0eea141c4de8a911c0a2a1c6aa8a8f1f7a35c462d8489095630f45b48ae5165203a41128227174a115c75689510bc2178c5058947008a0444609850d0f0a0ebc30b872d0e6603cc6118535033a313c3f985430ae601245c483e9025d06766878cd281e718f431f80f30a6e0c248b2411195ca2da44a889cb0a0e1834288819d016604445c486910b8630c2088c7d7115e2a447028a871aaa2a3c1f48110833b4c8c618411195ca2ca4095812f01ca074439891cd1bea0c246118d4f189d03a662a8c590fae22bc5448e0b137a08543ba8a871aaa2a3c6878c5b09122efc23180e9043a2f5c0ce84e909d60da4a209479073201e45c484071e12044476b8c2282233f1c6a781c5022106763eb88af151e3ef430687d716d22b940ce8a04843b0d8ca46419d88c60b6c171822315ce21cc5d288dd043a0b82074cc5b177e12242318c5518b21f5c4578a891c1626f410a876f01d2088c5d2840700260e841cc8369258e019c0ce83472c0503a63eb88af1512382c3ba8c130a1a2efc4de8b6915ca25444a384631826129c10a87d7115e2a447028a8f1f7a2a246b884ab187a2da45728617095203a45d28457008a004caca873317120f745eb40e988c6304c5448d71094e185c35f88dd042a2da4594802501d22e24927819e81d330c435f8c13042a2a447028a87197e046c1f888b901d2308c30086bb0b52523c5eb80e71e1d03a607481f50e5e04a2254c5c7033d129e10a8b69165202cc1d0840708122e949ec8b88894b46f405786b2894722bc6af88788913122462d449fa4be1d94064449d81b2360a24dc537221a))))) (q (q (q (ReplayFast.packedGroup 6 0xb20dfc5fb26da22cc5438d550c8203bc5bd40db9aaa036a0dcc7e50bf61d8c0dc8e3282271f942fd87631c66044c0dcc827185d044e454841901be1f943b1835f0a4a10847338355048240b457685f902f206e402381bf0d1e1a24212842b078e044ca28807f17d6105c15041bf8a4a1f943b185010a9506e606f852508421f943b18e330d22045e894863481bf0d7c29284210fca399c1aa8241124a40b445487631c66187408b80df037256a4a0c84ce837322a43f287631c660d7c29284211cce0d5412089250c3a045c06f84190c4240b40bc80471dd215e40cd83df167200d497d8424822f149441b887f01aa09f206fc61d06be14943f28e6706aa2bb42fc88a9042a1d8c71981b90a9a20c4201804723664724272811708822a8420780b317d20dfc06f8d190ac906e62fd8c2e822f1874310835f0a4a10843f28e6706aa0904492902d0bf61d8c71980850a52045c2bc80470a9a30ba08bc1b9037e10dc5768e8110fe0d8417e875b087e045c25092fb17d510663f287630832149421087e51cce09b4139824102f23f9a1aec76706b90e2e11887e71db50d2e0bc8504805b2a1c32f803517a61a445b88e9d174e1a244578e0f11660f24866834b05c60e2c5ea890d005915be0389426883715ac56b440395e6106c201434b979e31f41a583b717a1053662b8bd5029a2e1a13bc84f04be507c13b853b27a1105620a8e588adb1f84042456ba61e4c1217bc2f31d6e0f1a074c2f7200a0b4401b8cf0812311641b2827101d254a40c982030121144e9b8801105ce11641b28f1304e24e4c0749529081a3d92018d5a30061000600280010a2515a612e8477074d069e25a81a709750a5624f943283131ccc25d8189052915366c180d50a010c6618c847d865e04ca064c7cd08f9018e3b587690192018a28fc54d0065144e28f85128acf39dc01b42e385c63eb4291938a8ac728944e491068ac309ec51145478bce015c51144f58036151ca18446d8eca180caec44278eca13d43c8436786ce258a1b8c4d30975030e05d80c3084d012e247804a8377149ca1f415b919e1b740cd830100d6056c2d78757037616cc31585fd02f20dc49e58d751dd10dc63ab81bb033601ac1b880d7028211b41628435194e42c22aecc472046315206fc40b01be066c1588d830cbe22942fd83910c461e443e4855b1761037e20580df0dba0ac49b688dd0cd6360c06a8b888ab7140405988a50c421e5c46e821508864cd445844878dce121c0dac6e515ce1b4c99e90d9036911be1f3855a881711bc333840b00223092205c8ad234501ee024840d081601ea2adc7db044a36122acc40114c9155e61288d911ae2b7c17f80a185ea02845ef45519032309a2a6c9470779152e34c87910af23a0441d454595da3b2229dc08300fe02ba00cc011224a10e417780188a6b3ba4319451f80ae2822079c36d01e5147629285750af217347598e891f890e8e3ff86e707450d063ff91e106820e8e6c183a285d71c6c1754417915223dc2458e59082e193c81a451b86ce348228ac3630861142e206942a8a1312545878e288a0b01e4317441b9212106a281c46325f5140631a863115ce3f740bc44bd897a3b120abc0d7081a1a44024948323fa055a113c8a9044d13fe3fb919085cb12e417284c2848b19dc12244fb976241945ef449f8eca1d9c064422d87ea1ffc24f822c89ef0d7c8a144f186d613c4168434b9de60d2a278c493011113b662c8c472896313a273c6910c69072e0e58c5889cb436c5d093e717a513862238cb889bf1b945738abf1066235a213c41d038507fe18181c283c7078c0ff8426880b07fc0f184048897078c0ff844a828b07fc0a2429583c60a5226dc1e303fe4aaa160c1ff058105560f181ff02a913660f181ff0df504760f1811c89af07fca2a438183c607fc1c044d583c643c21d8c1e303fe0ec2269c1e303fe397a266c1ff03c61e12265c1ff267113260ff89ec898f078c0ff8fca8527078c0ff8292898b07fc0f18f36898707fc497402583c607fc01243af83c607fc1d744c183fe078c9df44bd83fe078c93044b183fe183a254c1ff13f1129e0ff9250894707fc89a448383c607fc8b1446583c607fc8af446183c6473222fc1e303fe467222bc1e3124d11360f1892a883b078c667440983c607fc65043bd83c607fc4ae430383fe078c4ac427b83c607fc49a427983c607fc4a9407183c607fc038426383fe24ca123c1ff12a9015e0ff8056846707fc4a8420f83fe336a0e1c1ff1d5905de0ff8d0c81e70f0c0e183be81d3116493a827080a7014c62340418022118c47b8482807f101c171401d803a11940208409007e00740798465033e113407440f383d61a14079904081d303a44818c5a81d311940f586852236004c20480e9077900760bb801d185d05fe342827b0a862a7432c876b145905de020801d82ee2aec01f8685081222b40bf8e55003a16fa0bfcabb007e18042318685081222b4069817f0b7e0e64251820f11ba1acc17f90ea841f118c20486850b7e0e643008a9f04664164064417f957600720bbc013007e446c61884630812083a01fc013081200fc008817f02ee118c232820f91ee09e413888d703ca083a0bbc177007d05fe00884090d22035c22b8262807f30c401f86910606117c252403f986212a40bf841d115a) (ReplayFast.packedGroup 6 0xcfc25c81df016e04940128296850b2a246b88079006a30b460a86bf18ba02cc61781ed17622b7c370823929d22f7a13ec035185a01e460a866302222fcc087886704ba09ac4578a891ae230bc0f68bb107da0fbc5cb8b7b04be09de35f8adf18ba11a4059850a84bf0a24617400d8a0e003212ec1ed176230bc0f9c3fd186107b66178bdf03da309c12f80fc83db07b40888bf3006a30b41f18079036e043c60a8663263a2a246b88a93127e4b44705872b15920e3c265813f0982371a0f6c11117e600d461683e300f2043c60a931d1512382c433858f03da309c13588231dfd07b65ef8c2f267a097c1e641b7836e30ba0d6c1ad0362488a0dbc25f036d074601a8c2d0f921f440e88c28836f11d404d88eb186104c623e836e80bf184c02f84ca821f043c615410b88b2067a058c459006a30b4aca80ad842a0d1203ccc0504ee30a403c80b1015a30aa058cbc9108200d461687d102222fcc1eb8c91151e343c344809b027a3d9c3d2852b172e09740588e910a662b2401a8c2d02222fcc1eb8c91150e32fc04d8689186202c45ef8d550e56135c23c84d921322dec02482c5050a30ba058cc1526da195203cc2771852301413e8079052a205c01a8c2d184e30ac344809b02222fcc41a903310821b740f980b110720ab4290862b0c6a376c0bc8b9704ca06dc0f6840102620f0a058c2c7186101e613b827d1856301403c80b1106630ba058cc0504ee09f46158079102e30a40888bf30d123fac1788323172e02c45d88391185d02c601a8c2d23be0ed454740798a4a30a401a8c2d0fa21a240888bf300f23fac1788323172e22940bc83ed0f2e08dc5d8855b185d01e62928689022200d4058829b05321e5c45387670eca042cac18079259d0a6611a817905310a6e71988a505330ac461740b18ffe02c213bc27718090a56617922905131bbc618427d980a02b604d80ad185d09de088802d04ee17d42f88c2f1862380c1639369050a367ca9642778d12026c61792290eae097e47a8c3080f3032c03c8424840b05e4a07834a821f2f7c8c68c2e81c3029c617409b985e30c4070809b11ea23a2070c2051862125c5ef409b8bba038441f86f504be30c4384810f10ae216c1938c29185e30ac01a8c2d0fa204445f98c15159209dc61388191bb62e5c5ef84fb014e026c1f18bc9150e408c183944b027a355428385e10a560b04794865f1c061b749b4815b0c6909de07e8bde84bf237c618424187220ac2088c1111861038619680e082230904088890311ca043c190825f09c61d1446c8c2e84bf086c61742419862240c75f819e8437114c5ef4111985e243c0888c30841b30a4016826a841317c455f40cd89020332102c10f1861073660a8bc9006a30b484c8b7a8393309c3e68c28837300d461687d50fb630a40168c268333219c01a8c2d04d600d461687dd172e101c1714181876e2e5a0abc0d70d1a073203dc5f10821004e009869100f6055a0bdc7ff047a0a54151830e82c723cc4138f1322fe16c499e415181ea12a20a6c4790811049e01a8c2d0cbe19b43398c05094a2dea08ace910f4a1e8c0fc84a908ae3b3497641138872110422e8016814f23d421a80a711d6216c08740df81162dea063c02d1809016e24a80df092a1cac063849506d621541a4805b03820bda06fc8e911e630ba06dc4950dea031e64c8c2e812f0f5c3eb8097098903165438d55151e3ef47238d29203a49b204dc035185a22bc45894cd07920f8c1f78bc917622dec1b58209089e30143318c14812f03dc1d481b103e9021630c8dff0189002601687e5182630c404280090fca1d8c8d685430c021f0c195842f117e1972042cbd71712308c0778bbf018200d462c8671031a1e6c2b18cbf1aaa41e41d592452d26184432081b1077a26a45078537000e13ac13083f90512003203ac413018e054202cc7e50ec6021402c8074810b04849a680598932067a016c02d033e0f643f2852501b60164733853d02260a7416e40598fca1d8c71980db106e01640168fc50d1e14947d688270f4e0d74348943706ea108473388ab0c8e049c10680df0a56150429e85550136045406781630212060427b86bf033202144278c5a810b1d8c12f824b05320a6c450809708ea02140a682b918b5053632f855f123605341d3817a812f197c0e484dd0dea1c7c2af817b2a4a0eac4ee896b149e190c04b414d93be2a4c0a6412781b61f942928e670ec638cc10d82dd10fe40fa06fc339269901660cd805909ed036e3f28763005a3f1434885251cce38cc06d87a7106e037c11b8203040208147288bed024e18cc02c9274824f46cc17e843e822f1bd46189207024d037e06f87e50ec638cc06d8837104e00b47e286910d1e50dc1ba8525222e11ec06c863300b20e6c211827718b5037e3f287630a4a037c1b1836d222d037e3b1802d1155036e3f28763005a3f1434880470a4a10847338e330226036c6c18ae70c66033c10288aa81b7037c06d4113805a50dc29287e50ec638cc00f8f950b965a1a06fc7e50a4a399c11b802d08421d8c7199129167218cc3ae8f9500f1036e3f28763005a3f143488525084238cc88b9129167214d2016c52508421f943b18e3301be06e408b85fb0d1e30b434787e50ec61494733835f06aa108412087c302261394348865f0a5617ec9b681bf01b6)) (q (ReplayFast.packedGroup 6 0x23dc8a2808680332f7c1c18c2f018e011400c8bdf1862114c47b88e91d7e00dc19388d9112209c2063c045185e2f7c0638c31121a114c2428c9911d20d248a3888120a1031e6178bdf0f36011461888f7090a0d3475f4019985e2f7c3cd8c31158e114c47b84851a6a235c57386e50dce0bd400c40a18dfa09e4521409b91ee137c047c8f7282501066178463006a30b40638045011e102c04d8345042a30c46ba88f70082235c0508ae6818f2f7c61782e711ee30c2047c08f185e026e0228bdf121a34d45638090811f30ac04d8199011d026e0228c251856031c6178463024e00d4616809b186200dc47b88eb091e22bc1688a8f1c42343c61495b1172e0bac01f8040818f30bc03f80451862123447b80c7064223a2063c4631aea23dcab2408f985200d40478c2c81372f241f9819e811f023c04bc7d11855023e01a8c2d18521f343ea8181184d01e66178c3100f22fcc47b8bdf1152025c69a407980f22a447028a891c1600d461680450bf2102c9b688a9114a1834612808f1856031c5d88391184e09ac1a2881906b2369410a809b185200e45e48bdf0b8e02cc06b828d16f5031e0478c2b006a30b40228c2500f22a445278a871aaa32fc5478fbd1512382c2fc840b26da22a4452860d00360f8c5ef8097018e2374221933d0b1e0384613826b068a20641ac8da5242e0e3c10a8507172e026c614803904ce2f2410984af0852489426292dd03b2061c2c6873f0bc21ff2070c035185a2f7c454809700f2023c06388dd08b611742218c2b0c3e074410a820304021d545e4849501d5031e6158a8f1f7a031c40b802d18520b7c1ae8b96818f00d46168045184a2f7c1f18c2b152624fc5488a4f150e355465f8a8f1f7a2a245378e0b0bf2102c9b688a9114a18345648c2704d60d1440c83591b4a485c1c78215172e026c614803904ce2f241098b03095e4c4c1618839060610242c781c3133a111c0ec918f244a12ec40a818710da1cfa04dca8f1a1e2a2453788410f4a092c1c383890425025e37381b4811f23cc56b856b17bd01e601a8c2d008a17e4205936d184a010c6578ac7176239345f94043806a30b461588af18fa083201ccc2f008a00e42b3804317e6122c47b841503822a5c5ef4043807201142b3853b012e010c5ef836b078e071407f93ab1e421f1c04487692b39010e0228c250136031c1fb8b7b03b60ddc1368b970496025c01a8c2d00f200e42b3840b182a1bd456480c51856010c3ee833f151e2a445498dcd149e24fc0ee91b709763b0404784c2818f026c1d9826d172e09cc1258097006a30b40228c2500f200e42b3853b182a2ec47268a8f17be37342a280c518561f7419f8291044a309c3b182d703a903164798dc0813709cc04b8035185a011403c80390ace14ec60a86f517be0dac1e080e5038a03fc0fa93ab180a0d6c82d959d0111025e24a8bde80f300e42b383c900f22e5c1368ef117bd01e60228035185a0fb41f383f117e62ec45bd848b11ee10541b1900e807300e45ef4043808a309401a8c2d191645640638c26807301146128035185a2b243a5836b092a00e49d08859109e0b4461581a30246305420580431de20f1c1e480e5037a040c7148b7b088613445f9892103b6116499e8bb10b1e22cc5438a9115263554702893f0c2202f41b84043806a30b4022836b27421d2c42c82d10246102c4278c2b092a20fc125826d04e61edc5cb808902de1f740de83c1079222dc5478fbd1b9a01e45d88da717e63ce4021855080f300d461693a1109e30ac1368b970fba01141b5874b10b20b44091840b092a09cc04481bd07820f2445b8a8f1b9a3ef45448e0b02de1edc125883f242e309c0218bf31f3230ba021c035185a1f749338f5b0bc2010c00f4045806a30b404d8079018a2f7c6188097008a0dac9d0849506ae4fd4758404597be30c404d80970e9601e40898b7b0d0201140998c2f11ea4e14710931a812f00d4616811117e6043c0628bb1186201e404b83e311622a1c65f8867013603845e4811316f61a04617938520fe4aec23a8c972bfa038a089cbdf186201e408d8c2f11ea19f488040e19862043c5ef8867092a0382075c113078d03165ef8c31185e1cac22c88f50aad02de0e780eb0251025e03c810f013600d461687dd0fa22e5c1ee8c2880f307b45d88c2f00f207cc6134079812e00d46168079182a198c08787d7115e2a247058f00812f00d46168079182a30bc0f68bb10cc604445f9810f10ce097413588af151235c404b83ed172e0fbc5bd827707ae2f2405b88171c16309c04d8777042a56549c08697119e16bc3ab4097816e205c01a8c2d00f23054331811117e6043c433825d04d622bc549893f150e32fc5478fbd151235c47058c2703da2ec40db872b15924b4406281df172e04943bb82152566132c04b8c5d29ae2f220efc035185a01e460a866302222fcc087886704ba09ac45780b7102e0314549893f036e2a246b892d1151e3ef47058c270e562b247d387772566151a092c035185a01e460a8663021e219c12e826b115e06dc5438cbf03da2ec41fa840d179233d45bd40b784fa00d46168079182a198c0888bf3021e219c12e826b115e2a4c49f8a871aaa2a3c6e68a891ae2309c0f68c2f036e1cac56492d104be1afc56f813f18ba0b6c286820f0466264c4b88285172e) (q (ReplayFast.packedGroup 6 0x114612805d17920a94549893f152238145478dcd07ae02cc04b86bf0cda30bc5cb80a3015a23641cc80ab11e608540698c2b16f647b43ee81dd03b628c2056c10b185d02ae01a8c2d008a30940218c050cda30bc46e83991b062b3c05640a3972e00d46168043180a00645f98045184a01745e482a5152624fc5438cbf151e3ef41eb80b3012e1b0c35f866d185e2b241c9842311ba2364069881711e6360c615826b068a309c19f8fa72626088c763846080bb02cc01a8c2d008a30940218c050cda00645f9803900ba2dec45c83ef03b634145488e050252039405580a306c60f0c74192ce81570fd407040a387260be202ec039185202cc04b8035185a01146128043180a19b4617801917e62b2407883f7185631f43e88a8f150e3ef46878d55016201747f1849f0156309c0728107182a3514051922280bb010c61780f1185600645f98b97067e00d461683ed008a309401c8c29180a19b463e8a93127e2a1c6aa8a8f1a1e3ef43e883f706c62b2402e8c151f52351496780e524461cbc05184bb184e110c09240b186c602c4455847d185e00d46168045184a00645f980391852010c602866d01e230ac63e8a871aaa2a3c6878fbd0fa20fdc0598097159230546a280e101ca488c051822d184d03861b1811e816300d46168045184a00645f980391852010c602866d185e03c46158c7d150e35545478d0f1f7a02cc3e883f706c6025c564849f184e0c6460a8d45014618fc072811e81471b0c360872d0df2134c43c8877104a128c2254097806a30b40228c25008630143368c2f00322fcc6c5861707ae0fbc6b88bc916f62a2401c80f1115e025c6144043985e00d46168045184a00645f9807900861afc1b9817701ae189c5bd867307de385c45986f51522381407080e51862195c05180b1033d05de6188c2f00860dcc6138ae7006a30b400c8caf1856067c40c85c70162085411c81e91e49010e03c81a3182a47546188c2f195e30ac00c8bf3006a30b40d18c15285e2dec1f78045184a19cc4598a911c0a03840598a8f1a1e2b240cf836508b234ec7a1827500860cd461380b104d630a41ac8bc919aa334c05b80e709d605da0d1cc2f006a30b40228c2500322fcc33381a301ae2dec1f788b3152238140708b27033e116461882750161068e0228c25006a30b43338079185e18cc28381910086066669d819e8087309c01a8c2d102e0664021826b19f106666178caf1861064631983090a4e1e3cb014187841e3dda0c0c7d1108e3d7a0b7c7350c7a16ec0f1415f806a30b400c8bf307c6011461291591c9a46544588c05182a2dec0dc8b9701160d040e4412786c6367c18e8190824b00645f98035185a07ec5cb83ed08620fdc18e8c050736360c05988dd0d7e3842091c24b078e1424236959c822714aca1888e105a613ea088c035185a00645f98045184a0a94549893f067e3b1c3ee8a8f1b9a085411b82910222094412a8c29073a305437b851e82231f7414b410f8b7a0282081c36507ee125418e8e29002e0f02042c23309b625c40424101808a309401a8c2d0cda437c00c8bf3159200e41fb8c2902023054776829f049611d4a0c944b096e12d472585b903a6076418681fe820300e46148045184a00d4616866d21be00645f98ac91a8a03fc080847507820efc072824b2446512c37a9336820312d472592d103860c0c806830d289503fe0e981ad096d03c602288f30a262f7a075c19d006612cc14b407980f205e2058c039195e11641558e2901623d942e382ef204102c60228c25006a30b41b1845908622dec33980b081c300645f98045184a00d461680b301ae2dec33992a8818f03c446e409b91ba235c4488193092e238421f8109286213d427e84f305a237441d6849908864b8c47740878ec6011404382d300d2019422d88d711ba00b41f2408787d61d2ca5181330a921924a9f404b8ec63f6c2b680c4800b001400183e30cda45248b091ef07010106479841a806f085427f4019985e00646148087008230546189145006d010604380c7003230a401a8c2d00822ec40228c250c6e199c38f88f700722f241e888b3151e2a1c7de8d5501c211d46e088e9185620fc1a480eb0136309c40c804b04d621ca025cb97003230a401c83310096073204dc087008a18dc38f8019185223dc070847511d20d240d18035185a01045d88c250cce00e45e483d111662a445278a871aaa2a246b880c70956026c0478c050d7e2a9cb3c810081d7011404386370e3e23dc00c8c2901c211d4474883f1b8230ac01a8c2d00822ec4612866700722f241e888b31522293c5438d55151e3ef45448d711c16031c2558ac90fba0cec90b8c270136023c60286bf154e03aa070c045010e18dc38f80e1090a067a070c0e1006a30b40208bb1008a309433380191852021c31b871f00722f241e888b3150e32fc5228a91149e35545478fbd151235c470588f7018e12ac5648dc111d230ac41f87dd0676485c613809b011e301435f80ebacf206ca070c0191852011404386370e3e00e40208bb1179200d46168c250cce0f444598a87197e340c05188f7172e104c07088e90692078410d815e81c3006461480450c6e1c7c01c8bc9006a30b40208bb1184a199c1e888b3150e32fc1d3824b091e500405740878032021c61440c7803230a437a80879862) (ReplayFast.packedGroup 6 0x3b341d88c29018a0b2c0f74017800a309c61780211762057c549893f1522293c5478fbd151229bc7058035185a00645f983e3008a3094564838f0fae408c40c8507137a087c025801700b201740e18057141201941ac8043060621040e98c290e7a00e44368ec7179101962838035185a01146128bdf185e197c3368673081630142888b7b23b601e42748109090d01760108bb1185e057c5448e0b242e2e5c01a8c2d00322fcc1f18045184a408c3eb8a91149e2a3c7de91410bca167c8a788412166102c06f8c2880b330bc0108bb102be2a445278a891c1a00d4616801917e60f8c0228c25088e45241be8c050166478c03c865f0c61010e4c78a150592463c40a401780322fcc01a8c2d185e00845d8815f151e3ef40028c270fae20640258a891c1626f410f83e320460e3c5378059002e010c41f898f142a0b242c9881480b300146138035185a1f5c00c8bf3185e00845d8815f151e3ef440c8d290dea012c5448e0b137a087c90b83e320460e3c5438cbf14de2f7c2048071133226744d582c90b26205441f8841274209845e490d51d55012e4228d94808700146138035185a1f5c00c8bf300422ec41f18c2f02be2a24705838f152624fc5478fbd008a309456481b1002e138441f91410385005e61780211762057c5438cbf00322fcc5ef86f5035e06c49d080e31791001661780211762057c549893f150e35545478d0f151238346b8801917e600d46168045184a2f7c1f18ac9008630a40258059000a2e5c3d787d504a6005c615804111e63e7415b8c0501d2110c35f866d1e1a30541bd918903e203fc10b8464802f00d46168c2f00422ec40af8a8f1a1e1f541298a891c1a00645f987af152624fc7de8045184a2f7c1f18ac92b62210466a833f1792499c125811d06d612542f1856f078e069c00b9362800b010c614804b185e00845d8815f1512383400c8bf3006a30b45ef83e300ba30ac3e8800480bb3e740b187f9088641843cc400584fe010c614804b185e00845d8815f151e343c7de8a891c1a35c401a8c2d00322fcc1f18045184a2b24669884119aa02e402e8c0500ca001440d85e5068d00163368f0d0ede0f8c00281c30466267c20e822b09d60dec043d1ef0c2901961258c2f00422ec40af8a891c1a00645f98035185a2f7c1f181f904b60dfc5e4843308023bc202ec04b185e00645f98035185a00845d88bdf07c601e402e88dd088606ec99e405d874630ba02ccc2f00422ec40af8a8f1a1e3ef400c8bf3006a30b40228c2517be0f8c564806508ba3c4c46e8c2b0d7e2b9c0c987d119a621046028e29017219b47db8bc91b1613ac8f290730185012e61780211762057c5478d0f1f7a2a245378035185a00645f983e3008a309456488171b06209c0be8c2b0fa2334c4208181068e335405c85e50386263c50a81fd09de2052021cbdf185e012c01c8c2b1792010c5cb805d106220cc6c1933d00b2021c42c885b21e605946304087a8460484043826720ad021e21c843d0212059427a82d080bb00645f98035185a00845d88bdf185e012c61580391792010c5cb87e70ec6057c5448e0d07c61e4c10a823104760dec043844301360052021cc2f00422ec40af8a93127e2a3c7de8a891c1a00d4616801917e60f8c0228c2515921ebc3ee833f1d8e010c40588451f4e0a0c230404380322fcc19f8035185a1f7461780211762057c549893f151e3ef45448d7107c601146128ac924ce3ce40c48817005a057460285070cda1852010cc2f00322fcc0228c25006a30b41bb8043180a0084618805d172e0fb48ac8a8f150e37346aa809118560cfc04b87dd179202b40cf83650b8e0e6c10a84230522046c12a8c2901463744088836705ce08fc09983a107d6044a051c091006a30b40228c25008630146178021033e171c10a866d0689025e02e8b9700322fcc0488c2b067e01146128043180a00d461683ed22b22a3c6e68c31004230bc01c8c290faa025c613819f06c611642e38103092a38a41b3821502460a42048cc31008630bc02288f326e202440cf4097812e2dec3b7801917e601146128043180a00d4616805d172e0fb48ac8a93127e30c40108c2f22162f7c22185c71eca0aaa04bc035185a01745cb8c31007230a43ea836300322fcc0228c25008630141f69159152624fc5438d55151e343c5448d71004219b41fb95170736085422181011dc501766188021006a30b40228c25008630143368c2f17be171c10a823d068a23cc0489304804330c40598035185a01146128043180a19b4617801917e6025c35f86c10d8601745e483d7054a2a245488a931c16381449f80ab0162309c0708817021623644798c2b137a08540cf836501460e6413f840d16f6076c0978ec1004103860598c2f012e1afc69d8bde816306646c1846b031e067c1b28d1f24d502ae0598035185a01146128043180a19b400c8bf300ba2f241528a891ae218642838a93127e2a447028e0b07ae025c36186bf185e2b2445288a9014602ac206839316f6237446c81db051a205c4798129182a30ac073813303ee02c41598c26816326f476084da815722a405180b3006a30b40228c250086301400c8bf300ba2f241528a891c16025c35f8c2f021630bc01a8c2d11ba23641cc881711e6085411e8c2b137a309a051c035185a010c602801917e6)))) (q (q (ReplayFast.packedGroup 6 0x205c446887d0a0e145c2a78369073e028c0ac82010f8a019a051c0192276072a018c6dd0d120904102862f0c6a4d9c2908e791e35004600880310135004e009805901b2012e0808acf11b9004e36e8689002605140f081df0c55004e00981030dba34ec034918d0d1205140254069893a030a033cc471d7a313a020c6571c321952018c82706e60e44b0180c3008223740338069072e32d2009c00502ae040c06b803101e61b9405180670026116418d88d9159e026a0abc10301ae2dcc1f78bd881af03cc37280d702ad05a660083ed1749055e29084e6814703cc36e815701e601a4033810300260f2401880a302d103ce081801306c60f246cf851507360e6406c806b047200c2051c5f902f2089c13280f28027018c030942d0025018603081e90145064e0d88f74829b11dc0a6418d907201ac573862f0336237209cc6c704c628fa04cc7630fca0262096c175087d0256487809505b20824208412b8d861b04224826313c9048e36091e50c350256487961311b60d4456f4079921e06cc46d407583d620d44878095107216bc03c401f8fce012434b826f07165a1c168801f1df601d2067c04914ca04b41c595830a7a048a04ac3510602584a048c4670029023e002813880f3243c56f8760806b05b400c400f9522293c5438d551512382c13f80350c1a311c5df8c5b020230f406f88191b8e118c1ac8507042a12b410e8b89219a2f5c007914f032606fc8678c230cee353c1548fc6801f30f45488e05151e3ef437a91cf1f8e308c07780590c6602cc007812b0e620a2c43c405b820601e402683a309ee025429287ff0f2a085463d80b30436016c1af82b1081e03146c740798436016c02683a309ee1ffc292809518f646cc03c818d023a2a5c0cf40798436016c02683a30ffe149404a8c7b012201e41f080a3011e015204ac04d074613dc1af821b00b60d7445387650082033cac18d8311aa23741168231012201e41f083cf0146025425f930684630f240c6811d097e0f02116c04d07460d7427b8765019e360c46e84430ffe14943cc821506be0104059821b00b60ac406281031df2103a02dc7ff005a012402d422385c2315210dc3410099084e0ba81ca84231f843b1841e841b06cc69d407583ca01d208fc1c102ea23743b28451267903b63fc81f301da05b40ba8765084e1e440c885b1039903b63fc81cb023e07240dd84270b124b5403585cb06a603b2105c15b06d6339c71781ef064a13c40bf853f1c7907fe99d88d703764cf20fdc76520ed07ce3b39006829f07240a741ef82ea06f43b288aa829f06ec035407f80fe0c140a741b988b241946f088b907360e7c1fa8f6480bb056c69d83650a3622ac0e481bb0ed201ac0ba818f00ba0e140bf8dba81171fac045417f837205fc16841ed91ae23540dd8abe83c71b0c14341e1839a556c00c41dfa2763fa48e881ca83bb1dac3b480ca83ab1a4470041d1811214ec0e541cf83b2074c0ff40458ed61da41b183f72bbe4e4402240ada01a511a030c061012a0f4c05640458ec601120d3c8730b3221da0c2ceed06520a7a098c68d028a069a028d2b90261013e028804e82a305449b4408ba2d6022a061c3910185004e0c28012814f125405340198d7600620e6c6b30031072e35b801882eb05d400c415982b200620e4c6d900310716354801883831a8c00c416d82da00620b9c173003106f6353801883771b5c00c41b98e2a00620dbc701003106d637f801883671b3400c417f8e22006203ec07d0031056e3008018828b17ec00c40ab81560ec2027c04f028905460ad8e0281ef03dc0a8408b811605fa0d3c90b0421068ea5080548333049478441698d1205a20c8c7f90aa5030e1b98190816f0f5405b40238046030a0c2c6970309064e275849a829f09240a74027804e136a0c7c0691665062601384d48303471c02a412787ee049a053d18d014d05ee1b5847082ef0cbc134416b8d2205aa0b2c7ff2d09058e203820a803f1f9400f40d1880203420afc40d02f504ee3b582ec805f23cc0174139a9a60152097d59700a9049686480548157358c05541238a324902068c107065e04cc06841218d720062068c26d27220f1445380d10a924fb478a865c823f1af400c411d800a565a089c7650ece043201ac035054d044601a84ec820700d40e54101806a1222029c03500a503c601a834e81d300d419940e3806a04ea070c03529e1037e01a94b681b700d4a3840c5806a2c4a058c035084502b601a8ba0815700d456e40a3806a2ff204dc035123d025e01a869c812b00d45e94091806a2eea03cc035170901c601a880880cb00d46314063806a4dfc5e9809517f9017622a82cd0271016e348851c807330f402a88b1238e1f3401c8c4e80b31b4c00c404b8c56141c2ae401186e62362002c011000901164538062808700d45f440418776064201cc8b3081619cc010c08b171100660028c30802f0f8c7824005807200645f98035185a0114612802117622f7c00b8c2b185e23cc0748c15008230143368005184e057c5438d55151e343c5448e0d1ae2382c1f18ac90c8218f40d786f501b63f6c5e483b1185100e600c8bf3006a30b40228c2500422ec45ef8017185630bc47980e9182a0104602866d000a309c0af8a871aaa32fc5478d0f151238346b88e0b07c62b24295805b1792) (ReplayFast.packedGroup 6 0x30f43368c47151235c486f819f152624fc5438d55197e38345728c2302ce1bdc009840f1e1a005c0e1820f060605344c18eab0972095c3978404802730045eb83d70022304c0058c3d0cda311c5448d7121be2a4c49f8a91149e3814572804f10ce0ddc1b28459015204945d280c500261b0c0ec92d1033a11dc2b040139512382c873801300c70f5c549893f150e32fc5448d711c160ea41d3806301ea093404240c582360a340588b4e81531fac13f80c5171201242068fcd287602a2062ca911c0a2a1c65f81db01de12f2061c377152624fc5448d710cda029c23a92d10173076c17289ae816b032426184b6815327bc22c836519c206ec42e839a814f0dac22c80c480cf3bb4083824b1935006e780801a80c72084959877680bf056c28d805d08b22b3c0b6926a809f002c080404ba67607fc0e48d828087064c2b783170085006e42f81c28017002c8c6819e801701540cf804f001619f400d815b036a339c08986568037006c0058c0118aa2f5c62782230fa204f4295867d0169006e005867d009e1f9414783110a46042499e87e50a861d8c06a84730151002e027801b0096015409781690ffe3e8411e966f03364a546c1800a809701545f680111802006c0278c1318464c745438d55151e343c7de8a891c1a35c43318c5515ca1cac0258223189e1f446698cd51a8a02e402f8337067e2e940308bbf0796019c1a388171036029c2698443035a198c03181a503e9019e2cb854680c72e9498e8a93127e2a1c65f8a8f1a1e2a247068ae50e5618ec26c81ab0352257c25b811508860dfc7b480a701662e246c1869703ce156202fd31d152624fc5438d55151e3ef45448d710cc6069c43b805f0bce4b4450e81ad06260c0a030c4592cdd012e03380c28037013c00d808f00c6057c030401b80aa30040cf804f00222b946098c5518462f5c331931d151e2a1c6878cbf1aaa012c1708c4f0fa2334c3d28d452bde0b045eb872b003613647668bbe809700446098c23263a2a247068d710cc6013c3f28011182603f40d980c30036360c4678bbf001205b40f381a10166441a00dc1b306ca1164025820d08760c9400d926a8187029ca32815c803720c46f880dd0036162409040b582b606d432a409b8b7616f40a9405f834e02d2027c19f0e56004402f863700aa304c62a8c470fae20640278bbf025e2704458855d174a2a3c28780d51f7a343c1708c4f10e21e8c1ca80c2809f300402a805f0c6e00441bb809b009e05a41f783d7171205dc5eb404f989e31541708c47103201543eb88b11e4a15740888a89151e07e47058fbd1a1e013c69b87a3072a08a416a814881ab150c33e83dd02761fcc38592b90622041410381092b3a04341938d270881030e0a485e7141e288204dc45906ca0834819809b0b8e0e6401c8135055e04dc6f68ed90265026e10682ff21d6026a038c36500e1017e39580110186017c62a8819188d017e02a8ae51802304c62a8c4718462efc09787d70aba22c4792850f099a2a247088e0d2292017a065c4cb0981030e10680c300a9031683293cf03723d94a8e40c3802240cc0d9881708b20d946008c1318aa311c61186630fae22bc6e38a89151e2a1c10a8e0b1f7a35542e383990eea00e40a1814b028e141c2068ba51f4e17843ac85710dea3efa05ec973060611dc07c40b58a8e21da053c1b311b9026e0da81b302b60732038c29f0371019e06c807d06d606cc07e8d83119e05b421d9591036e2d8c090404b81ae0832020c23f077100e6b1088b924d500de03e821280230014008805480630daca2883c6802300140088bec805f02d40738128802300e4018802f104e004408e8059028a2374221933d0a4e18cc31580b30cbe00dc77c403980222efa017c02f020100c60028bed028a00bc0188011005e04bc6238039152624fc5488a4f1c0a2a247068c2300aa00bc2058c3d18022b940088bbf0c1a0164033804b1712076c0208bd706d601c423a93030136424a020c1db01de005c05e8040806319dc00880590096476c018862e81371114020404b8d220754317933d01aa012a038c059002201c499e845d0a42075431991b31dd20742038c059009605b421d406780b2004437a81cb02da012c22d933d0a42045a021c3130221010639c91b7027100be00886dd0082010c0178e03014e0b1c377901900d620e40cd86890a4a1402021c0430262010c48586dd0d12030a021c1450082004403380430dba1a2431582b10022141c097855c80cf1b74344862b0a2e148415d82b1267a237407880cb018a026c0c6806705fe0bec2f681b7039a1d648a68143028215dcb18807081e318ac28b85212366026a06cc76319cd035e0b68d82818b0774673406791ba0a040bd40418dba019c70186ef11ea01040628acf032e1a2491740418bf219d43848040818b019c36e86ef058e1a240a886350a4a148441c40678dba019c34680c5121617d43b081e7159e2352062c05500ce1a34008808f0dba2efc062868d056200b4292816b1b062294078855a818b068c0a29232818717d492e8761032e48aa04dd33d0212063493888dc80cf1a2400886dd028a18ac15d8031a366028a009c20f02990046085800500b200440a294828023016400980110c6e0912008c0130062031400980310022040c0a288d911ba012c31786330136)) (q (ReplayFast.packedGroup 6 0x54c29880f7098e07dc3fb847500fa008c455876502ea022421d853b11a200da011c8a720ba0422010cc4f17ae1bd400d8ba504aa1f540b8863b0f51006e41380ed0ff207cc03e4013801630f46008bd7054a2a246b8804f000e209c009815b0042006c0cf4021809e209c0bf8bed06ca116469d81c10649006e0278007104e0d9422c8d3b01da1afc0e481bb00d608fc2e38399011a02c4283849f0f2d004e6118013033e141c1b28d3b056a1afc0e481bb03de317403580b3031d005e0058c3d18022f5c1528a891c1a35c40278007104e47041ff82150a0e004c5df80871f21004e30a842d033d00360088c12800f0154027800b002230046098c3d188e19b40038181054a3bcc5eb809f189d001e5488a4f1512382c0088c13001630f43368c4718022b94027886700e23a84009811d177e001c62787cd1e02217c123820f138e005c02b8ba500362e24006831917ad00365d28a93127e2a3c687866d10ce57bc1a18ec70812212c03690730a5614bc40286850092008c006857480372a447028a891c1a35c4264401798262a247058ae50cda2a445278ea10f9a006c4b98f0110be2a1c6aa8a8f1a1e38346b88867184607d40f881870e7a074c0ed81cf00ae02ac5c4884d174a2f5c07c80492896201420092eb0719001e0098bbf001604740088c13180230f43368a91149e01c47508e05151238346b88c4715ca013c003815b002e1f6c04540179826311c5448ae51c1a005c4338057174a027c5eb8021152238145448e0d0cda076c0178f69075e071a003c79b00262efc005811d0022304c6008c3d0cda2a4452780711d4238145438d55151238346b88e0b188e2b940278c2321be07d40a98bed002e070c50580250f9204943ed809f09922f5c0b38027000e087c01485371b32026c22187350d7e184c8fb877a804f03d45448e0d002e070c4c7820f0a562a1c3cd811d152624fc6aa8cbf14de35c40278155080a1934274852d0d7e042420480bd1306410c75584b5049607f4221803b0f8a205403f881701d2222446d4025982619b46238a891ae2437c5488a4f1d422b947068c23002e070c505815303ea1e6c5438d5510ce015c5d2809f17ae059c5538025000e087c0148f5d1dc6184c29b806f02dd009661180f515ca2a247068017041e070c549893f150e355465f8d7118260554013852d007a3d7420480bd06f24034755401380e22a3c6878a891ae2382c0088c13001630f43368c4718022b940278867010a067c86f8013189e1f340128c2300ee076c5c480b500ce2e945eb90e904a63d9c42581ce804b311c62787cd0cda2a246b890df06ee2a445278ea1152624fc5438d55151e343c7058ae503e200945c480b5174a43a412981c3098603fc1814025950e355462781f10cda311c5448d7121be2a445278ea1152624fc5728aa7008602e2009c0111826002c61e866d188e2a246b88071010a437c0cf837718022a445278ea1150e35545478dcd15ca013c02f8c2303ea054c0228bd72d2603d40b38aa7016a004c0928ba50a5a407c0128063074a4ca2042ca871aaa2a3c6878a890022304c0058c3d0cda311c600804f079205a41f783d717122f5c04f8127189e1f340338c23013a18f4283852b100a01244e6406782b6019c0c2817e80ef2a247058c13188e1f3478083770cda2a445278ea1152624fc5478d0f15ca1cf404280a70152061c0528bd680e32a4c49f8a911c0a2a3c6878a891c1a35c470580111826002c61e866d188e3004572804f10ce01dc62787cd1e02067c038811d177e3c3442f801b048e015c4e38ba509922e240568c2306322f5caf783431d8e0c0c42585c5027902b65448e0b0f9a19b46b88f0d0036261c42f8f0104662a3c6878a930df202b40b0884d062a512c748863b04b2257c2264071801630f4600804f002201c40b483ef016a2e22038cc13188e19b45448e0b189e1f3478086f5151e343c572886700e22e2405a8ba521d2094c0568c2302b6019c5eb819919860a4c253850d1bfd02b65488a4f150e355437c81f104f610240e78a2309460672038c3771512382c6098c47189e1f347808a93127e2a3c6878d710cda2b940ed81e300e20214261820f184602b422f89ae816b0d9422c840d28d627bc1cc80d303764fea038c37702b618dc5448e0b1826311c62787cd1e021bd4549893f152238143368ae503b602d403880a70926124405f82d1025203946eb40b5988e313c3e681db010a2a247058f01152624fc5478d0f152219b45728bd72bde02d4054820f04fe330c2588198810b2a4c49f8a891c16021205ac1db149e381436180bf0e7e02dc08740a98986091c77240a786ee01c423a80b4810b2084760877680ef2a247058c47001630f40088c1318022b940278867033e021404f812502d22e948738057177e017c0228c2280af19b45448d7121be2a445278a8f1b9a3c34237822500ae08cc0608f5d1b32288c4a380c4808b304c3368c47151235c486f8ae5014e030c249849117120ce43f5804500ed02160088c13001630f43368c47151235c486f819f1522293c5478dcd1c1a3004572804f10ce2f5c1eb808502b6017c5df8f0d002e015c1198a23128e02a43ed846f044a03047ae8d99018b184c07540a9952238145448e0d1ae22b94045c4c901162e22042cc0117ae0f5c0088c130016) (q (ReplayFast.packedGroup 6 0x4001890d03da20bc567814f1cc100060028055000a000c0038c55187a0024231800b0ede00346098183001e2e943ee88af15122a3c6b88fbd1a1e00449f181d7016608dc11f807d029e23747f3803d0446360c6278cd309d60cec09191eb02fa00040c44011801a001c0c18c55001e2e943ee88af151e343c5eb80110006002400e800b001e2e945eb800d000e31543ee8c1300122e2402380211846025c077932b0a561f946d185770102020c2e8934c801f002c001801700110036005801b0011002e0018009000e3154623800b03ae085400681831b8d003600181d7042a118c61e851526a62e22005cc55188e2f5c0068ba507b648f45478d0f0022001c00781831826311c5eb800d174a0f6c91e8a871aaa32fc5448d711c1631543eb8009187a000c00e8b890aba371c78090e70a1a004c0058bec8027311c10c8c1315ca308c0b381e302a9003e6238bd7001a2e941ed923d151e343c62a800f002356c4627400f80060024231800f095a2e22007c79b188e2f5c0068ba507b6001c91e800906ee30f462a8673001d0036001800908c6001c00881830026003446e40138006101c231814f039206ec11c816307320da400e92c68023000c231805911ba038c006c81700a500260048011000e00345f6400980222efc0038c3d18aa2b940018bd7011e00240098ba517da1f7457f845315122a3c6b88e0d1a1e56c46278763005a304c0c187e5002a02cc00c815d11ba1e4c0118519029e2bb411a812c8033012c00184531b0623340f2816d0341005600184ab06fe489410a82210256065473340138012023c5eb8011177e001c62a8003082600640c188b3151e3ef46878013189e088c3e88cd5049605943ff8049029e0af415f821506621d5494e88728027000c004841300221d8c3f3816500920054048814f0716079446e807d019e007c5f680350baa004a004cbd700222efc0038c3d18aa2e248ca8a8f1a1e00945d295b10012313a012c007187a2efc5c49195151e343c7de8a891c1a35c43398bd700221dbc62a8ae504fe00646098dfb01823ae41748009189e088c3e89073024608ac4d08f0d048d006602d8011800e3154623801103060062008c025002231546238bbf000e000c40c89c1174a08bc2058052804b001c61e8b890ce6315462380199032014a008cc55188e001c047855d1032004400c818300a500660a2850700b258da008cbbf188e31543eb800701c22a247058819137a023c2ae8d71187a2b945c486730032304c7868e0b1e02217c7068263075e27940084019977e023c2ae8507028a01640638633206646cc99f81cb00321754559400d80062a5c1b5800d02da05cc6c180db029e07140de82cd059e0b440ba853903f500860ad851b0131006e1b9800308c601a446e401788c600fa009c00308a6072c06b88dc801b000c23f92f280170d94001845300ba056c819851b0072090c96d400780062a840058007182619c45c4819f0006114c0f5890f036601e403d8411107217b406680928017000c550800d0006243c0098c470042313c0058bbf0036005cb0c401b80e60fa400d8b888043311c62a87d700260034001890f00162efc01080171169008603983e901a22e2200dc1eb28860142009cc4718aa20643eb80071826000c005808f177e22d45448e0b1c1a037c4de84cd031606cc97d4011800612ac05d838d06fa0ba4224400d802201940038003121e1cac6098c23188e313c0058bbf001a005cb0c807307d2004c5c4401798aa000c5448e0b242e2fb45d283fb023100365df8c4718aa20645728bd7011e4e6c5448e0b1ae2383406f8f01137a0c7c00640138d2e01d404a40118016004462a8c470fae2efc001890f002622d41e4811917d9004e5448e0b242e2fb40158ba480233154005808f000e1cac5728c131846311c5df88190fae22d45448e0b1ae2383406f89bd1e02217c006c3cb0195002e0d985030005001e001890f0dba34d40a281ed15420c2c18090eb157e078419e4003800a0154008800b0306001c001800d002e2fb2006c19f001a000c0098c4f1846002c61e8c0115ca013c0038827004204745df88b315122a3c5438a91152635c47068d0f1aaa293c49f8f0d03e2009400d8ba50faa094c01384090f5e128c107914f027d009eb3a91ef01fd006e3fb882703e6006c03e82f3023e02bc1a485ef0baa227400c8353029d00964598a871aaa07c45448e0d1ae23c345478d0f15ca1bd437c801b174a1f541298409077a251c3d784a309063a54127821700663522010c04f104e018469d8169174a1afc0e481bb0faa3844020806a8027013c00391c10026067a00bc15b09f20dac6738765022605d400b803702fe1244a0840178096234410540138ec61f84673807d04e6080c78f87c1042240a40184003801a001c027800b180230f45eb82a5151235c400b8013177e3c34010819f0c6e313c5eb82a5150e32fc1eb8569151e343c5448e0d15ca00940138ba50faa05c466187af1ece11e44258409077a120c25189771c2e000c07d40278096056c41380ed0ff207cc0bf811f004e237419281c90376229c0c84027888623447c880a3223100966278bd70dea006c5d287d502e23d9c0d785c9014100866278bd7187a0a945438cbf07ae15a46aa8a8f1a1e2b944138c2303e2067c02580210c7e) (ReplayFast.packedGroup 0 0x9a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h58 h59 h61 h64 h100 h122 h123
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u53 Z3110 53) 57) 61)
  have u63 := (R u61 (R u57 (R u53 Z3116 53) 57) 61)
  have u45 := (R u61 (R u57 (R u53 Z3122 53) 57) 61)
  have u29 := (R u61 (R u57 (R u53 Z3123 53) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z2690 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3632,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1409,(R Z4101 u63 63),Z1409,Z1409⟩,(R u121 Z2102 121)⟩,⟨⟨(R u71 Z312 71),Z2889,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z952,Z3831,Z952,Z952⟩,Z1562,Z2256⟩,⟨⟨Z504,Z3299,Z504,Z504⟩,⟨(R u70 Z1103 70),Z3953,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1684 65),Z2410⟩,⟨⟨(R u6 Z647 6),Z3436,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4026,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1879,Z2570⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u53 Z2760 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z3691,Z856,Z856⟩,⟨Z1425,(R Z4130 u62 62),Z1425,Z1425⟩,Z2150⟩,⟨⟨(R u65 Z399 65),Z2910,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z982,Z3898,Z982,Z982⟩,Z1582,Z2304⟩,⟨⟨Z532,Z3316,Z532,Z532⟩,⟨(R u71 Z1146 71),Z3973,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1730 100),Z2430⟩,⟨⟨Z682,Z3495,Z682,Z682⟩,⟨(R Z1321 u122 122),Z4045,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1926,Z2613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u53 Z2807 53),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z3749,Z892,Z892⟩,⟨(R Z1480 u125 125),Z4149,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨Z437,(R (R Z3099 u122 122) u123 123),Z437,Z437⟩,⟨Z1003,Z3917,Z1003,Z1003⟩,Z1618,Z2340⟩,⟨⟨Z564,Z3341,Z564,Z564⟩,⟨Z1184,Z3989,Z1184,Z1184⟩,(R u100 Z1778 100),Z2462⟩,⟨⟨(R u71 Z727 71),Z3540,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1371 u123 123),(R Z4063 u29 29),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1971 7),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2855 u117 117),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z921,Z3786,Z921,Z921⟩,Z1519,Z2224⟩,⟨⟨Z472,Z3246,Z472,Z472⟩,⟨(R u6 Z1065 6),(R Z3935 u62 62),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1636,Z2369⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z3388,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,⟨Z1215,Z4009,Z1215,Z1215⟩,(R u100 Z1836 100),Z2487⟩,⟨⟨Z771,Z3598,Z771,Z771⟩,⟨Z1387,(R Z4082 u29 29),Z1387,Z1387⟩,Z2011,Z2674⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2695,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3641,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1413,Z4116,Z1413,Z1413⟩,(R u121 Z2109 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2894,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z961,Z3859,Z961,Z961⟩,Z1566,(R u100 Z2260 100)⟩,⟨⟨Z512,Z3303,Z512,Z512⟩,⟨(R u7 Z1116 7),Z3959,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,Z2414⟩,⟨⟨(R u6 Z653 6),Z3443,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1298,(R Z4031 u63 63),Z1298,Z1298⟩,(R (R Z1901 u69 69) u117 117),Z2579⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2791,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z3710,Z866,Z866⟩,⟨Z1456,(R Z4134 u45 45),Z1456,Z1456⟩,Z2161⟩,⟨⟨(R u65 Z408 65),(R u121 Z2944 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z988,Z3903,Z988,Z988⟩,Z1586,Z2311⟩,⟨⟨Z550,Z3320,Z550,Z550⟩,⟨(R u71 Z1153 71),(R Z3977 u63 63),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,Z2434⟩,⟨⟨(R u7 Z695 7),Z3501,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4049 u29 29),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1941 70),(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2813,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z897,Z3758,Z897,Z897⟩,⟨(R (R Z1505 u29 29) u62 62),Z4154,(R (R Z1505 u29 29) u62 62),(R (R Z1505 u29 29) u62 62)⟩,Z2201⟩,⟨⟨Z450,(R Z3103 u123 123),Z450,Z450⟩,⟨(R (R Z1025 u5 5) u29 29),(R Z3921 u45 45),(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1622,Z2356⟩,⟨⟨Z568,Z3357,Z568,Z568⟩,⟨Z1193,Z3995,Z1193,Z1193⟩,Z1786,Z2467⟩,⟨⟨Z735,Z3563,Z735,Z735⟩,⟨Z1375,(R Z4068 u45 45),Z1375,Z1375⟩,(R u7 Z1978 7),Z2647⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2862,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z929,Z3792,Z929,Z929⟩,Z1525,Z2230⟩,⟨⟨Z478,(R (R Z3259 u123 123) u125 125),Z478,Z478⟩,⟨(R u6 Z1074 6),Z3940,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,Z2376⟩,⟨⟨Z612,Z3408,Z612,Z612⟩,⟨(R u121 Z1252 121),(R Z4013 u63 63),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1841 100),(R u121 Z2528 121)⟩,⟨⟨Z781,Z3610,Z781,Z781⟩,⟨Z1391,(R Z4087 u29 29),Z1391,Z1391⟩,(R Z2034 u36 36),Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 (R u53 Z2714 53) 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z837 65),Z3649,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1417,(R Z4121 u62 62),Z1417,Z1417⟩,Z2132⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2899,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z973,Z3863,Z973,Z973⟩,Z1571,(R u100 Z2264 100)⟩,⟨⟨Z521,Z3307,Z521,Z521⟩,⟨(R u7 Z1126 7),Z3963,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1715 u36 36),Z2419⟩,⟨⟨(R u70 Z667 70),Z3469,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1306,Z4035,Z1306,Z1306⟩,(R u6 Z1909 6),(R Z2588 u122 122)⟩⟩,⟨⟨⟨Z88,Z2796,Z88,Z88⟩,⟨Z875,Z3716,Z875,Z875⟩,⟨Z1465,(R (R Z4139 u45 45) u63 63),Z1465,Z1465⟩,(R Z2167 u122 122)⟩,⟨⟨Z417,(R (R (R Z3074 u58 58) u59 59) u64 64),Z417,Z417⟩,⟨Z993,Z3907,Z993,Z993⟩,Z1595,Z2320⟩,⟨⟨Z554,Z3326,Z554,Z554⟩,⟨Z1163,Z3981,Z1163,Z1163⟩,Z1760,Z2444⟩,⟨⟨(R u7 Z706 7),Z3510,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1349,(R Z4054 u45 45),Z1349,Z1349⟩,(R u70 Z1949 70),Z2623⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2838,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z903,Z3763,Z903,Z903⟩,⟨Z1510,Z4162,Z1510,Z1510⟩,Z2211⟩,⟨⟨Z457,Z3200,Z457,Z457⟩,⟨Z1041,Z3925,Z1041,Z1041⟩,Z1626,Z2360⟩,⟨⟨Z574,Z3375,Z574,Z574⟩,⟨Z1200,Z3999,Z1200,Z1200⟩,(R u100 Z1828 100),Z2472⟩,⟨⟨Z746,Z3569,Z746,Z746⟩,⟨Z1379,Z4073,Z1379,Z1379⟩,(R u71 Z1994 71),Z2652⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2880 u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z937,Z3805,Z937,Z937⟩,Z1532,Z2239⟩,⟨⟨Z486,Z3291,Z486,Z486⟩,⟨(R u70 Z1089 70),Z3944,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1661 u41 41) u49 49),Z2380⟩,⟨⟨Z619,Z3415,Z619,Z619⟩,⟨(R u121 Z1260 121),Z4017,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1847 100),Z2557⟩,⟨⟨Z789,Z3615,Z789,Z789⟩,⟨Z1395,Z4092,Z1395,Z1395⟩,(R u100 Z2048 100),Z2682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u53 Z2754 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3670,Z849,Z849⟩,⟨Z1421,Z4125,Z1421,Z1421⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨Z368,Z2906,Z368,Z368⟩,⟨Z978,Z3875,Z978,Z978⟩,Z1576,Z2268⟩,⟨⟨Z526,Z3312,Z526,Z526⟩,⟨Z1132,Z3967,Z1132,Z1132⟩,(R u100 Z1722 100),Z2424⟩,⟨⟨(R u70 Z674 70),Z3486,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1317 u122 122),Z4040,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1921 6),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2802 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3722,Z882,Z882⟩,⟨(R Z1476 u125 125),Z4144,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2179⟩,⟨⟨Z428,Z3095,Z428,Z428⟩,⟨Z999,(R Z3911 u29 29),Z999,Z999⟩,(R Z1612 u64 64),(R Z2326 u125 125)⟩,⟨⟨Z559,Z3333,Z559,Z559⟩,⟨Z1174,Z3985,Z1174,Z1174⟩,(R u100 Z1773 100),(R Z2458 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3519,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1356,Z4059,Z1356,Z1356⟩,Z1958,Z2630⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2849,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z911,Z3780,Z911,Z911⟩,⟨Z1514,(R Z4166 u63 63),Z1514,Z1514⟩,(R Z2220 u123 123)⟩,⟨⟨Z466,(R (R Z3207 u122 122) u125 125),Z466,Z466⟩,⟨(R (R Z1056 u69 69) u117 117),Z3931,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1632,Z2365⟩,⟨⟨Z578,Z3382,Z578,Z578⟩,⟨Z1210,Z4003,Z1210,Z1210⟩,(R u100 Z1832 100),Z2483⟩,⟨⟨Z755,Z3575,Z755,Z755⟩,⟨Z1383,(R Z4077 u29 29),Z1383,Z1383⟩,(R u71 Z2002 71),Z2660⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z2885 u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z947,Z3827,Z947,Z947⟩,Z1540,Z2252⟩,⟨⟨Z495,Z3295,Z495,Z495⟩,⟨(R u70 Z1097 70),Z3949,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1676 65),Z2389⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1286,Z4022,Z1286,Z1286⟩,(R u100 Z1851 100),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3619,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1405,Z4096,Z1405,Z1405⟩,(R u121 Z2093 121),Z2686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3633,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1410,Z4113,Z1410,Z1410⟩,(R u121 Z2104 121)⟩,⟨⟨(R u71 Z313 71),Z2890,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z953,Z3832,Z953,Z953⟩,Z1563,(R u100 Z2257 100)⟩,⟨⟨Z506,Z3300,Z506,Z506⟩,⟨Z1105,Z3954,Z1105,Z1105⟩,(R u65 Z1685 65),Z2411⟩,⟨⟨(R u6 Z648 6),Z3437,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1295 u58 58),Z4028,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,Z2571⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2765,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z3696,Z858,Z858⟩,⟨Z1426,(R Z4131 u63 63),Z1426,Z1426⟩,Z2152⟩,⟨⟨(R u65 Z402 65),Z2911,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z984,Z3900,Z984,Z984⟩,Z1583,Z2306⟩,⟨⟨Z537,Z3317,Z537,Z537⟩,⟨(R u71 Z1148 71),Z3974,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1731 100),Z2431⟩,⟨⟨Z686,Z3496,Z686,Z686⟩,⟨Z1322,(R Z4046 u62 62),Z1322,Z1322⟩,(R u70 Z1935 70),(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨Z141,(R u53 Z2809 53),Z141,Z141⟩,⟨Z894,Z3754,Z894,Z894⟩,⟨Z1481,Z4150,Z1481,Z1481⟩,(R Z2195 u59 59)⟩,⟨⟨Z440,(R (R Z3100 u122 122) u123 123),Z440,Z440⟩,⟨Z1004,Z3918,Z1004,Z1004⟩,Z1619,Z2342⟩,⟨⟨Z565,Z3351,Z565,Z565⟩,⟨Z1186,Z3990,Z1186,Z1186⟩,(R u100 Z1780 100),Z2464⟩,⟨⟨(R u71 Z729 71),Z3545,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1372 u123 123),Z4064,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1973 7),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2856 u117 117),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z925,Z3787,Z925,Z925⟩,Z1520,Z2226⟩,⟨⟨Z473,Z3247,Z473,Z473⟩,⟨(R u6 Z1069 6),(R Z3936 u62 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1637,Z2371⟩,⟨⟨Z607,Z3390,Z607,Z607⟩,⟨(R u121 Z1246 121),Z4010,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1837 100),(R u121 Z2516 121)⟩,⟨⟨Z772,Z3599,Z772,Z772⟩,⟨Z1388,(R Z4083 u29 29),Z1388,Z1388⟩,Z2019,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u61 (R u53 Z2702 53) 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z832 65),Z3642,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1414,Z4117,Z1414,Z1414⟩,Z2112⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2895,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z963,Z3860,Z963,Z963⟩,Z1567,Z2261⟩,⟨⟨Z513,Z3304,Z513,Z513⟩,⟨(R u7 Z1118 7),Z3960,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,Z2415⟩,⟨⟨Z656,Z3446,Z656,Z656⟩,⟨Z1300,Z4032,Z1300,Z1300⟩,(R (R Z1902 u69 69) u117 117),Z2580⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2792,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z3712,Z868,Z868⟩,⟨Z1457,(R Z4136 u45 45),Z1457,Z1457⟩,(R Z2164 u122 122)⟩,⟨⟨(R u65 Z409 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z989,Z3904,Z989,Z989⟩,Z1587,Z2313⟩,⟨⟨Z551,Z3321,Z551,Z551⟩,⟨(R u71 Z1155 71),(R Z3978 u63 63),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,Z2435⟩,⟨⟨(R u7 Z701 7),Z3505,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4050,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1944 70),(R Z2619 u59 59)⟩⟩,⟨⟨⟨Z188,(R u53 Z2818 53),Z188,Z188⟩,⟨Z898,Z3759,Z898,Z898⟩,⟨(R (R Z1506 u29 29) u62 62),Z4155,(R (R Z1506 u29 29) u62 62),(R (R Z1506 u29 29) u62 62)⟩,Z2203⟩,⟨⟨Z451,(R Z3104 u122 122),Z451,Z451⟩,⟨Z1031,(R Z3922 u45 45),Z1031,Z1031⟩,Z1623,Z2357⟩,⟨⟨Z569,Z3359,Z569,Z569⟩,⟨Z1194,Z3996,Z1194,Z1194⟩,Z1789,Z2468⟩,⟨⟨Z739,Z3564,Z739,Z739⟩,⟨Z1376,Z4069,Z1376,Z1376⟩,(R u71 Z1988 71),Z2648⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2863,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z931,Z3799,Z931,Z931⟩,Z1526,Z2233⟩,⟨⟨Z480,(R (R Z3260 u123 123) u125 125),Z480,Z480⟩,⟨(R u6 Z1076 6),Z3941,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1644 1),Z2377⟩,⟨⟨Z613,Z3410,Z613,Z613⟩,⟨(R u121 Z1255 121),(R Z4014 u63 63),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1842 100),(R u121 Z2529 121)⟩,⟨⟨Z784,Z3611,Z784,Z784⟩,⟨Z1392,(R (R Z4088 u29 29) u62 62),Z1392,Z1392⟩,(R u100 Z2038 100),(R u100 Z2679 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u61 (R u53 Z2715 53) 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z840,Z3651,Z840,Z840⟩,⟨Z1418,(R Z4122 u63 63),Z1418,Z1418⟩,Z2135⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2901,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z975,Z3864,Z975,Z975⟩,Z1572,Z2265⟩,⟨⟨Z522,Z3308,Z522,Z522⟩,⟨(R u7 Z1127 7),Z3964,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1716 u36 36),Z2420⟩,⟨⟨(R u70 Z668 70),Z3470,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1307,Z4037,Z1307,Z1307⟩,(R u6 Z1912 6),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2797,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3718,Z876,Z876⟩,⟨Z1466,Z4140,Z1466,Z1466⟩,(R Z2168 u122 122)⟩,⟨⟨Z421,(R (R (R Z3075 u58 58) u59 59) u64 64),Z421,Z421⟩,⟨Z994,Z3908,Z994,Z994⟩,Z1601,(R Z2323 u125 125)⟩,⟨⟨Z555,Z3327,Z555,Z555⟩,⟨Z1168,Z3982,Z1168,Z1168⟩,Z1763,Z2450⟩,⟨⟨Z709,Z3512,Z709,Z709⟩,⟨Z1350,Z4055,Z1350,Z1350⟩,(R u70 Z1950 70),Z2624⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2839,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z905,Z3775,Z905,Z905⟩,⟨Z1511,(R Z4163 u62 62),Z1511,Z1511⟩,Z2214⟩,⟨⟨Z459,Z3204,Z459,Z459⟩,⟨(R (R Z1053 u69 69) u117 117),Z3926,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1627,Z2361⟩,⟨⟨Z575,Z3376,Z575,Z575⟩,⟨Z1202,Z4000,Z1202,Z1202⟩,(R u100 Z1829 100),Z2473⟩,⟨⟨Z749,Z3570,Z749,Z749⟩,⟨Z1380,Z4074,Z1380,Z1380⟩,(R u71 Z1997 71),Z2654⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z2881 u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z939,Z3808,Z939,Z939⟩,Z1533,Z2242⟩,⟨⟨Z487,Z3292,Z487,Z487⟩,⟨(R u70 Z1091 70),Z3946,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),Z2381⟩,⟨⟨Z622,Z3422,Z622,Z622⟩,⟨(R u121 Z1261 121),(R Z4018 u29 29),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1848 100),Z2560⟩,⟨⟨Z790,Z3616,Z790,Z790⟩,⟨Z1402,(R Z4093 u45 45),Z1402,Z1402⟩,(R u100 Z2049 100),(R u100 Z2683 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u53 Z2756 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z850,Z3674,Z850,Z850⟩,⟨Z1422,Z4126,Z1422,Z1422⟩,(R Z2143 u58 58)⟩,⟨⟨(R u1 Z370 1),Z2907,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z979,Z3881,Z979,Z979⟩,Z1578,(R u100 Z2269 100)⟩,⟨⟨Z527,Z3313,Z527,Z527⟩,⟨(R u71 Z1139 71),Z3968,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2425⟩,⟨⟨(R u70 Z676 70),Z3488,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1318 u122 122),Z4041,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1923 6),Z2594⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2803 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z3724,Z884,Z884⟩,⟨(R Z1477 u125 125),(R Z4145 u62 62),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2188⟩,⟨⟨Z431,Z3096,Z431,Z431⟩,⟨Z1000,(R Z3912 u29 29),Z1000,Z1000⟩,(R Z1613 u64 64),(R Z2327 u125 125)⟩,⟨⟨Z560,Z3335,Z560,Z560⟩,⟨Z1176,Z3986,Z1176,Z1176⟩,(R u100 Z1774 100),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3524,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1360,Z4060,Z1360,Z1360⟩,(R u7 Z1965 7),Z2632⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2850,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z913,Z3782,Z913,Z913⟩,⟨Z1516,(R (R Z4167 u62 62) u63 63),Z1516,Z1516⟩,(R Z2221 u123 123)⟩,⟨⟨Z468,(R Z3208 u125 125),Z468,Z468⟩,⟨Z1057,Z3932,Z1057,Z1057⟩,Z1633,Z2366⟩,⟨⟨Z579,Z3384,Z579,Z579⟩,⟨Z1212,Z4004,Z1212,Z1212⟩,(R u100 Z1833 100),Z2484⟩,⟨⟨Z758,Z3577,Z758,Z758⟩,⟨Z1384,(R Z4079 u29 29),Z1384,Z1384⟩,(R u71 Z2003 71),Z2662⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2886,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z949,Z3828,Z949,Z949⟩,(R (R Z1558 u29 29) u63 63),Z2253⟩,⟨⟨Z496,Z3296,Z496,Z496⟩,⟨(R u70 Z1099 70),Z3950,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),(R (R Z2406 u45 45) u63 63)⟩,⟨⟨(R Z631 u69 69),Z3432,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4023 u45 45),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1852,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3620,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1406,Z4098,Z1406,Z1406⟩,(R u121 Z2096 121),(R u100 Z2687 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u100 Z2692 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z826 65),Z3635,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1411,(R Z4114 u45 45),Z1411,Z1411⟩,(R u121 Z2106 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2891,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z954,Z3854,Z954,Z954⟩,Z1564,(R u100 Z2258 100)⟩,⟨⟨Z507,Z3301,Z507,Z507⟩,⟨Z1110,Z3957,Z1110,Z1110⟩,Z1687,Z2412⟩,⟨⟨(R u6 Z650 6),Z3439,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1296,Z4029,Z1296,Z1296⟩,Z1883,Z2573⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2766,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3707,Z860,Z860⟩,⟨Z1427,(R Z4132 u45 45),Z1427,Z1427⟩,Z2154⟩,⟨⟨(R u65 Z403 65),(R u121 Z2942 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z985,Z3901,Z985,Z985⟩,Z1584,Z2307⟩,⟨⟨Z538,Z3318,Z538,Z538⟩,⟨(R u71 Z1150 71),(R Z3975 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1733 100),Z2432⟩,⟨⟨(R u7 Z691 7),Z3498,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1339,(R Z4047 u63 63),Z1339,Z1339⟩,(R u70 Z1938 70),(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u53 Z2810 53),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z895,Z3756,Z895,Z895⟩,⟨Z1492,(R Z4151 u62 62),Z1492,Z1492⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z442,(R (R Z3101 u122 122) u123 123),Z442,Z442⟩,⟨(R u53 Z1011 53),Z3919,(R u53 Z1011 53),(R u53 Z1011 53)⟩,Z1620,(R (R Z2353 u45 45) u62 62)⟩,⟨⟨Z566,Z3352,Z566,Z566⟩,⟨Z1190,Z3993,Z1190,Z1190⟩,Z1783,Z2465⟩,⟨⟨(R u71 Z730 71),Z3546,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1373 u123 123),Z4066,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1976 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2858 u117 117),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z926,Z3789,Z926,Z926⟩,Z1522,Z2227⟩,⟨⟨Z474,Z3257,Z474,Z474⟩,⟨(R u6 Z1071 6),(R Z3937 u63 63),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1638,Z2372⟩,⟨⟨Z609,Z3403,Z609,Z609⟩,⟨(R u121 Z1249 121),(R Z4011 u62 62),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1838 100),(R u121 Z2522 121)⟩,⟨⟨Z777,Z3602,Z777,Z777⟩,⟨Z1389,(R Z4084 u29 29),Z1389,Z1389⟩,Z2025,(R u100 Z2676 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u53 Z2703 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z834 65),Z3644,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1415,Z4119,Z1415,Z1415⟩,Z2117⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2896,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z967,Z3861,Z967,Z967⟩,Z1569,Z2262⟩,⟨⟨Z516,Z3305,Z516,Z516⟩,⟨(R u7 Z1120 7),(R Z3961 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,Z2416⟩,⟨⟨(R u70 Z661 70),Z3456,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1301,Z4033,Z1301,Z1301⟩,(R (R Z1904 u69 69) u117 117),Z2583⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2793,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3713,Z872,Z872⟩,⟨Z1460,(R Z4137 u45 45),Z1460,Z1460⟩,Z2165⟩,⟨⟨(R u65 Z411 65),Z3052,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z990,Z3905,Z990,Z990⟩,Z1589,Z2315⟩,⟨⟨Z552,Z3323,Z552,Z552⟩,⟨(R u71 Z1156 71),Z3979,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1757,Z2437⟩,⟨⟨(R u7 Z703 7),Z3508,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1347 u59 59),Z4052,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1946 70),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u53 Z2819 53),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z900,Z3760,Z900,Z900⟩,⟨Z1508,(R Z4156 u62 62),Z1508,Z1508⟩,Z2205⟩,⟨⟨Z453,Z3198,Z453,Z453⟩,⟨Z1032,Z3923,Z1032,Z1032⟩,Z1624,Z2358⟩,⟨⟨Z570,Z3372,Z570,Z570⟩,⟨Z1196,(R Z3997 u45 45),Z1196,Z1196⟩,Z1798,Z2469⟩,⟨⟨Z743,Z3566,Z743,Z743⟩,⟨Z1377,Z4070,Z1377,Z1377⟩,(R u71 Z1991 71),Z2649⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2869,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z933,Z3801,Z933,Z933⟩,Z1528,Z2235⟩,⟨⟨Z481,(R Z3261 u125 125),Z481,Z481⟩,⟨(R u6 Z1077 6),Z3942,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1647 1),Z2378⟩,⟨⟨Z616,Z3412,Z616,Z616⟩,⟨(R u121 Z1257 121),Z4015,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1844 100),(R Z2537 u117 117)⟩,⟨⟨Z786,Z3613,Z786,Z786⟩,⟨Z1393,(R (R Z4089 u29 29) u63 63),Z1393,Z1393⟩,(R u100 Z2042 100),Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u53 (R Z2723 u49 49) 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3661,Z845,Z845⟩,⟨Z1419,(R Z4123 u45 45),Z1419,Z1419⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2902,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z976,Z3866,Z976,Z976⟩,Z1573,(R u100 Z2266 100)⟩,⟨⟨Z524,Z3309,Z524,Z524⟩,⟨(R u7 Z1129 7),Z3965,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1720 100),Z2421⟩,⟨⟨(R u70 Z670 70),Z3472,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1309,Z4038,Z1309,Z1309⟩,(R u6 Z1918 6),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2800 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3719,Z878,Z878⟩,⟨Z1468,Z4141,Z1468,Z1468⟩,(R Z2169 u122 122)⟩,⟨⟨Z424,(R (R Z3076 u58 58) u59 59),Z424,Z424⟩,⟨Z995,Z3909,Z995,Z995⟩,(R Z1609 u64 64),Z2324⟩,⟨⟨Z556,Z3328,Z556,Z556⟩,⟨Z1170,Z3983,Z1170,Z1170⟩,(R Z1768 u36 36),(R Z2456 u64 64)⟩,⟨⟨(R u71 Z714 71),Z3515,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1353,Z4056,Z1353,Z1353⟩,(R u70 Z1951 70),Z2626⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2840,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z907,Z3776,Z907,Z907⟩,⟨Z1512,(R Z4164 u63 63),Z1512,Z1512⟩,(R Z2217 u123 123)⟩,⟨⟨Z460,(R (R Z3205 u122 122) u125 125),Z460,Z460⟩,⟨(R (R Z1054 u69 69) u117 117),Z3927,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1628,Z2362⟩,⟨⟨Z576,Z3378,Z576,Z576⟩,⟨Z1204,Z4001,Z1204,Z1204⟩,(R u100 Z1830 100),Z2477⟩,⟨⟨Z751,Z3572,Z751,Z751⟩,⟨Z1381,(R Z4075 u62 62),Z1381,Z1381⟩,(R u71 Z1999 71),Z2656⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z2883 u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z942,Z3823,Z942,Z942⟩,Z1534,Z2250⟩,⟨⟨Z490,Z3293,Z490,Z490⟩,⟨(R u70 Z1093 70),Z3947,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z625,Z3424,Z625,Z625⟩,⟨Z1263,Z4019,Z1263,Z1263⟩,(R u100 Z1849 100),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z791,Z3617,Z791,Z791⟩,⟨Z1403,Z4094,Z1403,Z1403⟩,(R u100 Z2054 100),Z2684⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u53 Z2757 53),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z852,Z3689,Z852,Z852⟩,⟨Z1423,Z4128,Z1423,Z1423⟩,Z2147⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2908,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z980,Z3896,Z980,Z980⟩,Z1579,Z2272⟩,⟨⟨Z528,Z3314,Z528,Z528⟩,⟨(R u71 Z1142 71),Z3971,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2427⟩,⟨⟨(R u70 Z677 70),Z3489,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1319 u122 122),Z4042,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1924 6),Z2601⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2804 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z3743,Z886,Z886⟩,⟨(R Z1478 u125 125),(R Z4146 u63 63),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨Z433,Z3097,Z433,Z433⟩,⟨Z1001,Z3913,Z1001,Z1001⟩,Z1614,(R Z2328 u125 125)⟩,⟨⟨Z561,Z3337,Z561,Z561⟩,⟨Z1178,(R Z3987 u29 29),Z1178,Z1178⟩,(R u100 Z1775 100),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3525,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1365,(R Z4061 u62 62),Z1365,Z1365⟩,(R u7 Z1967 7),Z2639⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2853 u117 117),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z916,Z3783,Z916,Z916⟩,Z1517,(R Z2222 u123 123)⟩,⟨⟨Z469,(R (R Z3209 u122 122) u125 125),Z469,Z469⟩,⟨(R u6 Z1060 6),Z3933,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1634,Z2367⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,⟨Z1213,Z4007,Z1213,Z1213⟩,(R u100 Z1834 100),Z2485⟩,⟨⟨Z760,Z3578,Z760,Z760⟩,⟨Z1385,(R Z4080 u29 29),Z1385,Z1385⟩,(R u71 Z2004 71),Z2665⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2887,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z950,Z3829,Z950,Z950⟩,(R (R Z1560 u29 29) u63 63),(R u100 Z2254 100)⟩,⟨⟨Z501,Z3297,Z501,Z501⟩,⟨(R u70 Z1100 70),(R Z3951 u29 29),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1681 65),(R (R Z2408 u45 45) u63 63)⟩,⟨⟨Z633,Z3433,Z633,Z633⟩,⟨(R (R Z1292 u25 25) u58 58),Z4024,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u53 Z1858 53),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3623,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1407,Z4099,Z1407,Z1407⟩,(R u121 Z2098 121),Z2688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u100 Z2693 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z828 65),Z3639,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1412,Z4115,Z1412,Z1412⟩,(R u121 Z2107 121)⟩,⟨⟨Z315,Z2893,Z315,Z315⟩,⟨Z957,Z3858,Z957,Z957⟩,Z1565,Z2259⟩,⟨⟨Z510,Z3302,Z510,Z510⟩,⟨(R u7 Z1113 7),Z3958,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,Z2413⟩,⟨⟨(R u6 Z651 6),Z3441,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1297,(R Z4030 u62 62),Z1297,Z1297⟩,Z1889,Z2577⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2790,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3708,Z863,Z863⟩,⟨Z1455,(R Z4133 u45 45),Z1455,Z1455⟩,Z2156⟩,⟨⟨(R u65 Z405 65),(R u121 Z2943 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z986,Z3902,Z986,Z986⟩,Z1585,Z2309⟩,⟨⟨Z545,Z3319,Z545,Z545⟩,⟨(R u71 Z1152 71),(R Z3976 u62 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2433⟩,⟨⟨(R u7 Z694 7),Z3500,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4048,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1940 70),(R Z2617 u49 49)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2812,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z896,Z3757,Z896,Z896⟩,⟨Z1493,(R Z4152 u63 63),Z1493,Z1493⟩,Z2198⟩,⟨⟨Z448,(R (R Z3102 u122 122) u123 123),Z448,Z448⟩,⟨(R u53 Z1017 53),Z3920,(R u53 Z1017 53),(R u53 Z1017 53)⟩,Z1621,(R (R Z2354 u45 45) u62 62)⟩,⟨⟨Z567,Z3353,Z567,Z567⟩,⟨Z1191,Z3994,Z1191,Z1191⟩,Z1784,Z2466⟩,⟨⟨(R u71 Z732 71),Z3550,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1374 u123 123),Z4067,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1977 7),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2859,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z928,Z3791,Z928,Z928⟩,Z1523,Z2229⟩,⟨⟨Z477,(R (R Z3258 u123 123) u125 125),Z477,Z477⟩,⟨(R u6 Z1073 6),(R Z3938 u63 63),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1639,Z2374⟩,⟨⟨Z610,Z3405,Z610,Z610⟩,⟨(R u121 Z1251 121),(R Z4012 u62 62),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1839 100),(R u121 Z2523 121)⟩,⟨⟨Z778,Z3603,Z778,Z778⟩,⟨Z1390,(R Z4086 u29 29),Z1390,Z1390⟩,(R Z2033 u36 36),Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u61 (R u53 Z2709 53) 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),Z3645,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1416,Z4120,Z1416,Z1416⟩,Z2130⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2897,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z970,Z3862,Z970,Z970⟩,Z1570,(R u100 Z2263 100)⟩,⟨⟨Z519,Z3306,Z519,Z519⟩,⟨(R u7 Z1122 7),(R Z3962 u45 45),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,Z2418⟩,⟨⟨(R u70 Z664 70),Z3465,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1303,(R Z4034 u29 29),Z1303,Z1303⟩,Z1905,Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2794,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3715,Z873,Z873⟩,⟨Z1462,(R (R Z4138 u45 45) u62 62),Z1462,Z1462⟩,(R Z2166 u122 122)⟩,⟨⟨(R u65 Z412 65),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z992,Z3906,Z992,Z992⟩,Z1590,Z2317⟩,⟨⟨Z553,Z3324,Z553,Z553⟩,⟨Z1158,Z3980,Z1158,Z1158⟩,Z1758,Z2439⟩,⟨⟨(R u7 Z704 7),Z3509,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4053,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1947 70),Z2621⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2837,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z902,Z3762,Z902,Z902⟩,⟨Z1509,(R Z4157 u63 63),Z1509,Z1509⟩,Z2209⟩,⟨⟨Z454,Z3199,Z454,Z454⟩,⟨Z1035,Z3924,Z1035,Z1035⟩,Z1625,Z2359⟩,⟨⟨Z572,Z3373,Z572,Z572⟩,⟨Z1198,(R Z3998 u45 45),Z1198,Z1198⟩,(R u100 Z1827 100),Z2470⟩,⟨⟨Z745,Z3568,Z745,Z745⟩,⟨Z1378,Z4071,Z1378,Z1378⟩,(R u71 Z1993 71),Z2651⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2875,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z935,Z3803,Z935,Z935⟩,Z1531,Z2236⟩,⟨⟨Z484,(R (R Z3263 u123 123) u125 125),Z484,Z484⟩,⟨(R u70 Z1086 70),Z3943,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1653 1),Z2379⟩,⟨⟨Z618,Z3413,Z618,Z618⟩,⟨(R u121 Z1258 121),Z4016,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1846 100),Z2541⟩,⟨⟨Z787,Z3614,Z787,Z787⟩,⟨Z1394,Z4091,Z1394,Z1394⟩,(R u100 Z2043 100),(R u100 Z2681 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2753,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3663,Z847,Z847⟩,⟨Z1420,Z4124,Z1420,Z1420⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2903,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z977,Z3868,Z977,Z977⟩,Z1575,(R u100 Z2267 100)⟩,⟨⟨Z525,Z3310,Z525,Z525⟩,⟨(R u7 Z1130 7),Z3966,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1721 100),Z2422⟩,⟨⟨(R u70 Z673 70),Z3479,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1312,(R Z4039 u45 45),Z1312,Z1312⟩,(R u6 Z1920 6),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2801 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3721,Z880,Z880⟩,⟨Z1471,Z4143,Z1471,Z1471⟩,Z2170⟩,⟨⟨Z425,(R (R Z3078 u58 58) u64 64),Z425,Z425⟩,⟨Z998,Z3910,Z998,Z998⟩,(R Z1610 u64 64),(R Z2325 u125 125)⟩,⟨⟨Z557,Z3331,Z557,Z557⟩,⟨Z1172,Z3984,Z1172,Z1172⟩,(R Z1769 u36 36),Z2457⟩,⟨⟨(R u71 Z717 71),Z3517,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1354,Z4057,Z1354,Z1354⟩,Z1952,Z2627⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2841,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z909,Z3778,Z909,Z909⟩,⟨Z1513,(R Z4165 u62 62),Z1513,Z1513⟩,(R Z2219 u123 123)⟩,⟨⟨Z463,(R (R Z3206 u122 122) u125 125),Z463,Z463⟩,⟨(R (R Z1055 u69 69) u117 117),Z3928,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1629,Z2363⟩,⟨⟨Z577,Z3380,Z577,Z577⟩,⟨Z1207,Z4002,Z1207,Z1207⟩,(R u100 Z1831 100),Z2482⟩,⟨⟨Z752,Z3574,Z752,Z752⟩,⟨Z1382,(R Z4076 u63 63),Z1382,Z1382⟩,(R u71 Z2000 71),Z2658⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z2884 u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z945,Z3826,Z945,Z945⟩,Z1539,(R u100 Z2251 100)⟩,⟨⟨Z493,Z3294,Z493,Z493⟩,⟨(R u70 Z1095 70),Z3948,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1675 65),Z2387⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1269,Z4021,Z1269,Z1269⟩,(R u100 Z1850 100),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z792,Z3618,Z792,Z792⟩,⟨Z1404,Z4095,Z1404,Z1404⟩,Z2061,(R u100 Z2685 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u53 Z2759 53),Z35,Z35⟩,⟨Z854,Z3690,Z854,Z854⟩,⟨Z1424,Z4129,Z1424,Z1424⟩,Z2148⟩,⟨⟨(R u65 Z396 65),Z2909,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z981,Z3897,Z981,Z981⟩,Z1581,Z2303⟩,⟨⟨Z530,Z3315,Z530,Z530⟩,⟨(R u71 Z1144 71),Z3972,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2429⟩,⟨⟨(R u70 Z679 70),Z3491,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1320 u122 122),Z4044,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1925 6),Z2604⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3746,Z889,Z889⟩,⟨(R Z1479 u125 125),Z4147,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨Z434,Z3098,Z434,Z434⟩,⟨Z1002,Z3914,Z1002,Z1002⟩,Z1617,Z2329⟩,⟨⟨Z563,Z3339,Z563,Z563⟩,⟨Z1181,(R Z3988 u29 29),Z1181,Z1181⟩,(R u100 Z1777 100),(R Z2461 u64 64)⟩,⟨⟨(R u71 Z726 71),Z3539,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1370 u123 123),(R Z4062 u63 63),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1968 7),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2854 u117 117),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z919,Z3784,Z919,Z919⟩,Z1518,Z2223⟩,⟨⟨Z471,Z3245,Z471,Z471⟩,⟨(R u6 Z1063 6),Z3934,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,Z2368⟩,⟨⟨Z581,Z3386,Z581,Z581⟩,⟨Z1214,Z4008,Z1214,Z1214⟩,(R u100 Z1835 100),Z2486⟩,⟨⟨Z761,Z3579,Z761,Z761⟩,⟨Z1386,(R (R Z4081 u29 29) u45 45),Z1386,Z1386⟩,Z2005,(R Z2673 u36 36)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2888,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z951,Z3830,Z951,Z951⟩,Z1561,Z2255⟩,⟨⟨Z503,Z3298,Z503,Z503⟩,⟨(R u70 Z1102 70),(R Z3952 u29 29),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1682 65),Z2409⟩,⟨⟨(R u6 Z644 6),Z3434,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4025,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R (R Z1874 u5 5) u45 45),Z2568⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3629,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1408,(R Z4100 u62 62),Z1408,Z1408⟩,(R u121 Z2100 121),(R u100 Z2689 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
