import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2457863 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104127590605) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 3440955) (lf 55528088969251) (lf 55528088969251)) (node (lf 105015911211163) (lf 126455917625396) (lf 105015911211163) (lf 105015911211163)) (lf 6510256153)) (node (node (lf 1302673) (lf 2023603) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 3309923) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 17248542909) (lf 139653412798566) (lf 17248542909) (lf 17248542909)) (lf 139103053717709)) (node (node (lf 100615582834835) (lf 141304358953183) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 1187973) (lf 12819226795) (lf 12819226795)) (lf 7047028807) (lf 15369789603)) (node (node (lf 10805813397) (lf 3244303) (lf 10805813397) (lf 10805813397)) (node (lf 101717107957911) (lf 10200743953) (lf 101717107957911) (lf 101717107957911)) (lf 14966989007) (lf 15638257893))) (node (node (node (lf 1597587) (lf 16040943791) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3227973) (lf 125905692598437) (lf 125905692598437)) (node (lf 11658900734477227884572) (lf 12482838586) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 52232909905995)) (node (node (lf 1319057) (lf 70926621024313) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 3457387) (lf 129205167038635) (lf 129205167038635)) (lf 1153025970829394080) (lf 140202833862875)) (node (node (lf 84626873552489231146975240) (lf 70927023808609) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1450157) (lf 14630821978) (lf 1450157) (lf 1450157)) (lf 120410416455883) (lf 13134568224772871192612)) (node (node (lf 10805829787) (lf 3522845) (lf 10805829787) (lf 10805829787)) (node (lf 31339772715033) (lf 15033171985) (lf 31339772715033) (lf 31339772715033)) (lf 15101206735) (lf 59930565173291))) (node (node (node (lf 581639) (lf 16040960209) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 3490127) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100905971869) (lf 16643981384) (lf 139100905971869) (lf 139100905971869)) (lf 990912328639266970)) (node (node (lf 12013723795) (lf 8523833451) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 3252619) (lf 7315267629) (lf 7315267629)) (lf 15235342531) (lf 6510338141)) (node (node (lf 50031738724379) (lf 2105597) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 1105937) (lf 12550856883) (lf 12550856883)) (lf 5167996997) (lf 1892455)) (node (node (lf 123705863954589) (lf 3375401) (lf 123705863954589) (lf 123705863954589)) (node (lf 101717107875993) (lf 100065759117336) (lf 101717107875993) (lf 101717107875993)) (lf 1728659) (lf 131407411962027))) (node (node (node (lf 1286289) (lf 15638077617) (lf 1286289) (lf 1286289)) (node (lf 8486322024707362447494) (lf 3391835) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12819292335) (lf 138553095848026) (lf 12819292335) (lf 12819292335)) (lf 68725718556701)) (node (node (lf 99516339626131) (lf 139104127525053) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 3539325) (lf 1433647) (lf 1433647)) (lf 1026932878448541828) (lf 1153045214564843680)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 14630469639) (lf 103916265447573) (lf 103916265447573)) (lf 15906480325) (lf 9076870068535266394278)) (node (node (lf 6644097059) (lf 3375413) (lf 6644097059) (lf 6644097059)) (node (lf 34638710399003) (lf 116559507521576) (lf 34638710399003) (lf 34638710399003)) (lf 120960574963908) (lf 68726792429613)))) (node (node (node (node (lf 548871) (lf 69826438324327) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 3277117) (lf 55528894308389) (lf 55528894308389)) (node (lf 855787295844155546) (lf 139650057355316) (lf 855787295844155546) (lf 855787295844155546)) (lf 8120967241)) (node (node (lf 1433735) (lf 135255098540210) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 3424613) (lf 58827831877675) (lf 58827831877675)) (node (lf 12819243169) (lf 138555109113976) (lf 12819243169) (lf 12819243169)) (lf 9298154428528259072156)) (node (node (lf 12282175639) (lf 141304358756543) (lf 12282175639) (lf 12282175639)) (node (lf 16040583343) (lf 11275378728) (lf 16040583343) (lf 16040583343)) (lf 7047028745) (lf 15772442819)) (node (node (lf 14832345237) (lf 3178773) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 12080021521) (lf 105015642742935) (lf 105015642742935)) (lf 16040714443) (lf 15638257833))) (node (node (node (lf 73733) (lf 17114718415) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 3375433) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091067) (lf 125356808634426) (lf 16980091067) (lf 16980091067)) (lf 104576584825608357357895706)) (node (node (lf 1543675923) (lf 136905775456441) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 3342701) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 15101321375)) (node (node (lf 88520954912905) (lf 141304359002337) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 15301910628) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 128108474425509)) (node (node (lf 10671579287) (lf 3359011) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 15435874321) (lf 66524279119913) (lf 66524279119913)) (lf 6107603027) (lf 58830516477995))) (node (node (node (lf 1630343) (lf 16040927409) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 3195219) (lf 100616656707747) (lf 100616656707747)) (node (lf 34638576148511) (lf 123159530176596) (lf 34638576148511) (lf 34638576148511)) (lf 53332555817037)) (node (node (lf 1220629) (lf 8255266875) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 3449251) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530505150531) (lf 106390194929471084095471648)) (node (node (lf 10404368998033204142098) (lf 17249018081) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 11274616839) (lf 12550824083) (lf 12550824083)) (lf 6241755205) (lf 56631493189671)) (node (node (lf 10805813401) (lf 3506473) (lf 10805813401) (lf 10805813401)) (node (lf 12416622745) (lf 119856968712216) (lf 12416622745) (lf 12416622745)) (lf 6241820755) (lf 1071986469458690218))) (node (node (node (lf 1679517) (lf 1153052362329948336) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582308) (lf 3277149) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 17114325151) (lf 128657893703776) (lf 17114325151) (lf 17114325151)) (lf 139103322218715)) (node (node (lf 117108525703317) (lf 1153060608667254972) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 3441023) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 7181475939)) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 15301640199) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465227) (lf 9076870067985174806694)) (node (node (lf 11476967587) (lf 3506485) (lf 11476967587) (lf 11476967587)) (node (lf 94905178124558541550665770) (lf 126455112319016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 990909030104334484) (lf 16980484331)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438324271) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 3277119) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504365) (lf 119858981978166) (lf 33539064504365) (lf 33539064504365)) (lf 1549291054011318296)) (node (node (lf 1695919) (lf 16712130743) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 3359079) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12685090977) (lf 69825498701903)) (node (node (lf 12282224791) (lf 1153061708850118878) (lf 12282224791) (lf 12282224791)) (node (lf 1369121227842879504) (lf 12214902838) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 50032947060803) (lf 59930430972003)) (node (node (lf 4228128799) (lf 3211543) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651925142) (lf 12482723857) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8781650092566125297862) (lf 136904835899561))) (node (node (node (lf 1122437) (lf 131407411994799) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3195211) (lf 1368103) (lf 1368103)) (node (lf 139100906021037) (lf 138550948364346) (lf 139100906021037) (lf 139100906021037)) (lf 122610379350219)) (node (node (lf 1812127763) (lf 140754200477880) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 3342703) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 17114587355)) (node (node (lf 828750302635278484) (lf 17249067257) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691405347) (lf 15704563818) (lf 3691405347) (lf 3691405347)) (lf 129207314768067) (lf 130307766132901)) (node (node (lf 14966579351) (lf 3178789) (lf 14966579351) (lf 14966579351)) (node (lf 11511308765289616048152) (lf 16643981329) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6107586579) (lf 109412288176133265261412394))) (node (node (node (lf 684626317392527492) (lf 17248919785) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875314855) (lf 3375445) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672815) (lf 136353669906516) (lf 69823216672815) (lf 69823216672815)) (lf 68725718605909)) (node (node (lf 29139004497941) (lf 70926889492541) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 3187075) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 141302345490641)) (node (node (lf 102814874558611) (lf 3195139) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 12214255623) (lf 33538661834773) (lf 33538661834773)) (lf 14027432139) (lf 13208364209916567142438)) (node (node (lf 8264866511433774596240) (lf 3244331) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136901614280857) (lf 128653061865496) (lf 136901614280857) (lf 136901614280857)) (lf 51132995624981) (lf 1071985919098699946))) (node (node (node (lf 385041) (lf 1007699) (lf 385041) (lf 385041)) (node (lf 89464347826477860678565896) (lf 3318163) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551866543) (lf 126459138850916) (lf 140200551866543) (lf 140200551866543)) (lf 121510733455517)) (node (node (lf 7822122132367603810436) (lf 70927023726655) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 3178881) (lf 4228243495) (lf 4228243495)) (lf 12027736542807803314182) (lf 6913024067)) (node (node (lf 4093878293) (lf 3178765) (lf 4093878293) (lf 4093878293)) (node (lf 34638441930791) (lf 15704342535) (lf 34638441930791) (lf 34638441930791)) (lf 6375989323) (lf 57731273498665)) (node (node (lf 12013854883) (lf 3424567) (lf 12013854883) (lf 12013854883)) (node (lf 105016045559987) (lf 139649252048936) (lf 105016045559987) (lf 105016045559987)) (lf 135254830104774) (lf 130307900350637)))) (node (node (node (node (lf 1204359) (lf 13503584176538449985582) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3391811) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860061) (lf 128655075131446) (lf 68723570860061) (lf 68723570860061)) (lf 52233044189259)) (node (node (lf 270353) (lf 2023655) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 3539303) (lf 102816082665643) (lf 102816082665643)) (lf 12416589985) (lf 12913153249393756454942)) (node (node (lf 1677910025) (lf 1148553160883421374) (lf 1677910025) (lf 1677910025)) (node (lf 11879702697) (lf 1089608) (lf 11879702697) (lf 11879702697)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 6375596059) (lf 3162395) (lf 6375596059) (lf 6375596059)) (node (lf 1515577) (lf 14227767313) (lf 1515577) (lf 1515577)) (lf 12396576851988690042896) (lf 61030211084387))) (node (node (node (lf 1105927) (lf 140203773452463) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 3342667) (lf 56628003282983) (lf 56628003282983)) (node (lf 16980091061) (lf 15033172040) (lf 16980091061) (lf 16980091061)) (lf 999920078253867210)) (node (node (lf 10134659219) (lf 8523849851) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 3424627) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 17114587343)) (node (node (lf 1269787) (lf 17249050873) (lf 1269787) (lf 1269787)) (node (lf 12282405043) (lf 16912523388) (lf 12282405043) (lf 12282405043)) (lf 1053962173263995074) (lf 1062977070778040484)) (node (node (lf 53328528793625) (lf 3211559) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297269) (lf 17046683665) (lf 136901614297269) (lf 136901614297269)) (lf 14295916739) (lf 131407546245291))) (node (node (node (lf 630801) (lf 17248919729) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 3490133) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819325111) (lf 125358956118106) (lf 12819325111) (lf 12819325111)) (lf 68725987057749)) (node (node (lf 83418980840616371656237060) (lf 14020102025499227422780) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12684992677) (lf 3416479) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 1153045214564942032)) (node (node (lf 120407194820755) (lf 3293443) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363446580124630417428) (lf 589831) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 3422855203) (lf 3178801) (lf 3422855203) (lf 3422855203)) (node (lf 136901614182553) (lf 98967321215016) (lf 136901614182553) (lf 136901614182553)) (lf 5704818709) (lf 59930565189677))) (node (node (node (lf 647175) (lf 679987) (lf 647175) (lf 647175)) (node (lf 128104447385737) (lf 3490145) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371806279240076607646) (lf 139653278580836) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139103322218709)) (node (node (lf 30238650343447) (lf 14093889002893577404478) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 1089543) (lf 11879702695) (lf 11879702695)) (lf 15503843527) (lf 106993846205060452603936802)) (node (node (lf 10805813403) (lf 3293453) (lf 10805813403) (lf 10805813403)) (node (lf 11437233557518980268054) (lf 16912449543) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449862223) (lf 66527500738633)) (node (node (lf 8338730055520019054755) (lf 3211577) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399648923) (lf 116560312827956) (lf 103916399648923) (lf 103916399648923)) (lf 135254830006422) (lf 15906676941))))) (node (node (node (node (node (lf 548869) (lf 139104127590573) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 3506491) (lf 55528894275619) (lf 55528894275619)) (node (lf 102816351084699) (lf 128654940913716) (lf 102816351084699) (lf 102816351084699)) (lf 8120868937)) (node (node (lf 1433745) (lf 1859795) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 3342691) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819308721) (lf 136355146301546) (lf 12819308721) (lf 12819308721)) (lf 139103053717661)) (node (node (lf 10268893331) (lf 141304358953151) (lf 10268893331) (lf 10268893331)) (node (lf 16040452267) (lf 10200743941) (lf 16040452267) (lf 16040452267)) (lf 4899528713) (lf 15772475619)) (node (node (lf 12684894365) (lf 3260687) (lf 12684894365) (lf 12684894365)) (node (lf 135802505339063) (lf 10201735192) (lf 135802505339063) (lf 135802505339063)) (lf 16040730831) (lf 136904835916005))) (node (node (node (lf 1597603) (lf 17114718439) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 3342661) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685107381) (lf 116560715481146) (lf 12685107381) (lf 12685107381)) (lf 52232909905947)) (node (node (lf 1450129) (lf 8658034745) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 3539307) (lf 102816082649251) (lf 102816082649251)) (lf 1153025970560958624) (lf 123710025195679)) (node (node (lf 88520954929301) (lf 70926889590881) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450153) (lf 15033171973) (lf 1450153) (lf 1450153)) (lf 129206509478091) (lf 13134568226422339960868)) (node (node (lf 10805829783) (lf 3178785) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136297) (lf 15033573472) (lf 66524279136297) (lf 66524279136297)) (lf 15101206733) (lf 59930564976683))) (node (node (node (lf 1122439) (lf 16040960177) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 3178833) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298010295745849426076) (lf 16912449608) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 999919527894007962)) (node (node (lf 12013756563) (lf 8523833435) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 3375481) (lf 4094009381) (lf 4094009381)) (lf 8338874188302428700867) (lf 6510338129)) (node (node (lf 50031738740763) (lf 17249050849) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388643) (lf 1187975) (lf 12282388643) (lf 12282388643)) (lf 6241755211) (lf 61029942616163)) (node (node (lf 10805829785) (lf 3408169) (lf 10805829785) (lf 10805829785)) (node (lf 136901614297257) (lf 102264782405656) (lf 136901614297257) (lf 136901614297257)) (lf 14698569923) (lf 131407411765419))) (node (node (node (lf 1417361) (lf 1153052362330144976) (lf 1417361) (lf 1417361)) (node (lf 8486322024707295297670) (lf 3440987) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 139652607492186) (lf 12819292319) (lf 12819292319)) (lf 105180088500219139439820828)) (node (node (lf 117108525670547) (lf 140754468831452) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 3359103) (lf 3288719403) (lf 3288719403)) (lf 1026937276495052932) (lf 1153045214430625952)) (node (node (lf 981886983952629915) (lf 3482023) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996881045) (lf 14630838362) (lf 103915996881045) (lf 103915996881045)) (lf 15906611405) (lf 8781695141208057757862)) (node (node (lf 6644129827) (lf 3391797) (lf 6644129827) (lf 6644129827)) (node (lf 34638576115755) (lf 119858042454056) (lf 34638576115755) (lf 34638576115755)) (lf 990909030104334484) (lf 13429720636300764741676)))) (node (node (node (node (lf 286739) (lf 61030076833871) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 3309885) (lf 55528894341157) (lf 55528894341157)) (node (lf 846779546229620890) (lf 102266795671606) (lf 846779546229620890) (lf 846779546229620890)) (lf 6510157849)) (node (node (lf 1695879) (lf 17114800375) (lf 1695879) (lf 1695879)) (node (lf 58827026554915) (lf 3457381) (lf 58827026554915) (lf 58827026554915)) (node (lf 17248542897) (lf 139654620758136) (lf 17248542897) (lf 17248542897)) (lf 9298167940976408625308)) (node (node (lf 100615985488019) (lf 140204310388927) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 12080021509) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754491495030974873608) (lf 15772442787)) (node (node (lf 14832607389) (lf 3195157) (lf 14832607389) (lf 14832607389)) (node (lf 135802505322663) (lf 12080783412) (lf 135802505322663) (lf 135802505322663)) (lf 14966972615) (lf 136904835915945))) (node (node (node (lf 172037) (lf 17114718383) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 3424585) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399665325) (lf 126456320278586) (lf 103916399665325) (lf 103916399665325)) (lf 104576584816600607743361050)) (node (node (lf 1812111379) (lf 141303956185273) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 3211631) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 140202833862863)) (node (node (lf 101715631349909) (lf 17249067261) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 15435874309) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 130307497681093)) (node (node (lf 12819095707) (lf 3391779) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119897) (lf 15436226662) (lf 66524279119897) (lf 66524279119897)) (lf 5704933443) (lf 109412288176133265261609034))) (node (node (node (lf 40134926082057) (lf 17248936145) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 3227987) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705591) (lf 125358553464916) (lf 69823216705591) (lf 69823216705591)) (lf 68725987057755)) (node (node (lf 29138736029715) (lf 8255135803) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 3473785) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 123710025212113)) (node (node (lf 87421711769747) (lf 2105569) (lf 87421711769747) (lf 87421711769747)) (node (lf 6863008549520194945170) (lf 11275395112) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315497029) (lf 13208364209916567371846)) (node (node (lf 123705863938201) (lf 3522857) (lf 123705863938201) (lf 123705863938201)) (node (lf 16711622837) (lf 123155503644696) (lf 16711622837) (lf 16711622837)) (lf 5704933445) (lf 8781713157805590528170))) (node (node (node (lf 1679533) (lf 1153052362061512880) (lf 1679533) (lf 1679533)) (node (lf 89464347790445215167578120) (lf 3342685) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 105015911309487) (lf 136354475212896) (lf 105015911309487) (lf 105015911309487)) (lf 123709890977949)) (node (node (lf 117110136316053) (lf 139104060407996) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 3473791) (lf 3154468903) (lf 3154468903)) (lf 56629748359235) (lf 6778806339)) (node (node (lf 6241361947) (lf 3211529) (lf 6241361947) (lf 6241361947)) (node (lf 846776247694688404) (lf 15301927012) (lf 846776247694688404) (lf 846776247694688404)) (lf 6376005711) (lf 1908841)) (node (node (lf 12013838499) (lf 3522869) (lf 12013838499) (lf 12013838499)) (node (lf 94905178124558541550665754) (lf 128654135607336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 120960574849172) (lf 15906726093)))) (node (node (node (node (lf 1204357) (lf 69826438291535) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3309887) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504349) (lf 123157516910646) (lf 33539064504349) (lf 33539064504349)) (lf 1549304248150851608)) (node (node (lf 927837191354318982) (lf 17114783975) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 3408231) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 17248526521) (lf 69825498701855)) (node (node (lf 6715326495144419672198) (lf 1153061708850118846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702701) (lf 12482723845) (lf 11879702701) (lf 11879702701)) (lf 58829040083011) (lf 59930162520133)) (node (node (lf 6375612447) (lf 3227927) (lf 6375612447) (lf 6375612447)) (node (lf 9076626847213796245654) (lf 12483436602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1712209) (lf 16712016041))) (node (node (node (lf 1220741) (lf 140203773485263) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 3244363) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100906021021) (lf 139650460008506) (lf 139100906021021) (lf 139100906021021)) (lf 122610379350171)) (node (node (lf 5570224147) (lf 136905708339384) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 3482023) (lf 1417261) (lf 1417261)) (lf 5570650179) (lf 14967070879)) (node (node (lf 828746454143238280) (lf 17249067233) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691405331) (lf 16643981317) (lf 3691405331) (lf 3691405331)) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 14966841503) (lf 3195173) (lf 14966841503) (lf 14966841503)) (node (lf 12416639157) (lf 16644186232) (lf 12416639157) (lf 12416639157)) (lf 12470404363979179180050) (lf 109412288167125515646877738))) (node (node (node (lf 756683911430455428) (lf 15906709713) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100617059360931) (lf 3391829) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672799) (lf 138552693194836) (lf 69823216672799) (lf 69823216672799)) (lf 51133398294557)) (node (node (lf 46732801155093) (lf 68726792364093) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 3219847) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 123710025113761)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 12214919222) (lf 33538930286629) (lf 33538930286629)) (lf 13758980293) (lf 13208364209366475784230)) (node (node (lf 1335331) (lf 3260715) (lf 1335331) (lf 1335331)) (node (lf 12416524441) (lf 136349643374616) (lf 12416524441) (lf 12416524441)) (lf 46734814781461) (lf 1941613))) (node (node (node (lf 647185) (lf 1007667) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 3342687) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866527) (lf 128658162139236) (lf 140200551866527) (lf 140200551866527)) (lf 139103053766861)) (node (node (lf 7822230220957683957892) (lf 70927023595583) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 3211649) (lf 7449468967) (lf 7449468967)) (lf 13893165251) (lf 6913024035)) (node (node (lf 6241361941) (lf 3195149) (lf 6241361941) (lf 6241361941)) (node (lf 34638307581975) (lf 15704580202) (lf 34638307581975) (lf 34638307581975)) (lf 7449731147) (lf 66527500755017)) (node (node (lf 15235080355) (lf 3473719) (lf 15235080355) (lf 15235080355)) (node (lf 105016045559979) (lf 100067638165556) (lf 105016045559979) (lf 105016045559979)) (lf 122059885166742) (lf 139104127639757)))) (node (node (node (node (lf 1335431) (lf 16040943847) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3424579) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570810925) (lf 136351656640566) (lf 68723570810925) (lf 68723570810925)) (lf 52233044189211)) (node (node (lf 401425) (lf 16577781943) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 3359083) (lf 129204361732267) (lf 129204361732267)) (lf 855787295642878112) (lf 12913288357932668928030)) (node (node (lf 3825410071) (lf 2105473) (lf 3825410071) (lf 3825410071)) (node (lf 1450159) (lf 14227767301) (lf 1450159) (lf 1450159)) (lf 12175256455500821782594) (lf 13134568226422340206660)) (node (node (lf 4228112407) (lf 3195163) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813353) (lf 14228267092) (lf 31339772813353) (lf 31339772813353)) (lf 12396644407632502292496) (lf 61030211084363))) (node (node (node (lf 73735) (lf 9372022478413690945710) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 3457357) (lf 56628540153895) (lf 56628540153895)) (node (lf 16980091053) (lf 15301640264) (lf 16980091053) (lf 16980091053)) (lf 8191345281055680184474)) (node (node (lf 10403094675) (lf 8389615723) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 3473779) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 17114587295)) (node (node (lf 32437673631771) (lf 141304224751841) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550840499) (lf 17046683653) (lf 12550840499) (lf 12550840499)) (lf 1053962173398212802) (lf 1044961022799544484)) (node (node (lf 53328528777241) (lf 3227943) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416639145) (lf 17046839422) (lf 12416639145) (lf 12416639145)) (lf 14295916691) (lf 130307900334283))) (node (node (node (lf 368669) (lf 15906513073) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 3178841) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819325103) (lf 126458467762266) (lf 12819325103) (lf 12819325103)) (lf 68725987057741)) (node (node (lf 86321931657363) (lf 14020088513050138345532) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 3441021) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 1013431976714698912)) (node (node (lf 120409073901723) (lf 3326211) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 1105992) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 6644080675) (lf 3211569) (lf 6644080675) (lf 6644080675)) (node (lf 9150418326558640242840) (lf 100066832859176) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 12544200348022960848916) (lf 68726792478797))) (node (node (node (lf 385055) (lf 1666398938913718322) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 3514795) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12819341497) (lf 128658296356966) (lf 12819341497) (lf 12819341497)) (lf 123709890928797)) (node (node (lf 30238650327059) (lf 14093889002893577273406) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819243183) (lf 1106053) (lf 12819243183) (lf 12819243183)) (lf 1035941177349128326) (lf 15504023779)) (node (node (lf 10537361557) (lf 3326221) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835849238) (lf 16912539772) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 100949364644900102929465414) (lf 66527500738601)) (node (node (lf 1351717) (lf 3277113) (lf 1351717) (lf 1351717)) (node (lf 103916399583387) (lf 119858847760436) (lf 103916399583387) (lf 103916399583387)) (lf 1108007568218308758) (lf 15906676909))))) (node (node (node (node (node (lf 155655) (lf 9298226494919463764140) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 3522875) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295844221098) (lf 136351522422836) (lf 855787295844221098) (lf 855787295844221098)) (lf 5704851481)) (node (node (lf 1695889) (lf 1859763) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 3375461) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12819308705) (lf 138554169589866) (lf 12819308705) (lf 12819308705)) (lf 8265136760400524181660)) (node (node (lf 100615985504407) (lf 141304358887647) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 10201636888) (lf 12819226791) (lf 12819226791)) (lf 7047028805) (lf 15504007363)) (node (node (lf 14832378013) (lf 3293455) (lf 14832378013) (lf 14832378013)) (node (lf 101717107859607) (lf 11274616849) (lf 101717107859607) (lf 101717107859607)) (lf 13893198023) (lf 128108608659625))) (node (node (node (lf 873787397950718084) (lf 16040911055) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3211591) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685107373) (lf 119859250413626) (lf 12685107373) (lf 12685107373)) (lf 104576584825608357357961290)) (node (node (lf 1712273) (lf 1693423836756508728) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 3178861) (lf 129204361715875) (lf 129204361715875)) (lf 1153024871049330848) (lf 15101321423)) (node (node (lf 101715094462613) (lf 1729453183732744288) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 15033475168) (lf 1466419) (lf 1466419)) (lf 120410282221763) (lf 130307766132963)) (node (node (lf 12819112095) (lf 3211553) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136281) (lf 15301640209) (lf 66524279136281) (lf 66524279136281)) (lf 1008921229322190992) (lf 61030076801099))) (node (node (node (lf 1237127) (lf 17248936169) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 3211601) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 17046683720) (lf 1564735) (lf 1564735)) (lf 1810525)) (node (node (lf 14161240211) (lf 8523833403) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 3408249) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 6510321745)) (node (node (lf 50031738707987) (lf 17249018081) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 10200743943) (lf 12282388627) (lf 12282388627)) (lf 7315497035) (lf 61029942616103)) (node (node (lf 123705863954585) (lf 3424553) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297241) (lf 10201137176) (lf 136901614297241) (lf 136901614297241)) (lf 14698569875) (lf 129207851638955))) (node (node (node (lf 1679505) (lf 1153052362330144944) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 3490139) (lf 1384489) (lf 1384489)) (node (lf 17114325175) (lf 125359358771296) (lf 17114325175) (lf 17114325175)) (lf 123709890978005)) (node (node (lf 117110136283283) (lf 140754468831420) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 3383707) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 1859683)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 15033171975) (lf 846777897163571364) (lf 846777897163571364)) (lf 8707854109071898132676) (lf 9076843046387410583718)) (node (node (lf 87650737709102135901454371) (lf 3424565) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576115739) (lf 123156577386536) (lf 34638576115739) (lf 34638576115739)) (lf 120960574963860) (lf 13429788191944845393964)))) (node (node (node (node (lf 548883) (lf 61030076833839) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 3162431) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855786745484361882) (lf 12214403126) (lf 855786745484361882) (lf 855786745484361882)) (lf 8120967193)) (node (node (lf 1433759) (lf 16712130791) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 3506533) (lf 58827831894059) (lf 58827831894059)) (node (lf 17248542881) (lf 139654889193596) (lf 17248542881) (lf 17248542881)) (lf 1826911)) (node (node (lf 10671546515) (lf 140204310257855) (lf 10671546515) (lf 10671546515)) (node (lf 1450033) (lf 12080685108) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 8634112179769926238370)) (node (node (lf 8117414157133615939732) (lf 3227925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7010591510958326464662) (lf 12214255633) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040714439) (lf 16712016101))) (node (node (node (lf 303109) (lf 140203773485287) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 3457353) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665309) (lf 128655343566906) (lf 103916399665309) (lf 103916399665309)) (lf 104576584825607806998102042)) (node (node (lf 3422724115) (lf 140754200477928) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 3285391) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 140202833862815)) (node (node (lf 6789122479188201341064) (lf 17249067257) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 15436128358) (lf 3557187603) (lf 3557187603)) (lf 129206509461699) (lf 125909316706469)) (node (node (lf 14966579355) (lf 3424547) (lf 14966579355) (lf 14966579355)) (node (lf 66524279021593) (lf 15704342545) (lf 66524279021593) (lf 66524279021593)) (lf 5704933395) (lf 109412288176133265261609002))) (node (node (node (lf 79790579942186610048679940) (lf 17248936113) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 3277139) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705583) (lf 126458065109076) (lf 69823216705583) (lf 69823216705583)) (lf 53332555816989)) (node (node (lf 29139004465171) (lf 2072701) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 3506553) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 141302345490653)) (node (node (lf 102815008792731) (lf 3162371) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 12080021511) (lf 1482805) (lf 1482805)) (lf 7315628109) (lf 13208364209916567371814)) (node (node (lf 15100813469) (lf 3162411) (lf 15100813469) (lf 15100813469)) (node (lf 101716973658265) (lf 125354526933016) (lf 101716973658265) (lf 101716973658265)) (lf 5704933397) (lf 1071986469458493610))) (node (node (node (lf 918828892453732484) (lf 1153051262549885104) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826474012186542088) (lf 3211615) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 105015911309471) (lf 138553498501216) (lf 105015911309471) (lf 105015911309471)) (lf 121510733455565)) (node (node (lf 117110136348821) (lf 1153060608667254972) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 3506559) (lf 4228243499) (lf 4228243499)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 2214830101) (lf 3227913) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 15435874311) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449747535) (lf 66527500755045)) (node (node (lf 15235063971) (lf 3359031) (lf 15235063971) (lf 15235063971)) (node (lf 94905178115550791936065562) (lf 136350717116456) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14966907031) (lf 15906726061)))) (node (node (node (node (lf 1335429) (lf 69826438291503) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3350935) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860085) (lf 125356540198966) (lf 68723570860085) (lf 68723570860085)) (lf 1794139)) (node (node (lf 1187857) (lf 2089207) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609451) (lf 3424615) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12685025441) (lf 69825364451407)) (node (node (lf 1253401) (lf 1153061708849987774) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 12483338298) (lf 11879702701) (lf 11879702701)) (lf 58829979623499) (lf 59930162520101)) (node (node (lf 2080595991) (lf 3277079) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651826838) (lf 589841) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53331750412365) (lf 1117020816129425576))) (node (node (node (lf 1351813) (lf 140203773485231) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 3260747) (lf 56627600613411) (lf 56627600613411)) (node (lf 12685058221) (lf 14227767368) (lf 12685058221) (lf 12685058221)) (lf 121510733373595)) (node (node (lf 3422773267) (lf 1153058410315186360) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 3359091) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 828750302635278472) (lf 2105599) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840803) (lf 16644087928) (lf 3959840803) (lf 3959840803)) (lf 1053955576194228418) (lf 130307497435301)) (node (node (lf 8191210140627843104918) (lf 3227941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 16912449553) (lf 101717107974313) (lf 101717107974313)) (lf 1745107) (lf 109412288176132714901618730))) (node (node (node (lf 237585) (lf 15906709681) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 3424597) (lf 127005338427555) (lf 127005338427555)) (node (lf 11732412989545260630046) (lf 139652204838996) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 68725718605901)) (node (node (lf 46732801187861) (lf 14020102025499227553884) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 3375485) (lf 12685025453) (lf 12685025453)) (lf 97926681115941660810297348) (lf 141302345490593)) (node (node (lf 120409073885339) (lf 3227907) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782372) (lf 12482723847) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 128108608643271)) (node (node (lf 2617548835) (lf 3309867) (lf 2617548835) (lf 2617548835)) (node (lf 16711622825) (lf 138548666662936) (lf 16711622825) (lf 16711622825)) (lf 6241820741) (lf 68726792478821))) (node (node (node (lf 253959) (lf 811091) (lf 253959) (lf 253959)) (node (lf 128104447402121) (lf 3375457) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551833775) (lf 136354743648356) (lf 140200551833775) (lf 140200551833775)) (lf 139103053766813)) (node (node (lf 1237015) (lf 69826438225983) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 57349) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 7181459523)) (node (node (lf 6241624093) (lf 3244301) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835947558) (lf 16643981319) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989319) (lf 66527500754985)) (node (node (lf 12013887651) (lf 3522871) (lf 12013887651) (lf 12013887651)) (node (lf 105016045559963) (lf 102266661453876) (lf 105016045559963) (lf 105016045559963)) (lf 135254830104726) (lf 139104127639725)))) (node (node (node (node (lf 1597575) (lf 17114718443) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 3457347) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810909) (lf 138550679928886) (lf 68723570810909) (lf 68723570810909)) (lf 51133398278219)) (node (node (lf 663569) (lf 2023607) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 3391851) (lf 102815948431523) (lf 102815948431523)) (lf 1153025970829459632) (lf 15101321435)) (node (node (lf 2214797333) (lf 70927023841401) (lf 2214797333) (lf 2214797333)) (node (lf 11879686313) (lf 14228168788) (lf 11879686313) (lf 11879686313)) (lf 12175328513094859710530) (lf 13134568226422340206628)) (node (node (lf 6375596055) (lf 3244315) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813337) (lf 14630469649) (lf 31339772813337) (lf 31339772813337)) (lf 123709085573325) (lf 61030211084331))) (node (node (node (lf 188423) (lf 16040960233) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 3490125) (lf 56628540137507) (lf 56628540137507)) (node (lf 16980091037) (lf 15435874376) (lf 16980091037) (lf 16980091037)) (lf 999920078253867162)) (node (node (lf 14161191059) (lf 8389615707) (lf 14161191059) (lf 14161191059)) (node (lf 3288703013) (lf 3506547) (lf 3288703013) (lf 3288703013)) (lf 15235326147) (lf 9371954918371161129118)) (node (node (lf 50029859676187) (lf 17249050873) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148170915) (lf 17046741118) (lf 12148170915) (lf 12148170915)) (lf 1679437) (lf 1062975421309026468)) (node (node (lf 10625473221738958618640) (lf 3309863) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12416639129) (lf 92369177608216) (lf 12416639129) (lf 12416639129)) (lf 1794259) (lf 130307900334251))) (node (node (node (lf 630813) (lf 17248886993) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 3342681) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819325087) (lf 128657491050586) (lf 12819325087) (lf 12819325087)) (lf 68725987057693)) (node (node (lf 99516071190675) (lf 141304224653533) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 3473789) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 1153045214564941984)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608667668) (lf 14227767303) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 135805189808295)) (node (node (lf 2886000675) (lf 3244337) (lf 2886000675) (lf 2886000675)) (node (lf 1531963) (lf 102265856147496) (lf 1531963) (lf 1531963)) (lf 121510330785989) (lf 68726792478765))) (node (node (node (lf 647199) (lf 2023651) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 3195235) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819341489) (lf 136354877866086) (lf 12819341489) (lf 12819341489)) (lf 139103322218701)) (node (node (lf 10256524826167014998022) (lf 14093884496544365527102) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040468655) (lf 139269) (lf 16040468655) (lf 16040468655)) (lf 4899528773) (lf 15772459235)) (node (node (lf 12684861595) (lf 3162383) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579116744491030) (lf 17046683655) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027448523) (lf 57731139051561)) (node (node (lf 24741763391523) (lf 3359035) (lf 24741763391523) (lf 24741763391523)) (node (lf 105015911276715) (lf 123157382692916) (lf 105015911276715) (lf 105015911276715)) (lf 6510256201) (lf 16980484301))))) (node (node (node (node (node (lf 286727) (lf 1957999) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 3178813) (lf 55528357437477) (lf 55528357437477)) (node (lf 855787295844221082) (lf 138550545711156) (lf 855787295844221082) (lf 855787295844221082)) (lf 8120868889)) (node (node (lf 1302663) (lf 1728691) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 3391845) (lf 1400875) (lf 1400875)) (node (lf 17248542905) (lf 139653681234026) (lf 17248542905) (lf 17248542905)) (lf 9298167940976811278492)) (node (node (lf 10671562903) (lf 141304358887615) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 11274616837) (lf 16040452263) (lf 16040452263)) (lf 4899512329) (lf 15504007331)) (node (node (lf 12684861589) (lf 3326223) (lf 12684861589) (lf 12684861589)) (node (lf 135802102669479) (lf 11275477032) (lf 135802102669479) (lf 135802102669479)) (lf 14966972619) (lf 16712016103))) (node (node (node (lf 1089541) (lf 16040911023) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 3227975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685107357) (lf 123157785346106) (lf 12685107357) (lf 12685107357)) (lf 104576584825608357357961242)) (node (node (lf 1204243) (lf 141303956300009) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 3309933) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 17114603743)) (node (node (lf 88520954929289) (lf 17249067261) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421747) (lf 15301640197) (lf 3691421747) (lf 3691421747)) (lf 129206375243971) (lf 128108474425541)) (node (node (lf 14966595743) (lf 3277089) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 15302008932) (lf 31339638497305) (lf 31339638497305)) (lf 1728595) (lf 61030076801067))) (node (node (node (lf 1368199) (lf 16040927441) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 3162451) (lf 96218610196643) (lf 96218610196643)) (node (lf 34638576148527) (lf 119860995244116) (lf 34638576148527) (lf 34638576148527)) (lf 53332555817045)) (node (node (lf 7748434236364146507923) (lf 8255266907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315365933) (lf 3424633) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 6510321697)) (node (node (lf 10404224882845128286226) (lf 2105593) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 10201653272) (lf 12550824099) (lf 12550824099)) (lf 7315529805) (lf 61029808365607)) (node (node (lf 15100813471) (lf 3457321) (lf 15100813471) (lf 15100813471)) (node (lf 12416622761) (lf 116558433779736) (lf 12416622761) (lf 12416622761)) (lf 1744981) (lf 1071986469458690250))) (node (node (node (lf 1417373) (lf 1071986469257216176) (lf 1417373) (lf 1417373)) (node (lf 89462576903014139050622984) (lf 3178845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 17114325167) (lf 126458870415456) (lf 17114325167) (lf 17114325167)) (lf 123709890977997)) (node (node (lf 99516339658901) (lf 140754468700348) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 3408255) (lf 4228259887) (lf 4228259887)) (lf 1026937276964839556) (lf 6913040483)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 15033491552) (lf 846777897163571348) (lf 846777897163571348)) (lf 1695823) (lf 9076870068535266164902)) (node (node (lf 11208532131) (lf 3473717) (lf 11208532131) (lf 11208532131)) (node (lf 34638576050203) (lf 125355600674856) (lf 34638576050203) (lf 34638576050203)) (lf 117112082825364) (lf 15906726117)))) (node (node (node (node (lf 548899) (lf 69826438324303) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 3211583) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 116560447045686) (lf 1548349) (lf 1548349)) (lf 8120770585)) (node (node (lf 1695903) (lf 2040055) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 3539301) (lf 58827831861283) (lf 58827831861283)) (lf 12685090993) (lf 69825498701915)) (node (node (lf 12282159251) (lf 140203773386943) (lf 12282159251) (lf 12282159251)) (node (lf 26941189365801) (lf 12214255621) (lf 26941189365801) (lf 26941189365801)) (lf 58829174317131) (lf 1876069)) (node (node (lf 1302559) (lf 3277077) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 12215001142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040845519) (lf 15638241449))) (node (node (node (lf 565253) (lf 131407411994831) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 3162443) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100906021045) (lf 136351925076026) (lf 139100906021045) (lf 139100906021045)) (lf 122610379350227)) (node (node (lf 5570207763) (lf 1153058410315186360) (lf 5570207763) (lf 5570207763)) (node (lf 1053944578930204834) (lf 3309935) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644342851) (lf 14967070927)) (node (node (lf 720660063086346376) (lf 141304358969569) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959873587) (lf 15704342533) (lf 3959873587) (lf 3959873587)) (lf 129207314800843) (lf 130307766132933)) (node (node (lf 12819095703) (lf 3457315) (lf 12819095703) (lf 12819095703)) (node (lf 11511308765289750265880) (lf 15704662122) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6107586627) (lf 109411845445267746617638954))) (node (node (node (lf 79791760533807327459983364) (lf 16040730801) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 3342675) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705567) (lf 128657088397396) (lf 69823216705567) (lf 69823216705567)) (lf 51133398294605)) (node (node (lf 46732801122323) (lf 70926889492573) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 3539321) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 123710025212065)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 12080701492) (lf 33538661834789) (lf 33538661834789)) (lf 100344827939109294114947140) (lf 13208337187768711561254)) (node (node (lf 15100813465) (lf 3195179) (lf 15100813465) (lf 15100813465)) (node (lf 136901614280873) (lf 126454038577176) (lf 136901614280873) (lf 136901614280873)) (lf 51132995625029) (lf 1062978719843958954))) (node (node (node (lf 253969) (lf 1007715) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582280) (lf 3277151) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551866551) (lf 139653010145376) (lf 140200551866551) (lf 140200551866551)) (lf 139103053766869)) (node (node (lf 6641530511650192507012) (lf 2089087) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 3539327) (lf 7449468971) (lf 7449468971)) (lf 12027628456416746422278) (lf 7181492323)) (node (node (lf 4093911069) (lf 3293449) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 15436144742) (lf 1499191) (lf 1499191)) (lf 5302214727) (lf 57731273498697)) (node (node (lf 11476983971) (lf 3408183) (lf 11476983971) (lf 11476983971)) (node (lf 94905178124557991190806554) (lf 138549740404776) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16577716375) (lf 139104127639781)))) (node (node (node (node (lf 1597573) (lf 13503516619794991923246) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3547567) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860077) (lf 126456051843126) (lf 68723570860077) (lf 68723570860077)) (lf 52233044189267)) (node (node (lf 139273) (lf 17114783927) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 3457383) (lf 96218878664867) (lf 96218878664867)) (lf 17248526497) (lf 69825364451359)) (node (node (lf 13745439023113) (lf 1153061708313116862) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702697) (lf 589829) (lf 11879702697) (lf 11879702697)) (lf 58829979639883) (lf 59930430971973)) (node (node (lf 4228112411) (lf 3490073) (lf 4228112411) (lf 4228112411)) (node (lf 9076653868811560468630) (lf 1187912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53331750395977) (lf 1925227))) (node (node (node (lf 1613957) (lf 140203773452495) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 3293515) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058205) (lf 14630469704) (lf 12685058205) (lf 12685058205)) (lf 122610245001371)) (node (node (lf 5570256915) (lf 140754200363192) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 3391859) (lf 3020251173) (lf 3020251173)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 828750302635262088) (lf 17249067233) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840787) (lf 16912449541) (lf 3959840787) (lf 3959840787)) (lf 1053962173398221003) (lf 1062977070778040516)) (node (node (lf 53328528793629) (lf 3309861) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107974297) (lf 16912621692) (lf 101717107974297) (lf 101717107974297)) (lf 14698586323) (lf 131407546245323))) (node (node (node (lf 368657) (lf 17248919761) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 3473749) (lf 127005875298467) (lf 127005875298467)) (node (lf 11732696719070832476190) (lf 123159932829786) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 14020102025499227553852) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 3391869) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 123709890896033)) (node (node (lf 102815008776339) (lf 3260675) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782356) (lf 12483354682) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 131407277777095)) (node (node (lf 2885984291) (lf 3522861) (lf 2885984291) (lf 2885984291)) (node (lf 16711622809) (lf 139648178307096) (lf 16711622809) (lf 16711622809)) (lf 6241820693) (lf 59930565189709))) (node (node (node (lf 385031) (lf 811059) (lf 385031) (lf 385031)) (node (lf 128105521160357) (lf 3408225) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200551833759) (lf 138553766936676) (lf 140200551833759) (lf 140200551833759)) (lf 123709890928845)) (node (node (lf 30238247673875) (lf 14093889002893577404510) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 1105925) (lf 11879702699) (lf 11879702699)) (lf 15503777987) (lf 7181459491)) (node (node (lf 85837127663781805736280084) (lf 3260685) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835947542) (lf 16644104312) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449731143) (lf 57731273269289)) (node (node (lf 15235113123) (lf 3178809) (lf 15235113123) (lf 15235113123)) (node (lf 103916399648939) (lf 12080185396) (lf 103916399648939) (lf 103916399648939)) (lf 135254024700054) (lf 16980484325)))) (node (node (node (node (lf 1335443) (lf 16040943823) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3195205) (lf 99517413531813) (lf 99517413531813)) (node (lf 11658617006051033448476) (lf 139650191573046) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 51133398278171)) (node (node (lf 1187977) (lf 2039929) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 3441003) (lf 129204227498147) (lf 129204227498147)) (lf 1153025970829459616) (lf 123710025195727)) (node (node (lf 3825410069) (lf 70927023841377) (lf 3825410069) (lf 3825410069)) (node (lf 11879686313) (lf 14630469637) (lf 11879686313) (lf 11879686313)) (lf 12175328519692063703115) (lf 13134550210374361710628)) (node (node (lf 6375858207) (lf 3277083) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136309) (lf 14630920282) (lf 66524279136309) (lf 66524279136309)) (lf 14027448525) (lf 59930565173323))) (node (node (node (lf 319495) (lf 17248936173) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 3359055) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100905971885) (lf 15704342600) (lf 139100905971885) (lf 139100905971885)) (lf 999920078253801626)) (node (node (lf 10403111059) (lf 8389615675) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 3539315) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 1843297)) (node (node (lf 32437539397651) (lf 17249050849) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148170899) (lf 139271) (lf 12148170899) (lf 12148170899)) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 10805829789) (lf 3326247) (lf 10805829789) (lf 10805829789)) (node (lf 16711622839) (lf 98966247473176) (lf 16711622839) (lf 16711622839)) (lf 1728707) (lf 130307900137643))) (node (node (node (lf 9887797121271134814212) (lf 17248886961) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322021408760414342) (lf 3359067) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325179) (lf 136354072559706) (lf 17114325179) (lf 17114325179)) (lf 68725718556749)) (node (node (lf 117108257235091) (lf 141304224522429) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 3506557) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 954875284410613892) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 99517816152213) (lf 14228185172) (lf 99517816152213) (lf 99517816152213)) (lf 14832738501) (lf 9076870068535266394310)) (node (node (lf 3422871587) (lf 3309873) (lf 3422871587) (lf 3422871587)) (node (lf 34638710399019) (lf 11274879016) (lf 34638710399019) (lf 34638710399019)) (lf 121510330671253) (lf 68726792429645))) (node (node (node (lf 9961593105864873607174) (lf 2023635) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 3260771) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12819341473) (lf 138553901154406) (lf 12819341473) (lf 12819341473)) (lf 139103322218653)) (node (node (lf 87421443301523) (lf 141304358953199) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 1089553) (lf 11745452199) (lf 11745452199)) (lf 40136939708425) (lf 15369789635)) (node (node (lf 14832345243) (lf 3211535) (lf 14832345243) (lf 14832345243)) (node (lf 101717107957927) (lf 17046757502) (lf 101717107957927) (lf 101717107957927)) (lf 14027448519) (lf 66527500509225)) (node (node (lf 29139809902627) (lf 3391803) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911276699) (lf 125356405981236) (lf 105015911276699) (lf 105015911276699)) (lf 8120967253) (lf 16980484269))))))
set_option maxRecDepth 524288 in
private def p2457863 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a44608c6f117631b44638c5717462d9c47f89071a0e162431f83f511cd23fe67d88e918d2230463788bb18da231c62b8ba3164a340c658843300da342443f88ff0c72342e2ab88e29a1323a463488c118de22ec6808c6c9a0723a463488bb18da10c4658ccfb11d231a445d8cb118d933ee4748c69118231bc45d8c6d118e315c5d18b67164a19cc33a806d086233ec4408d031a0e342468289149a1333a431982990811341e2398471012534164748c69117631b4460892718dd340e67d834916ce2c941a38025110e22044748c69118e315c45d8c6d118231bc35a852b0c860ffc680c927122933ee4748c69117631b44638c570ce62e8c592867500da10c44608c6f19f610141688cd499f723a463488bb18da231c62b867317462c9433a806d086223046378b6708e611c40498ce919f6240c67fc7ff11c933f6380888899f722ec63688c118de33e64938cf79052244267aca8719e72b645624cef9796034c5fe4ceb86ea1d34666c9f319972acc54b4cc3847a08fc650cca1002132f60fd873c91d332f44748c6e997b33ac6368cbd19860a9c15482a117462d9c59288c3199a315c298852f0a52332c012809300da05741a4867519d923a66758c6d198632f43df82a117462c94474843300da155466848e999d631b46618cbd0f7e33bc49388e899df33ac6368cc3197a1f0c3df82a705422e8c5b38b250aaa01b40bf8cef19e611cc0498587124e2442679ccc3197a1efc6758c6d05422e8c592855500da05fc67787c319e3249c4894ceb997a330c15382a905422e8c5b38b25117222f46378c570a6214bc2948ccb004a024c0368ceb02ba0d24239818b080d33be44088e51206101a676c407036618f2675ccbd19860a9c1548ba316ce2c9445c88bd18de315c2988ce9004a338e0ae863c999311742034cbd99860aa45b38b25197a220c6658c57117a31b46648cee99b3258c5454cd784760dd2664cb2516ce330c1548cbd199633aa65eccc3054e0a845d18b67164a335c6648c6f1172230c6368c5702b605740aa8093197a1fcc03687c70ce6163c31c4cc999ae330c15382a117462d9c5928cd918da22f462b815b02ba05546748cc9197a01b431c8cdd8ac61f1a66cccd919ba335c6618ba3164a05fc20087f319c5335e66b864318ae22f463687e919b2335c3218c57118631bc45e8cd518d933ae62b88c3103a31ba66bccd919860a9c15482a119ae315c46188bd18de31b46758ced19df1fa43e34ced8f7224144724ceb910a1ef44728909080d339e20388811225335e5d18b67164a19046748c6f117231b466b867500d9336666182a705522e8c5b38b2507f633646378ce718da22f462b8ccb0c8633a635b86b50125339e66c8c6f19860fcc5d18b2519be338a672c7031111338e493881d122621f43e34ce192a2004266cccc307f60aa41508ba316ce2c9445c88c318da315c219806d19af19cc3208ccb8b8a170c0124cc397462c946618ccb110622142058cd719b231bc45c88c318da315c21984310c82336e339806c99b3335c6618ccb110a102c206888317462d9c592847308e2332404987cd19be31b445e8c570d6a190a66bccc319962214205840d17462d9c5928ccd18de11cc23880930a4614bc66b4ccb99862e8c5b38b25199631bc6708cc90fa233642058409068e0d2466d802499b32d9c5d18ccb18de338466487d10f92330c5928cdf19b231b445e8c570a5e024c2388ccf081933866658c6f19862e8c5b38b2508e610242068887068e0d240128cd90f9e337c63688bd18ae1adc3214cdf88661fca66ccba3164a14c42938cd798ae22f46368433086201b2665ccc317462d9c59288b9118631b462b8ccb0a6233342058ccf868e0d240124ccd917231b42198cce99971f3c3f984330cea102c443864099872e8c5b38b25199605f4661815b02ba32f46698cc918de22e46678c6d0fe63332669c7c90fa20b742ab806c9987332c0be8ba3164a315c66988bd1985332e5d18b25199605740a88c57118622f46378c6d0fe6335649388e499972e8c5b38b25197a33540ad8155199600941a3840519ae1f243e887f30a5e31b404988b919b1335666a816102fe315c45e8c6d19bb1fa44754cd598ae22f463688c318de2c945b38cbd174605343f98cd499972e8c5b38b2502b6055465f85310fe61f4463688b91995336e5d18b670a6214b462b8093118633662388c6e99af06ac5d18b67164a0c2404988330b1231bc66688b9118631b462b81550fe5334e62b88bd18da33345d18b2502fa10c4036855519a5335640e87c899a7315c45e8c6d118631bc668c92711c5333e5d18b251172230c6368c57086214a40364ccd97462d9c59287cf0f9a1c24385802502ba055c62b88c3199731bc664c8351066024a663c97f198b017c4a9897299871fcc6364cc1929a004265fc7090a621f3a65ec7090e16009265dc01100be2534568897099730dd465bcac3196b2b944f64cad995a25f2659c7ff00d932c64608cab18dd32be5178cad95a2290a655c92711cd1fce3fa87f300d932a629786b50c71329e19d8423080d329622588f8994714ac2614ca180fe2544569897e993f25fc03f4c9d92c22b6a64dc4bd09761f1a64cc5bf0b82009264bc24b0ec9325608485f6992709443b24c9181d6179a647c033017605ec0af808100d9) (ReplayFast.packedGroup 6 0x33063bc84cf0e35253e4a78cc09c77028c71d4e6b81a60d5a6cec5bd1b3939a603f8817130a29c45574e6785120a3c31386250282051428c8515197528be5688a2e9ccb12ec2a984e49cc716dc31e4d91928239846b387fd1b21398647388e50d06378a72fc6e70dd231f440d8c829cbb22e446c8ad512d22b8c6524de58b46379272dc0c10225359e21e8d669cb315742ac87369caf16f42da86889cab209c12a87609ca70eec1c74e4d9c9a394633e880111c539366cb8e4c9c9f073433f86dc9c9b238c472867f1acd392e68585329c93244448a84691961386627c8e189c8f157c26f4e45913216fc27b8e430ebe17ec41388250222024a721c02309ee1d7c3b2882704b539062af84e49c7f209c4354e3d814202943708ba29c77018c03280a5100a21b2718ce2d1002200c7184e399c6e1dac71980a3014a2e5c436877d0fee2e9a71bc76b006a00dc58c87770efa2cb45948e358df61cea719ce2d0ffe1ff4718ccdb00da38be21e88e69c5b238c472843b19b538ae7158c3d0efa2fa2715c76f0ee22f7a714c68f18bd389e0d181af0941336e33a8cda953716242be886a8c43236c56a896915362ad43d5862110f5389623289149c47073c09a4e2188720d9a702ce0513c5387e35286d89a23209c68849c7938e258c6b8cacb114927ae0e78d7092cf27ac4b388a4996706142b18cb29c3b0c741424e1b84920e4a516cab314593866412875e9c2f095c1c94e15965e1f545934e1385b201b2708c3d11161383e1cc88b69c1b2354705cd5d15a9382640e8caa9c0f361447b4e0595b2270a701cae5150938064a388b09bff2a445424dfd965635445934a1180fe11544c18aad142137ee43e8df984461e3c39c456d8dfa22222b5c56b0ad937de1e38d8c9beb0f1c6b8496792ce2b3a6c7c33b08460d924c3c3c71b1d257603f895d130d37ce20a83ea9be322143e44def82ba190a6e2c5bd1b8937b625c84fa9b87204c47b4db5864e0d626d5c42f11d50dce1b98dc29a7b1fe403649cb92ce272a1b9c11b111e251c6e48b0b1b7e2c3c1938db506e636ac4e1895f13c634f26dfc3bf1b9d36d608d89471b6a36fa6bfc88f1afd271656489c49bd735745424de9878637426f3cddf11b13426684874e9aa300bc0168d509bcb1fe44364de38ffa32ca6f0c89708ca35da6efcc9d13c93776373874a9bb71b9c3a74dad88b236b26ecc2510ec1375e54389c29bab1ae46e9c837122137464a38dc09b9f22744584dcd860a024a6e5c3b9116115b62b688f6940f281c2104dab911e00b40148b170c162c8c6b088b10ed60f546d54dc9879622c269ec02d005634f26e3cad913c5371634e85f49a7b34f44584db59b6a370e599860f162d36d64478db49b831e4c4574a8795b22a1a6dfc02d0052223c45888ad07960f543b58b0b160e0c9c13683751b7b32d44e0499794f6265a6ddc88f1a3536e640487529b6f2584563499995a226626dac8ad0f0e1e4c595823b160d36ce47d857911f136c603f814912fe266e569899a9b5f23dc17a84549b5b0d041c84dab84da2c1a67cc6ab19f136a63c688ac9b4f13740364da591220ce41dc83909b47279c1368da192c6271a6cfc87b13c22b9455a4d9d8d5e14bc3214d9b8d3a18f26ccc4d70bc1365e401806c9aeb22546ba4d958f160f544574d939046244a6c8c68111c5363e191849a9b1b0c8c2514d8b91b236265628d8795b22b5a6c2cd5d13c1360e4a288b09b031aa42fa4d7f8f0e22b26bec95f152535ee490868f11f535e634685f49aef0ce41d983909aeb16d435385f49a9f353c4e34d738d6617ea6b8c323094935be40387609ad716dc6b54d6d8a62190a6b5c6650c7935a64b389ea9acf10ec0364a59958a2b644f1835892cb259452c4d65927a22c2529cad914a5358e66c89e69ac3223c6964d5f958635765728ae29ab70c8c13e4d5995222b0a6abc6b10bf5355632588d89aa713b43a54d518dce1c7a6a7cab3159535362d086de9a972bdc0138d49868a0d0c01249bb958226ea6a3c3bf115d35161f489fd92d227f26a1c7f711c93506016802b06b134fe1df88b09a7b0f2c1ac8b0a9a771fbc4724d3995922ba269bc3cb128e22ba513cac1144d34d6377887a9a6716d42fb4cf399e6278a698c5a9163534be21c84a49a5b251445649d3955a274a695c329082a0d52694c91d1149349e193839b04760d643a78d2593c22a465728a909a47133c38f4d218dce1c7268fc88b125e22c268ec43500d9342e2aa8d0a9a3716d42fa4d1985c60a4268bc73b0e7215843fd806c9a2b1cec39c856109bd32c62c68cb09a270aa43e84d11904a024a687c81b0fa1341e48e88f89a0b1ba43ea87aa99f72b54674cae5153532c618480929957222c496891091ff1c1c01248e991d231a445d88c118da31bc67d8cab196223fc67d88e918d2230463788bb18da231c62b8ba316ce2c94219843100da33a431e863f10fe1484683891899d323a463488bb18da32c447f88c118de0fd44938916996323a463488c718ae33a40aa8ba319f622ec6368b25196210c40368d051a1b1ff44714ce991d231a445d8c6d118231bc5928ba3118e315c67d88ff16ce33a4238892719ce244c4718433086221fc03685570c8134265488d0395ca270247fc8e918d2230463788ff16ce2e8c4638c57105633a247fccfb11d2)) (q (ReplayFast.packedGroup 6 0x1840328d390d0a3c743444ecd8bbe04ba765c8231126244274bcd5f11ed34e669c8bb31df219e476e4d399df2257c7998d391776222c48a88b1115a244441e847b11c934e677c8f330cf22e8c6bf8baf173e1a3c46188ef1d0e23f469c8eca9d0f028c05084451d0e3a5c2514ecb95123ccc77c8d2f17163c6c5d380a501462eac3738ecb11ca21b4207842917260ca476c89689d9734bc5c580a30142020c04288e10fd2129441d83d51d9a2e1c4548ef4975f0294051880710d23b2c3f48bab10122eba743c0a301423a1a799c9391df13cc675c88f69e5f092c3b04f2d9b12229278dcf1b1df30184032868712be3be2795c23b009609b277cc0a50142252c3704ea79df23a9c5c74f29814a0284793c9450dc13c96222838e9e472b5c46a4f219abe229278fc8950be13c6e4af80a501423c6c5d98edd1e3b24fc3704f1b8fee029405189390f1a21b278cc5b50be13c5e37d82230f0a1cea78ac89512213c4e3fb80a5014621a2697c0a301420f2c6974f118dd21c724c0c98100fd3c3e3c087369e17201c434492b9256389253cca7b14f13c1e06485e69e0300840ae8e8e99f733ec3d64eef912a17d2776c89512313af63e987389d6324c405180a108ca380e1df84a29a132e0c07583c9026d340e45f841511b12b8e3c988ac952b2ebc40e886892c738445c1496190f609b46818ab492bf258c2da8e0317763bbc5db8eb1171e257c48d891d1766223c45687930f0e3724458876b0f1a2e1c5d58b9717160e641eb8ba704761b9c1048b831dda012c2fb826d09d234224afcf0712c2257c5d98969911e22c24afcf071d622e3c7018eef176e2eec4b1868d0c8a3be44af49619e0e3ac47018eef176e2eec4b1868d0c8a0e644b08bb312bf22e405280a3152a1dac4528ac3158a25a44af8ae315ae23dc46a88070fa621a254ac8b9014a028c7804961971e16d444788ad1e1e17dc2748ebd12c23c2c1e58b8a92c31dac5748961152a1e4c3c38b87175639ee3738e7a9e1f223c45685b50f1a0f5c7764f0d81022d0c09280b902253c2e19383991172028c05088fb088a12841ea840f170e23641048ae11ad20d52783cf07128e2eca784c33b080d3c1e3668edc9e0b1114207849a9df3028404f8399073e0e945c58b831d9f03ac09b4eb19c062eec7778bb70d1a191477c8bb3123a3b3c1cc8eb11172028c05084a3094a111420788fb1e07382c46c4ecf9d9e380c7778bb71df22ecc5dd891d11721a3432280a5014634a43b58eb11e0321b443587d3100e3bfe46a8efd9c1623da758cef917661b345d18eb11df718345c14ecf9c063bbc5db8ef917662eec48e88b90d1a191405280a3014202140408ac3158a25a44af8ae315ae23dc47d88d911aa201c222840f0fa621a436686bd093618cc1d98b8b082a3b3c5c94ef9913a3bc45c183bf11621b3477bcba30c162e5a77ac0a5014622b43b5878710d21e345d587d31dbe2e9a779c9cb04e13bc6050809f02120f1409a4eef92c60214040866f0cf21af2776c081168601945808113004202e427085e69dd70d042024ee9888a244a74cc4e91d313b9e0648ee09dcb03941b54ee3821234ca76ecedd17453b8626285e69dbf08246904e9b898213ea701c0650d6201843538687124e3a6c5d78ba3112a029405180a11dc23b3443489130fa623843fb844508ca117c2528b8f1726380c5d58ecb1dbd380e1978ba70dd20e643b58edd17661e4c1e58b87171608ec10483750e3a27b670189ec9dc31ac403080650d4e1a1c4938e9b175e2e8c05280a30142201c4878823094612845d5840f11c210a421c86ef10da2e4c5c583291db23b7e5d98edd8c122e5a76dc60b17053b663b583990f261e341df8b87174e2e3c104823b06aa34943a6496380ca01844b186a70d621a124b1cb9b12c63b467688ba29daf0e644584ed584121c7a769c7c108193b462fe8b969d9f0d042034ecd814a028c43588dd10cd3b2e05280a312723b263c3886a9d8f223c4564ec58fa61c6a75dc0d306b12a2e11d874c92c72eec5cd86450d9a1a745cf85a911863aac5d9888f116222b46bf8ebb17161e344b18793170d258e5d58ba70dce1dac1048b97099e348c5428a8b12d2258c55a8a5710f6176c19380d3171e0f145c14d7d847621ec3a68d7d156d3b0e1ba8ec195d23afe56489f09d77384475d8b829d7b1e345d34ebb8c0a2e5a75ccae91d6f2b2454a4eb584120d546b18d229d6721ec55a896913c22a141ac85d90e3d3ac6050809f1d5f04241de81349d4f028404f839907563a9a756c7030f8d3aae5cd8ea98c062e5a753cb83021204d2752c7f70e713a8e00f80210e1923fe5a18b010e0a23fa750c20906b9372e4488dca9d3f03140b04e9d88f622c274dc0a5014620743f488689d33201c3a54e97877e2e3a74ac3cf115d25c602f851b145e25c267accf50e393a4e12b87689d2319a44734e8f8a6a190a6abc8951aad3a36051809f0ed61dec1428b869d1720243a54e89865e0dda64ecc9d15113a1e222844b094210a45c94e8590121d32741c3b309493a06266871a9cff1f5446d4e7d91761f5446b4e7b84761d3a73cc5ab0b5a32ea670c6e90fae134438d495195a625424a9c95309963382663ccc700fd39de19383769ceb1ed43d685450a3539ce06883569ce31a3431e4e6f92e2017a736c68d11f9) (ReplayFast.packedGroup 6 0x2e6c58e87730ede3144625832307aa251c7be849d10fa109c212806d1a7a39644364aa195662a827e8c221050922d64f1876b17362c747e48c351fa2313445a8c510ef2312c19188650df621ac69e8427094207347ab8e199132386245ac76b07aa223445a4fd193c61dac5cd8b1d0ee61dbc6288c4b064621941ea8d3d084e12727e4c9471f91279656489e49f9722644444a9d95b22a727e1c179093d3e2e445891292ff183c61a497391723f1c407807f12fe2b4c4b98fc30fba1f6c02f4f798c1a2f1a659c1ad080d278e61a8fb318a23f544f18fd71ef1278e7d98c51186a3f5c4f14c998b461b7a56bc8e51966239a54bc7eb0fda01b24f1cfd51f9632646078fb318a22d7c5cd8b1d1fa23124191849d0946103c2118429084e10940e78bf918a601b40288327073e22e469485a3158a2b2c56c8ab315ae278c54b88d706aa3e2c3e981fb0f1e1e24434827b1896313440382310e2a1d324bec97d00fd3f6e29187c69fb30b441564fd59faa31527ebc3d30c1e2f1a7eacfcb1fa231247e9c8950d4e24527e8cfb31f9f31447e6c60918693f2e7d98fc998a230d44a5860918913f1e32e8fc5883a23627e1c8d711aa107420d865b00bd3f0617a82f306e93efe2298fbd8d2623ea7ddc0d1083a0d5a7dcc451198d3ede0b9835692f3017c53889789f6b192c6234fb3928e3ec63c983d5116d1576432855d10d53ebe258874a9f5b07342504fab9172235a7d4c6e718953e9e34e85f092a325440084df19be210127d2c05f09a625d4510cac114413e8e06483569f1712747c58284943f2b4c50f4fa1885223927cfc0bb02f603ca7cec1e904593e6e0f881ef08093e6645e864b11a93e5e2078ad915ae235a7cac2cd08093e4e17f840c9f2308f4379874c9d3f371474f85f49f1f202447b4cad8b3232b403f4f8d855210122f9c87f0be53e2e20781fb06a93e2644788b29f0f088c6c74f858d6224627c1c5bd11113e060d0817903a13dfe0e3815b0369326644e83bb193237446284f7d8f2222ba64cc3bb06820e3c124824d1b5a2d7c5cd8b1d19320424088810f178e024c012860d09e6312435285f09ef714b42614f79923624746298323085212727bbc40d080a05f46694d3d8ff634f27bac39f08b2303a7b9c8eb10a2239a7b8c71d0e461bac2694f6f84a20e3a7b6c32f08960faa7b5c257072d3da62db866f11ce398c1cac63905ba05f4685806c871b0e54440838c9bb3226c6ec4f6799e60d527b2c6830d0201b27b1c67d0cfe01b27b0c76d114a35643a74f5f86d20d940c380f09ebb118c08283909a2b34547adc0370e753d6601a821719313d5e2ae85a49eab24b47634e958f263a527a9cab710f53d4611d8ceb8dde33aa7a7c2170e713d2611d8cea9b9b011c6e64cd1905611c44894afb925a2bec66a8cd1111e22b441e8f1512261a9c35c86bb1cc2119c0498b5b1e9e2d9a730c5b51cc23a7601980370bcd2bee7a4882b1052334474e86a70d76024c57d8b5b16ce36447a7c5fd16bd3a76447892d1d3a24527a4c92d19a2223c4898f150d721aec7a44f4d86520c9c6054f4b8b6a17927a4c467087610f423e809315f6378c03688e31e8b156c4344cd1925a223c47f8cd11e8a244c47f88e7111e3a727a2c92d111e3d127a3c42911cd3d1641e88ac9e8708247788ede9e7f2ddc0494f3d835e17ea79ac6e70dd231ea786cdd704d925f6568897c9de3358c1aa4eb1897614d26ffc74b1bfe1c6a755c033030e378a747c033006e17a271ec1870bc9352619483549a7333341ba4d2f91761f5446a4d1b91722352667c0a501421b825c9c81b0ebd29565648a5496870d044444a89993a1c724f8cac9151123fe69c8eab176623fc3378b9b0cd22e8c4f88ef10c022e0a580cf3515d527c64af8d390b7a3aac5d9888f11fe19bc5cd85f50be213a45c7808116860214032893d1a5e22c44568b8b07ae0f543b58b830226396c5c380d31d1e222437286fd0e062e9c5d582091a4d23fe7558bb3111e34e42de895f01022d0c0428065176e17d447f891b1c7a247c5dd8f151d6222c440e83d71d1e044a47fcd1b171e2edc7558bb3111e34e42de895f00c6018432285f501ea352479e8b8b11fe2c045c984431a062b6c56489f1199e2eec786844512622452786c32706ee0e6474dc9311161333e5c98d0315b62b244f88b8f064e028c0508083010223bc225847906ee0e6424d4b019a723aac5d9895f111e16f42fa85f1014602845808b43199e12fc25c86430bce0fe41ff8f0d093523fe69c8eab1766346c4af888f0b7a17d46a485f11686021479f8103111223fc74d4f41928e35fa79fc88f0b7a17d40408b011686021403281130172179c44785bd0bea00844448e8f0dfa138279eceab17663ca64478f27928e37226a4c95f1d562ecc05280a100c20194793868a9a373aac5d9895f1e523aac5d9888f1a7216f44af806100ca1a2c68d85f1021e352279dc78d11653526778888f0b7a01845808b43010a352427d8ded0982179c77c80ee9dab1b9c3b88ed49a9316f427b88ff1a92222279cc88f077e3802515cac914553aae7558d390cca3b7279bc6ef10122a2a4faca1713e93cd6665874a9d1f008405f8e8e9e67230447c4f238186057a6a4cb011686352278dc6fb1df30ce44444ef587a6126a76ccad91e4534e64af80a50142))) (q (q (ReplayFast.packedGroup 6 0x2bde166822695cb309c3258c2495b3081c6904ad392823f8a568c7711e852b263828e449583250c7264abf8e0a390a012cb1d00492af65888abc95772ce455d4ab9964a2ae255acb3515692ace59e8ab2955b2cc45564a8396322a0a540cb0d150129fe5828a7e94fb2cb453e4a7b965229ea538cb0914e1299658a8a6494c32c845304a5f91363daa50acaff14bd010e018804280732be401c4027804e2852049c0351f39014e018805280a300c4028404f812e013a026c0970099013e01d804e809b00ec026401d803a024a00dc01b0125006600c8092804b2d7c0124abd96a6009255dcb7b00492ae65b38024956b2ddc0124ab396fe0092556cb7300492a0e5ad802495032d3c0124a7f968e009253ecb6f004929ee5b5802494e32d2c0124a6596ae0092530cb630049297e5a08024811302240124087810e0092024c0490049011e02380248087010c01240398072009250acaf70049022e0458024808b0114012405f942a017a008ca15002126fe50a89be80ff29c403f495994e2256251bca71146d25be538896e94772ab451d4977955a25da4adcaad12b5255e5568956946b2ab451a49af958226ba4aacac112a926d656089b493272b044c9498d958226324b6cac112d91be656986f894372b4c50d4a3195a628c24e7cad3139d26ce56989b293172b4c4c54a1995a22862506cad11419273656889cc948f2b2452349a1959226824c1cac91305293e56c8f5293532b644d4498595b22612526cad914c127fe56c89fe94832b9452049ad95ca26b24bdcae512f5285e5728a5e8593285c1644177942e05da502ca17140915ee53d857a935729ec4d54a4b94f629922a7cab30a9d12de55984b683cb2acc0f2487b957e21ea524cabd10f5291e55c887a94832ad443d4a3f957621ea37cca7d0df128f654186f8947729fc37c4a1d95021be22d9ca4d0b65286e52485b29433291c2d949d7949e16ca4d7ca4b0b6515ee520857a935b28fc2bd454f9476153a4d5ca3d0a9d12de50e84b69353286425b49a1943612da164c9d7059107964d781e4930b26ac0f24983935a07924bdc9a903c905de4d0817680ff261403f4977930601fa02fc97b00bd25d64ba805e92b725dc02f401192b600424acc9590021255e4ab801092ab25540084d138e16344a310c8bb0c41399e4648e669d6b1df475a4dff8dce37fa722c01d1c8938e64a08e389c8700747214cc3807e330a56bc0a115ad3c062e28f009c9301247244e33928238ca4a6c02d12993d863738f609b731bbc6dc4d939126364a7b5c3431ed52b1e44d8ac69edf226c7b74f5d877a3d7278dc89b1e353b7e3b88ede9cab1c1c72a4e4f9286393a6cac88d1b2903f601e80fc8623026c1884d0f8e06343a0dec0990379035e01580d6994b23146524211805a0842106c02d0419083e016820e848700fc1214241807e0902122c03f048913be02084ee89e3010427844d3805e134a26ac02f09a9013e014804e809b00a402640d9805603622cdc09d0b35166604e85989a0f22e46834d05917634127cec2cd1f393f9e49e8fa09f930f2c6c74f87878e3e1a7abc0a51ead37b60248dec9c8f00dc723492b912e24aa720c0371c81396e0228e5a89f7012427d44e3806e138a029c04300a5169605285a481df00cc07740f1806603c2079c03301e5014602180509a330ad468c41d181420742658c0491961044e022811284c3011c130425b808e096a26fc03709bd08be01a822e84bf011c12f4263808e098a12ec04704b9139601b84e489c300dc27044e7806e139a116c035045908a601a8228845700d41154227806a089a7c0c0a11f013e7e0198f9e9d63154c7584e65806e39927bac7911165253637386f10de60044107894d15a226c2563c3411edd22d65cd8b1d116a117c62a8ac712360c8c7ba8c530852239c4728fe31bc60f5433f8c51124231227bac91b123a3ec46284ac7916a3ecc6288ac707a62f1c242848716be2e6c22d845d012618346248ae38b423dd2563cae3158e22646264ac79f6631447e48ac71f9e31227bcc52f0c713c7629787ce9a231e4c45b4ae3916a2d7c5cd845b08ba024c7e48ae3064634443c4886b0b4230d46248d950c1231426e0c4f90ed134d60e786e295c722d422f8c5516be2e6c22d845d01263de457183d5090a314448e892118a631242d086a51e392ade56c8ab71a692b8e7bc83231f9222d422f8c551b8231245718c51123a314c21484a5039e3f564bf8bc69b8324846e08c509ef331347e488b516be2e6c22d845d01263de462485a115c6314456384851eeb1a943704ac79eea2d7c5cd88b508b6117404985a10646117c62a84451fce3fa47f588a5158e2b2457488f91172314c2148fd49fd72e6c58e876b0eda3f5c69e8c4a9eeb22d422c8c0f1eea0e945fc8bc70846073c6fa4fe997362c74403880910d22a5c6274fe7884e3f7e0e684a49ef33f7c1ea83d31ef231427f2c7e911c93f8e2148ad709493f7e7ef8fce9fc307242524fdf9f9237027eec58f0b0221aa7ebc8650b0621b27eac8f911863a446234f598a5e1c0c41787c693c73f3462448b5864630d47ea8c4d113230d47ee8c511fae22d461a8fd5189a278c7ee8c510ef2312c5cd8b5f1a223f243b58b1d0946069c0d181c300a20a147ac85f49fbb3f2461a8fd51b2a31327eac9e30ed6) (ReplayFast.packedGroup 6 0x419e1048ee69e273c4c3bd8f2b8efe30ea789c3a90652171c4528ac515862a1c6e38d5d11f623dc227844d101e3c4c62c8b61173a30dc374820912ee290438f8359015e131c2d94f13875222945628dc7149a2a1c789860918753c4e1d483290dd2082438e83550fa61e6c20783e111da19143144e4b83ca30246468bf118f216d47258c8b20ce31142da888f115a3c4c3c38c809e27082419488ad0ed622c41cc86e91dce270c1df9059183e3cac5eb4ee7950e371c38f8ee706b1392e1948c7917e2082481183a9114a2b145438dc706b2419c06486e91dc21c7a0f2d057215a3c4c86c8c6f18da2c945d18be518ae2ff472586950d2e31a463583a917462e845918b6518721dfc4528ac5159607946338781218143762da90db821217d286ccf13215a434434790d7a1a6317a86ac89d1e31434e3048c36a1a342b4867d0b51915433656281e51595432e37a90c98b5e293a0f2cccb06521bbc52785b10b5e431c3a6880d1302255414781ff03c9431e11c823519413c4e8568f132187322c85dcc6f216b18246224f13a15a415c7898c6d164a2e8c5f28c6b17fa392c1d48c69216a319c3ba88091d2f3a5c45250b58f0242d285bc77f187142d65d190c09e2742b478990b3991241fe3048c429e273c4c7ad8c049dc722747714f5b8c122fda789d057216a41fc7898ae91d6e36dc7ad8bed212e306c44e907510121bbc62087770e963fbc2748ee29eb740b43ba90ba9e2723dc40388090fee3c4c4318865064242dc7ad90b2a0ff42d483f8ae91b6e3adc3b585b520ae430c5f6909720ea306c40486ef113a1d2c27485f7218b04247f750c38ed642ea83fd05707ba23dc404907f0c12422285bc6fd1662364285ad0b5216e430c3048b972181430e5d990c18df63d6c3fb8e190e6e42f426e886d1ace0c847b288eca17f1cec39b82db044d42f672c85a4a16f2cb45d58d90a1673d9472c90b2a16b1dac82b90b515d236dc3c090b6a177229485cc3a9205942de63e8be90752229285ac3dd20fe18243c08c3ca167359c47650b182120e42857c411040a0d52856c88f1b51392e3f78e4b1eca238a855c5b10b5e050c65050a9877e3032725c8030dfa239416c82cf0e7a1f243e784db0b12392a853ca470c4a189c84586f10a7e15a40a0851d214b28bc73750a38f1a351a850c6fb181e226c3fb88650ec21ce41908257044d426e37e87ef0f8e238c4728d0b2135427e7fd8d4717e5427637e87ef11c6239439b855f2137062c3425099983a425e7fd844b073608ec7609042a12b1e3439c50938f06223445650918896335a847c3d7116d351e4488d46a11b112c1bb508b8dde20245278ae711ed422661f8b19172e417a843cb2d1756417c63d50858df61e0c446875ea10716e426d84c2a1031e043af507f91ee201c80d9075101231f43fb87810df6226c39b88630ebe13742bfc57f0b4941f638e8c9f0fae331283dc8fb11ee203c3eb87d9082641e6227844d198d41de4428390a0eb2cd45d9905f190541ce7fd88f71822202444883bf20d2316a838cd7f18cd41be44883c5116141b60a28cbaa0d726344ba50698f0e22ba833cb3d1776417c64350638896418c60c5065955e205a831cb11171e417a830c7e911c5417e82a86830d021fcc6b388e494c32e7c00e80190036298282ec9f506e9416e1948a4ea0b30f5c4585049a092051a82bc8c51196318a82ac8e311ce10f43f9505393262602828c34304b9413e7fd8a4f15cd41360de895b134d412e4d281bc9b0b361447d50499336327a823d04707460ea45f9504797b20e7c5ed5045918a230c6125043865e0dd2820c29b0f9940fe2f384b90bed40f6635864b18bd40ee35c86bb003940e680784c10bed40de1548f76a06b03b421b8366a06740345eb5031a0622f6c1d68bc0a0630e941d18bbca05f30643ea8c14a05b2f943048bdea05706b40b05029875a012c1385027981a3fec610502598de192c631502398f21dec5f850219a7a01b426e873ca03f0c0c18381f8a03b09543b4501b983630bc7fd8c8aa0330aa454b87c8a02f2a5c3e350158122161c809c7d115f20aaa808c8bf117630b2807c049008a17da806cbc31ff62f02805c8bd11763172742c6ef1d094026634864b18b9400e8019007990e1f5463c5005835a057a801cc871ffa31e2800cf351fff1f5438d4ffd8dd21c6a7adc0351eb53fee22588fa9cf731e45f88c811cf6307a7fcc70b067a22227fbc84510a21f1a7fac8bf117230ca7f9c5b90e1222227f7cfef1fe33fc4304860f17953fc661c860d17893fbe6358bd30c1631027f6c7050ebd3fae19e888903da0d927f4c36706da0cf41144fe3813e014a7cecc650c1a2f327b5cc650c9631625bfcc1516ae2fca572cb7b15ca2dfc46a4f539c9a1a1c2f04f43806e136c5b94e4d8bce06242f04e45867e16ec4444b4f92be19b45a74e43821e0e425bfc8d7082a2ff43258bfa96f722f445f8c2496ef0b2c3e44b4b803e0cfc5a54b7386960114023838c96df01a40af4b6b8092011c3b44b6798362ad40f7838e96c71f245afc73d15ef07a457b4b5b8dfa1f2439c81f515ed2d5e1048d2a96a730541e28bcc969f18c43388af900d92d2e0728b4786d20d9c16c8228968316dc29885290c6213842f04ae595ca309445e88d4962b30341a1834515052be63e382d10fa1)) (q (ReplayFast.packedGroup 6 0x1c8a87bd07b15d143d633785b71d1e43ce5c38e32a0f72794831c3571dcf03242f242c983ca0b246298bef191a16dc831868d111e3b1c6dd80f51dce1e3463b4ee78ed622c483d832904120efc60e844b06ee27bc77386e721e5418e83190ad18ed41ee1cd90e0a0c72fbc629889f1d8e41ec3b5906321e71e1c63f42c987ba0b245dd90f19ed23152164c2c91ce143a61778db0872b239c47183950c79439e7888c4e9ce32c745cd8e32991f1fcc47242c986520f742db866f11ce238c16e8f6900ca3d2c1648c8f1ce142be2c38eb09ed319bc47388e305ba16dc7478f691b0a061c0368d0b0c8202ec8024d858b6e19bc2f242c985ba103c747888f1e96178445880c9030e15841cc806d06ae3a1c6c241e583ca0b245fe8bf91daf17f45fb4a4394861662164c1e505923b5c84ecc6b1892415e3018c389daf07941648c4918ae16a482b8ed720e342b46324ed797ca0ca476b89e114821b9c8384ed784120c3c447832906b2034c82c8bca861f223c76b42c983ca0b2462a830f0bfe322a187c30f18a9426e8568c7896a718045eb430f911e180482c8bd68593079482b8b5305920c3c34785ff188d40ce1d48f13865242ba187c5ff061d174e1ac856990ea174c38f430f96a60ea46238c53061e2b145618a871b8e29346ae88fb1ff623dc789856918953c4e403909b189e20246268781214115a65ae8b9916362c745cd83a904121dec6a48f13081e0f84627905511ca19143e9862710ea1c72187c8a50efe30d2164d0570592314c6308c890d1e223c1878ffb1a7e3072187c88f0d1e191c2d48b3716f20ca45748ae715da291c5268a790c0218943138141028a050c2b48da918ed0b2682b82c9061e1a3c623903318bd39e60ff82051cf140ce447868f21cd406e6b18358861f415c47d844507ba0c3c6288b352036180444e8bd302120ef41c8838d110e0d0c1a2804715df17dc2fa84f709e61af4046825c861f415c1ee830f111e22c43008dbf07ae40ca187c88f1ff634fc60742c995da29e45738a4d15d20ca41ee909d18a22ccc5ba8bb118be16a4323868f148e180431386250dca05040a281430a1a15a463a82c91906426c3f788e511c61f3c0c582cf06061a14155855f03d21cf2164c4b515ce29345778e670dee145428b879f12a2253c7378c9f0822081418782c88ad312d437486ed12a200444d28a39037a1b2429f85690a39427684e868f21d1427684e90e9a1d2311a877d0ad18b143ae2d585ad129d43a644790e78c0241645e450df8efa348a84ec88f21be439c84e8601212f22b44588dbf07ae2f345e08783212e2f3a84ecc4b189e1e3484e50e7911e0ca445688b121ce16a4845860107ae2f343c18bcea1cf312c3c183bf189a425c60750df911e3b5c104888f15d227946a4840f21ce437c3b588aca1cf223c3738ae913ca0ca41ac88b121ce034c1eb85fd1789439e6bf8c4ca1bf2ba44f890e70e392d4e5f08b53210f17fc5f65073821204c25a9cbe1111e22c41eb860117792c360698bbc83cb415c2da81e5161a31b45928ba317ca31945fe820906522d4c63583a90ef62294562905f18d21ba47734b5397462c9444788b11d8e2d4c82f8c6896a71dac1cc832917ca082463785b50dd23b9c4f78ae7077e304c7fd844b06ee1a3407a8dba961b2d4c6038b8b161a3642725c5b112a92e7e1df8bf30896410c11d8d7f18012d4e72581e520ae2d4c86f9073210e2e7c10483a906521dec4528ac51b8e0d545618d5d0b6a23ec1f090e921d63182876c71f193e152c66250eb9b8e0d640648a4d0bca3b9c32288750c4d43a610483a91b8e0d54207877b0b6a371c1ac80c9150e179c262872321cf1f4c47250998fca017c5545073a0e6421e63b9075974e2ca482f8c72a0e72e7c83a876b20e642625cfc68f16422e7c630905f18b941d682b906320ea32246bf8c7ea0eb41d46bf9086a0c7425c8318c8921c336fc60e5063a0ea1b9c10483290b6a223c45883991dce2b9c47d83bf20c5437e5a98bef170e2c2482f8bea96a7392c0f2905716a62f9c5f190df0ed63b1c5f6877917bd437e347902d17da223c45890df1afe2fa286fc399111e1ba419485b5101223dc5748ebf1d6e1d2c27485f701ea42341df8bdaa1b30a3c4c24c95913a32525a9ce4b03ca415c5a98c6118ee1a3c83dd07b0ed61dec84ccec7191141ee59b8bb516f23c4c644888f1afe22c463f83bf21313c4e10486e9075222945628ac3150e371c6ae871d20f635225a9c3290b6a3c4c5a9868d0d1e316462f86e90412223c76385f111621dac27483991dce2a4c7458d7f18b52d4e7898b530ed641ce76390de96a73c4c82b8b5321b22b9c82b88f71012203c47d844d089e082437485b521c2279c4f08cd9142e1c7438f87d70fb21e6c01784c521be178432290730c5235fc0a090e597522db466350e1a1c2415c47b8807065216d41ac80c921be223c7a58e9d0bce1a0c34088ff1eca138425c903f1e3206c435e85811bc6438e1908868a1b3415c7898b5321b243861cc896921bf2cd45d98d90a1b3082437483290b6a3b9a860cdbf18212d4e63a888f187622c45a98d7f18e12d4e84b860b16a53c4e19485c720ae0ea4789868f18b22c7c5ce86e904121dec4528ac5150e371c527871d0e3e0d541ac80af0fae1f642568413143239ba789d0571e25) (ReplayFast.packedGroup 6 0x99e26d85e083c32ba45008d030cb6105446b8fc7089a113c30a83290a121b0447b897303c20fb415d897913aa2a9c14987e303c6367c5ab41e191ee1134225844f0652105489d89e713c236845208711040a1f8416081e10292002c006896d1b86287451e896f137e0914133496d80fe260450e896d0e8e099a0f0c99d133e25b44dd89771b86099c0f082448e2333144bc895b1372276c64f8aa7133e370c0a483110fc6002c1048711048a09a289dc3291e260d5c4ad80ab133e0522284cae91402340c32d841511ae3f1c226844f06521b0447b89730a120fb415d897912b6275414991198016003c2d94509889a112c22780b7029226744cf896d137626bc4bb895b001e370c1028f13058209144f38da104cf09a41338509009d426e0f2911918de2fc484d911f87520e9c88f8c8aa13719646818adb13ca17fc5ab909b191544660f283dd1fea44648a08be5228a44ec89e8329082a452447d8ae915ce27946c383570bae340a8a4c329082a06641f58a0113ca41c65ab9070a27745145f28615229244f45d08b230652105475e913b11f13af61948415102220541778c6918ce0fa43818787140228144f28ae11a922d5c46b81fb1d7a31928a4d14517ca2e845918b650c2a452489ec3a7227945261948415228e36cc89dcae915ce27946c389ff21663c4c68183eb0cbe44ec4cc8e6ea28f0ca420a897712fa267c8a38d0311ae197c3308e6f1a8b3c4c15d8d4513c1451e1948adb15aa27944fe913b07d545165f28329082a31ac1d4896718ca450c5628ac31b0e27fc6ae88d707d223e43e9879d050e201c89687c918d1450e6358be5216f42dc69451418652105432c8d0315aa27f46ae83eb07d223e447d82ef0d2639c42fe860117be2b6c30a841522820e6c89c514185de27941948d491e260d5c89d81ff0b9a267c52389d3227f1e9c14950db81aa0d6a843c8910b7a436a738c6910d261a3484386591a062b6c4f28615082a17fc30085bd16ea2ec45e98c9f133644ec1cd8e70a2770ca48598357019e052288cc1e50896446489d8dbf182544f688d8bcaa277112c89d8dbf17b544ee89d83a70bfa446c5e2513b8cb2340c56d89e508960ca420a835701a644e688d91379b7e2f0288cc2c9223144d61d48329082a2b145618d871b8e27fc68188d72066352485983570a9a07fc06785d11cde25d44aa8a411332273437a814905260fb2889c5bd175d0b262ff911283cb0f740f282c91716301c76b8f6917f13b5e76b8bfca2671ba4601513191ce23944018cdaa25f28c464f495391c2290438f833512a5238637686eb12a10b260f282c911c231b2896c6fb0dfa319c4048c68a25725745398698a233415c63548e197462c9471942c98592238488c91298c022f52893c5ab0b5a2542891c6fd0e7144860f782aaa23317fc88d8c889af327bc573837711f62cf607a8d7891c30b240f288e1118a23246438bbb167a1fce89087f31c5923864709118a23f446c5eb511d86b21ba46cf511997762cf4719511784ae13e488751138bfa3102470c8e10bfe444a88ac097013609c2889cbb3166a38ca829c2e905e609a2257c4af149d3a1e1bb8fc120a603f2738cc1b175f227486d48e191c239c41cd8baf1b7e2e3a5d7ce71074e447471948e191c22ebc719911b0c022c1271cc139166316f431e4b2d899e1c8a470ce710652445434691131c7223e465284451d0e238488b83bf1a8e2cb488f83950f1a2ca2596c8e511c62cc421d803519b5238689187d32232279c66c8edf11c22c4459687871a8d2386891839511c2336c16b849d0c02449288cc3291a920d6420780d311ce449424e82d7223144961eb83bf1781448e47288e30876446666d8dbf162138e657489e51a92103c47388e511fe446457489e51a92103c47287d313e20ca471c8358a22744543468e71065207ec104912311f232942228e87222e0efc6a38b31223e444c1ca511f91c2215424e4b319a8e1dac1df889111ca238c88f843b13ce336c665803716521cf43c188850dfa2cb41c78b3104623a12891ce7104124454346832915d22b9c4f289ff223e444c71988ff11ce16f4207863d02723a1c1f551218cea38ba88fc8e511c6103c21d88ff06ae336c069911da2362c121cac5bd0729446e1eb89689c7338e488d51198fee2ca471951159ce223dc57489e5065244542078d4906ae0824069888f212d445673888f715d2279419488e711ca23fc33a911906b238e43e98ae913e2445488dc5d90e4544661049114a22f30545888e30a22b378c889c7f7165143ce2d586f5148d43c6385829f0f9142ce194841301aa0d5a738cb0921e50b260f283dd059223145dd90f119190b260f282c91ce242ca888c1a70941443e00e8019008d44361ab816707d5442e44c85f4a213012c13751078f5a15143da51059336273c14983ed01560522881c23104d13a3e37d87e71d1d44064038b391012440463f80e30df61e0444d87610e76095c26d80468fe31bf43f8873ca2032edc59c880918fe43fe69e90fb8df63a3e3c087389ce33a3c73850f58dd21f5c3d650ed84121b9c76f881521d941f6374881120f93a3e2db866f1d1e43d487e83a921f543f687a866f11ce103c47190fd12ce1fdc2db866f1d1e2e9c719496784121dec4b38d48a1fb16dc3378e8f21f72ecc71950f98412)))) (q (q (q (ReplayFast.packedGroup 6 0x34361cadb1b6e42da006cc49082a259c5d08b230652340c46b864520f62804006817306ae00a66b48acf216d00362a68329082a198c5338a6b14d2266402f8f1305761f744f08d6907da2b3c0a48d290016003405b877514762902004d09b0c2a07941ee8ff5005200245f08d4b07321b0c47d8ae71b0e340c322909307322f842db8b09170e411c1d58bbd0b2a1b1435986af08c2007400c90a9803629c2361c3990d86424e4b48bec8d87411c1d586c31779352e5838b850652105451e8d4b11f62ba457389e51b0e27fc6a483571a060fac1f482b703ae02ac32d897512f2256c4da89d5133e083c0a48e7d00f60a4a6a5ca3d16922e1419484150d261a448548adb15aa27944fe8d5d06ae0fac1f488f9015643a2004c3dd1fea352c004839907360ea41d3909311f62b9c6c38d030c8a25a460d8bd31e7f2ecc59a85b70b2a1b1435986af08c23cfa86ec01b1569424e4b4906b98361b0c5e940099a9616dc30a8329082a28f427890dd15b62b544f289fd1aba35046a48f1306ae2d5c1f583e911f223ec0ff80ab05de1a4c0a4899d133e26344e980d7052620243d38a47135e00248358ba521262ea286ec329082a340c32290a921ee23ea51ec329082a4372278c6150652105427891050c2a0ca420a8d0311ae196c6a28a3d215223ec5748ae713ca3afc4ff8d4106ae0fac4ba80ab227626340ca80d706ee183460d44f18c2a0ca420a84f1220b2b6c56a89e513fa35746a08d491e260d5c1f583e911f223ec0ff80ab05de1a4c0a4899d133e26344e980d705261e9c52389af001241ac3068bb089e30dbc19484151a06235c32d8d45147a42a447d8ae915ce27944ff8d4106ae0fac4ad80c90156263c06b860d09e142a63608d029a973f3c85483a71a9542a619484151b7e303c85490dd9f8e2b6c56a89e513fa4432854cb99163618541948415215223ec5748ae713ca3afc6c389ff06ee340c1f581950cb644ea854cb5d17322c6c30a83292096361c2de888f1af141ae3488693065210548258adb15aa27944fe8d5d06ae0fac1f488f9019643a2825c6910d260ca420a8d0311ae196c6a28cc512f2327c553904b11f22ba457389e513fe44ec1f5504b8652105440882ef07d21f8c50089e516ad35161948d449e8741ac06b4029889600a4363cbdb205a36fc5f64029a1360f740f28ff500520e644b486c69a97446c5e34cad8fc22c0e8518c4a8d8f07941ee8ff5213600a41d383a90732112c2228c5118362f4c36186c715aa357447b8a25944a16dc60d8b350d8928964038b350b2a22740848d33071a0e444428343068a2d3c0238c8309ee1be64048c7c8d8f31442258c1b17a616dc59a84451a061914362c89d02120e44699838d06860d142f084b9008d1b0e34685948053112c0f080291b7e2e32014c1e1089a112c22786150652105401489e51a823524789835703fe03243618fbb0c1604740658c350b6e17943228d0315ba2b5456f8aa113fa357453c8b590a261b2447b856b193e269440491048d87112c89c40298c2a280456d8ae90d86340c4f389e113d2191436086c71b42265c37c860b00521b1401e803b16ba04841b9c0c91e9500a6015802906e60482362c8f7089618543628dc3134b269444890a911611be622586f908961d0c47b86150d8a370c6df89a59afe305a289c44d089e0ca420a869111ea260464f8955198a441428987db0dea1eaa4b6c7a105251d1e29485a48d8b11342278977193e267c362474396a241bc5a246f9960641bc58746c59a06196c20a88d71f8e11342278329198a25cc10282bb0fc20b041f68149016e002c0068a410df21d0c3a382688d872b6c6818645082a0ca46a0835712da03247a58b5c83c328f420a832903c22b6c4f28357019235240ff81fb16ae3c4c6a08adf14f22b546ae89fd1b6e1134225844f0c2a13c4694860909aa1dd402e81650cba03340b6816707da2d642a7c6090a9e1b242b58cac8a9f36dc694876b0c1a1a34348807f130227544aa82930dea291c2d3854f0d8616547f846c3971e2c4460a8c170df6345a2cac89d21b9153e6078baf178d13c660d8fe31fde0ef4084813289ab18245ac841515b627946a481ff16ae0ca41ab8f131a822b7c53c8ad51aba27f456e844d089e135432d86c12276331473788f707da327c4e6880f05251356306844d089e135466289a5193e06f4348856b0d911356306844d089e0ca420a84d511ee13c42ca880f0d92441482544f192ee327c4c7910501ae02bc0558a470f4e0fb226ac6090c1a11342278329082a1a44361897712ba327c4c78a23220a035c3ed800d015e02ac26a8a4707da1ea42a741e1889a113c19484151a063f1c46b86450cb628f40f089e51b6e35046a48f1306ae2d5c0ff8cc512f2256c0648a25131e1b043628a1d0c1a035c00680af148e00142788c9e943b31442bdc5b70bc913c669486090eea13c450e89730f3e23dc2bd8aec947b2ec44dfc609172907860f0896f822a3fba4b6cae91402340c32d8fc7089a113c19484151a923c4c89d81ff198a25e41f68c9f13aa1a44149897311ed07860f08ff117a51c466a48f130a1307fc65d41e19a0619142258445082a0f742de850903c22dd45ae8b5112ce0ef444e810916d20e441a183451e861782284cb3316362c3c4b383bd113a042459383911a96) (ReplayFast.packedGroup 6 0x18b26e7c80f1b9d4236064835903f608248808c76a0fb06b432049a7837a25dc4d3507184b21da2825c253071d3ed60bd80bb01dd0276004809d0c1239cc6214ed7889632de3ba823b114a32dc8214e73928200225cfc329173d373e104877b20f9352e194835707d60fa4067819921d134fe3f788ea973f104c7db4b098bfe2ec2577c1ff06b12b9619484131ce5079614387c8813b2504644400987ba07947fa800918122f6404e8a6b16122ff45fd868f15dd02760048c0917b22b9404e8b0995d23afc5844b73882e235c15d83e896cf113c2268c9e9613223c4588399173d027600481e507ba3fd46048ae517fa02743608aee813b3b5c5fc809d15b63afc5848aef9ff62bba5adc7e115b12c26346888f1b7622c407a8399077e2fcc08ec32f211902765c48b4d1616236446a8417083202747fd88fb213e2fcc227844d023a331464f87871b86300204ec09d194a2bbe4478d3f17e52b960048a6b980a26967ad8bfc8f4b1dd411d8cb91a51027646c88d5082e106404e47478aa21692363cb8b0032007400d8a80813b2ff444785bd0d221a4c3e98b89169a2c2c403809d193e33143ef87db17fe300c3c686fd16b6222204ec807102a20446008c030e061e1c04e411d8fbe428c5ff409d8f8e218c70c874680130794004809d17e2447c5f890251a062b6c4f28c6f16ae434463c409d80120f740f28ff5013a0e6408e8be5170a2d245f1864b2126340c222844f0896113456a8bdb142e35743638be10f4a373c5f647a596120e641d5861b17791b1e34788f70b52180431285730bfe25f44fb83ae823b027400481e507360ea41d3811d1a960f747fa909318221b1c62f411d813a0e9c1d4839b1a9602741cc896902391b1e8378bc8823b02741cc839b07520e9c0f28009023a11141ee8b3518362f4c30dc5b5113a04241c6839106860d145778b72823b0f747fa8969023914fe32c8fb4823b1134227832918a2317c81e8b75176216a43478d0315b62b5456f8a47142e357453c86250c4e23dc2b987a5096a05044ae89771472269c28e81bd0a7e1b2204ec00903ca0f747fa809d17ca2f8c849844b0d8d0276004832903ca10541ee8ff5013a315c08e89a513c235a44fe8d5d15c20fac47d861b1a05269608e90710a251b0e3228f4a8a27315c194841507ba3fd4635896718ca42743618d03134a27844fe8512934b10541948357019235240fd83dd15ca340c3e986450e2234a43b585e511061ce2388cac5158627fc289cd5d07d6186c47d411d87ba3fd42258c131b7e00a6635802918d61b0c20a8d4903fe07ec19483571e2631ac4b38c6518ae11342278ba116462d941ee8ae51a061f4c2a68657198a25e464f89d5154e1a54289811d0e22432c3f14513958a2b9c69488f70ed644b439c411d93fe29aa04ec00907ba07947fa809d147a424c58f8b61173a434c62f811d13c235a46ae8ae1209623ea08ed09316ae43ba04ec44b16ce02746b48ae11a06192c860409d8a262d9c226844b089e0ca420a8d411a923c4c1ab81ff21ee192c3478d0315b62b5456f8a171aba29e484b80cb0c1604745ac86c9013a15ac64f89a512a216bc853509781922d5c4669137212e21fc89290b4a1ef112c8604b67889611142898329082a23341ee816d0c961a3c6818adb15aa279450b8d5d06ae2d5c064902712de2d9a85bc5b50bcd2d9e60d868f11ee201c5e983bd216a220c2d3887f110e16ec2dc8625148e2d9c28687a50fa2320a85ac5e50bce157c3438fe3030a04da813c6090b6a30ec2f384db1fde409c58a854f877a1356084889d072105b6226844b089e171c1948415163e2d845ce8c5f12ce42d456d8ad515be27946db89fd1aba29e46a48f1306ae34a40fd81ff09aa1dd402e81650cba05b406681670a9e0fb285ac44b18222c842228d030c8a18345e485b5077a1b12289c329082a144c8498b1f16c22e7462386591a062b544fe8d5d07d223e447d8db305de1a4c8a350938c961a3c6818e299c1623ea581c6591a062b546ae85ff1c5223ea289c44b20c6144c6238c0f0c96340c56d89e516ae2c0a289c44d089e0ca420a86591a062b6c56a8adf13ca285c6ae8a791a8235248598f1306ae2d5c0ff80cf01a6144c34785a911ee189452385730f4a12d4849909b8a3a28e402f8b3f0021424e02c853f0d9217f40de89a316b225f2289c0d3019e19646818ad513fa2b74550844b16c22e7460885131122425a831cfcf089a113c19484150cb2340c2ff8adb15aa317c5998b751762279450b8d5d0d1e16a46a4835711ee189452381ff019e15cc25a8ca0832b065405881489d7b19142f24009801231bc85a8c8b22362f5c3058c449c0b1b9c3b8871e9b630ca48314a6b815602bc1f68a4f05da25b2004d09b0c2a0f740f28ff500122f9462485b714d635141cd83a9074e352e6a58c129a8b2e845918b65065210547028c6b1a8a2b6c56a89e513fa35741ab83eb11f223ec6d9816701563af40cc8db09a8b0ca420a8d0311ae15346a28a6702d605cc1f5835713ca2802702cc4917422c8c1948415001a381456a89fd1aba0fac0cc88fa9c0b0ca420a8d0311ae19142a68d4520f6299c500816b07d529ae2258c1314d60ea41d38d4b98d641bc5e54a6b8896304c227800d1b7e31aa533c66312b629a251dc2051e260b047028270801b)) (q (ReplayFast.packedGroup 6 0x7341f0495387520ca438782090ef622945628acb15862a1c6e38da11a820d6489b80cf0ad2254c52789b913b61bb437391669b9f181c5e64d438642128259cc60318762b0649f8d4294bb16a43134035806a2cd45d98c891b22314204ac0b901dd00d600483a9012a1a3452e8c5317362c747278de3006a259c5608c4a95ff168c36c403598a60ea4207841308220f7c01a8c4b0ef622945628a9d127e2c745cd8b1b16ba2e6447a88c51c6641546238c4f0d2a43d483c4035927e2c745cd8b1b16ba2e641d4844f088a231401a8e31189e311c47686951ec60c8425086d710da1dac3c088a5219a313252ecdcf089630743468595072b29745ea4095872a2bfc04a8bb51b222e62308cac511490e561d48445118a00241ca89670c22314c5cd8b1d18961fdc877893f11da3d8c19084a10dae21a443688070ed63a5a308c44b088a00241ee86111b9e2ce460e894b14ba2f540e783bd09460b54221867b22b5373e49f912515df257c6c84611889611145778611164330745ea894b199d2bbe3088a5d8c1e310a1cac3a90652103c52e8aef072a36dc452877f186a18446214aef87522cdc58d8d41127e19e46b488ed159e1fdc452877b164d29765bc8b5d0c2324fc88043e18942216c3714395918a2ba447b840f07521134225844f088a1afc1ca916907c222943bf908912ba297430843e1888a112c207839522d2231457488f714c60f84208841307520ca45628dc71642373c5b390791316425c2d885af01ae2bbc4a84dcf8752203c2b9862d0c52169c3228dcf1dcf082477383589b9f3f8c850893f11da1fdc83a4b21958a371c54384450896103c1ca9169118a2ba447b841108260ea4227832922c62c846e7916521fa423460e4b21881e2c828b4cc53178e303c49f8cce9643112c5908fe321433074558d10d17a90e564628ae911ee201c54f8a6307be0f842088413081e0ea4226844b089e45ac452860f0ed61dd43bd83952142422483c895d212e2ac443a916ea113203c84450a198a63134625893f21410e561ca916322d145ae4628ae911ee2a7c53183df07c21044209844d089e0ca4561916b22da2d9c83c895d1562425c43a85b10b5e25440ff897b218e45be40b85150f661534314516d918a2ba447b880f0c1e30d4844cc43127e42228b5c40f072a45ac0649164a2d70e548b18ac51b8e103c1d4832906b208243079169988643f649f88ed21fa1fdc62c439598a62e6c58e8c47127e1a741ca5167848a0c441344b21927e257c5905165a2c63a44630893f11cd458e33c866518c133ce6798356a2c3075c15b8292a2bf1a74889515d83b6083a8adc5b50d8945668a88c10a2af252482c5155a2a2303a8a9ca670d2a41e28a7c8c514022ba48a75151929236fa8a7c3e90f3a23e2839c1cf20e5453632a865720f1452e56a8a170c4945265028ae0a28f05140a080d6a0e70ef48395145839e1b728a1cf4b0bce19dc8a0c4b909c13a462db86650bc92c865908e9118b92c8682a88e70cd22c82882c0350fde23fc4715055a0aa19fc882513b8d521a94887513999b228fa89bc03b007e2da489ac20904d9365e61f8603189d20064008d96a25b44541048ba4a1ef2f1c667c1cf077a127a01ad0f70dfa1fbc01a80370e79257e4af8ccea24b00cc01b8b1d0cf217aa4afc0a1014a257c371511f8cf23d2a886c1cf1d5d0e563348394a20b4154647843b1ec5440633c88e685cb09c413682e50621436e194841321b543de69d90ef887a2b02535c1dd05250026004894714d543a644687871165434e32e841911b1412e1a1904aa1730b1446b50b586220b0420b88d6a0fb09bc13682bd0621418e11d90429f9f1bcc11a874c9e7f1784738c4bb1cd7154c2704a6b94d6002400690bb128e322a6a2ca790d91014e029813696071bd44aa4b018b6a17824b6c1e312d928f66ef8d02944b0e9c735496f9bbe0d5a30dc81309da2c046e145139bda179a278cfb51e950036004894700190b262c28534805341f431c400d801a00a40b6cc51013b0b246354029801a2fb404e80290736306c1d38bd307322cd463588c507ba05b430d8c5e83c31f9c39b416d801a02745f680290736306c1d38bd3073207845738d8702da340a0f0c00d17da0274014839b074e41ac60d8bd30732231447d88f7088a28920b6c6451e7d00a66358bed082a2314194802903c2314458186591a062b544fe8d5d07d60fa447c8a3d11f500a65d88b75166631ac5f68415119a231419484f118be40f434790931a06112c56d8ad51836279450b8d5d1a560d5c47b81ff019225bc5e983bd216a169c52086250c4e12d42b9814512a22d9a006c09d118a05b45b28b2317422f941d480290c2a00346249143228a113c2269134805323140148512801b171c1d488c50c2a16dc6a2844f001928f61778e7082db42e40b6461ba126111430d416da05a17fc7e7809d02da2b9c6c38d030c9628f20b6d02d0bfe05b47e750279b12340a0f0c8c520c60b240f0416d813a05b43478a3da1a613c62e388c503c228f42e388c503c213c20b6c5c7082a259c462832907ba3fec47d844503c205b43258d0315b627941ab80c9204d434639e90c195ee1f3a752c7810df63a9284ec64d213939ce64186e918e9027604e8e7318d9429e3858888a13f3ed42f2509d8282189a84bc6270a86) (ReplayFast.packedGroup 6 0x44960758366a23b01a40338804888310fc220806c9c27239447187390316384a880c43108664402883c9f510f544067b2806d0ac2238a7b4cf690cde239c47184310866158403650ff82aa190287ec407059e103287bc2eb03ba0a4287acf0908160c047ec50ef84461ce2873c9f113ca438638e90cd90ee0d525a0c5b71d2219947da863d1682190285ac46f0809428e2a084d2a143133c2d49097a2721c6a845cba30036006455c4b938e062e4a809c41b0fc2235a727c6ed0656293a724c041198a2c626d3ce490be1366e1e48d8e9a3b24c488d4b35926e3f4a58ec1a902252c662ba819f193d2c561bb82f106f12b3e065832d06ad29ae4a390a2934317942f3818b1b4d144681a8d1c87c32214809430f8ef62292029c01b003a011201bc00907ba0c3c466803712961054225844512be0f84288896700a6306a288c3e100120f7418788cd006e252c4af84150896111460a80538a22014c58e451194d60f8600483dd061e233401b894b12be112c222851107c2306c0298bd287c3144400483dd061e233401b894b089611141f08fe30c0630344d08bc487c30ea4288800907ba0c3c466803712961054225844506523f8c56783e115b627946db8357161e0324606907517892c460e78136959f303c5e389a1877a073c251813705aa26821f0c8c5082a235c3e983a907ba233422583e11ad22b3c5878c0d178a2c441de81cf21f604dc16c89a1830e110a1f0cd03082a19141d483e08a23366c004830f006e252c4af83a7082a23141948b1916662cd45ba8bb118a2310458a8adb15aa27946ae8ae51a563c4c1ab81fb03fe03240658e9118be16d42f285e70cf6131469e90fb18fa38dc5b3907912a216bc28884eb0de2268271bc6951b852c5608a8c510896306c462889d16292c661d3811500120c3c01b894b12be105422588c50652183c58c8c0d186a16d444e8b1515b627946db907b1a562c4433d81fb21fd2c562da8415119a0f7468188d70c8a1f4c2f285e1030e03bc22180b905b217d42fb90fb0f971a946f64037806e112c22280091c6e1f2c4a58b148f97112c22280090c06252c3e54e37806e366e3038ccf8c0a310259cc4df0e7d2c765e98bcd12cf0ea44b34a3b90361d8201bc00912960c3c20a844b088a00dc5358b391476259c58a4a6b861e113458e83a7082a231419489e713c235a46d089fd15c22b3c68188d70a9a333c5998bb1188231d402582091cfa1df43f0826d04e242d44ec89db139a33140b58a6b07d9333e20a8967161e30ea58ec3a716ae31d43078c3a87c30ca41b940378012252c187844b088a00dc1f087cb14762c545878ac51b0e371c681864512fd2c5660d8ccf17a52c3e3bf8d2894770e641d4849f039e2f4a4bfc329082a0dce1b983568f9730346678bc487c343dc6074037861e0e9c1f08033006e2cd458e85eb0c8a38dc5878d0287c325fc004894b022a0c3c1f08d6915c2340c32288c5082a235c3e98acf13c235741d3870f08960ca435f87cb14821b9458a804b0b6a17942f08fb509b613746cd8e4f0ed634a451d8b3316ea2ec462f86572115393e02586e5118a10546b48ae111ae1f4c68189e11aba0e9c387873915ee183c5998b751762317c32b908b0fba28ec6418e4f0eee31f2727ce190a66393a845c54d118a25e48a98aa711ee1e643f14b1596221e0439b85b509b62c523e5c30f1ad22b846818645118a105446b8acf13c235741d381150012169c2f285e11f6a136c26e87cb0ed61e046948b1118fa2ccc5ba8bb1009628ec6cd8c5f0c2e370c8a64d898b421b623e5c1151f6a169c18788c5082a35a457088d70fa6340c3228acf13c235744fe83a708960ca40048d8915ee1cb458a860f0f96387e2d08e1e8f97169c3e98645118a366c2998c5f0c2e187c47b83ed100e1e743e58c82962b303458a8b112113226c4444e4f90361f2a6c4d0fb0e7221f4380900f017217d46b1c5f70b1637b2588cc41187a1dd469443e18012252c4af8115074e0c3c20a8445065234ac1ab81fb019225fc1f090fb162217942f3867b0cee01b4190849d09420f6c36786d710d2227478c858d1bd92c462da897e961f362469443e19296257c69e867b07c125fe4bf8c508c9f1bf441d430f801200d4187894508964382187c30f08964494327915495df13142f0464f928a2bba1f3c3591ac63812187c9451afe257c22588c5065236fc5888b51161e2e3460b8e3320aa456460c85a90dde20248458a41148e1a544f08a63153e2d9c1878f13216633143278515220e0f9c3154e0789ba3c3a4a9c7d30fd2439a01ac44b088a23141948009006a254c59a8bb3191224fc727840f1ace19f42d187fd0db21b8c3468495039e21a45e988071c0e2892727cc1b127e333c5e980d3074e2ecc59a8e3320aa317c64185a9158231d4104911c965318145e94953889611141ee89530c0e2ca45db8c1d17aa252c029c1cf077a128c16a8443030e014a594c3a9081e181c4b3844b1c9e24fc4af8b29179a10ec84481cf1ec642362d186e29c9f24fc4af86070896393c33e90899ace00c40198b11160a41d60e783bd026d393e3fb8e31927e238a590c4950dc5254e1d4844b088a254c4b38607164224fc5608b39982a333c5e64953889611144a9860716410f864a583e11a79254e462844b089a10444a98b3887c3))) (q (q (ReplayFast.packedGroup 6 0x21404180811a121b1c0308bb312be2e8c490860d1706018c2ff88a51d4e2e6a031cd0900c22ecc38780630ed61dec5c383d325063a32684c06117663aa45cd895f1746028404f860d1a113aa60308ea8a5332a1c38d4ed1928223b22f5c5eb0bca16e42704dbd86f236f413640619da22e6c387894711fe0184032888f1e962c0488d8dc909c24a5e01080eea52b36fc88d8112a5273c0c47c4ed192be3b42948c6591a353b765d9895f1db94a0e941822ca51f1b9c3a6528d8b7a49fa945c5bd113a17c2944c3b921d14a1e3ea86e91cfa1c7420781fb06c94a163258d2ea507028c04f828503ce0a0a940c4bf09f52e2e064835701d62e2a93fc89d1685257e4a5895ea4fb198446c4ea99d522eca828c39120a20e3293dc0c91d39389644b8e249d93029405188231d9149e63c188aea4ef170c444527587763dba671c5c519c549ce10e836aa4e32054683526f83f609b2936c8b911ed49ae44385c124d303c41b552678a6218e2649c785192549961b480b91ebd498e26084faa4c30574205525f8faa1c7292ec88510fa0eec1c8525b948a166292cc4bd09c9495e0ae8640a4ab17f45cd4a95814a028c3e987d51529494e25e84e0a4a30e6c568524f95f62eea926c4bd23fd492e7cd825a8ecf21f43b3524981d61792923c71f10ee0d62922c459248605ec653524387660d9a920c32310c9479644991e49cd7326c735523f981630cc79b8c2ca47b0e4c8e58390a4770084078523985521f3a918c36906ca061c918523786760d9491ac42b085a01b2919c33d0e020da41b287390e76061c2b0923185ba01b2917c34706922af2916c91910fa1f22915c881080e10340c582cf00d948a6380873ca44f158c0c5806c9c9716bc7255225904a1a942c85221a44219fc7b18de3244710c447250498c5a18940cb816b2091488647388e30866378a90fc789243b093c3b04e818fbe3a0290dc415083611545068e6ea43311a448a521788ce244a90acb8f0036006400e8abca427223c8ac52119282483e191886c95472814551520d867a0cfc8f7520b867e1c0c440833d16d60ce419d83e1097e1d7c3b4878904b54826017802d0e45481e02f8aa90fc5481638a90cca29b16dc8a68e62a4072e0c00d801d003229fa7b4c369017a3d7a009c0131ed1440600991008a23004c28844418026110289dc0132275014e00980529003004c4004c8f8026323a82fc01320bd384e0098e129343004c4d05131802644c2362c0130d891fce00987f29c5b004c71651178026445a887c013221d40860099020a033004c80c5037802640da044c0130111405e0099016969f004c5a740878026021a022c0130089022e009808a808f004c023500f8026403a024c01300912dae0098b6aa073004c81c4ad780262b5a569c01315a53d960098f649a7b004c69e4f6380263d8a7bbc0131eed2a5e0098a969ebf004c7af4de38026378a6c8c0131b21359e0098d669c67004c7194cdb8026336a68bc0131a2d01b6009806c99a7004c6694cdf8026337a900c18b02fe10227d2cd87149e23547e384ad0cb619647d251ff8ac213828fec5530a6546061679180a3f705f40af4e318cf238c28f7c01323dd47e616682aaa3ef060425051f5830a07428f9c17f02c13d9e1cf83271ece22928f8c0250bfe2ae21e7c36706d60f3c11451ef910e220480751ed91321da282ac01320a924a649488e2a3d71c0c40d8762a3d308e4829874ca0ab250c82a516b840e080465d4ac7877611645634d4b84060cac1ac403187760e3200bc3c31a2100562328b348027005c00a80131a9645ac0188d4a947b28f469551e78e0620c48ba51e5905a244a8f1c8410dbd47863c48dd8a3bf13ec2fd51dd8d2e23ea8edc111072d0d7620e80d106b947664048f32a3af131c375871ea3ab1684431459b8ad6166a8e9c6390b1e1f1a0c9c191032623ea8e8c919108a24528e7c3bd239b04246d651cb860a09727cbc6e50e9a10147cb8a92a38f24d48e351c9838e1b6a8e3c465122547160ef81d506a9470e19985ad149d470645d8ab6a37f194445e88d8a37b25146bf51bb854e10328dcc5750e95417611d905ca36f0a9c3e851b5854e11c420651b38c8a1b72284c2050a1146c63c588b2964b16d42f14b0591f636cc8954031802e004c00a8a830bfa18145928031160946be43e88aca35b16142fd51ab92de235a8d4c82705fe1d828d3c80f12f946962b9862ca347250447251a188a60ddc0ce88faa33f1f7c87c854911a946760558146a337114c07c8376a33316dc2f451978d1e230c47d8627088a04e420351958842256c5044e9d81ea04ba6a5c0150026005c01285b51d3900c61eb80308067352c5334031806600c4588519386d211ec1b551918956146a8c7c895122546364fa8378a3170c6c250518990fe244220fc95b1412107a8c3c6b70c7146163568914a307108c2024fbd918a113c7de518187ee0aaa8bfc24f22fb0c5c185517b849a11841c6517984160d528bbc4511f8223e28bac2a70f9145ce0e784a2a2e320943b04cf58ef6082467a88a4a2df06cc0d68408a2db06bc096516b956a45a63018a82a2cf1d7c8b2c765104e096a8b1c6eb0dda253a1f3c20907cd456e77890f89b4f220444386a71b4d45664a48dc8a2ab13442658cbaa2a7290456a514d8b0e1902788c20b1e21) (ReplayFast.packedGroup 6 0x336e0308cda9a2f018468b405180c20142658c061196101b6030806c99a701846694cdf80c2337a99cc2c7083d47ce2058405035647ca99bc775047632e665c88a4a66b1db41058d21058e0d52999c061221e006400e801b00921d8a998c6e70eda1c6a997c0610ce219b4036532d81d6060c0c29125110e179292fc6e924bd4cae16c822ca65305f40b05327878242c2992c6ff0e022ad2991c0610882239416d836aa1bb018400e90dca63f018498f86bb0d720062990c89512294c7e03086bb0d72006c81d8ab4a63b244c94d8396a46315842b185e88e77018411190ef0e761584918531b952232d497b887706f14c66609823b18cd48d60309234a62f01842889124a62b0b7416d836ca627039c1e48fe8a3c720fc8f15291923e4a42854c061003a42a294ec06111360e4c3b2929d0ec14c460bf92aea61f4c342fa85b50b8203c2986c0b9022532ce0d98cb29e1b3c347024a07873608ec3b886e704121c7c5428a8f152232d44e58d69251e1d3c1ba837923d209a41aa83590aee066c15f817112fa281a985c0610cee19ec03653099d724a3a983c66d0c814c1698185c50b862aec45c8ab2a6074c0464688bd18c54c0645c88c318c14bfe3e787c706060aaa97ec0610036006400e8a64a5f71f1c3e6870b25f30c0415551b1911a46c274dc88b1d354bde11d87770e9d4bd62c284bf0a654bce011852d05594bc6030852900da19ac0a7863ca5df043c1cb52ed842e407a975c83912314abe0d492ae90af1b7442b86daa44b13e42d0922494d3194468d46638dd239f43ea8d2f10221c7474081750586256c6628a69193e1a4c34b8662a5d3055420552e79012300a972c3a517e54b8e4a59240a5c3073c37052df939a39ba8cec62b0c4a06648ce52dd84624a3a96dc6cf09414b6619084a4a5af180c5fc52d58c062fda969c06110ca218c19085a31ec6359c47652d1821a021a3a3c57d0e8d4b3e5738ca4a59b112c197837c81ff03fc04352cb838e1b7277fc8b91dfd4b260048bf4a58f018436981cd152e21a2962c24d1ca502d605a81469bff133c6ff52c38c0a2efa960c2590ec14afe5278ae711f93bf645d8efd1a5d4af62c58dcca577357450b88fb11ee189417a85731cd13ffe3748ffe9bff1dbc6ff52b997ea0cbc5f952b78aaa14d295ad15311a94ace614820917b92dfe5bf8bdaa563019c34552af817e057a956c061122a4a7448852ab80c2006402952a98a7e31243288c56a54f041c2fa52a5849a0e3a951c3c3081a07bc12e48338d7220cc48852a1906a244a94fc0610036007400c8abaa53b06bc658529b860e443a941c1110be9443e030910ea503018435d903b0036006490a8047008a0e5a01ac34d006900de1a68036a127247c849400d869a0032935c5b524d540063cb90009e231f64788503990fa40e2721c3451c851d9e030817b00d91d8e3b38762806b23bc01a521b883a486a01bc265006d1c464628710a2d700b48b54b73917e2dca73cc02d1cf1424e45f9092801b23bc00650c7807e431a67ac3a919e9269e04c89a6a07f16e481f50e596564392869c8bf21a5381e3fc8e068d8b16d4362509d9196427256cc77115b1432e46390caa02b163c80a50298efe40a2745c6ef1d1540e64419038957f226455f4963917e258a5adc77116b5375644a8dd4a43f209c90f4e37918638da58cc04116314076383901c9ff723147fd4e43913a390a7b6c8c51ed948e63859238a2f70eec8bd50a38956428a85ac341216925b615d896ca1071bfc841512185fe448292ac58525014936395924ca30307d48c051f983d247e258ec0bf1639493e030801b0032007453e4b6b80c2006400e801b16d546365f6825118f937360308dcca21f006c8874f83913a3e0a870c32f06f13e261d98465071d3d5622590429dbb007c10e8f5e9db70d1c4444ea7912a16d44444e8d8672227408483b70725368e44e8109077a41425ddc01f01dd2ece0258da31d752eae19c8f5f24ca007c91e4ba7923e346a5d1c78d1ea92e5e45f841523552e3e069839d06ad2e2e3588638970f1a446e14b83879a0da254ac6450bc1258e20a88d692bf0f647c448ff912622222f5c2c3057e09a2030c0611db9028e3c08760810b07c412d406192be2e8c5cb80611db5020e8c68a9881031e0c44688b280c301845d3878d00cb251c847406180c22eec76e892d172e257c5d19255152a0214041808112c61b1c5c580a31dba1e4c5c3806117762ecc5d58edf151e35a4104888b11fe3a9c5c1870f00ca41bc2f588b1171e03241cc8db492c701845dd8edd11163a9c4b14b8b9d1a3b7254ac8ff0fa6438454a8b8aa1c33b74030892d17753c160f482289df704246f04ef785521f22773c0eb1e95355e2de8d569ae333646b84ed184920e3a764c01f01e53aa65438dc721c13a9e4af8ef6952b018454a8bba9d1b01849274e3b903a24d4052c45f1225028e0308bbb0e1e0294051886b103a38ea684c01f03ce3d7a5dbc32706f12ece4968ec897371bb40ea871c9717238c5db40638f120a0a030c0611766257c5d180631df502862148ed0813f205468382f1251d018e0318ac3196a2b146e380850106020468486c700c22ecc4af8ba30142027c2ff88ff173616d47578ea7171e0c9c5c583d31dce2e1a5c5c0a30142027c09a813701ea2e2c782837680c7)) (q (ReplayFast.packedGroup 6 0x4c645f254418b7a3c7aa1fd36b287b0ecc1b2463b8046007c2de863b02be01a426f5419811e0e2c011801f09be01a40af9418a85f248c6375411a822312aa0cc6af0c7d0e2e0488347283245342db8401285e1c04399878f0f0207e4444838b04c150ee79a871f2002300c1048beaa85f1abca175439a08e2292a1bcc8318ea3ffc6445435917223046425433890e120c4345425a86650946445433923a2484636543187924492a17d4190b6e008c31c852109c150b66418c7518fa32248ec8deb20011be637c8c82a85731cc4048c70a8331abca0c5429a7f23152a05c6b52815509e3578638a84b247c63554239906400463a542184763cc2a0fcc7716f22ed463f8bef183a301c503c327140d50764608f309e6b3cd463986ef18e1506e45c88bb190d506601185bd0c72505e29084dea82b23ec6f5871aa82709240fc54118cb23192a07c36506d60f34078540d864e4cda6e9c8931ba5502e31c85b709c550262ac84dea80f22642fb540580da14a480b52e9a46a4ba2a01c1af03521032a00cc7f0ca2316a9ffc06900d6110a9fec94b25c14fee3b6928f1ab222929fcc5ff18dd4fde2ff869d18dd499e2e19266a7eb111c2248c9ea7e7088c1e3836ca7e3220c37d85f70bea162c93153ef847220343a653af9296073c1e493af094a37d418d832127da1b7437085a31fc601b40c48136a7db1aa435293b0a75f0f240e7894b26d610d42d1908d0dc2018435486a527620c6c25193af10d14ec600d93b0a11b252c84653eb862e33fe23084a280c70c8c031443f887e33fa9f4c5b7229a3ac432053e7a6fa0daa9f2c81f10424aaa9b8c06d26d64dc29f1c15b1cc50cde19b8a40a7c3222419e833f00914f7e4428368a7bb1bec3c282171a294f6e10f836ca7973c7c2fa84f9272f041c9555387981e4e0e07590b6a667040c2fd52eb8df61e143b0506d828241b28edc30504b5241e35d8906a03b048c98649098206031a483c6b9221d24161a2834323dd014e48386bb0d72014c48489051d964a044428b6a9d971aec35c8ecb04b240744428343278a1da280ec259072e476c2f6901c9d970d1400c825925dd014e48386b90d76014c0878345003211d498e4053920e1ae435d8823122611d49cb805320722daa483d2eb120e3b2a975c01f275a4bac23a847727314bae9d6834512321d6c9774907920e2464975938714be4f142fd9383110e011c1cb490788ea11dc483939727324ccc045870527960e243b4533380a64cca9ecc41512c645241f553d78686021a9eac109077a0e32678c82b19e14f4e1268396a7a3179c72680eea79f09341c653cd8d9a17829e5c01d09e64e0a9e4c10507194f1e29887c6a78b13dc024538782224e1a8edd1db072e4bbc9c3938f277e01129d9c6070c062f128edc47723b54ebe9d793b299271bec64953c38e0e1da4412882700354f060888463072d4e9e27c846308c24e9a9dfc4f70ed14ef622c8406a777359c47653b9821e4e3a9dbc2fb10d14ed643487d319814ece0d9858f06124ec600c801d15654ebe2c781b30612006a9d6c10f0b8217ea9d5c4631b9a0ce41d9846125560e4a9d4c4f9274f006c9cc53a5906220bc95553a3904a209c95553a1936a25d29cfc8231dd94e7629892fea7370ce41da8f6ea73313dc27c801900914e5e12b8707003620dc6e05333a6662dac3aa88830bf54e5621b81d0a72701b49c8c4dd0bc14e3e383870500893d7e7af80f100ce08a29c6cd871f314e2e98585e4a71308741b45387906e20e495553859fc604d29c1d03b0b7e17ea9c0c46f12314bc635192f0a6ff0f4c0e78130a6fb0cfc19e8ab2a6f71f343e381f70555469e40891a6a6f30ef46d653778f1248429bac92100194dce668891310524aaa9b8c0e706cd17e6128889b072517ce2f985f8a6df1944315536d90be214416f536b886e10d403653699e962c040c3856100d94d969b2863ca6cf16dc73193658c720554294806ca6c7223c78c53599192231c61244419cc24d6447288e30d0211029b0c3cb1a3d3cc64048f311d094d7e49e905ea6bb08541b2535b91ce238c9acc7fd08814d5e10e873ca6a7168469a5185926a21fc9a9882b1052006c2349184a6ab0a9400d535390fe462448981b30d56119c00d53518db6217436e534f884e10940364433886610c4036534d91ce238c2198800a69714546635221927e488267dc6e91cfa1f5467d534988b20e3a9a3c8f91b6639a29a2c29d08094d0e1cc8369208d4d0640f882100314cfe99f87090e1629c299fc7c70f9e0c0c40f90a89aab18545bd8d54a67b037c2f2533ba6762f9c3ba8c70a6771db43bd8be8a44f31dc3bd8bee80c30184913522b80c248aa91bc061246d48860309220a4670184919505580c24152009c0610025440603091008a230184288444180c2110289dc0612275014e0308052900301844004c8f80c2323a82fc06120bd369e0308da69c27018470949a180c22682898c06122611fce03087f29c5b0184716511780c2445a810c061204140660309018a06f018481b501780c2405a00dc061003500660308018803b018400e503b80c240ea569c06115a53d960308f649a7b018469e4f6380c23d8a7bbc0611eed2a5e0308a969d5701847554ac980c22b22730c0611cc1378e0308de29b2301846c84d6780c2359a719c0611c65) (q (ReplayFast.packedGroup 6 0x1242f954918f8e1f3444184010c812dbe31c863f110610043e7451196de524426d838b28e2240c39394630e6613742889015003252a6541878d25f30064a5945118b6e518c2228e630c723de409c815f0a5e2994033817d25f223ac3e48abb100e22fc40e847915661444363944713fe2b9c683878d156952464818b6f0e4e518c1c594910366405400e8e6aa93316f4a47549192062dbc393838b24ce39aa7bcc5c51ef20062a33c1ab010e171431e4e6ba99e519c26f4b6f8716240c5b7947128aa39ac1c5890316de51c4a4894a908f15246735838b12062dbca3885b71952007400c92ab0092355aa2ac5b7293e18f2735c903061239ac8f85259a8aa2ba492c946511f549666198c8d117e4962a2ac9f11b6e1c7c45292fb982a0e945e6525998f252c4a2a871e96df3994a2991f116de524431c90150b1e496403592fa96df39945b7801d0c821394441946780d64bfa8f8c30920824bea481c38b29321ccc4819467298647c426d85b727d252240ae94db95061e34a59c08b156a182434e908aa3e352643c6838b29321ccc4819467298616f4a44869d0d5e007400c91f11569522667194bd0c71519e048830105f6522475892570c8202241fa815509b2531a99ec0190b0e495e2e292569207240c471848111d5240ea4c878d12053fc699e8ff0921b322ca5888a49207526448684dd09b6240c80894c30e660e2c222876b0f1e1e04a6d8479011252cc34694671dcb4dac19f8ee4a967530c23c80911d6252caa6dc9032932530c1c594db29832274a60451186720ecc2888364a9b70e2c23082b12932243426e85b70e6618e49f48eb10b1215f4a5e815300da438c190848105bd53568ec8c2b065210548a78962921b52643c6890ca997321460e8c7f1e6e2fbaa36c32927b1243648194c3121a11e40488eb107165224a4c8733088a51b444086390c82513c8c994d4a8db240c486949907161114a65946d29ab1a34808876b0f1e1e04a33c69d285e519c0048f4d17e951b61c5949912062434a6589032986243423c80911d620e2ca44830929321ccca3694d52866536634e949aa9ab0db4a278640a997530c23c809129121e046f685f0a47f30ac91f8bdc921b22744865495a85e1a7c9d8801d0032525494f490da9321e34a4c8903121a0e2ca6194c188c21a7435793b1003a006497e90dd2756422c540878f26e924361c5890d110e170c2e28ab5004a011c02283930c0e0ef453f490da9320e2c39394c092174abc31f4903a9320e2ca6585b709ba4fa4a6a890b121a240c31c8eb10afa52f40a994d7a1c601b2a6ad4c3289e1194a4c87330e4e0e2ca6088890d6a243c35080c329360d2c9b594d3a8660db2a65c7270b7a532c48694d18c72533e2a984bb09bd53369b5836aa9971ac4a6054c9985e301419483eaa98f0b7c03654c59d723a2aa61c08f1d62514aa60c8890c7a18e406194bca9330e2c22284c50ed6509c2db947129324fa40ae83f511d652f431c845b08be5056a2d868d0d3a1abc9d8801d253e2ae45568a7b123e5052a5fc80911f952f675884bb011552ee09485e4a9730ce41b454b7a5662fd2a5ac461295152ce2db949f0c7d4b9e9738c00a963307c1cf8c08a82b1ba43ea9414a95f0ecc5a354ad987652ae3048c64a95316dca47c6af113a523aa53c89d0bea3c64955810f09e60122a52cf4b2947513c9f454a18c16310aa4fd44f0bc9508e48e9422a93b32144048c7ea93715642d25499a84e4fa40d5944f0af5525e357801ca90308ac16f4b4391222d0aa13d4272901525648e8ab4a9033994a2994810d5e007427154819cca51aaa13c45b284d50dea2d9455290623ec5748db7114a50da453c8a71111509e1c59481284d524e19c8e20a84f3994a29949316de5244a1354939cca5172a48c5c30b8a022a5b7c01d00322dbc272548f803a0064807548d928221a2a45d48b118a2304616548b9866232464354819cca0e2ca4494810c81513e05d944e9be737cc502887aa023404461888c9190952060469480a913170c2e28088a90f315462285fd18dd521662985ff18d9520e8018c8ca903138c273802116dd51b617d830926d61204a28c55910d10e2ea36838b28a251c422d801aa8ff086416f547d90d21564270547b98ea322c64188fb1bd6497aa36c38b28a251c4a36801aa8cf518447d8d5f28cd51c60d981ab1cc551b6a369470a8f318345eb5477839a01b2a3acc4318da51ce3058bd4a8e30234a2885b7003e1794a2793e8a8db1c2ca3154518716008ca28946d0e021ccca38801b02b606cc31f8eb10a52137aa38c347060a51be15181f8a8db008c271546b8b7a18e2a34d1d91d723cdaa2dd41b28b551461c59450a8cf0024a1c8c2ea8cb3fd44628c30a8c70c2418087c8a8c32fc46458c0907522fc46408c8b266e307aa2fc9ff1be551762de8640a8b750d46465459929621a29fbd3f718a9515ea168c8aa8ab2a1466c8d5d159623ec4528c8aa8a3008c27184df0e021ccc034855328a2514e0d981ab0c7d514600f801b1b9a057c1808641110e07e2a0bc47708ea006a1c5c38b282e023c2db801f229a1794a27c17b02bd513644e8888a85f5094645942f1919512e6ae91d8a8932ff448f8c08a88f0ca46f95419911207e444b8260a82f008ca0b9418a88b04cc09a818101e5510e377874ca633) (ReplayFast.packedGroup 6 0x3ffc61454e3a9c630527ffcfff1859538e60c902f1ff9537e31c88a71cc952be73884e10abe18e2a2bcc2f1836112ca2b438b8b7a0e2aa2ac209180d39063378e40a8830c6c43454278032057a5c5cf810941229e31c9455011e3ac21facc4f0bfe31a21c5ce7109c2157c5c540c187ea1e34060427987960d9a060c38b284e4cbc06083f52882170c25e94af29be12e433293a30f260beca7b88a7120609e22c8c69f0b2151061fa838b0abe237a9d1c5b726c6223ca7185f692070ceca2048df8f1a13821fac9030182170ca5794df27461ccc1c588df19b610c4a6e801d097212ec35783f4a9bb0c0417d82de91bf4e8c39980c11206170ca5794df097212ec1c5855f29ba19ac03688df07eb170c321840107ea0b7c4309500a9bb4e8c1c5855f0182240c25d85c3295e537c26d868b02aa190c22d9496a95f12f425d85c30f9e518c64d84010c8606cca575415913217c29d1c903097a12ec060838b284e4cbca818903284e0e2c99785df097212ec2e18023004203042af84c50ed6537c28893a30f2a0c7c997842508b2116c222866f0cca50bca2b8f3528b65374a0a864308020b7c0fd90bb2a162ba447c942b25ce1c7c66c8acb114a0e7ca87cc0d2a1b1824609550b93e236dc38f88a52a1330541cf8bfeaa0f182463753a38716030448185c329be12f4011855f0f12541422d825b274554161a09088aa070a843e75501a6da0b7c9db884929fb164400e49038716157c48194ed8f1e1382a71c6af2555537e0d994dea8d322241a48347201d240e1c594ed0cde1994481942f265e0acc2ef80c10abe1914222876b29c61ccc3c083f108b2109419082df0542516ca30940d19062fb463e9469183550368239439158a2b2c5618d8719963574a6588f911f636cc46a88d925ce1074a0691d929fa1a4c633540d98f62faca068c18a9fb47643ed881121c9518660f8c09064e5182a7bc09129f95376997842506760fc4a1882cd081618cca5ccb1d0be551061a3822aa02b1ac42888cb11e29240e22f80c08a231ac4a2043f1867653721c1c1af255509e61fe83f105bd03061c582790e4e1444a3183830f1a03021c1c023120640540d9801c81830e2c06085b71c8d03061c580c10a2209e4393946329da19949978383036611e478e948e8707030428882790e4e518c399838b1c8e177c337932f070611e40d781a50f1e3f8c0978fee8707518c1c1878f285e11140048c31185e2f746198bf518423fd41d48b0f1586357447c880708c643c4a5343839df20e0ca5c40c18a2209e4393838b018218c448787c6a9eb199472354ef985e340c60249038b86240aa69c3a3266d030628882790e4e518c1c585bd112a22244818e47265e17d40d780c11e3a0112481c0210a62240a288c2790f1a1442a60c0091865237e34f86cd0d964edc00e451184f2530428881b307161ccc357869d003a526c18082fb29a6336c16f88df276d534e288869d29ea53dc13c844529de0e2c13c94c109b6157c288869d0d16062c0c481b30d5e0074184949b0e66534aa7fc66b00d953f6a4d93b6a98309e43c694c0a9df1e3ca7754c1a9ea53dc1c594ed0cca19bc2ef82790a221ccc2af94c0a9f7310ca7cc60918d953060d984450f1e53bca608ee523260cf40448478a9ef1e0413c54f58d621442a60d4c108c253ce357801a96df220419e833f201d144628885c309762dbc1c554f197e64b9c65254e98312062c1b554b5811e53a2753c3b529711446753838b29da19bc2ef82790cca16dc399855f088a1e3c3c0878d29de3b948c98511067a52d2a77d42f202200246168c31185630bc5ee8c3317ea308440483a911f2357c5874ea7871609e439394ed0b6e537c3388781288216dc92a8ea71e46190aa76ce47071553ae24284870dc150fe19c943ea5c324dc97054e5876e52e2a5ad4bd0c8552be2c7801c9e3b0a7c00d870b1e3947c619c94aea0c706bc0d58087068a031a65bcc31183a31fc6448cb717dd139675f8db7114a30bc5f68c7d20c6306a13cc38b0abe45042de8279112a1ac42f8427984f20e2c2af9141296a06cc31886af23e211e400e92ab113a34cc27254b58b7a09e41c5855f228217c494585f310fa06bca318478a4b34dac1b34279a9d61abc0d9838b0abe4504a1385b704f2223c2fb92ab06121994a4d94ed265d09e63b584c5088a53941c594270cde53ac3468665285e157c2db81b30d5e37349d194370732515c79a949b265e177c270879500460074a5a83090602438c240848d26da07ec10f8279026e49629d1d141280e4e8c92991eca76f0c249db54eb8716157c8a094270b6e19c4a7294eaa9db251c87154eba9ce4a2c2f98eb1035e53a60488478a9cf17cc9578642a9cb1ac4a1385b70716538c01084bb1205538e1c594e18abe1382a6fc08f03563ac432154db927a446aa54c3212919509e1c5933d8abe139a5b7c0211207190c288c17f0356057a1c5c38b12061444a1387270e66518c5b784db28e252a499e94daa9534d9c73182a107ea1f24a48c84905bd2dbe5b781b30a22240ca13872728c64cf41c594cf2922163c00e94a896df144448194cf16dd537691a836aa84f509c28894dd29be240c1c59471267a16dc73894910c82163c200801d0f9e21f480754df8a22240c1848e712921537628889030716499c67194c3808a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85400d82a3048e0c64202836104f555ae07280ed0b6e0cec3b5873309ba48dc91a806d0732101478482a105320a740ad8ab515762ab4a4488bb0d1a1a84a4a8ab31d2e20243c08a7c9ccb391c73284e2a8df196462753d3a002327473e4ed7803649a480f82f910d1369604f8cc6877336941dc8ed727a549a6a37801a9ccb1ccc06180c11cca495c26f80691b370cec2118d9b24d1546e40e94049ccb0cec2a98e65246a1ccc2028f0907e205743b382a1053a52f27c2c93911c5030e0618f851ae6237c2af8e710b6e546aa94c259071d5406aa2923ca9eb2f645458bf2a8d716dca2b93e91d62023ca27490b921617d2a26cc9d0e353e162718d738f1a030a31dc36b06ca0f4407840c38c76030c3378e468187030c3c0863b1ae63e14a7a942e9f0b35cc31d855f01861ccc3c78e470bbe19947c28c2f2a4e42a677294cd067a2ad27c2c6650b6e3e1400495109f0b2dbca664e6b9fea23626b9c0c1112a14447c2858d09f532a608292aa8c7738cc65480c30ed639ac6b987810f1e18eca26946b285e430c8549568a163532c75c9500a15351aca1790b1001242a4a1c544d8c76030c3c787811cd632a43b594cf2a2650bca2695292ad330bc6418bed18fa306c40495379e6e3ae46525529a89a533ca89942f0b7a4044a94868d0c7154a6a9b8c2b182e2fa4a9c844b074654a2a9bd5211e624c647e6c5ff1f9954866168beb2a423062a26cc8b27ee5132a89c5bd0d3a18e231dcca901861e043c78d731cd61ccc060863b28d650bca898ca91cd6030c3c0878f01821ccc6b9863b28d642c67738fee8c771dac31d868d0d3a50bc8588009298230bc6168bdd18562fd41d488092a6d42c61d98f23867222748588baa8c77137c03494cf113a16f431d863f255e3c8c2fd839709f6024412e55658d1a1b72aa0c8091d163a1447b804105e215d40cf912a87eb0fd44048c4d0bfe319aa8ad10f25560e32a51c58b09f551aea518e90a89b533ca35507ba6d60f1c1b240bf817e01126b9ce6b0186023c7588ed70f0213ec83d8d72a153356491f4d738b7a35ca83dc87f00513b5e0d881a90c7d39ae65480c30e661c9c06087810f1e39ac2db84dd23a641eca2687a50f92547cab28e632152526c2db91d30f4a3b5c3e450a9929654523d2c8212682485400d924f25fa4ec494f90a9156a0e8c197844b0f49513683d80c30e4e39ac26e87810f1e1cccaa094372899550604682610b6e00a48e984fb0f8651340ac81a9010e07e44408d32a89b1acc731507b81861c9c73585b723a61374654878f0e660304a269569285e50fc004907b25fa1f24a8f9541011255941a28e63111217bc06355698b6e474c4a5943f20f61f24a8f95651cc65456a8a90e3059e0c84ab3c6d309415456a8a85e4a0f7201c410934100364bf49d8929f21521b1c55a88bf06520ea420a891d006e41ec57488f8a5f3006497c8a82aacb5534810829b284d513606187271cd616dc9eb944caac71a8c73194370342558642288470dbd39ae0618727299e39ac3e387cf103e4d542de8028aabf05e4791555d882a32945f9555b81d24e2a8e9c52f23a5556614d955786260b7aa90c32f07465482018c045008e00c2aaac339076a0d92aa9c52f0d3e18e2aa8c63d0c821ad4758554f87da0fa4a95c197029132a68c38ca8aa4b0fb41f582ed0525534645f9524a30f1adc04780c123a221fc8c3863d0aa63ac440e943699530304a6885b719521a8431c86a1126654aca99c81d122d52966a08b0a995353442db94a51952526c06187330e4e2074a8f87c92a9e54cc731890110d20c8418d82aaaa6720743e4951f2a9a54cc810554fa94a20740608f849f8705f47e154a5a94a53462de94d0a3ef061c8fb5533aa66509aaa6c06702a60224155554b893a12841e98f80aa573ac4a9586b5122d534635894d0aa934e841065547865e306a679ccf31149551605c8044aa870f1c1b45541aa7e14a4a8f87c905365452a9fc7c706061f3aa9ec39f07562f02a9dcc29194a3052a9ccc2b1ff6305aa9bd4651d2d54d610981f8aa6720d4a98c29b0f914f5e1a293d6aa5f087c1b2552d92c62ff2453c8a727d236142f2552b8b123ac2061c5bd018554a62728ae8aa4f50bc0045525882a0fb2a91c5f70172403a76bc5e528ae14bca8f951505360b2c166949500324ec492792fd28b229c455a8009287e492455e90311dad54862259336aa3f1c2ca8ed3550f91030ea7080c329da154c271951ba8ae1792a1bc14f02b250dc03640c39d5a030aa8cd2af0be5545603682ab01c60222a6fc89d16962224087870b0089515e31c8d850c813ab6738879510363ab2a1bd0f1010d4ae67a692b8818716f406153d387220e3c022825325553ffe2258c0e9c834fdc6454d85835a513a061c0c31c82537c73884e109c61904034900501763612061d4af0d3a030a7f8c827063651626f5cc2f18ea320c6448c1b0faa3fec6f58ffc871750dc45294e3158a2a1c7ff40c3a95e0e2c06080c2969722742fb40c3a85e13143b58e7109c2138c86180690abe4c1c80292af035a030c5a587890d5e509c9e98ff128ad4f4e44e93d296973fbca8a83c9169551e6a3c8c6eaa2f3cc463e5515a85e544e0048c2f2a2330843048c26a9c730c42258c1c9fff538c2258ffeaa0330c463f8c85183a53de4048ca49fff) (ReplayFast.packedGroup 6 0x103c2f786af003a526c18c8869100e23dc5738d87269e135ca428d9711b24f4ca084b4187721e5406086af003a0c64aa544e38b02163c43443f585320c0ca28806c8773055439984d900da1abc00e8299062a109416f40278b8600a48e9953f0039004e2de802700260fd201cc88b1229004e35880c30b7a009c1dc80131236238c01c90af24ae138c1a3864102aa00a471e44e395762acc48f869d157100e606080131236009c01c881d1f1500e606080c30072004c01383b912361e3446f8e7109c6156492b8abb1566247c55c8d351681004e01385bd07ea009c7c280128f831c9c44443fb911624b466840138026030c1dc85bd004e1f041fd90af0c820fe40aa802924ae38f63c6879311be138c0358559045e1abc4a38ed710fa416469fc0ef0bc90fee35890af24ae2ab455d88bb0d1a0fea3e0c013004e16f406180c111d61f04a449585068e4d123e0c6b128b642bc014868d07f60d1ca5d43fb8f0e1e4c3c692570ed61c345568ab314fa29c45a194211579004e01385bd00260fd631c855311bd004e06080c300721f0401385bd01861e3473884e30c820fec3e6881d108a004c1fa4a1588061f3a3e0c0c101863e3401388eb07ea222c496881d12250fd6013878d018639c492b8a7b0f2629c43c38a7d098a0ee454082091c0a2a3c4e58a851aba2aec0458089008a011c2de94af0d1a00a446f806b00d203043b58ab3117248b447b887d110a201c1cb8abd04760e6c4a38269061a51f2013c02707ea16f406180c10f82440406080c30b7a0fd401387c1123600e450a92570c8200a404483fb0f9a238c40e9494942b154c9a747c192363e3447687c119c64d9455a8abb054224748c38ab28f833e343e0925700522ad455d8089124652543508ab88f833e3448d8637080e10241a482a70f86021c6739494804f030406183f522fa00e434685bd07721dac0138e3d29da154c92b8641156a2a041fd95770f9a201c40e88451566238c74b88b9157500e691c86371151009e69f917d0d1a0fd475685bd01860ee406084c50ed63e3471e94ed00d201ac29e85530ab2495c01488eb156a2a040238045011229f45418abb14f6022cabb86e7114a2b145658ac3150e361c6658d5d196a1c6c3f0922d10fa22141cb8405157a1f0401386b11565009e19386e7142a009c01c88b90c36027c8d0897d1cde0c8c7e39459157148b6a8d94052762201c9364f8d868e3e3271ecead0f2a34fe3c787330e4e45f41fa85bd01860ee4060876b1c7a34fc916834705523e6c0fc522d8d621a349168637080e10241a482a7010e52cc541522da4ae00a43e3933f156a2a045598abb100e560271ec72722fa0fd42de80c3077203043b5922d2816154c31b94cf115210cc3468e3d29230d241a083f7156a2acc55d90470f9222e4ab74e3da81618dc20682a11c7a01b2a05c64107f61f3a916c727018620743e482a1084e5012454c347115145f62de86390aa653b48be83f5018616f49b282a1018210942028df1120652428c3c81d245945f606183f50b7a4d9415087270f921ccca4883f5018616f4880c42526c90fd61fa891b11c6461c1fa917d1ccb1a74a1743f5ab060fd42de80c30182461c85786410052502c73284e311d644041fd884510be53cc123c2470615502e2de80c3230e42bc0149583068e0304a0594bb880a0a8ca79540b9cca0fd4271917d28b60ee406185bd230e42bc320815500521a3475695831e6a0304262876b081e0fec19193430bde544c357801b048e0c2c403884511ee3a5c5748399094607449ea950b03f652ec13d534398f2321c9e98c8ca30f0fd42de94aea2fb560c1fa85bd01860304aa8815b1cca39c4a05801b10560a8c123917c9ccb0fd47568794920320ac49a94408bdf320c64493d318e90fd67198ead0e4e1cccac1878f1202030c2de834711120ee4060876b230e42bc320802907ea0a74212840487eb05548578347204201b42ac83f512363994a1743f58d1a516c1a386af24d208c47cd83f51906545c64543f59f3e3f8c946868d28b60d1c9a195130bde1abc76b8497092604d4ac383f51d2d561e62a94198c0e2f5a8c3c3470c725614758957501224a341304901818616f41a38889230e506435a86a11202526c76b5419868e18e4ac28eb1053a0244a0c55858c7218f42a9815500d9560e75685bd01860ee4060876b29121a34857925700522ad4540808914fa2ab4abb86b1156620244608e971236238ca4a5577808a011c1cc839f071a2af2756d5770f021e247565581917255ee1d48e96aaef16f43c080c3295e39c4014876b07721e2427192570d6255ec270806b045e0d1c3579576aaff1f54a2a557d990631cc6018beb183208247b3557b898a2ad4540808914f62ab453886e904120ea438f8cd91596229448d9495220223b2abcc58b0b1e1da2abbc70724d2095400d5575853a07e2ab9c27306155156a2a8bee9f2b252c36c4e658d3e3b5a6d5ca9d0f5922a6154840c8773030c060833b1cca0ee42af85df265e48d47ca83f0877336ac3c38e650b6e17940729249018636ac454833b018239c427094af260e223c35784fb07722c742fb48a986761c9c39984dd111222a491b55718676108ca18556f900e3a5aab5c4dd07e136ae73285b724923fbc73280c31b5603042db85e52ad639c4a89556d8676)) (q (ReplayFast.packedGroup 6 0x532a318c6311b36544c92a85bd22fa17c28c3d54123b145f62de863d02b6544c92a8ce3113a044c2f9510187360c9c11d8bb29b37073c9a846358fba331a318c6670cd601b43c780c30b7a366c2de8667269e19ac036887d1102227439e821b044a2bdc318840b08b6057431a910129853c062d094ea9b3745f419d8225299a366c0ae8f01017246b4321517d8b7a199c335806d0f1e17c46e292550c860574857928d11120ffc3185101a202130a898cc531ae632226f7d2551bde0122880c4f3055d431616c8408a15f1bfc3808044a0af31f47458c82855f170c00e815b0c85030e82b85b7055e0304009855f01864504a0a505781864cf400940c38f020306009855f018603042734e2d98a635ce3018c42818303046b984bb0b860abc00984b91c593e0e42386e09c5b190c0bf951890bb223c2f8462f8dae1282060c78d0e66030c15780130abe533c26f80210b8612e4321817f02b601b471680c1086244c442e88450c5e4db2716c73307e248dc07881250be5030606180130abe533c15784df0b86190c0bf868b0e4e01b43c780c1251a18c2481cbe10476303a318c94b06424d3c250849d039e0f6a061c0c300260abc2af878d22824d8a25ec81d1935030e0098665265e19c42db82af0abe030425e91410be2220406184bb0c86539c3ca815b0c6122ae61f860918d118c618f934f2a96101442e88450c5f0a64a7e40c38b6e0abc009855f097a45042f88881265e0304061922b02ba530c14e934f080912f6009932f0b6e0abc2af80c10e66136c06184bd0c860574a61829d071512f631a9255245617c21c5c321269e0b7a1c0c93d1c590d2e25088ab09350abe15780130c5e157c3c6879311be450492984e70042008c33885df111e1acc9d1903f11120e2c793834b070238021c5c90301390dfe19c8f82855f38cc009855f0716139c34e863120ae4014009855f07161a2c0c5818500ce12f401186330c5e03043b5878f0f0242bc157837ea15f1ac4a2d942f0d1a102494682f709360e648578c831916306c63e942117d942bea2d942f0d1a4fdc6cb8e971012144661e860318990e2e85780130cca19bc99785df20ae136c31884bd0972008c010862f0d1a157c32284c50a2243141c58deb913a3be21c5d42f0ed6430c6f5838b073244043c49129a05a0e8ca8751018f2a087c9b5836ca18b1a34262876b220243145a55101a85e430c1a58deb11120e2c44c95092a2253ec88092e71dfa300a880c415073e4f4c60c45ef980a322461784150bdd42be06080130c664cbc2af9057200a0a64838d34f081118c682b84bd002618c4a9f9004a0af004c06080c30abe137c2af8633245618bc997905721fa0d248075057868e0a7420650058d5e1acc00e4eb58d3e1a8c00e4e6586762222720cc53225231b271ed46f18d134d619d842307962d0620282f7093902769a7809d00d9278e14c806c810b00246184013810a004c25d85c3005212e40108947111e4a542fb48a79876312c3028bcc810b004c25d85c3010a18e242fc3230776126a1fcc7d518590e1e76b89e2810b030400980850b8612ec25e80270c820084802838700d2229c27343f5913641c21c3c023004212ec2e18641200a019c1578179005247ec357801d06ff1e3c3c0831b0942126c422830b04be0e1c1bf87c0862b2fe41048be0810b021421488eb010b004c25d85c30052021473286b50d420074a4d8900810b1ac4042409d8532555a042c013097612f401385c300521904042809d062a12ec2e1864107f212f47e54315813a1e243c0885f108a055425e84b9004603043b583150676101469a806b055a0bfc8f64315a8b61a3425e85c3098a0c5429e84d71c8254141fa8b3316ea2ec46028c89190631d46208c5117da306c10483270dd20e6c92f947b1d6a2a14229841b083a357473791a711ed0fd634e9439158a2a1c1fa8d970dd23ff4abf871e87eb30ec71e8c4a862b008c115806d07ea0b7a04ec155062a2d04211876b098a103c9a184bd269e135c04e87949f0b09341854b4189b24d3a18ac0c1098a1dac18a8b41067610147c28c8b2906336456588a527ee0e6426b8365059a01b27c2c33b080a0a1c18a8f3528b613143b58f851912320c63e8c7520021f544048a8519d21eb27c2c33b080a0c5469a84d70f2a252c45a8ed78bfe415a71ec5fd18c934d61fa806c96830c5442f8845097a0304262876b16821abc00e8d3500da135c720809da8b61a344a588b5251a38f404e4ead8bfa31aa71ece3d2a123ab460192e717fa301c3ea86591dfd3ab61cf8603181938f64528e97158a50ac543949d2002365a69ac2992ae60b7a5a0c3150f290fd614c9496877308245f643158e661364357806d003a0a649b64085802612ec25e80270b8619040aa802901822d043c483150676108c25e8405010a0bdc1fa40858046021415643159682004c25d85c300521abc00e8827062a1564a2043159682004c2e184bb005219040aa84bd004e0ee43c480c1062a1abc00e882700da0b54a6c8868862b008c11584bd09720c5403685592a0a34d4413886905ee0be420288810ed134d6011801d055a096c20288812af10c5625e8085062a0fd416f4085803a138c165840511020d04042957896831a7400984bb0b86190401484bd004e0ee4a2d868d098a1dac3ca90c31682) (ReplayFast.packedGroup 6 0x34e46228c8b0ed600cca178ed90d3a366c7d3c60f17ad34e669c8fa71912310c813c60f22be2f527d3d3251f4d00ce30a803317722cec6408c8b186653046468c8717e2302419484150d7e0ea467988a5158a361c6e391c11a06258c81985d1173e15345334033a02218540198bb518fe32246428bef180e02141d486bf22622292019ced9202200cc63e8c8317da301461780372a4e10548ec85bd0d3a2b9c31e89ff02725322019d0110c2a409c0198b8917ea300c6008bd92a4e1afc8988d29075a457c5df513195962b0c6658d5d230d00ce81380331a520ea41d5902d22be2ef2019d027202218545628acb158636dc6c38dc713fe332c6ae921b2a4e340c4b186bf0a9a44c40198b85230e2faa019c415065200dc81983a923b2341c47d8db31a822e7c5d68b710065486e5658ccb18562f7461683a910123a2c74b84e90d1a4a2a813d439158a2b2c5618db71b0e332c6ae923f204e300c6008bf31e6e2f62813d02722632fa4a308c7aa04f548440494d5194a00dc5ed4ed9a04e3b64a17866528ba44c47d3c91d17da30146178c51082a0ca490d8a9320ae13a42de889d1f4d486e6e38a2522be2f4a76cc6451db2322c6198c8d17e2302468183a91e593b6676c8c7f191230c46428bef180e00d41d48f2123b13b663228ed918fa320ca778bed180a30bc56a803728953b66813836f0c8a404430a9495158a486c76c54959a5252541d48bdf205a180c3328be0a92b2fd45fb95270c0619945fc521b958a2b2c5618db71b0e332c6ae8e6b24362fa463d8c011856518601b94d4a437404490d8b8917ea300ca9386bf230d486e20a8b1317222f7461683a91012461c37787db27de476474b86932435409e3229027285e199469c945d99164ef6622905d8c06315269cd2b91a72411c8be891d153231fc5f78c1d29c6417269cd2b918fa320c5f68c05183630bc1cd8f370476112c69c5027a77a30cc6468c09204e24329ded0b1277a50e463e8c83180a306c6178809082a39729decac515962b0c6c38ccb1aba39ac91f955d082a4b9a946d34f23f53ee620587bf28b92cc69b2863f110e1efc2054731884a0b442024725953a1eaa318c6310e621c943e9876b0fce1e3c3fd87f91a7a214442a8155269e2cc48fd8fb90676329c8d68cb308b653ca8fdc34127793ee69a78155292e06cc22d91fb0b6e4cbc320914d003a14d2598d34f02aa52540aa949116624a34a4b844528b619140c29421094a50bc1cc9461293622945998b75176231f46448c8317da301460d8c511f7231aaa4dcac51596361c66588d52995525e24e84a103920f6aa4ac33b29d22cc2a48d32f1cc5520e61a8659187133de35a8cf687ff00741ff852b0c8551f64148868a8f711b4235801a8c6338cc318526186924982706ce0d11f1510699785e8a5f318f431c81550a4a01b2862c6450a1a18e25afc15d19c643f42038643265e50840c585550d151b6e2128f9b2ae918de36c84970db518c6061878f0c621bf479891750c6e4ec435986fd1e6245d49d8815b16be0cec39e8225043a16f431e856d0c8614a4298806d245651045594b5f8dfa3cc48ba93b102b6117445490c50e7918de31886fd22ea3cc45af86370d664372862caf7218a089a31bcb5f0c621bf43c780c30ed618dc39e821d0d661bf48ba8f3125f151be1e493708c6f1bf43598f3122ea18dc15492f9803a4be231bc68d197e1f243e788070c6e51bc0d986a322de22a4206942f292151be346801b253e00643639495117255ec5384b5f8c621bf48ba8f310f1e030c5af90dd02b651bc19d873d044a08742de863d0c8615b4978932f0a5214c4915868b156a51060d79440a8df1bf4798917521ba056c2de863d0c8614a4298873d15ee51bc113806d068e062c205546f85b2086c20583491569437600c90dc96bf18c437e80c316be1cf411285bd26ca51469979421070d51060c480c696bf2d7c318522f868248ba5afc6fd0f1e030c5af85bd1e6232fc3e484fb0be217cc440940327c945d64109174a843199ca7f51df803a4aac8ef4f318a5e207c3e346319e6231143188c8b0d3a541a99ec665264b16dc2f0518b88b6462a857c8f71012365a798c6310d1a516c3c780c30ed61a7435786b3285e3cc4857863123f71a7499e4f31a3f631f45f68c831e6208c411d8c1b06822274946932525de11ac00c51fba81a4cf42de8fef1156178440486451d2e47ec8e79046a687106c46c4631a68618c48614def902a25f2318d3430c62030c6f790afa7063fba6f7c6310b6e37bc9a1942f28b61e3c3b590af16ea2ec463e8bed1882320c6028c6b18361bbc1cd832704763cdc7988a9315321a443498a4f13ea2edc1ba80b308a226044c9860b01f942be3189343285e1e3c3b590af281b30f43048c66a15f16dc6f794391596332c916902d1156182479b8c0c9bdf4a3437f87011bde22749d690aea81743f4997534592fa276418853438c6216dc061933f8cca178299ec38702d94ac60ff832b046a25ea318c631256205b27dcc39b064e08ec79b8f3115262a6434886931b0e27d47e3929106ea1f6c3ee8fb8a56318c41c3526d80d64ac2916cbe518d23cdc60951fb90fa220444e873d28722bdc5628acb1b0e332ca6588d911aa103c1638405088a5032857c87d215e17ea8d6cf0908160c04156517d923a))) (q (q (ReplayFast.packedGroup 6 0x473aa8dcfc7198d54663068b80aa2f18345e1550f8012309aa85cdc320f223eaa83d0d320f1540605d836aa9af2a5ca6b54ff90420c6c22d92c7094153f691a833b2983101c202815529810b9e8298d0705ce0bc413454f78fd6030ca5d54f3973217fc5d054ed8472205494754d98a9a1c6aa6ac60717a95306150806ca9771fac29494b38cce1592a52cd87150e1f7c99885491a35526e020803f0e9d52563738ac31aba2b2c665809f11ea067c947874b007e525293ec41d24f9525e36c87ed284152562ba912a9d8b1dac2628ec501813c161668f0489a313443ef871aa8c315c48c850a5918223dc5738a9d1b0e2ba44f88efd24be400473e8d050a920b0c0ba856f214a4642a2ed287110e4dc2a25cac515962b0c5438d871996357492f90011a5e39f4745809f23b20b0c2a481751c914a1e5438d87250d510649f88ec99c33a2c2ba8e85118222945628ac3150e371c6ae8f1119c247640cf82f11c9201fc64f90b301aa284c6a58455224e0c9c5275439818617829d7d0f70f694eb651184d2a70f508436c50ed902643b29bec20924bd4dc654e8d871a5e43146824fd5a7663f5299bd3ab07214a2e4a594510dba1b640e685a300d91ca63948c20a43730ac4048c2ca30f03948cc517d95422baa009ce33002544c64a68a4e8203040402250b181ce0db2648c5b71921409e34e9010997b371c6c389631a561f4c65e5011913a16f494591130bea49547f786390c8619ac9574631914a0dfc30486030066178433284e597fa0e7c609437f97ee0e7c606403397f20e7c60740138c621cbc3b5878f00261bf43f3803318662fc462284e50e7a07ec112821d25fe14a4298806d26fa2acc2e2815301c2031c1bf80f51916320460f832f04760e8c0818dbd00962f5a272cc33188a1e3c3f386fd0e5e549c39e8c8b1e622bdc3e4884710424ec4351860f27fa2f5a019c0130fce1bf43c786310e5e1dac019873d03f6089410e92ff0a5214c403684e517da31046178ab50b8a0cfc0a980e1018e0dfc07a8c7d18360cbc11d810317a6012c1d08dbc89cb1cbc01980130fce1bf439e82250c6208743c7837f0ed61392539c5b7204d139697f852900da16f481384e50f4b2f843018bde89cb4bfc298852909ca0e6481883a3157a0cfc9b844e5a5fe14a40368531202207ec3d28a7309c9409e0769440a02316f4a17891d28421a7455d8ed982a618f2272c5bd25fe14a4036853128ca139457488f911f6201c34687c92a9a514431e4a7380da112c9b58c0d157a0cfc07083670792183c5e047a5986230846158bdd14ca302c53985c5067e054c070823b1a52031c5658da1020609b40258bc2806718c400987e70dfa1e3c397876b0066310461795270f4a31042de915f17a6181499f8c508f4b30bca9386bf180a0ca4644841517da31f45ba8b3328ca3cc430a8c1b0476112c1cd904313de27cc75f8dc713fe332c5748d2b06ae53241f481ff01560a1c65f87c9100e1e943a888fd031e13b4275869912ae29ba019c63100261f9c37e8f310f1e1cbc3b58033196f50bc48e8c430c1e180c5ea8c5316c71a74223c6651b3500d620a832907d100ce0198c3117de310c6038085006a0ea48138cb6806700cc44e85bd28ca1bf422395270d3a457c76c8b63100e1f1c2989255275a17ec088951f00893b665ec8bbd082a0ca41d58cf30c0e03247488be096c7388c6948ac31aba23e401b8b6317ed388e1d483ad177d2d8e01b860f177d1ca63018c22888f3084a88915f03fb183c5e14033a8ca50e45618d5d03fa00cc61541fd8dfa07f447c8ca517b600dc5f94033a572411ca1c8ac51b8e52945618cb51596332c37e8b5517222f745fa8c0b04764cdc1bc8451006607f64038b6280673a5c3a68fcf0ea22c643788951015232f41ac40138c62004c019942f03fa311464593af1f4d07f63c7876b03fa322476c8bef186231fc8be8c1d29c62a641d1823b13ea410a0fec78f1fc61dac48e8ed9185e2fb46418c7d18360cbc79b823b08962a644fa837506fa0e641d080f51c462f4a019c0130c621e3c3b58033191630cc0fe8c450f1e1ca41db8fa683fb320464386ef188a2fc46468c8b16fa2cec5dc8c1f065e0e8c11d9337114a11242238ac515962b0c8e08da1199632d4a2192f706f2202c27580b327ea01fc4c0895113be264c147897b03fa03f418891088067004c318878f0ed600cc6448c4321621ca41db860f17a900ce00986310f1e1cbc387876b00663b661d987289a7314f40364729867216f444e8ef90dfe1c04394950127bd28c65188b66806755a40198d29206234e41d18bdf205a180c5f086651dcd34e66068603270d29ce5ee83a3181500ce1a690110c2a2b145658ac31b6e361c4ff8ccb1aba32d491f8d3914e62ea45b68c3d18f6305c19783a308964684652837516e6469c11989b1042200cc8a78faa806731ec5618d5d182e32945b68ba9065e34e41d18cb52342469c4ec8811158a27fc6c3844b16e62cac5658da108320c440198e6f2052526c32f8bcf0c8a31342db924894e7548479b88090dde3a2c8ec8b51171a303447b93ef09da113c4ae8a730c121a62397c72f018134e65f48beb29ee2f6a019cba916da2cac63d8c170fb60cbc8d08ca5234e39ba009c78f0c621dac76c80330e5e004a019c76b0c621e3c019942f1db2) (ReplayFast.packedGroup 6 0x214ca4b4ce39bde338a76cd28f05e223e2671d589018652eca10806d26ca338c0aa8883156a22a4154958d034a55843e44defab12557418f8da5884a18c2670c7ed2afd211645c86910d26434ca838e6f1bde23e2318c2a124c2566455a4447a97601b44228ed9156904369b58da481df1a340098ce101de30ec304860f18ca111c5e640ef99c21a340778c430c12183c636844717a903be670810d002655740778631265e4c940608561100918c62db80131e6a1a3403580670c6203048ff91411d8a39c43e9802319b22b7468d86452912539a318c76b0b6e1a3486293250cca3fbc2ca8630a18b16dc99f949e9f9b30fc455860f0cca366c5e840ef8b6e516c79a868d0ed62b145438d871d8a3f343e98d1b0c8a03bc40285570c7103be5628d870fa63eac543871d03f6431433180ef1806105461650c580d62b149c383f101d6198c9454fcd958a2a1c762876b218a2b143b58663158a361c6168fcd28971f8420b8faa9f9b1dac7e6538785662b143318fcd958635745658ccb158a361c5d68b71165e31ec61694a5013e4cf47e686910d26434c66350c5958635745658ccb158a361c2db868d0cc62eb45b88b2f18f6529404f90c5265e524431c815500da1544a258c0320264e1c3468f94a8974664075928aa18b2b14331831f218a03ba331cd87150e16dc2e3868d0faa4dc49048809101e2ea45b68663187903be1598ac31aba2b2c6658ac51b0e2eb45b88b2f18f6300ca52809f01de4e1e7e686910d26546a077c31f00ce16dc346866519c610944a5950101de178a862c06b158a2a746c385b70d1a10ac10f83f105be03ac143928b0faa34bc86287b2a51730fc3078bd099c3004cac7868d2aba3384428885510a60e1c36c942105ba565c1c34ce180260434346955d0ed6030c6709237a5160e1a7e6cc6718d22c8c5d0944a99c33f3471683871e6a1a3430a86bf246e503c5628acb292a2a1c6c38ccb2b021c7490489631f560d4c6168c2316aa2e446708c2aa46f0c7c0358fd512964daca804fcd9f9a516c71682b31e6a1a3430a9237281e2b145438d87270e5254ac08fab0e3a482438d8175069e152452785cf1732299aac0c7d51b2d52565618d5d1802300c5c4949523b1503e7ea85bd222618c291bc0670d1a0cec215821f246e2b149c3864519c6503a91bc06b114a0e6491b53879b0e34bc6cb410d821a2a5c3f6885310a21a3400993870b6e4cbca48863902f639c48cc53878d1a4e1c1c3410d821a030c34695810b6e4cbca4886390a521d9c2f1559ba02639baac6c70b1e62562eac5801aab030434ac08386a73b008c384939cab03030c34694bb284201b4ac08ed98b8a3b62ac0c68d2842499c06194bb00da5604422c8450e163cc4a8f81c126a1562e410951e9663252c6fa410d96621a34009810d187652ac61d8d3f2b1936961e3894b1bea54041b6959501e10436598868d021a34fc6d294fa9d331c2429884c31d32405a6d2c10d01864c943468b31021a34fc15994650ed61914aa99563158a2b2c5618d87199635747358d1b0fbe564c34886932b16340c20c8c0117122c2c5a68da4ab172c4cac55593984e340c5fe558b97ea2d545c8958b1855558e452901109cb0dfc30484e4aaa734fc061949f99223fba69fc5b700d619946b592672ac6527a086c10d070d057e10f806b26d6566469f410d821a030c598955d0ed6564cacd959300ce51943468ac302be171431e86392aa64abc0ac942724aa4d0414d87c9150321f42fd415f8d1a499c033894b02be1c2c8788f31108e208436f81c70035057e540808714ca29f4194815f0dce29042d3863cab3b4b5c5fb559984260a7c16f55938d1a3de2422c845108e1b627bcc21f063e019c03583c712964dacac995012ab20db47bc80f0821b030c598955d0ed60434716959915b636dcacdc5bd204e18c2accc645063e39ac4a5840f2b2f54047ea5595838e1b5c9a09458aa030f4c0e784a497071c242988af896df530c5b780dd17050436aae821f063e019c035868d26d6043416f85c30e1214c414d8f311fee190c80b801d108e0684370410d843e0c7c035868d26d60b7c14f829b1a7e1714a8086430a5e495400c810d0be5564e4a581c71be9540619f95009a7f010c02383c704f52cc63468d3f10a2214c3f68a9726ce0e1c0aa9421166256460c186deab1f30ecac6c603189545a6294818900d934feaae91691a7e1a349b382a100d65634109838aab1b1a349b382a12b1256342129260ab1b2ae43048a82ab173f1c6d24d3f8b6e1a343328d6b19c64d940aa86650b6e55fc18f82a1018652ec4a58425071609dc25281cf1a7d45a68b48386ab131c242988f3122ea0abaac1c1550c854ba619d92e900d94b768789535100e4b728b4c0c30d1a55748b494210b7a4d92ac0ca830c0600928b4d4bb05420c7c65f934f116a0b7c930821322d152ee2d194baaaff10ac18f82a1043e0b7a0c8c1910d913ee619d92351f7117666e385d906b155ee63e8c83101222e45d88b33214a23dc75c9056a78f40dc55a8709278d2d7e2de815d06922d7c6ce840d0d660a9c00c50378e160d1c81b5577a4723e34abac529269d55ce1a48b5eaadf22741c7556988b6117486e555d80261e529b3d32f26cd51fe14f947eaaaf16dcaa8c0ed0bc955363068bceaa8329cc0365521913a)) (q (ReplayFast.packedGroup 6 0x3b143318a952b252d3e0098a2a921324244229465009a23dc47d8445100e091c077955d0c1254447f78ffb18260f4c4d490110d8a22145a74909908a5194026824701de19944844a2b8cca544c738933c9213183c813869d1b364032422c2470ed621144848a2b15d236dc45286091fde0e645fe839f1462304a515c845048e28aca7c4b6f915220f40ad958c94e71c2c1548d13068e40643e4852f00ce1f4c9b38d210d6607ec6e6926894db16dc2988e9902aa19c43204a2b908a091c077804d117223dc47d8807088a40dc3048b5f15721c2429887d115f20a9c8029366921303bc2db955d00263384060d32f01821782422c0ef0b6e004c332933d01830304738851fa1fe2a5a123c0ef0b6e0134aae876b1886147c610824717ee24244228ae915ce36dc6c388a52ac6258c7f7837f0d661f4c084958d22f6523a422cbf7184222e461e8b9516b22c5c3cb8dc311f63fec4228445181a558c1dd8fef0d5e1acca8a824d27a9242645c8c3d0dce19944848ae913e23b149924909984223dc47d8ffb100e11144848c0c848f308445c8c3d0dce198c57488fb1ff6111460683c7048e0ce44d4466393e23b14862451faaba310c45c8c3d01de01343b5851f17ee198c61c8a45158a2b0c6c394a51aba404c7e38a2a948b22947f7839906fe28c644e91cc94572c5c5ca8e6f188622e45ac8dc311ee23ec40a844512fa114c6068341077626a626a8fee8cc730f4373876b054a198c4528ac5150e3b1499e466386fe0d0422c85efa69e530228fc5b719c24cbc28f87eb2871147e99794fd25d201b42008a731f720302077c797009a004caae876b0c2a03bc5998b75176231f463a8c411912314437388b90c3617bc602851f15ce23dc47d8807088a198c6178ffb18363ab4484c3bb06460a944a584a3093a07340e381cf00da535c02882d90b4209ec126910e8cc731446208ead18a23104222860517a62d7c34e93c710a64ff228fc4cf0dce2a1c6c38d2309a2404c93e82031cde25d451790eb0a3e293c196895509d626a22f7cc51188218142fe8bd318d60a949b581cf166103be02680132aba1dac07785110bde563c2888e2d0dce51943cb86630c36180c5ae8b991636308c5fc8845114a0e1c8138032908b0ca420a8ac51586361c6e389ff294a3574681944b11f62d9c83c89cf02e605ac1ad869984065492331cb1716b22e546108c3517ee198c4528ed7204e0dfa331cac51586361ca528d5d289649f4a8545efab1e38b41c388b90ed60a942738663158a2b2c5618ccb1aba027c6e188fb0bde180c45a45ef986a17bc5fb46638d3a503a2f7c445172a2d6458b88b91b0e5294809927d1cde25f49a7845329820d0460640ef8026563c0778510848f0a942cd40ef81de0e1a086d44b2a0d03be077804d002655743b582a509ce17bc37380670fda0c7c10f810d15d23adc7ea85bd0d3a3a64123410da8ca04322f7c69d246d166e19183c712964dac24e42a58b4653da123cb6f086a5662086c31f11f611141e3843512961272077c0ef0d3a0e1a077d55d19c248da026c0132aba1dac30a80ef16ea2ec463e8c751882322437388b9009a320c3ea8809021a31441238c05054a30bc2f78963099a131c56d8add15aa3adc5508d5d20ae1eac47c85751462146a152c8b91906111c63e88090dce31045d88b7516660f743318a9315ce415c74288f90aea0bc40cf807f12fa275415244479e22327480942a58faa43dc67d87ad083a2a7c73789f11d01091e63e8809191222e43468247185e0f1ca2e8a9315ce3a1447c8ca50462111460d83392add091e2db8c7d1012322445c868d0cc62b9c47c84452ae6091c997949125f2561431c919902b62ad49c1876700a21484ab64247867601ac10f907a821b31f4641880918ea32243ea8bb116ea133c2fe8dff285a40042ba819f150a44ac54882f11d0901360778c8911721a34aae804d0b6e04346028447185e0ca42cd932f2922499c31c81390a5214bc036814f02a6437455a882106320a94123958d088a1f4c9ec459b985e30142db801318ea31f4373868d0ed60acc03387ed1a7e030c635859b15b63adc74c86c115aa27f463584150b6e22e4620860b1fde41ac2258e5d1eda00d44038139050e43c43e48ab5110a037c484459b8d223014617832911722ec45ba8b330d1a53bc322865b1cc6541c422813928be2b9a223c68d26ce1fb418f95891b49043602685b70d1a004c086932f24ce18e4a5785292a810436aae868d009a04343f695528277196c3ef8d1a821b33849b3404d81de322445c801318ea31f4373955d188209943b58c51099e338c0868c05009a404c3f0944c809b2ccc5ba8bb10bfa30bc1948415099e1e5c45c86e70c2a111c56d8ad513e228ac5238d5d13fa3a0469185ad0b56080c4a8895912aa25ac5228a6d13aa25d42cd95250276181434c804d09da142a223cc2f0652105426786e71cd6191432f84470e3e2a145478a411ad217441ad4447976249f45998e6f139a0ca420a87970dce2dd4346820321d6291c5008e392a4904360778c5118821a342fe8c6b1bde03bc6208c5119c617f4635868d021a4e740619421088d0436671868d00ce043493685bd0c7a18e49578f79a4aa17ca086d55d0d1a087c18f806700d604347bc4ce381de3144620868d0bfa31ac6718def90a2) (q (ReplayFast.packedGroup 6 0x118c0e847f3927a1fcaa4fc39b074e2f0290dc88f0b7a486aa4bc30504c5349e10480d31a4d3a6e1e58e9aa92b54ec63c4edd867a3b72a47c91f001152260099311911e16f498885f4a8db16f442e545f95b63eaaa2ec1af289b00840894fff9ffe308a988c5f124aa4c42a1cd2e7181150b661f88091889509ea158c78a847313c4048c54a81f0b4c16c84a0a81b30744918c12a817319c4918c7ea7c70e6c60253118c724c4432153d988ce11a486e53c7844a1cf29cec5890a694e1e1118ea6a70305f403653718a9253629b6cbff0dce300290cc93724314d96a1092f10c714d0611087f0a67f06940d78134a4b30f1c92c4cdd8a52337299ec8bf28d94c964158467122d4c762e29572a62b128c24f8321088505e636f81a102f2509a97ec6c7082a4bf201ac8bf00694ba62b085e09d8b10ac7624013a5d2004a928c32f082a4942798ca971e6125c64648970a5f3119c67852e9926a3bba963c341258d471e44b91c6a5bb0ea45ab52c788de225c9b9931c9ddf1ac477752698fb22b6291bc6332815486e31c92550be138f671e8c84a3a3225c9c04eef8b7a3bba8e6c47512253bbe44a91d1202a1ac40d78eeea333073436f518787a6128a013c7090a62009a888c81d218943fe4408366a18b1ac478a50af82060112852d4c3020617d2845c0e90af5416e150905b197e2aca83dcbf507562f0a82dc2a124c1237666d88dd063a127282bc2ff03de098a820c8c520b5409e75b8e84a0230b6416a827aa01b03a47484fa59b0e235c1a78fa49f9b4c549974e77873e39da7dcc2a903f128ae0c0818306cd178e05780d6866f19142f1404da1d60cdc4a74013809a004c7c78c551456430a7cac3ab17ad3e3e7558c8a9dcb2f5c76bcc8b1da3183c6224ec5853a08649b64eab8c06311269fc347081532de2678c44969f113c47e404d9c660132594c8532b22378a55ac1b3222129b619388c10dce08241cd8f370ba62a4a152c301080d0136026942f0d3a0a924b8c32914810a965a7840f196e3224026942f002631d463e8bb116661dac30a8c41054a320c5368c2f12e228ac6284a6d884a4d3ca108a6c92e320243ea88b90dce133c6ff942309da13ac5428cd919d22b743d587ad11b60a24330865f12e12a06212934f28423262152c04d002632dca178b4f0f2a0c8c15285bd1652073c0e681c7092211fc54b806d2b1a0b3c65f8ab52b2a4d0472195130c7a334c58e925515012ca6026891b285e2d3c2de82a5269e2ca436f95130c7a211c92a817d255e01b42fd8b6f859e21f46694b29996e004c026891b285e2d3c6208d3f18a20a949a787950cd6508454b82cf165232fc19183d316de128a74cc31b10424b1a5a7c04d285e2d3c65b801318a20134a17891b1d313a8e14c84049d331e5462083232a022ca272ec66f1cc241844718de31d5605f49f491989a7f0a946b5934f26d605f42218a971a7d38e66f18e2d839a1b8a65bce33196d37be95785f49b4b00748454cfb952e20848204ce3a69e116c2504cb7996e01325b7c5bd22be4ff4a5a884709f61f2443e85f08ba72a1c6e385d3149d2d8e00f80f0952b0f1c10f827a94e73a8c1a4888894db168c7ca4a45939a43da331c603173118c64608f8e809b38cc0264247913a0eec0afc9091c8600c2077cc2706522ff2060c71f0a961f92026c0130ed6185402680c101de31d4abd8c8881df004c0778c3b0c0618246258a2b18c903be009804d018216f4a2d8f3501de527471694fb11ee199457489f11d8a1782077c0ef187a180c304860f189a319c5b18bce81df18543b5804d0182516c123801302be183c3188ae913e23adc07786632002211627e8e8a8cc722ac34e8fcc8c6323dc47d88092436112c4558bd122be3062123cb17172a30fc40488f7214a53120afc0c1009a004c0778a2b295a004c515940d0ed6004ca2d8a2b29f63cd430a815f15d227c475b8db70cc6354452288ab0c1220247458ba12149057e47b8809115503beac7945b1c5a14442de90af15ce0e1c6cb869d10124dc2060c247018230bc4228c6b0ed65574620804d191222e463e801318ea1b9c30d8bb116ea2ccc07785b70b8e1e5c30a815f14da2ba457389f11d6e361c4ff86311d8a3a04a2590d312f2256c4ea8a73180a46648c380ed28ae3a64294806d152e2ad414f870b067a4b72539c99f0652511c01a8a47016e05242d9807b001e0a4a536c8b911f63fec2228c1b07761b147f7490986863b42318ca871b0e3a04086415f985e22e42db876b0c8a4cbc33686710fda0c7c061863115d22b9c75b8d871d3253bc10f8ee502bd18c63f688f711f63fec4038445183643c41dd8e43156a1c24298901681831dac077824718fa004c63a86e701822ba475b89f11d8a29b43188b5f156a2dbc4844631aaba004c0778247191222e40608ae71b0e1dac63e8c750dce2ba475b89f11d8a29b43188a73103e208486e81b327c529ce00980ef048e03043b58c7d18ea1b9c5748eb713e23b145368a73156a05746ce95688c63191499788d90fda0c7c20786308183091c64488b901de16dc026801311ee23ec4038445121205741a490fd0181242681b85b7278e2ad43f68a970a624cbc87f4845802628ac077424781de004c1238c3b145652aa123c0ef0b6e091c422890915d22b9c4f88d870c122d3c6368c670dce) (ReplayFast.packedGroup 6 0x49542fb4b538b7a223c539903911112ace22d880706062acc2078b8b081107ce1a3801b1112116c18d82a303e60c2c2028807081e2aca55cd51b123e2d4a559d45b290e56f447b4a83928e42b253ecab3150629c45568abb14fa2af455c891f0eee56925afcb2f16e22eb466343ff964e2da45d28cc683ef251c7198031243649b41c08fb3111e16f488d8b5f14e60ffc0118347111207b40fb8fc91a4e1174aa94d2787ba56e44a3945b080a103c9a7806110ba156c27484fb0b1a218c3b58d27189a546c62794231206312c3ea8f969a4f29b46938c71190231ec61e891f29ad349e53691b72892247c69351b79e6a516ca4395b32b5e2b6c75b874f1d1608ec5f543ff928e446c44785bd14fe56ec44491b708ba116c1ff51b78b7a56125afc9472236486c44785bd0f1a22bc98e848308ba116ca5591df0d162a6cac14a7f809201142fd43819c6616f44a38381236e2d7c44790a7223629fa5afc6b30d5e2d7c22d801894ff29fc0124381911e16f49ad838100461c2cabd84fb10b94d6e2de935a87030e043f5946d2b1201221c0c5bd0702486aae1c39d1d7537461ea8dd0a63b16f44478edb24da4c74ac2d5852aa7044caa95585811e02340ad8087055e0ab42aa9070a6b72d7c0ae845d08b636748ef43818d16055432195530a620112018c45900620d041df84d52b0a16f45a181f304ba0be417f840d1f02251c2514031911e0efc6d6811108b2390cac2834109aa16f49ad92a51212443c018852b0c8618e40aa83810d16156c2b1894706461e4c436559f911e04241e2959f09a9570618c824d050553f63c694fcab7f1e4c4af550fab56543aadece0b2b653b6e3808eda854b0a9420551b78e1214c48028821236d56ee260946ca45b319c5f28777245929fe53f8601157156e66298c771886133ca0f55b78faa300aadac111255556ce46c8fab1c7a1f54a0855b186320a0aad7cc130bfa3032853c347214d56b6ad58bcb0c0a30e29adc88f07864a949ad4de9911e37a2ad5d5ab186a18045e255ab8bfa182c5e355a38b7a17c42fa92552b4556a669e8736ab4f17341ab4f7d87863df295bc643256e18f2386d0050e194d6e35786b300364d6a952c34108d64a92ad2c23b2839568e58e8642ab430b641174e1b8212386a273c56109cd567e6e68392ab33128c24e818303a13b0e76188f892df25bc46c556d928e55b2acbc33312a9565637e833b043a3ee2ac9c067044a345a92bd2571565564639e80c30e7156164488341071d1ade35b958188e62452951c89106820e449518396aaff23ec47b8445100e40da93bc70924ed55ee29795831e6155ce54b9458aadf22fc4628c8ca09f2314197904e83c31bf40f0556d8f1a22daab4c7d310c9529644594a4aac7252c18d87e7104221929e7c3c1279d541e3c995069eaf21ac7ab8864a94f180490152a188ce4a82a4cc88b08ce52629e5c019003a4f2aa52c475293324b44158912a8c7006400e801b15054f2e00d8024a6eb2a8451f4fa5805a3e92876c77121d925ce408897280a7226402943818cd20e02594c85116514dbe48e94a4a6d316fc9e5535b8d66526241cc47510714bbe35f9374a503225494050f5886e43d2922c5a926dd3a4e03093689ca3226c7494833912a20ca6eac34525dd10b6216924496d720b4862870323ca375444a89110d762dac18087d128c6155c6e692f50ed110fe49f843f1ec64d6a560c943158239446b352bb91864aea7cbc8851f2d043648f810c92e7247c4b94f71a4123dc21c0c93d0701242e2de890aa8771c3ca1d4bb3874e2eca786c7711e1900de47780369503252c5404b2980c22ca29a2c09b26894f2e27b94149683116c5a051ad867646b236dc3470db53b2e2da94a6907320e4765532391324f2a98dc06b26454a0635c9280a62708ec98d50f580ce4c4a04fc76d013d3a6619d90f48dab1b5474c44479176111a69ac45b1a6953b63b894ec871701ac1c5546b8bbe51aaa33c1b328cd4f7601193dca7df1bbc9f74d7b918635ea9b7c8bd26dd4b4e4a592d2972f0ca45cb508b8ce2422a67dc06719f548663569218952b0c7454a5529913654a2958c6f3256152a63ff94a8a9a30ca4a685447917e511a9b4c2dd26d14fc643e93f09d271c1c74953eb87764faa9e0c89d27814bb638092eca64f227499353078b6e4c1a977c89d25dd491619c92449b4f24dc6d3511784b2445a80cc70b20314c9649a9324a8c31504a3054938766524a649c89b19254fb635393eca7130cf49c452f381224bca8c8c5412321381e37d8e06a20b250c882546591de5192aafc1a12abd47f625d91fc80c30b740305561901a08fca21555d81565492a73c73729ce1ce2aa9c88f0be929b65368c66aa8321b47eb85a4aa770d5c4b889e0aa37312448f8c549d833b0408e5515851e39d2a89c949116d48ce10e9232aa1720248e08ae71e65430637e87e70e6e1ce4a6790c0aa0f0f6445b54fd8dfa1f9c39b8739299e089410e92fea9ef087468a54e7a99e5366a9f91f90f9d535e26793d2a98b252484754c190da21ac3f6883a81e302ec0bd80f0a9771dc492f54af97e204745ed4d2798f22fc45eb8c1f0dce1dc46934a6d98ca31246378bfd17ca31a4609877114d952ae2b1855b10d9336e3bb8be691bb0b6c472438199b619d433983c30702359c18e88dd094a))))) (q (q (q (ReplayFast.packedGroup 6 0x58ae3058c36ac534f148b35025851a0fa27afd025191902e65a380b91ebd589e38284b922cd5896ad68c48a05f40bc60e5007a00e3232b11cc5918c21f5462e56219886133c63b561f9c9a01b217ec2fd1c7d58766b18ded011e4c32815c69d2055586e45c8d1b11b215140b49338ac332fdc5df860b17f9585eb08930cac1f582cb078d62ac2b19145805613aa5e01b26b1c5b5111e358c6dd560f8b6a583cb08c08f036237b49b1560fa61a044c2f280210d021382b06c9391d8d582e2da888f0bce4f4405c80212c1336eca5185f6ac0f251c88d56058f0e53123fac8e70fea3d8aa22c1092889580e60f8c8104762edab00c22500d947be1a491eeabff13ac2768ca0822f0c9c5428a8f196a272c6b48bb704da045c1ac55fd895213ba954d2a918c231b43238c528863239447184311ec557ee8b186f50fc557e637b8a4eabef392c4c0478b911a1e2c45741f7a24207daafac6fb1bb2324c2318cb08d0b158c34255f3952a01b2ad8c24f2b6157c649a8df4a7b74dac9ed806cabdf06bc23c55ed87560cb40658358abd72a1c92f82031e22361c3748d2f1cfa4dc41a7841d149e25d47258a66abd307eca6c86e50e3d579e2c1858f0dc157960568171197557863058c6eaba703b41e8932d026d57462d48c62927b10e449e88e4a913040c9c793c523d929fe2fa810714fd4646612896317f5461e6178b971809444637d8fcaa1df11140e79186a02b464414887b2996f315465b8c789aaf574c62846a18d4257448884b778fda2ddc43242d785ae0b7425046b78292549235ac78521dd1ac60ca83ee8d431adc35886a12ba2355c35a9489105234d448b4d57aba2578435886a10b7a22547e98d5714fd1adeae886b10d6e40547e955e38fb61f744ba4ab9912e11bc48a4aad803a006400d8aac8d6f1ac4350847302b61adc55c887f0cce18f2af0c6b10d4257447e983091e29574649986b0a7c31bec9f051cd8386461a67bc82b239932ae22f8d928d631ac4ae88cf7195600c231dd4e90c754ade0ad92b6a4531fec43350818df642026abc5bd035e06ac9148d5694ff006453f5533926a54caaefc1ef04b5577611d826eabb7253c4aa8e6f133a0a2420895d982920fb2aebc707168d575616682aca5d7094497555d39882133c63a55d1aba233dc0b640a38df6028aae8ccf7070d573e68b95cd844201b2ae5c1ed0459572624e84a3269e4dac16e95c78306110a8e6c897239957166338773187156f6abd8c3d2b771de463855b998ca248c63b412b894204ac24e55afa6762292914d2290c8544b65c4912d17093e1618c8f84ab4b37348a08768ab3331dc7028beeab1331dc6ee8c7ea5cb54f49728bbeaa5b088413e52298b0a12fc95b4ea3843a48a2238c4711d451ec6a968c2a8f5f1ebc3d85585990a1ba463b543785ee47e241ac467106a245a933d2670c7218f4294814f152e50da3f8c2250fe1553e3e987ccaa570a1caa751dfaa560fb2862c87907d533de44a86b1218a16dc9928935122a33dc23491de9fa30c747e85583863e087c142421b8e02086c39c557b8eda1dcc61d48eb900201b447582d90e71554e075836caa5b300420a8c7ea18b208c49a90c4aa1f13e42f8550798ee301c67a8bee82b3056495b47af90de1ebaa7ed52d184d328e3828ca3003947be1a391eea9af1bec26d8edb11120d240234ef583863bd2a53cc8318ea1f54644546d8ef21dec5ef4cab904632aa7e6c341246d33f61a18cfc992316dc92480eb07a23f341e88c91018622ca926ce710f9a39c492687d09ba7493406146b58d6a374a90ec8312439401680284bf21813d7e7af8b46a89320c43e84d47928e351aa16cf410061508e8de8030a7cb395400d53cb8da6338a781c8b91e0623da9adc2cb05594c763e990faa623162c2c7875e85fb0bf417c8760a5270a843f687c8a4db16242c28e50a4c3170c2e28046a45743046e68cb10ec145f646087ab22fa3cca023c04700921d92651c4f51945486e3f98bca94ff007400d8a7ea3eb1c143838a7ea36f2ffc1938c149fd73fac62a50c18eca4a6c3af50058b1216143af4feb988a3e5e3028bd69eaf50b461e4f45928a541a018c031111e1a744a4911b22a2568a777c5a10dc139069f28a970f9938ae37787ac9c170a949308347011134d62d0869f10d60c8424494210dbd336e7158cdb1875349e7d68d3c99b7336c6384bb3917223ec7058faa971f314c621860517a92e2e45c929296a70b6c1164ab990fe48ac31e43138626338a559c181094929f6028828494db22e470647f3864e2e3a386c06108150f661ec8f748063223c018892d1dde22b21c0c45f122900c61c08031111e251c7198dd122362a0c3868f271c8229b455c950e87031fcc01893110d661abc447870d14fa251c6e8911b1e4e4ae41c08e4110420c6c7ab876b2a1e5124a8d8ab917964c645f28c3918ca08245d94a7d8062223c6e894fd0f1a4302539c0d306b51c3601893110d661abc1df894722360e0418d84612b310e066d294a7279507de18387d083e7508c6264031870207dc4a3888f0b7a2a0c018833b08460f2c69a88891fd61c32018c0311f6638cc1c081f70d1a251c88d86b30b7a223c5418a7302261abc1ee95b914da2ae40f9825f14fa401422d831b15660c2c5a991f519c6158c7a24b53911e16f45a984030c82) (ReplayFast.packedGroup 6 0x62861c45d003138769e291ed1c3a373279ec5c50b86021a70ec1b31e79011e02382810ac2158c86183c71c3a48c612582151ab71e246ad50c381ca16ec2f44f1791364eac9cd4e1d810e011c14085610ac616e42f04281878e40d49b59612808f0f1c4428881067a0cfc3c480470502364470e84db0ac244749ed80eb06be48c270ec789110e0f1c1918e1d0ac617a4075835f14f938766c8878905023c5c88e83c727b601b407580512b050a06861835f067a220407680eb01ca1c0c1e3804724620a0470e52598f6e1d7a918c5611c3b01b40288e1c85032204381921d110e155c90584c30eb6014414050c38e061e2493092591102487491890c2a4b30f1c1b3925900c215842f4526190fe221c2dd85b92a86085402350c3a4b2206c90541c18382430a927c81b0e061fac43385510f8d07064a581c0a42b053c32041c18f121c0c90a83190382386400c41c190361e2438181c125091d763f585a310c5070690a8319063e1e24125881b0e0607043e388630aa21d720e0ca9710b6070489d86e0a42b1e2440d88650aba21ac3f685a1253e0064930921504961fb440d87030fa21d763ae889917251d763ae924ea42b1e2440d87030d8e1d8443f92150fa149863c4881b10d616844328a97253e00643f6855d0e064a140e0824b24c14a7e3818899243d4a1644c8760a4c3023491782aaa49f1c0c97a9261242948be9a7845d0941485697892f4a407226c1288789096947ce4138825003147ae5f98bd9208e08ec7b04f319286359c24f4a3b9b3a14bc35785bd0c7205fc3818f30896b1c0c51d41e3917a28045318adb07d60fa431288db03c612d42a282bb20d946563819016a21f32247818c8aa1bb0edc26a501d926635d435386dd03464072868c9330d4e245a59ecd5d196a3fec59e811ca0c3079c12d50398b524ad2666cf37199a3b327a1c2030016352c1aa81711e85324e44c92eb1baa09446498cb1035e0e4c27b93d69d331aec35c80189b1b00f401f8bb716a1323e47b82f511f520061e98d8c8fdf273c4a8866f828a549231dc6fd0fde11de47187370abe384a217c4770031022649c8088879f133c5e2408b8bc217942b08766811310bc473808b011219bca16408b885e2394473856310020cec00f808b191e01b474c80bb2635022e0338189079d022621788e511ce158c400833b23e60b447b2806d0c7606240f483ce810f022c04480870031200619d842f11ca239c69d8801100605fca74821d235940ae3bd937ca01f1f7420d8faa9fcb0d641aa8171058e4652766c3a304763d5266fcdc3102615d43a84b4b88b248bc1cb4abd90f221d43ba8a8b11ea534a55bc8c7156d2aee3f786fd21a110c61018e4b149d072e0e58430955b18ac2a288d494e3201c7994a65859609fa3fac8070f991d9649192848d8f1e248f541cb99be1fd2012c4650719006e33c90608033006400d801d0086009444785b5201d009600d801d00320094021888f03962514a31860520b2480a0e5cda50bfa518a024c0e9039604ba021d0dd0036007400c8043004a180ca3140438036007400c80492556010c2da940680871d9486e801d003600640098043298616d480788950d79010e530924f14e2006c00e801900924aac02194630c1e40e4a6185b5201e2d2c901868d27da48549c18a651186178485b86c7261619e40648327073e4a7c6798e9725fa201c40492931559010e02192030c1e518a475c7d32661010e92780430b6a23aa021c01b003a0064024804325563b342f948eba3fa298492486c714e2006c00e801900924aac81c94c31a662d2c34693ed242a299446185e5073e03a474b88071012405c5564765a1ba29c400d801d0032012402192ab221e518c30186090c1e40e4a618765004a369490193ed0d4e493c2da8d33192a29944409215157a2aec26e8ecd0bca492406480e90d8e23ac036902b1a2e0e7c193929f059a0b64679840b25f93b363678ecc957b17849e6930b0d960c84a604abb803a006c00c94630c123694a6193ed0d3a29844618603004a01242da860f2406325490a92ab1a662994346903914e247f427091ff0cee4924363839f1d2e201c40487c7155929c655e924f14e22aec86e4a71a8c62af4927801d003600643bb8fb314e12af63b5801b003a006402492ab221e1d9681c88990ec92aee3b9946294f725047f24a658032007400d8921123a369455d9055155a29944048899249d29964908da50036007400c891d157610fcb218e3314c200942d486c724422994194904520aa2ab45608a7b0dd2291c5749645113a2af2b22c019003a006c02492ab089623f434685f2ac87007400d8019123a364455d564189d217cab1fcd630bcd568e2c595a2ac7b179c2af8f4aac7734b4a508c6cac73062c34456378ab2157c36f563598aa1964646473b86721cea999c10702064f9402251f591321d7c441933323e94bb644c85ed036243028b2c88f1c21421644686fb22ca42128b8c87907560d5a6eacc9309ee09443c288990df645c49758dd5008e0d0c52f92ed2b69468e21c87f7234558ce28b880b0f55362e6c588a4ac6316e426d85e900c21cf292bc02724ad58be3508c1118ba20748e3562d973a1a845dc55d38b6a3d2c2f384dd0d0d32462da888f2ba632449c192490abe1a1aa2fd0e728bd34de3c3888d1a6d)) (q (ReplayFast.packedGroup 6 0x21a678ccf127723402899d13317fd519623484a083eb05fc900840703ea0ab2085cc3306523022022c10b00894d669ac8c2d119631729a9d5d118a946be22594be915f24e43c687f7235e4d4c43e88af091e23929a9c7f70f1a24e423b51af92721e348d787f712721e344368e591c254be618382f910c902964458931014928de2b8829113aa28dc03f869728c14b660e7894b0949468e2b182db152e34f44024da38672119444b838f12564ee448b939f10524a6c12e81c703ce128ca1f8bab109e19dc36f492b8d4e4c92355ccf70d55241e18d84670945228e8d190f51bc500961cc8bd9208e0eac5de88a317ca368c4918921021222745f78bf1004a24ac97c89069b47228c5ec83ab177a0e7c82392d917ba002449a846519ee014c6d152d997b20eac5de9047073228c2686cbeb0faa2f9a451cbd90756411c1cc88a312962ef40e792d91a1a3cc67988f629a1b2ef40e78cff1a1a00642d092d90c8a2f645f79353093e1114232845917e22f74a328d0315aa357447d868d27f94d4e5f78bbd039e33fc68680190b424b64322840f00c24d4c222846508fa2fc4a2c9385900e2e2a9a9c18b177a073c9a984a29a1b2ef496c81cf08c6343424f84a303164d4e16a84430682135296cc1cf19fe4d4c00c8105039e4e12798c43b25b134360e784631e6219f46864cff863633fa355c8971c4a486435554f7839e25041e484391bea129487a83211bc63d8ca7b43cf879e2f1a858c679288142263819088879b0f34858564787de382c31554f788725102473c14107d51a16473868511c91aae35580189d733ae4545545389ee4f827f4c0230e0253da559c4391bc61ffc42a8ab31fd13c3e37d8f0e92533d8c49440e181c2021a9dcc6ab2771421625c9084a86f222c49788ac9ccb223cb228e64a7931bf43f390949577157c55d53b98d5a0062705ca4b14050d2670582a503ea0d240434f6f84a21e247b785f927724a72959c3c12791494643188650b4247f4a1b87cca0d3207c41080189e9359148884f21911a41a24f6c39b13d920f64a884c919891ec63f387eb0fd21f4c40388210f72207c40d883f10861edc40e80190356069441e84630f6231dc63f8f21180e307463f8c77034a1114252839913da2fbc7a483d519113d262228c7718fe3074603839913da2fbc1e9839493db0c9c76f89ed19ad3c863738c1d191a38346188df517de1dc45458ccb094a0f2c4f98ecd1911383619d840a8f63207440d87e90fce1edc410881f00321fac41e8463034a06cc4208843107e201c3e984450f6231e46408c1f0dce12941cc8e0d18660cbc7908df517e21dc47a44f219866307c6408c79088a30249288bf107aa3c84a75942e9e433fd4b2389629c1b208440f90c28f63207440d87e9152e1fb43f387b71042207c00c87eb107a118c3d888b9034a06cc0d58843107e201c3e9844508ba12941cc8e0d25724acc7908adb15aa279475f8d5d13fa23f468394530dce291c2d386432c9a0f54602964b18bd59365bf8cd717b22f8cb25c623288d514e1cc8c1518ea335c1ea8be69e4322e43e98f2117fe10544b188db123e19148f18c649e430e6445c8841100e1f4c790945307aa301420a896311b650943229198a8a7201c3e9964b0ee2514ab25c8b90fa62f6420a896311b6247c32291e317c9514e373945329ea568e20a8ad0a8a72a4c54c8dc713ea335c5bf52b3873230a46058bf51e4230bc1ea83d725662f745e187711dbe08ec08b4f21923a1db47904e0d908620fc0d284a50732117445c81b31082201c3e984451bea0f2ca298e0d123a50945f68c1b233208ec985942118a2317c63a8e5f0b5230bc883c32f220e410aa29c1a5036606ac322818d28a6478c07692a88f6306940d98843107e201c2228c7108ba129461583992b461ec46fa83cb17d231f43bd891d1e433c8468347b1985622e43e98c010f62258c46d891f0c8a478c63355a387322b6c56a89e51aba341c63e83cb07aa30045ab8be8907b06940d9883f107a201c3e9806128a6478c2318ec72b45592662b891f18c5568e981840f088a50bc9b5934f2c8e235c6468c61191231b463b8c7f183a301c347839f2b45591e56d8ad51b6e357447c9495191632043b6890cab471db474b4dc1905e37022abc8830b7e16f43e487d10aae14ca51dc88f06763f2421183cb1e0a0d9c20292610816116422d8019017605ec0788b1d02c216d42fb8a3b2b4559162e085bf010d590e0d98018ac273ed420355c3877636b28ddc883246a0d84b1e4f7d8abe179a7a3c46b23751a06074818b0bc910ce21989390d023d1a448c8911ef955e635d80189dff247c3478efeaa8705fc03640e381c6021aa9ad34f080d28ae19395c283a328ac0e84d6d8b8635b269fc2a91a7d530e40a844d11f1452e325914b1f3146664a59198a1931bc48644a6588d2119c00c421384262994a9a4831803209549aa88310615472635491c8a9831c1427b9463a82a1a94976d40725da50529f6cccf0df6381c3c0959300da4fb49e68feea7db16d46675393a6164e4a9ebc7390e6e089426e806ca79b03b49cdc67b0bc94c6e00c825b2af13f5698890c09ed3221c7b44ccf9faa2f4c6678c50a4b31c0c2ab92f524b14bf63478c48a5e331e4632868f18b14bae9048b26a53f22041b2526188ba10128f6c82f1062) (ReplayFast.packedGroup 6 0x24d42328de12cb237dc0d19394acb311941dd849cacaf46640e6858f2ca72ad42508309003159466f287f71ace43ec47682211ec5593668b8437079933e644b8cf8998f4dbc04f8cc6a4eb1e14afa9274a9171a84a45564b865a033c1ac487190e221d443c85d291c326f4121483d91c21c7438d8203107958e60cc819f299158d698585e0ac67258c8a4d149006958a60e386dea04b0cbc4aa895113024fd48125627a726086c06f53a583624e92afdc0450297052c06355db8bca03cc06f43138cee4c2c36686cf062556ce072888891932324aed4003800657ea08bc3a1022d50d6a1a95b2abcb00acaf252578d42495a82dc6a120b5537e48294dea35f23048d75625913e00dab07c0232c4d014e1b78052a07716fc81d5295a52a2172a61c8c5298533363ba8cccaa471bbcb194b4b86de2d2a70dc3431c353dfe3518f7ea6cb1a8c9b254c1ac8a548aa00c33d2801465640d9194a7ef16fca604ca38b86328a86ec6a127ed3d1e1a08f468b770ce486e40f38b72099a072c5b901e5021e072808682a30544043414b8296021a0abc157010d043e087808681b7036c04340df81be021a06ec0dd010d05760ae8086818b031404340bd817a021a079c5bb010d02ee05d8086814f029c0434021804203ca0b0c02102c1007e00f8160ab5b2f1c5e491bf17a956865f1865117c1567e49986deab03085cabcc05104f555be8f7856ca07740ec2f854e59116536e74c94bdab020062950c88b12624a8470488332af151160889050a82f24c46df4183830606041b55401843a07e2722ce451fe6021a9e8d40118994f16b1a8c6e87970f2c610415f913a057a0a9c153010d4e3e91980e106cd4d36ab78ff518614d2e43a887111aa173c38d527981d6539277fc64b1dfd419e19386e707361dc483351358ee208ec4e189ef15262b9c13491a129da337c9a24e4384760e6c3b891349c3b050c6634de780f601f440b4cb1911a49e2081c103271d17b66f38354868b22341e28109068a221c70b9644868b0f145d78c9509f217b40d98345110a567a2f6ce430bd90d1664a84f9175e06ccacf8cb106860d1470e45eda78a17b452f53298c623a2c34684e926c517165e5839d182505662db81590c8652f49e841598b8a00840478158867f221419e833ea44713dc7f65189a3121a84044945aa363300c4608c08a313022472ed00b1cba32127b2c40b054a0ab2401d34d1eca200c911501f860a09822e0c0392c8a221c44783c50b82386c7f14f158d4e3c522e0c5b50b820f14a224cfb87aa46c201cc0390b6a155ead596248227112c8494039807216d42de85c10b7e591444385a7111e35844a491510ed622c41cc83d501121e1c3c693031fd62e3c08984fb252a1a34354801923124ae42ab81fb045e01ac2998cfb1e6a592c43d89ef152635a491f8d2b16fe30048488bd88aaf4ae400c85bd2c8a221c2d38883203e155cb258f3515262b9c523887b247e28046b48b7f0896441c47e8231287207e41438034a52b02244a48d610b6a16f42e085f3252a068c9a886e10b462184b1c8e26822716d42de85c1011e1a942d081130be61b8436c858d09320734344856310d1237611795a111b94626151845b081a4ca420251018f2635827ffc6b910523c5272ec8c718c1155eb2293550aad2beea0b84f91ca100e601c86bb0d72526400c49619792316c6238c3717f630448808be2807324c48c48039127b20a453249398d1e18c2220c1af0be50cfe19c833f2c5110ce28b934a811324e46df808887972f0c3058c268113536c044960d0f0e24e421983cb08823132044c4331272110404448af8896441a044c43301120f2c49e8e5d2c1a1e4c4578c4b188e2f846078bc71846240c37383a11196441c57d8ffe88670f2c49e8e5d2c1a1e1c3c9876b2b5a25842198c35188e2f846268c0f178e2fe418a89030dce0e9c025832704da270c5278afb11863faa4b0c3cb2c1a1e1c45789612c1e31324b0d2b92b5a0f2c49e8e5d2c1a1e4c3b586e72c9a30d46238be1178e2fe4611831512060e9c02588cb12c15936b068787115e583aad6c3cb2c1a1e1c457960f18950f2e49e8e5d2c1a1e1c3c9876b115e171c57d9657079656b491090552572592c4f78a93247e536c7f58ab3111e35941cc85c71cc2112c66b895392a62f7aad6c5c71272446cad643cbac1a1e4c457893907952ace5598c3caba319f46b354bf803204142319050a6e706c49b94fe78b8e56b2559c605179d254e3028bbc927b536c49e85a91cba3644ae8493dac1a39746c888af2ca21e4c49c893d062a0f2e1e584391566239249ecd912c1a1e4c3c38e5d2caa595c4818c0f1636594c45796512c9e1dac49c911b2c9a0e84025826d13862a1c7f38953127a52fab2bc9391b7d3f9e72e8d91188e2d745cc960d0f26593c457965104120e9c3c396552ca621e443a876b119a2a1c6e38edf0e3e0d541ac84cd12a60b1c0688fe7184621e443a909912ea392c86cc23521b14bf697e8c46acab316c2d48c4caca730dc2d48c34aca331642d48c4aac9f2f8c2d48be0ac9b2f1c2d48bc89fff3ffc62a564b9e6a4d645274e5dac1a1e1c49c8e5d006139866078bc10c0a3032219c93908663982ae8cc371792181462354bf97f616a45fc5005811e023441d4cf999f233c467b842e9a031c1480240c7818e))) (q (q (ReplayFast.packedGroup 6 0x27fc5268cb502860ddc1f583ef033a234c3d18628ad5b233445295b92d57183c9dc85a127fa5a12944c7d5174a2c9c5b487dd065e2b1456189ff219632d48218237046653e4836841907d5242e197844511de24746948479158636dc0c78d5d196a453c6d99177083253e21fcc8cd0f1212043b58345205e1d046c082e107f2111422d846726b2401c48e8d29158636dc6ae8cb51b664e9c19791a12d0e015420c914f1fa90fe6466890b07f2401a485c8272d22434464b43f986360244466878909021dac1a2902f0fa622e448e8d291586357465a889907f23efc22996772d1e23ecadb894b1fe21a3434b85a326d2588c9b585350b7a128494486d7039a242a1fcd69107f2325a9d3cc2d0faa30a2944c33b1e12101444482a30e0a05727eacb71268d0fe6466878909021dac6948ac51b8e247445c82e12d220d148178d810fa63fc42d183f92d0e3edcadb968307925a821fcc7d31fe2168c4a588cd0f1212043b58d291586357448e88b911de0c6c0489691068a40bc6d98fd5089623d4346869526d2588c29a85bd07f2338c36b863887f30fe4a4a4fd5929634a45618d5d123a22e418d8ffb1d2e183c4079685185a073c6714d818fbe1f6c639446d8b16161431c434588da13dc44d92891faa044452f96452d224e9c1a28d812d0a182cb4753a7920a2334a53860f1eba5a127ead28908da13dc48296911136233488b83971faa04243c387572d094a269d3846c8eb7394444d810f07121c143b446cd8d4a1aa400c446d88da3944b48889b119a1b34084810f2d0a488c3c387578c1e529a366c46d1ca2591444d85f688db1b3427b890508d91b368f992892d1e1aa408885f288db2334411900708da529c48e91f30222201cb48889b0eae1d6c1c98397073211146838ae91b6e2294587860f0ef21b345f35289919a11b4b5294a688db47cc088889b068a4a2401c95b71b025a3ca4783cb068211b41cb875b0bed5aa60288062ad4f1f543ef8b71175a2cbc0868c2cab7755ecadd56a58c125a42a3ec93528f95a8e35986af003158764328fd71075523eb0e834d0d7e2334b4e96851a3a523ab4ec60b2d215a6e63887d518f55876b4895bf0c165a12a47d68f291e401a94ac5fd2d21020e04187872215020eb4d9213119a4a548038e011f6634342409151205e31c44a38c73236e08ec763960b0ed6358c79b80f501054a568a88e0126c21a9c94a960b2c3a450433b8f4aad373804453520f8ed6483c99d4e01913e2334a5383d7119a529c4478e00acc30c84985516d87924dac073916d093d47564a591f323aa5982885c8cd1132442c69694a6a2171f4c4a5969b09f25984b4b96912d3a442c08396a18c1e5a12b4fc469273d5a7646685b51ac25a4c30194a6ad375a6c46687d32d2e4a54a5385b523965a42b4dc7d3282a5a5e4a586a50d5259868f980192bf30c6c4324fd589ee13e444c966092bf0cc4afc46cdad0a2334366895f294d1b36b4281032d2213dc27c87d311323f5430186092d26319435491f300324f9418c80df10ca1b347a54fd5ad2222642fa85b52395325e304968e8207226464b94070be2041c0818fd4992f22644418c972c895a562ad85a4a66713dc27c889926650a2e1458e74ad1f5a5c6325687a9f231cc3f08b5ea9f31f743ea83fe8b23252c2d085910d3e438c29094f8a967252ca5990e329f301b4a10919889035a1ca7c8d0d2d1e5a54a5383a3205e12042dd51cb8c065a4a240d4f92d0e5a3c6869695294e0e8c81784811d1a04249d382572c8a501a240d68f29f23434b4a94a7074640bc19c968707321f4c2dd8e8d2396079cb4d848106c95a6e74685bb2396079cb4583392d3611f41b2569b8f2a3f5ab4cd5b912465a5e3ea8c68ad2b581cb43568fa9f25a1c686968f2b6d5a4e62787d518955a4661f87d5187553e6b438bef29f2301cb47c3a92c0e529aa7ccbef2d0e53e481783a32d12529ab46c46108c6006299bc339266d5a2e44e93ab0b7553e66218fe32d0e5a24a53910d29f15a264a39164ad0f5a1c81796892d0a34341d68f39294d56deadb8bfead135a1c8178bef17aa0e9c1d68c07294e251c6e55687ad0e2fbc1d08bd4ad0f34341d0968597a21f545e6568392964dac24f849d039a5a06190806cacff4ee448b4cab926a32aaa32d4650352007aa32c0bf0352058283bc87d20ed46e60e39464927f370c40991b8803724fc00d529da53a0e3ab3ec785002559ee5fa83cb185e302c95c839f19e559e6101871eacef0e7c19391a0aceb204c6a94fb7864e0e7c20e8fb71b1559ce25a8b77224159c63c483232482219c4a58746acdf0324592566d839e252c400566b94ca3a6448a56698fc225d2976ce1925d9544e34686e09b930efca8943cbacd237248de83caacd337244469667928e4162b32cff9010d598e25d85e09de73bcc5475661821e04449f2565f839a4abab2ec88f270f1e346964dc99506372239dc73b270e48ccb2dc6ff010d52de78684c52c15372679c8c2918563ecc5ee87711856302c11d965b0b6a223c6148dc901ea17dc2748ddb1526419c7938bf49b9330ac605823b184209944478947223637244588bc3257252dc1cc804b1b79596eb038bc318461814610474990ee1d241bc4871840621c4727548b839e0ef42515359a9164d629cacc31269a1a845bd4de18646) (ReplayFast.packedGroup 6 0x44be4a585a30b421e547f1886506420c6c036801903620122885d41b119a401c3e980fb1296073c487868d0eae0c8c40084e32a021114b4681b311f640bc00c8ae9276e36dc2d18d2926d6325e1cf95b6921f1dac99d920f100249042c18309121e20ea495c6032d211d5e466891b192e529c48e9699200e24ac190831b27725a443ab96852396426e98591448eaf5a444668c970ead24ae48d88cd192e529cb4c87d301f62474803892b1faa380400c846916693f56415879510c924ae4668c97294e2474803969912561f4c4668c97294e5a6448e90070646380448d801908d24734b42860f2d2138062d0947c9947117c59a4c9791a203ec79a88cd192e328c7009151010640bc7d987d51a1a120463d8e69200e3ad47bfd2132b6d3ad63b8832704120d544f389e1199632d454588f119ad39a67d98d0d119a454481780fb01061f5463d823b09025a149b096912b6e012c10494b69c03328cb42969d2d1d328e48d911a992f380436d4a5798f61dbc26783d70b523d147f18b110192176c52b8cd922ca50ea36dc6db2d092a0644594991ffe59aa36dc6db2d25239e1938d9f0fe51b6e302969081f7233407d94a7128e233407d8d7f294d1aee30296848b2324cc29cccd1277224421fcc5b5068b2264a8740fb921603ec88542e98dc20abe0e3894b109e168c917419d8d5a5a7a07dc8cd068a40bc3a08d810fa61dac3c48d0d09025a441fc819d158a2b2c5618d871b8e36846ae8cb501f614e435080c3200e506c48e82e9055e1a3436d8bad18e62a048f980191946159c47385912d0e3f54b478fb72d4e56dc44c84f90d752a0636d8c73175a0abc4668345205e1dac3c48d0d09025a441fc819d159636845618d5d196a14e4350941b200e0ba448e80fb158a371c44f87411b02063c7ea844b274e2cbcadb957d064e1074104968706b21a4430180c92d1e3a44b4946db855e1a344668345205e1dac3c48d0d09025a441fc819d159636845618d5d196a14e4350941b200e0ba448e80fb158a371c6db889f1b021f5436d818f192e5a1c348880f2d1e52544a581c71efe2a04597849f020e0f6a64bc8cd0d42401c48e941b1f6e56dc59793a708960cbc20c914e965f056c65346db855e1a344668345205e1dac3c48d0d09025a441fc819d159636845618d5d196a14e4350941b200e0ba448e87d3018603ec5628dc71b0e36048f980191946159c47385912d0e5a3c7db90d3113213e4adb93a70d77108c19d840724964f0c0ae42af919a0d14817876b0f123434240969107f206745658da11586357465a85390d42506c80382e9123a1f4c06180fb158a371c6c08e9711f63fec22993a7055e1f743ea880f07fe05947db95b708460cec653840502b63c1400c8ca302ba1c1c36d806d0b3e1484a288564855f23341a2902f0a721a84803891d28361dac3c48d0d09025a441fc819d1586357447d84531d2e2b2c6d08cb505d21d045b88bad055e00642b38e68855f14e446686a1200e0d14817891d0ed61e2468684812d220fe40ce8ac31aba3fec9d3941b1d2e201c07d889f011e056c653957d081e101c9258609110a22048f787692d1e12fc75a82ae8a7303ec46683f90a72006459790070d764e7a597cc9707f214e400c818f119a588c72e876b0f1234342409691033a2b0c6ae8ac5149a371c44f8345205e1d046c0891d191e3a5c7fd93a721365a1c03980790c1e203cb428b2f18e61f8430189752d2655c4adb957d064e3d0c4698e4b2575426e02a86571b1605a43148627096615cc3cd851d16e244ba64bc3f90a7200640c788cd2c46397407d876b0f1234342409691033a2b0c65a8d5d159636841a2902f1b021a349cf9007123a1a3c34a968f1296071c17496870cae362c20784a110c21b82174c91d22ee11441978d07274e204417445398a72242eb52968e8a7320942b388cd2c46397407d876b0f123434240969107f206745618d5d158a29341a2902f1b02252cb3f9007123a14e464788fb08a65a1c32b8d8b02d218a428692248a7316843469369244a14e42aa86d881f71dac3c48d0d119a1204b4883f9033a2b0c6ae87d3088a03ec655845d200e506c8f98019123a23ec346890b0faa325c978894b0b424da491288690a7212242aa86de992f1dac3c48d0d119a1204b4883f9033a03ec655941b200e247422e8019158635748f9844511f61a343e980c3192e16462d085910b0a52ca485c76b0f12343446684812d220fe40ce8ac31aba03ec6559007283611748f98019123a111447d88e71a0e32d45658da1068a40bc3a08bad05d23f52473c8cd068a40bc3e986971f7e588cb4784f90b210ba648e969122ee08dc174832704de56dc02596852ae2365a07dc4450ed61e2468688cd09025a441fc819d158632d46ae8ac513fe0d14817874126b24e9c197890b16e22eb407d9043046e239c803891d268d239e63987e1088a360446686a108d2588c00c856716be1064473419d919a22943018b0f2d325a4c803860f277216d4991968481f731cc3f08b2f274e4d6422288cd205e36040c7801908f21a84b1180fb114a5aacb4c40fb828601f41978ac5158627fc5268cb507d60fbc821837711a610640ee80fb033a18a431384b32135242e466902f274e0cbc9ac84451b021f5448590070d4211a4b1180190ace5ab45628ac32512)) (q (ReplayFast.packedGroup 6 0x2e124e9c651173a19645d08dc7082a0ca43038b8113a617448af49d393a60ca420a86510c0e2e045ce8659174219146e39275019e457e1ab839f22be2e3293ac8bf0652293c6c3962d123a258c5ce807100de01544ff9275133a27440a4896d29a149d645f8329149e2e143e98b3f15fa015c6e38415136a45746a4839f171a5a644aa86f70de6393c5d68ba9174a009c4829274ad33129c37586f1120a2e9493a8ba8a2bb1c548ae49d39b0e1944b16891d12c6227c038806f00aa27fc6e388bf082a0ca41d4803706ae00d4a2380cf0ba20524527899f13a625b2257c4ad095d15262a5854911b55a4e32b8d8aad230c6c4a581cf25b2128c03093b69e5b3cb446a568f87321292b43d32f246e43f458e8dbaad0b1a84b35cfb3196d596e7f98086ac631dfc6225623996e2fc41d48c8aabc3307c1d18bf0ab6f177c4d055a38f02004a664c15b199155f63c48012aabb2274699550f88265492a1ec3392879539622d953f0a5217baa5ec6ed066b0cd452054b784a209f2a59c95b12ea267c4aa84ab23393d7e9818f5f11b2323290acf3d0316061c90a8531018d32a644d952919520e42a4fc0df0bcd5266011870b274d39263ed8e48a91f0b640c3806c88db22741dd917b07225a8cb46846d0bf551ee41087c905365012a28d42d2605052e968814aa877038c2f25437a4ae540c997536981d6268265bd607196d4d4e0928d62996f31145eb8cb72bc140be7a08f292c153e5e2da888f26c617dc0d8902e996f3ca45f88c09196e35843c68c79041246f46408945188a223c45883991f2e2f5cb05804b098a3c3411d9151183d3e5e4479156996f25146bf8f97181200c49a98089260632044a28bf1111e4e1c63c8cb71fd608243738e05150a41bc9b48c1e9f2f31544a28c4522ca3e5aa01c0df0bc94f0e0e3922ea75f06ac00f51bb86761c2c8dd808706d50b561eb81cf0946127c9ff82d500da061c588cfe316214e9e3e487cf0b1214ca9b4c32714814d860438366a68722143838705010e575a240c5b51e9612042f34255910659143af82550ec14ca63828707010d4c8e39385e6927703a459241cb9276072a986c4150fe54bc6b51926700314ab640d87c8a44b1c3c44f90230eda07046404ced99da0a9431e86410b0e0062676c15b19d942e620d90b921991756084890b0b2a45ec35280188b9317542e490969343489411289a10bce0d9c26d920ca44b0da4912836ca52b035c005955ca51350b444685b71111489644296312419483e380965aa397136c39e51498c964d0a12ac2552751450e9dc94bca25f2efc3078bf6a24b2efc3028bf6a2174a5c5dd94c0a0cf16d48a1502fa61a513427085e69fab195c4ba4fd380da4c2c36c85590bc13dfe41593b887070c241c1492f925e3dfca1b86a7105620a442380190dc206947e94f7f911624bc793c6a712213a6e0e380189cd3527c5df83a117e538565e480d3188d36fe8a48d029a3f1c0c1a08b4323ce039491c82a924da51ec00c940314bd343648f8adb15d23efc4b947579e72581c8c48083182a30646868757183e36fc60647579f662f6c8de8c1726c21d5c70a8d1e9b7f2f046868fb317b6012c8de8c170ee2251c404888f1e5222c45f9960b073208249be84c5150a2a3c7868ce9139635a411c8e2b04e22d5c15a90f70622273c4ed4d0d928e35fc60b8d0d0ede3032686cd0d1f662f6a686cc17182636fc7348c1f123e3432734c9471116030c79488b11c2b0f2c95c8bf30732568a6dfcc17150e3b7c7948bf29b032a1c9be4d0d95ce2a4c9944a81898a585252bcfb50bcd24ae2da8933112a1a9c6ba92ad0be1243e9d78db89217227435492828903157c92942f38e9e0bcc3a543fb876e4492061c92d07f63ffca724083ad22243cadb88cd1216529c0418947231224ac07d8f351c2a36043e98fb31b7e34342408cdb205e08ec1938ec722365a14b05804b0186358cb1180f5176e36f44f782091b8e293c8648b69174a3eec2d88508921f23344858f29294d1d5e445894707f64ee41c046db928e2a02041d69301064a54b4740838db6233448594a701061f54b4980fb0062588c328894714ae5a4235dc8cd1216529c4a380fb121e401c3ab96930062588c34786512d1e020c3ea969114ae1aea3abc8cd121e401c48594a723121d5c49580fb1e6a39a4b47808322a21f543f0902f1f662dc468684811efe0c9c1049135149e169c8334e69919a242ca53890f200e251c07d87d30d1e588c88d888f1d8e030c793960a921f1a34466890b294e251c44583810796243c7ea8e692d1e523c74d95b69cd323344858e69294d3f5636d890f919a242c68e94a69217243c4854fc594ca2452724c7dd0c6247647248e8a921f5a4448796a0992f195c7e2492b81f65a6a487c94b0eae03ec46681cf12565a4c487909b228a4ff4b48806b0642191433285a12b7639747ea910b10025404b46840f26d640bc64b8d8aa21703ecb4895bb113e1d5c3e988cd09021e546c588652c3a103c18484a09fab233449596931296243c8a286651cba03ecb4895bb27fa1684322909b0642073c3ab9325003211a48dc8801081e12046c5490f839e252c44f80fb0fa6243c9dc831b08ce20047ea490f8fa603ec4a581cf121e1a344959693113e1d5c46690072836442c2408e97100e44bc37190e32615) (q (ReplayFast.packedGroup 6 0x1e2c62c878316d22dfc7b6844b05d600d23c5c78d270e21f443f939b1a2d1e0e86490cb18e24f2463d42eb9b8e45447d98945223617141ab80ab02ce07fc06481fb1a82361c28489550a7a19544e888db0fa61f6c8b082eb05de0dd475f8ae911fa188c52786e5212a25148a8911b20ce3e5a361cdc7082a0ca42e283571a56350413389ff1b0e22fc5ed8bbd16922fa45f18f6d0896032c8648035056e075c836894f0caa26c446d87df041d17161a68e6917b60e745de40179b8e10543618947150631943c18d49227a2f943c9801700ca17123c1c209154915a61ce8ec11ff50b5603d81488103371c6c3841505aa00c42b480810f061e2c32c891f1a051e2e4a38c6514d632c460983d724351e0e4a38d870ad21c3c16a80311b8e105446687830e061e2c48f94348f070b540188d870f0e1c3c2b4888d0f06247c4488aa59f662f92448cdc71c1e2d5a3c5c88d1e4237441cc8b5717c91e0e20a88cd07ba258ca1a87d310361e0a040c56905aa00c444688ef1b0e105446683dd2a36258c3e980810e1e50d4381881b128e1e1c3c1d6730f9102066c3841512c61f4c0188dc718961e0c37d873903f635241cc80808ad30b5401885690f16312c3c18d608f1715a416a80311b8e1e1ca628fb30e2b2f1c58683a717c115a616a80311b8e2bf420a832907320f541eb83bf1a560d5c58681fb01a62cfc5e642d585aa23bc6c388bf082a23343c592a9154a236c681891f2a362d9459185a90ad2319437d87148f170b546e3841506521e2cb028b1107320f541df8d2b03f62c344488b3f8f061bec71a8d1500464212586c41506520d5c695834d16ae2c3418a4b1185aa2bf64a48f2091232bf4625478b9292371cb028c47082a0ca45e48e15144a0d5c5f183990f150b564778dc71b0e105419482d51622311c62c8aa512922cfc5e4930d144a30444488be2967f1e34a624aa5919a4aa45524b1185aa2c44625878d14d6303c0898d6118912c462d490410dca1c5620a8d87237e246c32883290e2a2bf66c391bf1236371c7d98be7144a446c5e647159b0e105445f88db0fa6371c3c6873903f6383c6a442d59b0e22fc20a88cd05aa2cac6268b6d18b64f44b2a88db0ad31f543ef87e104ce27fc6e388bf082a0ca48208e4f0dd61c54836952521b64b7a16ac8ef117e105419486e7149e0b5462385691f66593a552d6491a0515a66e38a8704121dc42b4835a85ab371c6c3841506520d342d482d51a06546c7d9831517c235241ad839b074e03246079073178d0b564a385a913fe371c45f8415119a0ca41a683dd2552187c1f58fb3088a0c54ad082d51a920e9c5e349d387323e8a25ed1fd0bc10dce38192ac84cf099c5d88dc7128e0dcc6958fb3170a08248568ba486e70dcc5dc84bd17421b0e48f8fb3001912f64a39151171a446c1ce8b8086e7222c68e8dd117020e9c5c242679b8e1054194837301920d5c133891b123a248c5dc8b111741099e6e3841506520dcc064835707562e041cf8b8d00b20154038807300ae01bc13383ff06b6080c0fd839925ba2e1444f89d317322cfc57e89ff1b0e22fc4b188d91cfa1f4c04187150c8a293c19184bd173a187c72589d12a4912f6013957d01be092413e437393a62e646c388bf082a0dcc3e986c311b50dce6c3841507ba0dcc5ce866f174212f41cf83ab171a41cc5c044bd882a361c6e3805900aa01c4039805700de099c1ff92dd170a274c5cc88bf065234ac5528a4f0b4e3d2c2f386450abe236c6818083123a2ee425e84e0954b1b9c38a86e91752258c5d6891b123a2ee4416897f8f1249021b9c9d31732361c45f84150c2a16dcb16891d1d7a2362133c89f13a62e646e38d87117e105419483dd06e62e74b1685b7123a258c46c87d30c8a099c006967d0bca03241ad81fb2b221cfc37e946a84cf361c45f841506e658b448e88d90c8a258c3e989d317322e742db889f12fe0ea41d58b85170259f4133900d2c4e3a424bfc9d317320dcc5ce8d87117e1054b16891d11b219142db87e39b8e36c21b9cd87082a0f743378373174119be4918d5486e70dcc4e98b990b4e371c6c38415065219bc3f180c91e96179c322930b1a060c8448e8bb91aea1a9c44a8e01264a3c64955969f1bd91f8e2d3835722e20ea41cf8b81170a17545c6466f8fa61fec69e89632616073448e88570d4e2ee21b9c9d31732371c6c388bf082a0ca4337896311b6246c48e89230c8a2ee45d08b1106e519be3e9866f0c8a192c5d087e307520e7c1d58b85171a2e043c783231296522c7eb968c8fc7274c5cc8dc712fd19be3e988bf0652293c3878b3f00e601c4037805915fa015402b89ff1b8e361c20a8d03123624744918bb917422c4469581fb03b643ec87290c9156e1f8c55289cd0cde253a588c3a9073e0eac5c28b8d17020c8c232948a93a7274c5d886031729274e4e98ba10bfa2e524e9c9d3173a16a445f807300e201bc02c805500ae0ca458890e5149e1b9cb2e8ba49623371c20a83290f0e53145c08a2519f62e124e9cd8713a6340c2e38dc70c2a00c4b16891f1742457c3c380d3298a2e024e9c5c71b8e19643288ba1173a274c5d88031111a457c06480d317022c449c38ba49623371c7a28b8516ae0e64588515f8b8e00c4039807100de016402a8057082a0ca41ab835b073202041ff82091f66) (ReplayFast.packedGroup 6 0x246c31a8c6b18ca29843d4812718d21bf440e888b0f920a1c1f4844513a654ca093c7a91b8e105419480170c6a31ac0938be507520d5c0648d2b03fe3c4c0ed808118ca29845918b650d4212f448d8267149a27fc6c388bf21962c3446d87db086241b452783eb29a2169c2d484450f463124314868d21f6245c85b88291bda3c7a586cb2316ca099c4ff83290caa195c4ba90fb0a7e470463347a98c6a049c5f28dc7002e31ac1d48d2b03fe3c4c0408c6516462d9435081db097a23341338a4d13fe361c45f841506521f4c3f38d3d11b640240b28655219625d4836853f07d653448e08a4f088a502c3d4939f0d1a18b2093c0170c6a31ac0408c6516462d9435081db097a233448d826713fe371c6c388bf082a0ca43c78323024e1114234846508ce00d4a23940d1b4a050c0a2839f0ace3f5c69587d30fce075c46d900921964092093c8cd002e076c19180810c6a31943c78dc718d6298435084bd1236099c54e89ff1b0e22fc20a8329069a049c1ab8b0d0fa61f9c3fc88db2012572486583d307762f2ca068acf1622245c4358fdd0b492c465918b65100e208c414882b18ce3694a918e2b031e0a3c8124b0d86461e3c9208fd7116220ac6d28c49239a33ba093c3230f1e246c1cc839f07560a14251940d1796049c0e4925d1a2d298648d8415119a0d341ee81fb1a920ea41cf83ab004a50345e5832304421194b2c95c7100118d600b86a103b612f448d80811b0e22fc20a834d1246192c63a88db0fa618d45308c830dfa20743e48af7154b1e3c9204a619b0e105445f80170d42076c25e864b11b6248c48d87db0fba298400b86a103b612f448d8567105222442228aa49123005c5998b7504ce27fc01a9447051a050470e46359b0e105445f80170d42076c25e864b11b6248c5998b751236099c4ff889119061f6c530856715fa111401a9447051a05040a1863495fb20a4552c6b9122d29869ec9321231e20ac98f48919b0e105445f80170d42076c25e864b11b61f4c040892318ea246c37e8891103a54cc3e389d38b0e47f439e48b18f1e0c8c3c5873e9143470463e47918f1e0c8c1dd8284897b317c4918c5683b7020435080171b8e361c45f8415119a0ca44b188d90fa619149548f6b207a24d40ed8791114234ac1ab81fb21f6316c8e080c909792286350834d07520e7c1d5802518222f243c7832308ca49047eb91cd105629823c8cd87117e1a840ed8c571f8e005c20a88d9207a02047b588cd2552317445087910dfa2c7c6c388bf082a23644b1854d0fa6099c4ff8dc7065234ac1ab8cbd058a02bc26e84db1cde4e9c4cc952a914302043508d87117e105446c81db18ae3f1c58f8017207a258c2a682671b8e0ca452787912172481a3c8c39f2c5d076e35080171b0e22fc20a88d9207a2334954864507ba35540ed8399073e0eac6098bcb08ca1b120edc41507ba361c6aa8b2316ca22fc46c86570b8e258c2a6826713fe371c1948d2b06ae0b144bc897513aa263429f8a4f03b630e4218860f252910c64ff90cb0f4210c229fc61f1c96075ca6844bd8b4e1792040c9350d421c3c6c380170102317c62b892312c6020c40e88bf082a236429f86450fa627fc194888b0f22111401a82870f92220c41984bc8f231a84489891710fe161c25e40818e1e361c45f84150102246c3c889230c96236c041881d231e224600b8fff27b1222e3e687c7050e21f477483e88f23233400b808112361a846e38d87150e22fc20a8c6b0f22236c445820b1a920e7c450940d1e223484232900923ca502a445cd87082a22fc3c888db0caa195c5918b650d42099c54e832912ea222c80486e9149e1874725828f0f65222e5918d87082a22fc3c888db0caa195c1338975131a25e44ea8e6f0ca2005c6358b65119a02044ff8dc706521e5c40e91c7281a0e7c695835704064a547258acf15491e4646680170102371c63592dd17ca0c8c5918b6512361c3c13389ff117e105419487d301061f843ef881d238e4904434940d0f121d1c1cf8c670f9a34ac8648287040610c683683ec81031a84387801704ce371c6c388bf082a0ca41ee896311b2404c6aa80830a9a40f432b8b23103a4b744ba8be5126a2c8c5b287d31b8e471c9208c130ed60e7c7b392050861005e45f87911b0e005c040841511b64a840414791802e0ca420a8dc71122222c3c8891b0c8a3d2c4e988b08f23005c448808113fe361c45f841512c6236404186450f212a968b18a4e94d70b149d0915c8f23222c496881d1226111401a8287249a2c0200bc791002e361c20a88cd196e29ac8808f5e94d729ac65b48918f22005c6c38415112232dc6318c55237e29ae48d8fb091231e4404089ff1b0e22fc20a88cd125e222c95488db1a061f4c041891b1c1220744898445036600d414387c90f9a1c242c380190a6615449db4791802e5a123c5c4dd2a811e0e14381ef1e4a0fa2040cdc71b0e22fc20a88cd065202043c68ec71166246c1cc896311b234ac1ab87d30c8a07ec064873911061bec2f28031128a4aa2361c88326450bae1ea8f748103005c6e38d87117e1054466832910fa21fc4458cb70f223b1c48d896311b21f4c322873903f60d6c06485e512924f1200bc017010246f44a2826713fe371c45f841506520d348a88fb322361714695835703f6032474886c316ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6c1cc80c9008a246ca1782d50bae2cd45e9839d01a60e9c60d8c5117da0c8c3c78cfb1fae3f742d08d418ff634f49859198966b020400b8329082a371c6a4835b0192011416a88cd285e2cd45f6839b20e6306a59ac8cd0102005c022942f039e175c19488bf082a371c6a4835b01920b545ba891b0732099c4ff8d8706461e3c40088a1088a00d4a23816701561b1c00c8dcd0612558ca96827d10ca320c10b87d305120a3c46d8b0318a203949c54b038056197c2e88b0312e91b1e0e78b351001175e0408017065210546e38d4906b6032402282d519162334a17891b0732099c4ff8a87069a0f742eb8c1b1eda0e6c1ce816701562fb45e98323039e128ca5a86c7166b06bc9bf46c797a6073c19184a325b2032400c8dcd06122cd4363937e966b310463a80c900562cd42e380d7131a35043b5871d1d0259a26a0c27d10ca2d4c030802323fe2c9259acc4118ea31446ab8d230e421dacab446c798ea1ba43738c8318fa1b1c3c493328baf0ca400b8081082a371c6a4835b0192011416a8c75119a50bc2eb8bed074e41cc5e948a1839e047c96c45d78102005c19488bf082a371c6a4835b0192011416a88cd285e1afc48d802b0732099c4ff8d87150e0d341ee83230bae2f4c06980d118a2228467d85a11fae21ac3e98b35103e397c46d8721088a320c5278549006a511c1448d158c3e299a67dc3232d1a128c0e38019197b0144ae048a1950e1dac3c48c7d0dce293c38f85a71dc1175e00b8081008a0c8c132836f065210546e38d4906b6032416a8b75119a50bc48d802b073227fc543811519de073c96c83af088a5a344fb89f9288e047c4c5816701561dac06b91631a46310216ac8cd285e0d341d5891d296241cc5eb411f8b423f5c4358fdd00c2478a022cdc7065210541ad802b1a92099c4ff8d87117e258c46c854d02e6047c38782d5008a256c903899f131e175c1d58a4f0f420fa41f68197015632f40a445d784ce361c45f841511b2258c2a68dc706520d6c015811f0e1e05cc022920705aa020400b89ff1916228460d8a4f0896175a450c329002e0b541338d87117e105446c89630a9a371c1ad802b023e1c3c0b98045240e22843a08d49073233ec5e983a717da4634b544cfb822a0dbc04080171916361c45f841511b2258c2a68dc706520d6c015817304ce011466289f9023e1c3c90382d51a920ebc5bfcd8712c6005c4ff88bf0652293c01b85d78f4200d2022cdc7065210541ad8d87117e23642eb804485770d341d48025073e33ea022cdc7065210541ad88bf13fe361c4b182bb07da02ac09c8b73032e11143ee82d5023e23640b987d3019235241cc88cd069a0f745bf83a9073e0eac527802501ae1b944c48999029218546aa804519f7304cb36953c808b01145e392a919df0c8c3c1c94b291501163c783dd0f061ce439b821709b624140638101008a2f2c5e89069129649425bfcdc7065210541ad88bf13fe361c4b182bb07da02ac5b988d902e635240408017191631442258b7f01ae262c4fc8037075d2dfe6c389630fa6047c00b87dd19061bf419489ff16e60204645844b183611346e3841506b622fc15d83ed015604e40cb82d5019235241cc8267022a0e9c0288bed0f221e3c9018783042e1cdcae08c7d09b6293c37986f1120a29840638567008a006216acdc7065210541ad8d87117e23640b9864512c603246a4801704ce27fc2e880af05aa0aec5b983ed032e187c0a4899d131a035c1d58a1d18bd0b5605785d10b4e05cc322854d019200ac4ad898f01ae0eac2f28c50823f371c194841506b6361c45f88d902e600ac6a482d50ba202bc5bf811f01ad2dfe6c388bf082a23644b1854d0102099c4ff83291312263c4cc895b20260aec5b98c7907da113c30f814885ab371c194841506b6361c45f88d902e6258c2a6802b1a92005c1338a4f05aa0eac0658b7518ea458cacd42d5917e0ca45278d8712c6020c3cb8dc7082a0d6c46c81730a9a00ac6a48081002e099c4ff834d05aa31d45b48c79240e0ea4a8482bb16e6009490183ed18e202ac37986f112ae25644cf898f13aa2dfc65ed1bf01ad0b566c388bf082a23640b989630a9a00ac13389ff0652404c727895b12f2267c4c789d5252a549432882d48f07220c43f888701ca085c3c19412996f1afc5334cb18dfa564216acd87117e49f420a88d912c627fc19485d1019e293c0a4819705a92dfe226844f12da576216ac035288e0b544b6453f9b0e22fc20a88d90cae258c2a6826713fe0ca429f8b7e9943458401a4b7f94d6293a41ac6a7126e20d45bf4ba9926e224c4168f2696ff24dc44a88332432006259fc2671b0e22fc20a896311b2195c59f95e296072c0c52747e39b0e105445f88d90c8a1f8a59fc54d04ce27fc45f8415065210c429f8a4e886322fc37b87dd08612cd624e93ff2b91222e99288291d36478a356d18501c9076e44989330d5a2442040c88b105220ac00c8469166a0202093c93310564ee40ed88290032049c39c4b11986e2c363078bc894c32dd45998ca093a72a744ff88bf16ea2ccc62f8c1b18fa432c0a1814520da40943ed9522911702044998f148f5324cc48b8a651c021684190848926161b7a31ac19d23a912f624486e083b721f448a41279266071c7c140818d42005c4ff8dc7117e1054194808103b6) (ReplayFast.packedGroup 6 0x187c533814900ea43aa03cc0171b0e105446683dd00f2509416a800d04ca11b42bd8d5516ca1c422bdcbc90ad3183462b446d80f2005c466942505aa00341918d87117e105446c864512c61f4c02281fb0c2a55f4236873f0af615a45bf88b109b6137439c90fb00a21c0413f82850f224fa4249826302a60bfca634569802e2334a12856888db185416a8d87117e105400b88cd00f2509446c846d0ad215ee32c8607179515a62b48bc688db361c00b88cd00f250944b180830f2e185416a88bf082a23642a68045058a00b413389ff1b8e0ca42e3846d2a7a0d5c5cf895b12f2263c4ea8569252911b62db8d87002e233403c942512c61f4c45f841511b219140418027001a55f4191804503f60eec482827d0492043c23645699b0e258c45f841511b2153402282c5005a099c6e3832907563eec3068a6685ab361c00b88cd00f250944b188bf082a23642a68045005a07ec040826706522f4c81e8c6b0c2a0ee47e3857b17da29ac1918a4f0ad20b5460d4569808a00b46c38963117e105446c854d058a099c4ad899f002e27fc1a683dd1eda02dc0a481952c7215a2448c3bb296d15ee1a682652a4d01e600b807911222f4c4d6857a96ff1f9c65849ad802e105445f8d87008a07ec1048c751b8e0ca451283a706ae03245678fbb04ce28a45bf8c5f0caa236c3e987db13592dfe6288665143928a6628820918ea2dd401681fb0a12175c7488c5e8baf43248658c7d1d1e320a2bdc01711222f4c03c85d717da28a460d839d0af528a64a583bb19f515ee448801717a6371c20a832906ae034c5678fbb16ea01e42eb86bf008a00b413389ff1b0e22fc60d8f6d089600d40eb82b71452236c2bd897514ce26d44aa861f041e1bac527457b9b0e105445f832904ce005c02285d700f222446e38bd31f762b3c1ab80d318a227fc60d8f6d089600d40eb82b71452236c32280c90caa15ec62f4a2997da0c8c5ba894b03f61f4c920805104fe4a6c0c788f30fbe1f6c63a89ada246320a479c02d12b625d4535899f12aa293c2d78148912301e42eb86bf1b8e361c45f8415123a23641718891173e1f8a448c94b069a0e64a9e8cfb00491f8e45f832904ce01140168d87082a23644b1854d14d6293c2d382c50d7e371c1ab85d114ce1c443f18b5c85c701146c3891d12c60b1445f841511b21534016826713fe371c19492dd2c4a0ea4a238357173e481c5bf85d11a2901e635f8045005a099c6e38d87117e1054194876b05c624744b188d90a9a0b1403c92dd2c4a0ea45cf8d29240e36dc8a74079923a005c03c8b45177a1c44abe8bc88e2301146c38963058a22fc20a88d90a9a00b4133853f1fa901e60228d87123a258c16288bf082a23642a6802d04ce371c19483ab0c0e3eec3888a6712ea01e429f42e38ed6175c022802d002e099c4ff8d87150e22fc20a832916ea2f4c1dc8c5f05c62fb43c7878918ea310463e820b040643243738a4f1d02392c83689d112ea549432b8e7e85c7005c02283b918be1dac1338dc71b0e22fc20a832904120e9c63a8fbb159e1e044798c4118fa152432a804b11b6151c2a282e309da1a5440989ad1452142a171c017008a0ee46e38329082a082463a8d87117e317c13383a71f762b3c479865511b61f4c0fd87db19061bf439e91fd040a00b45ba81ff0f0231f4864895513a227fca92814312a23104025876b12962d9c8638a61006a0b841718815050e006413787cd038e27044238d5d2a2623f22ebc6bf008a005c6c388bf082a159c2eb8d611122236c6d28c5f0773568cabe83b918e9369600b8b75008a00b413389ff117e105419486570caa35041f594d1056e41e26a0c6550cae005c5ba804504ce22fc194861f028a23cc5f6878f0f1231d463e820b226123ce5ba802d0412142463a8781219231f2448c94b0b42175c35f8d611b4a005c5e98b750ace023c6e3841506521f4c4678d4118be23cc0a088910fb61f7c6418c7520d21e3c8718bed074e28941ab8c51019236c69858f4a91e701140168267149a27fc45f841506520faca6888f3089e11340eb95f70c4d224602282c50fa6005c5ba802d04ce22426d2c01716ea159c0478045005a099c6c388bf082a258c46c87d30a9a0b146a08c5f0cae224683c88911906481c834820910d20c8c5f64d618ed6159c022802d002e099c6c388bf082a24744b188d90a9a0b146a08d610b8e1c445a28bc9167e195c9038975041214fa388c0451b0e24744b182c5117e105446c854d0ed600b400b82671b8e0ca41d58fbb1a52299c56587111996113c01b9079089a29aca4d8b490f1243926b0c0451b0e24744b182c5117e105446c854d005a099c6e388cd065256b41d586071f7634a45ae8c4720f21c426a0c7d32b46004c7ac80828baf16844a58d87117e10542eb891d12c623643e9864510c62cd62c786d8953702fc2fd45d7808a07ec00b8dc7082a0ca45e985d718a2034c512835717da0e644e9c32314f9175e00b8bd30b42023c4a5804503f6099c4ff8dc71b0e22fc20a83290bae306c7b6844b073a04e401a81d7056e1a9459a8c7516ae2fb41918a9b10da21ac3e9881f23e6236c64186450c7e274a2ebc1fb0bae2fb41048c750d4a2cd62d0894b1a823f5c39f832109ba4c2c8cc806c8baf0c8c16ac3bb14f9011604080171b8e105446683291a92)) (q (ReplayFast.packedGroup 6 0x588c1ab80c90caa236c3e987db190e4ef437e8c451fc61cf426d860f17ae073c09785b51e9642bc083938b0cf60a7c83483211c8251642be91fc8007371c20a8329010201e409f962306ae032400b8c8b17e24b7463c834d119a549c02281fb1b0e22fc63180030292236c32f81d682931f6c5bf8c868007020403c8dc7002e322c09f8bf118c61054194962306ae03240229033069a2334a938b7d04ce361c45f814911b6000c0ebce9118a9000e0168979154e39bc0ff90eb019e293c0018508829301140168dc70102005c03c8c8b027e2fc4819826712b6267c4bc89d51cde4b7463c8c632b460d3446695270d7e1054194962306ae07fc5be89ff117e299c87580cf149e142458186f1190e549464087e70292063c8ea413f85aa09d41328081002e01e46458045005a099c4ff8d87117e1054466832907ba31bca17866f12c62364162854d12b629ac4cf8a4f027e11b400581d723bd0b560408079064609d400b8c8b008a099c4ff88bf06520d344a5838907320eaca588bd719de5a3422288a1006a511cabe81d7056e318c0a282d48713020403c8323008a07ec6e3841506520d5c064838918f21e3c29f8bd700a2034c13f8c551e961e3c4a58323261619ec3fd8d1724824be47eb90fb0c9d14fe0408079071231e43c78415008a07ec6e3832906ae03244a583230a910e260408079082a22fc02281fb002e371c1948357071202ac064894b064609d4133820b04060b5429f8bd70a93073c1e9966d114209f46e681af026114fe00b808100f23b5a1c4c4150652020403c801713fe22fc1f5844507110ee67688bd685ab09945be802d150e1dacabe878f0f12318c63c82d518890e26b368ee485ab32044a690c91d0232ea13ac08100f2005c4ff8dc7117e1054466832904ea246ca17832305aa0d5c572816717ae43bc1f542d5810201e400b827506462334a17891b191627fc1a68399075652c45eb8cef088a5a34a2388a1028255f46314275810201e400b8c8b13fe371c6c388bf082a0ca41a688d921a605ac5cf8c6f07d60eaca58844519de2f5a09fcd87117e105446c804513fe00d4a2381d70c3e11b203cc045005a07ec040801704ce27fc6c38a53117e10544668329069a0f7403c800505aa246ca1781cf0a7e2fb419183d310024b6422293ff006a511c0eb82b70af609d463a820f0f1e26c44db88a104fa37340d9813f12f215241c480b7028a317c1dc8c510cbe176a1dcc66522890e260e7880106460f4c3c7827d114237340c7899916ea253c2eb8148827f2dd40b2813f028234f44a78c5f0e7e129c26f866528e109d64ff8017039e2fb44008445288e04e41e9832325b201140fd8d87117e1054466834d07ba1c3c1c4827502ca05ac0a0844311b6317c16e94a70772228413e88652d1a37341c1881b26fe06cca4b8d6b1d910e264ff8445006a0a1ca238017008a07ec19188bf065202dc0a28a4f18be1b943748e5f0dce0ee46418d350f9231f413e8dcd05ba092c79e936484eb01144ff8017039e2fb44008445006a0adc0eb944701022dd41338d87117e105419483dd0ba209d40c781b3071246cc46d43898fbe23ca13ac1cf17da200418283d30646373423c88a1071209d409a457b808a27fc00b81cf17da20042228035056e075ca23808103f60f740648167015615ec63a85d1060a4dfc1c495ee8ba3005c5f683d3008a07ec1918b7504ce361c54388bf082a0ca413e8d5b18821dac1dc8c7d18be25340a18d411d0223cc46d457b8192073c40083d306461e3c36388a11b9a09f229fc265082a099c00b804500f2001416a88cd010250bc1048dc7065214fc1cc8357019227fc1de8c1b1eda059c22580351fc60a1c0558c75039e22fc097857b19061f9c37e810720d21f222bdc0c903fe08145ba8d870af6236c3228b03143a28a432a8c5e8af72dd43ed87a1145239e4527453f802e020403c8005119a0b54a1781cf1b8e1054194853f18360e6c1ab80c904ca3f8c09b453f802e020403c88cd05aa50bc13282e39fc6443216ac017000a2dd403c8045005a099c4ff8d87117e10544b188d9058a153416a82e3006a075c29f82650412481c3d08045005a361c4b188bf082a23642a682c504ce39bc0408017119a0ca41a68b3f149e549c8758cb68a7f361c4b188bf082a23642a68045058a00b41338975002e2dd41948a6b0a7e11b452742e3808a00b46c38963117e105446c854d058a099c03c800505aa256c4fd898f002e04546e38329089600dc53583af06ae293c2e885e285ab005c4ff8dc7117e10544668329069a0f740b2865d02d62e7c63583eb0732252c0e784452629001603c89ff1b8e361c45f841506520d3448e88d90c8a001432e927d02d62e7c17183eb07320094222832305761e0c3628c48800b361c48e8963117e105446c854d008a0b14016826713fe0ca44ad897512f2267c4da89d505aa00341328a6b149e0014388846d0016075c1f483ed089e0522236c0451b0e258c16288bf082a23642a68267005a25e44ea8975136a256c4cf89ff0652083c73e9525016e052403d81971941001645f83dd000a01d40038b65041e19bc73e86b685ab01140168d87123a258c45f841511b21534162826712b6267c737807913fe0ca41a686bf1296073c1718a6b0fc6293c0128801088a00d4a2381d7016e) (ReplayFast.packedGroup 6 0x2a5c0aa92588ba3082404d809704d61df45ca41f980ae0164037807100e6015400d837307fe206c16d857d176a2e243818265096a1d8c0fc887f111a224c44d87c91a1e2ec45dc90470fa61fac54b92f5097e1dec45c891d1e5a054c29f864519da2e4216dc70304ca2bdc2e8822f05b64ab21b9c7e706e517461328af70036078439a83728b97353c88a457d80362504381881b0fd21f1c43185511ace29ea00dc01b0b960a6e4df8ba08037006c44c878104ca1e1c5d883ad07460ea45c08b8d171243d419c8f5d0afa2a5c7f1829b20e9006e00d85cb8f0e2ec22a4cba10bfa182c5cc8c911701006e00d8acb1b4215222becb950c1e15ee7468b808037015c02c806f00e201cc02a878107fe0c3c48d8b950c0618245cc8ba116d6006c5dc891d176915263c088990ed6099404d8097225a09bc118854919ca04fc5ca4549910e483428fc70309ee1da42f893a50bed124e0758b9888032e640758b8085371c0c3ac825704b2037400c852d0f8d04fe30185b517310116646949d2b11004eb358c8b008a1004013801310fa220c385813f17ae0a6c3068c6f0bca55146e242f78bd21314af4429b9fd604fe009870b11060114200802728060522009c013008a1004013813f186659ac645829b1812000c56282f7092631e491288a5121a0e641d5890517ae147c2db91d32d1a135228fd66b191643748894493842e564217bc13f18660a6c6048003158a0114b358c8b05ee124c5eb83ab114a32c49128c78892710040228f3d23a604fc619829b1812000c5628013004e59ac645849318f2489448689052d1a4c9a249c04519620bde022813f29b214a42008f3d23a630cc14d8c0900062b1400980272cd6322c19182f700ce088416c947b18f2006491294671dea3e5445242f79e7a0114200802700da0bdc2f2814885ef59ac64580e301b6561a14dc013008a1004013813f2cd6322c2498f3d0536087ca6c852907e601b40a990dd0c790a6e200804509263cf48e98013078e009cb35957d0646070413e82f7086a556494f82df0536098a17bc0450026124c2008027027e0bdc97f449380260f1c0228401004e59ac10a957d064609f40f787cf05ef14a41f98148853748341d993ab1aee0db41c781ef2a89004e5f88045027e30ccb358c8b00261c0c40d87c90536302457b853f0ed61ce4811429b80261c0c022881b0f923d6420082f721e20a6c79e92f085ef004c381881b08025014aab814880272fc42008045027e30ccb358c8b1902004c3ba853f1812147c0a485b7092614a4a2b82f68927009c906966b191651bc1dc42f7804e4834014958d20d24bfc3e686fd05560bdc7828b4710ca124c9f3451facd6322c09f8c3317e232043ba853f1812011420083210a3e052229fc0030752184228fc5b700d6009c9b5947f0a13021c2f244318672490a200c1490cca31bcb3590ce87e748341404389838e1b5c834945883af0f2496c414998aa59ac7c74045808a59ac6458a970cd619c4a1440458fce31e43e9813f18660114b358c8b152e48940a48c0902161054001896312ce2b1456d8ad517e222944f881c1075632045eb86e72662290426285cb127631520a4c5bd152e1f9c63c966b191648943e9813f18661e5c30a814903ae1edc297838927624374933438998aa10dcb358c8b06360e242ff88a518de0e644a58fde87130c6c1708c55086e059402288cd16762ee45628ac3150e361c4ff8cb52696235446b94bd0cbe4f1420b897912b6252c0e689d5133e3a0c250968f0526307c222832f0d620dda0ebc1492cd6322c86e86388293554454b413f808a59ac645813f0fa61f9c63c8149110e0d0419d91ef296214c40eb86450a3d075eb358c8b244a3cb20a4c13f0292220c384870b0f761ef40ae870d0c8105260a482a708b620847bb4149827e05243f585ee8293052479e966b191611749d8852f03ae2be43e883f3080233b432182d5a65e43720ebc7b1027d052609f82a90292344c834845d02b610320a4c7b70a5e430c81b413f827e0d1c38595772472539422e852f276104fe0a48c552cd6322c9fc84311e7a0e24a1091ef02ba04fcaba8cec808b23347fa941b26060b540228509071247bc0eb9239027e10c4a104509919a3fd4a0d82d5008a2a5a236c2a108150116981866b02aa109c69f9305008910c6212905a87131c2429880272a06508216ac2d5290d075e29481d7269e01b4a728cc91e3a416a16ac8cd2606506c7fa85b702922a5c3388155084e011213ac3c71b1d05260a487090e1605740eb813f260e4cbc9a7905a83af1c24385815d110a1f14294934f081505260a494e503ae14a4297934f199200620ebd239286d05268f783470a6250da09fd23924ad01163208ced0a6247ba00bcd3d0ff6556a001c8bf082a2334194834d1b0e371c4ff8267002e020402281fb005a01e46458b7d027e2fc4b11952725ba07fc1ab8c790192000c0b28b9f15ca42cc0b380cd1a7a236c5eb8c5507d65344b1881cf05da3a446228fe321f6318c0979075190203d460f90c92c0608ec224895513e657fc4e88ccb12da1d3a001cdc7082a0ca40408079027e588c1ab80c9002e322c5f892dd18f201140ff9033069a2334a938b7d005a07ec1338d87117e000c0a489751c96293c0eb88db0c8a19447a58c5483af10c490341498c2a))) (q (q (ReplayFast.packedGroup 6 0x1dd41328097087e33e45608b89171a411c1ff912d04760c9c10489c30bb23c32021c2db0d0a2e0416d8bb10afa2e24249892317422ee4037807100ae01cc02a8059003643943ba8043077a2e342a489c30102328c5c8404385b62ec424989231742073c48d8bb904ca241c9dc93fd1fc6168409a8107008515f616d868517020f2416d8bb104ca124c4918ba1039e2e547f18401026d15ee1d98da30af63892249c2db17622ee4037807100ae01cc02a8059003643943ba8493114a0e641d183ad171a2e0449a89bf1c4a2e842bdd3b9039e33fa249cbb905b62ec42498b890af60e8c1d68b8d1df62e022bdc49317122b2c6d08bb900de01c402b807300aa016400d90e505b62ec43ba809b012e09bc118823b171a225c19c8f8889272b2c6d08bb900de01c402b807300aa016400d90e505b62ec43ba809b012e0ea429f854904de2e445c6823108de0d0444b8397126a4dcc1c042db8e1a0b6c249454980de01c402b807300aa016400d90e50136025c1cd95dc892701bc038805700e6015402c801b21ca3ce45c6823b17120c9c1cd89470136025c5ca877704de27045488cb506f203d4447911b007217dc45684e90f1a376c1ff42db919a09945ca8fe324261522115c1e71d19006e2498b890af6015c039805900e20154037801b16be09947a08bb105b60ffc3db8bb50e2207ac11542db9e822ec416d878109262e247a08bb10b9615ec4408887110a09942e487f7176a15f429f81f9172207eca8291ef2c1e38d22e4c78109263d045d885cb0af62204442826521f607ec0f5822703f201ac48d857d1c262ed2249c7bd0d8e1ef42bd888104ca124c48d857d176a10e43f1457d9236248c48e87ba89271ef41e4826509261fec5da449385b61ef400d857b06764d642e5832500ae01cc02c807100aa01bc5af81f9114a07ec5628a871b0e172487d83ff29f215f4374871b1cfa293c20785cf09260db22e4c8a5158a361c039807100de016402a80570fa63cb446b840f06da03ac0738b991a7a0ffc37485c88ff710e44a087e3914623923decd370d0a2e023ddcba117721ec64118f268d0b17445d8433f91020cfa2e5c57b0b962ec41cc90e88b970ea41d18b8906722e322bdc57b176a015c02c806f00e201cc02a87b107fe3d045d8877b0b9607ec132868517120ea40fc891b11b91ac63068607174219e45cc46858af62ed402b805900de01c403980550f620ffc7a08bb10ef6006c5af86e90b9607ec358891b08721a1488a89c3150e1c743e989bf11da2e84a7b8679199d1a16719843912360e641d68e21170203ac07394f70d091ac602b805900de01c4039805507fe1dec0fc83a3171a1ac4a49457b80ae0164037807100e601543d883ff1e822ec43bd85cb03f6006c5af809b012e1edc92f8b89151e272c88a826b07460eb4118857b17191ec63d88f4117611ec63d88b950c062e6470387bd1772224c3dd47bd9236248448e8ba1176a19e43fb93ba8f771bec09f88888f632e543bf85cb0df607ec0fc83a907462e245c6821d1136591477c4759a81e089a2e5c05700e60164038805500de006c5af85cb17123d045d88759176a1edc3d88ba48f6f0ea4104877b2056375c88a47b1a1f63d045d88b950c1e2e043018609027e2e6400b8ba08eb3172c5c48f4117621c461d4805700e60164038805500de006c5af8ea507fe08243bd86e903f2445448d89c313822a1c38e87d31f42015c039805900e201540378b5f0dd22a1c38f84c51b8e2e449ac832912e2174c1ac85a71e0e2e62386c0891769172e2e58d3717611b1e5d883d121d1172e2e583a3075a2e345c086b7937e2e8435890728b97172c358c401172915f602b807300b201c402a806f16be22ec2be83fe8803180c30784008cbf4c949d48f1e8baf2e042e8c60f1729172e2e585d70ba1193e21f8ba08baf227c4918ba106d20daca6683c9086a1244846930b199d172e16d801b0b9617465da843906d5172e02b807300b201c402a806f16be22ec4528ac51b0e0dac2078e7d11ae4c745d2457d81061dec796401b84ca006c69b8bb105362ec45ca8fe30c06183c5cc8b810792073c76742db8efe2e520fcc5cb1149006e16d801b1d1e2e9200dc5d703f22e242be8bb504ca1c3c00d888d11262ec45dc877b075217bc6a7912c8037006c3818265096a46a40f7825b0afa2ed400d84b5046217444e1826717220d046d08acb0e0632ac22c91fb177217bc5d89289077e251c6d686119f8651922ebc1f905b62e242be8bb500361c0c039807100de016402a8057081e3a3c1ff85d70c2246a48c04611859e103c2be8bb500361c0c13285d7096a46a489081ef04b6184471d8bb88c23006c2be8bb5081e175c25a82310ba2368456589c31b0e206c38185ef17624a245ce86111236247c5d0875d269d18467d591bf0fa6347c5cc45ef8752247418745d7841218420fcc81b171215f45da801b0e0601cc038806f00b2015402b837307fe08242eb81f9081e17bc2e88231096a1846446889311362ec45dc8b8d0ef624747b345ef9386099c5c8842719a5175e02b805900de01c4039805500360dcc1ff857d176a22045c984b51a1e12fc11891ef0ba22e4400189c283f3015c02c806f00e201cc02a801b06e60ffc40d8b890afa2ed438181f9046217444e182671722102c68787c91132) (ReplayFast.packedGroup 6 0x18ee3048b588bb31dcc5ac45d7800a22f448f864b1f3223643128627058e15140b492068b9f2da43b5803b0f262d2489b83a71c86251c3a145918e021bfca4f45518662565a21ccb7b11963182155c2a90542055c0a6852700d904b62e785910fd22504472881b0fd21c0c3e396711fc602243e48c41128210e482f8c510852359c21d843d0a461544434831b091e125430282ab00322f4c76481070259173e3f489410872022463a88e31a7618ec6b3878f0aaa2aea2c8c0890fd2250462088e50112250482f8c51099e31f437387e9087230142148c2f1c660ca420085a91196173c2c8832314822fb45428ed48b9f02246b3894120be31442d18eac8b2300140448429185e359c71984011196250482f8c510b521fa421c8c05065214f42078c7d0ede133c373879716662dd42c8948d1916201c8208a4110f62a4c5428a052cea1d2c3a6871f09d60754105906d0fde2d9c1f545918876359c21489410fd220744808d0b26f510e621c88e48803022462f401b9a06105456d89e514e5001600d8b85000a3ecc5d842679126015a02cc94b094221ac0e3807280ab210437140438fee359c8584005972a198c6c88bb500aa010c1338ba1123a2ee402b8b910d5a2e540028b8d00362e146ba8da701ea100433b8281171202044f7860f1cee01645c04401a03a1792133c9231b222ed209fc707293d01bea96909a808701bc5ca860f1702180c5cc813f137e2e8402a80430d4e35d49709325020e01ce2d080188087006c5c283d3039e00145c6804317720c8c96c80711ace4d3c9b58bb5269a2e445c492b9000635e2038c677211901be5ca860f170226fc5d08059888a176202bc9330b223344414914280ab173c5c888990c9e2e54037807100ae01cc02a805921ca220443f887d112a2ee43318267171200145c6844b0ee6010c00d8b85078e0a046c89035176a34a45618d5d194a47644038bad202e154c20085e684cf1dcc02188a5158a099c2eb464f972a22545dc891d0baf2ed46c886628b9f173c22d845d003226fc5d086a50b424ff42eb45d9803659b45c245cf80362e145ca86090c1e2e84b368b808afb0544036429ba71603a49c9406384a2018a002c00517420a6c2e7400580de01c402b807300aa01642ec801b170a0eec64990e50c9e2ed4002829b0d0900162ec857d1712006c5c2844508b21194b468b911772001448e8ae723b21e3c191894b1fae1f9c5d6464f958217662ec829b8536221c2eb801b170a2e5430185d5173117662e78ba10bb2193a342c01b170a22749938391071e24245c08111049a44ec3038ecb1731193e00d8b8519de175a2ecc05700b201bc038807300aa0ffc2e78ba10afa2e24021845908ca5a345c88bb90bb243943b685a10d0a2b14694864e8d0b1684001864f976a1a944a593fd0db21ac45c045d980362e142e8c3bb1edd173e00d8b850bfe2e64a8c8109264e55742ca85cb8b165a322bec6b70bad152646088fa89271e3c39d404380860a6a16dc93508722b5caf841f98c8a158c7858b8a8243168c4a5890708d24ee400c86df0ac651f204dc8251e2d026645c894b06462b145618d871aba23e447b84451bee5a0c24e81c7081e41a47d586bb012f1e3c6f240438732006c5c28b95027e183c3018b81173217545c6839f1712100492493cd0cee4f6a00dc2db1762006c1d68b8107462e341d486b71711006e021806f00e2015c039805500b2006c872854910122eb4403809b012e0b6c5d8877509262ed46948acb1b4209bc11d8b8d04622474132889d01320ecc5c4912d0a7e1f9c37e8b910682116481b8f770f8e4f041cb810f054e14b400c40998afa2e04037807100ae01cc02a80590036439404d809705b62ec43ba804309262ed46948acb1b4209bc11d8b8d04622b344cb891d03f207ec04c85c9172214fc5c48339071e0e4c07a81210192464a2e4c341269115f6037807100ae01cc02a80590036439404d809705b62ec43ba804309262ed46948acb1b4209bc11d8b8d046224741de8e8d14622e2429f8b908a93010c037807100ae01cc02a80590036439416d8bb10eea124c5da8d291586357468384450136025c5658da104de08ec5c682310a922e649ea860717011526037807100ae01cc02a80590036439404d809705b62ec43ba804309262ed46948acb1b4209bc11d8b8d1172247474b868d0b2a2e0416d86848927124c5c4864f008601bc038805700e6015402c801b21ca0b6c5d887751242271c2498b89087201bc038805700e6015402c801b21ca026c04b82db17621dd4137823b171a0ce488a81fb06ca0edca8c449380de01c402b807300aa016400d90e505b62ec43ba8265069a124c5658da1222a44b42a481fb171a250402182db176209942be8ba125de2e4440194f28afb0b6c5d885d117021fdc00d8109172a4fc409f873d175e1f2c64a449385b62ec41a6804300de01c402b807300aa016400d90e50eea09944528921174238cc82a9221173a2d7c5c88329199a2e342498ac12259124e021806f00e2015c039805500b2006c87282db17621dd404b8099138627044e48ab71522265c2d385a91d162e64274889d223e32542fb80c9170203d4090404380862ed46c88b9909262e8416d8b088927010c5da8bb91b222e64493806f00e2015c039805500b2006c87282db1762)) (q (ReplayFast.packedGroup 6 0xfec81a91a326d61584592400785b62dd45ac805716da010417c81eb169a011c5a4877f0c762de45628a87000e0e641d683a3168a2d4419c9279206a07ec69e8a9716d2497c5b84007800a2b0c65a8acb1b422b146c38a8705b62dd45ac805716da010417c81eb169a011c5a4877f0fa618ec5bc8077007e00ec0038075007a2bd4136826f03f60af418889d913b628344d98211042e2d441bd837910ee0cbc7408457198a247468d81751f55085e17c81eb169a2d6416d8b7524f2198a0f5c63b16f2015c5b6850b169207ac10b8b5905b62dd433182f900ae2db416d8b7516b207ac1a2877916d2381c2858b49064618ec5bc83d3070236344f7800316aa4d3c96c86ba83d7142c5a4832300ae2db43c4834d00820b6c5ba839f07562d445a28381112217440f58b52868b142c5a482db16ea18ec5bc83451a52248c2ec450b96b20b6c5ba863b16f20ea4285864f961e18242eccb7d0c9e2d92285c5d9168a0b6c5ba83a916b21dfc020863b16f20be402b8b6d007e00ec5628acb1586000c6d08cb516aa09bc89b8d8d061a381c69e8459077a4d3c0e4849a868b0b6c5ba863b16f2015c5b688a5042f2b145618003196a2d545638d8c80832d6416d8b750c762de43868b65008224743278b7c80832d6410b870d16ca252c17c805716da22642da8041038e1aa436e80710bea3c64985867b020e06bc27b832109421384968936b1776179a020cb590e1a2d941a2804100310d1617c85b500ae2db435283448083015c5b68b59042e1c345b291d50f122d248f9864f16fa0be42da894b05b62dd45b48779007601047f885930b46197c36585e1098a494c8a0850b0c1e0fd451687431689197e17c85b500ae2db444c82db16ea2da43bc863b16f200fc01d80411e321b1c8a0830f0bc22b1456586451b0e36845168d1b04da1c64285464f85f216d402b8b6d033a1a9c32f421796b20b6c5ba82170d750f0e906938e842f015c5b6878107860be437d873709b643ec7038b5923aa06745be864f00da085c07280e32715085e0fd8217043a2d245a6863b16f20b6c5ba803f00761dfc1d4826d1a9e2c3a327c1c7011e252c02b8b6d0f021bec16d832105b2564c110940f094a2ad4b46914507b50f0e02b8b6d05f243ec1e1891b0d0a1ac416c930a87870be402b8b6d0df61e0439b85dd0bbe0f0c32284db21f607ec7038b590c762de416d8b750c9e2d5451e8b4d2b264834a3786628c9f0be402b8b6d1c0e2d649a786b11296193a1e1c2f905b62dd41cc89a1169a0ea41d58b4907862d12386c2db0c122dd2358c64500ae2db417c90fb03f61e0470386fb0c762de416d8b750d0a4754985819d038e0c84ac98b7d094a48bc5a6891d073228f45aa468596b2193e16d86bb16e918ee6c882f88bb30b6c3868b748b9f0c8c3c4965085f32d7416d82f916e90f0e02b8b6d0df61e2416d8b7507022d441cf8b4d044659321c0c6fb0f1209448f095f5256647ca17cc60316b10b6e02b8f4116d9015e02b864f05b61dac76342db80ae223c32782db0dce36a45b442db80ae193ca4d8a9913960b6c17c83811692173c89b83a7211e2d121c0c2f929362a644fa80570c9e34441cc83c31b190be602b888f0c9e2d3474a8057169a526c54c864f16920be46e58b5085f3193c02b9165168a27d44e5803f007600f41d0837904da0cbc0fd8fc907950b6e02b864f2159015e5ba864f007e010417c8b7d00ae2d142ec8b710dde0b6c2bd8b510c762d241e9838113e6332c358438196a2193c01f803d1b1a0de45a6832f07022d5231dc077007e00ec03a803d0eea526c54c89cb13ea09bc13682bd06222764506837b06f20cbc22b457b9c4a33dc74c42db85b62d241d183a916a23bec5a642db8732193c2ec8b710dde1a845b088c70e8215ec5a8839f169a0e0416d812916aa2d645bc8b69010655ec19790a129362d745499383150e1314800457b821218ec712405796ea193c17c8b7d0d0a1cec02b8fff14c9015e44a805716aa1a9c992864f0bb22dc4377803f007a010457e90d119e200644038b79038e1d4c5498a99000627d45a68df70af643845a8473b8c1a2d922ecc895103a1762342c115074a0eac1d68b51169a2d243558de08c7745ec74c45d9906629944894381912a108c19d838116823a6217cc6850c760be45a8873b0bb2193c01f803d0ea227cc56592cd16aa1e4c1cc839f07462d345a4842313d51e4e01e803f1a522edc5bc843f16991d46327803f007601046d08ccb1b72376c3a88b7116d2201c3f3886910c60c343c78b49074609ba39dc2f916a2193c01f803b0082164c2d18b590ee61d0c6d08a2d19961cec2858db91bb61d3c30184c516e22da43728b5d0fce4e0c985873d169a4d040fd839f04da2d223a1cb51007e00f44f98acb259a2d543a1891d24422de23a1c8a5073e0e8c0e7934f169a37d45a4473b8ee600ec0208a2d0a16180c2628b0116b91c4644e83c11c350be63428b590c12180c5b28b5d0b6a165448586a50c9e0064b4693d505f2522a386c60f16b11b1e1d683a3168a2ebc5a8463b8c762d9235dc60916c904a611183c706461e3c919828504fa10dc9f99555292e01440948986886f0f1c3c7822306460a1491984371a2e1bfc9ef80dd00a11ade37f8ef88d6317643a7468596b2198e3078b448c9f252c5b2894716ea) (ReplayFast.packedGroup 6 0x2de462b81cb2cd62dd45f18a8318b2223c8de915922a2316c5fd8c11082a22da1e8c5d3084e4d3c5bc8c571292103c1e88bfb16fe2dac63081cb2cd62dd45f18a8318b2223c4f68961091e21243ae90190f0e316c45b831b04ba172460848b78dce0824193839b06aa2b4475a8dc70fc22602424c949109222da4b0c7eb0b462df44a48b7517c62a0c62c8bfb0412516451d9069038e380c25183d700e225824f6d34f0fd6117422d847d20d22e422e9c3d117f62de462b8b7517c62a0c62c8b8918222e343e985d3088a27b45c045d397122de462b894516fe2e3454b81cd23161fb45ba888f2496128418688550ba62e5625a8c5a971b0f445bf8b7515062e345cc8b9508b60a9c6f84b9996f2315c4a28b7f20d2206c22e81c718b6128418685d2972b2a0c5ba8b7f07a22e345bc8c57128a2e441868b810ba70f445fd8b7517c62e24608839b064e2de462b8b7d1506316410481cb0dce08ec13489c3150e174c5278e05188e169c2629634972351642d085a3278600625c6c06b06420a84a4c948097132de462b89450c2128ee3c3881b10c9184644783bf1b5a116430891fa87a32dfc5418b7517120f4451d4b8996f2315c4478d82970b25147084b7f96f2315c4478b7f22b22fea5c0d1bd18b52dfe62e8a8318b22dac6308b7517c62de462b8b7d26fa2a14548966b111e46f462d8f371d0a304411883bf0b912df65ba8be3150631643be8c36839759ac8c49303039641125bcc88f128e4164b158bc88277247c09d4b7596ea56fc5e44b75ac562dd25accb0116b23d2a5bad10118ad2dc698488f896db205447c472b8dfe1c044418d3d0e56038c0a885e900c2101a0d8c46f1f16163ca5292c7036206b49514b6b913e10025b4c8cd112a4c0a5b3c33b23052d9635889bb048103fe0e280ff025d2d861d08cd696bf359ca204b5d851a0a242194b59ac2e358a5aac08f011a13ec011826296a32414087923c969b58446b14b498abe2d1e8a08f9691bf136c46f4b4587a22c1259fca2f0af12cbe2da8dea94871a145214b19867a1c1c4444b09842a3a9a1fdc33907f52c16075936927120392581c28f120d2bf627b908294c313745304af58dfa1f1a169c06724520b4c68b4ae5931a1762563c89b0ec126862da80eb076e268223ad601287d10be23a842e89270ed42494abb9abe329255ac0ed241e4f1c0364aa791064d5c0724a7b9c3247cc960801894e706c472d41a38dba068c9874a6b8e161f3a533cbf712c63082530c7f90e7d0816102841b1ecd287610a827482b30b0c092c1750f7500a650e802302b6117459780290d6604940e181588597320c601839f1831049622e8b2f02b61acc731866d20e252441658029011e16dc3218eb1084a287401181b50936056409285e6946f4cec796402988ba28740ad85b70a6200a4983932f054241c2518c08311a928b66458c7927f6320250ec15b143a52448f7845d21f9287651691ef0b6e06cc0d89237143a00a2516c5b7011e1acc95b4a29991239f463a4a1d82b6101c87e8529115248540364a119e7a0574320464d8fba1f6c2bc462d8c5a18a4419864d0bb128368238bed27c6306a0c1c8811bf6088c69e94e903061b7a14fc29f00d9281e440887f249203ac7be931693f73c143e4436186c60d8414249eb9f5231324adca6315b62ba431386251ff6256a4e4c6c70af115463428578800f001c2a84005800a29824e3c005240d26fe002904c936f001c00294b2935b001472449a7800e00145824997800e00146864433800a001c219483d800a001c41e4981800e44d24bec007000a28424bcc005000e331a4bbc007000a28da4bac0051e8525ce00380052bfd078e003800503c525b600380052bc92576003800522a9256e002961a92b3001400395ea92af00147f248c9800a001c4644955800a55224a8c00521310136003804c821b0014003810c883f001420f494f800a3e924a6c0072689248e00280072255244e0028007268d2436002800727e9241e003800520d923ce003916291bb001c00291a6917f00140038a069163001499c48a3800e001495d488d800e00148244833800e392a401c007000a45aa3fdc00516311fbe00391268fd3001c87547e3800a001c87647cb800e00145b347bd800a001c83c47bb800a299a3dbc007134d1e4e00380051d0d1d4600389588023001c0084743800e255a39dc00712a11c66003800521551c3600389548d8f001c4a746bb800e001464f46b1800e00144c04685800a001c4be4663800e00144ae465f800e00144bb407f800e001403f464f800a256a31dc00512f1017e002805e8bb300144ba45d1800a33122bcc0051cdd158600290c68a17001400389728873001c0028e6687030014661437b8f1a34f49eb43458846498217cd46d1e562f9a07dc0fb1e5a51b4ac742db8c0630ea15ec0891839085eaa38c2e83d754e46404195991630bc63e8c7518361b9c827407788724e5203ac1c3020e04c202bc45b08110106a3285f6807f42bc098403d800a001c4ff832f194a3fec225811d22ee46842bc8e8700fe02cc05889d5149e3db41f782b9227d00ee1f483ef02d20652003c2db16ea18ec5bc82f900ae2db45ac804103d62d340238b49000e193c16d8b7500ae2db402082f903d62d340238b490c760e641d683a3168a2d44075833924f2)))) (q (q (q (ReplayFast.packedGroup 6 0x75c5884d9598b63cdc62e4d93881e4dac46b85a30fa65162650cd9306463f8c18d83210802317c6af8d411b1a34a4561894b0a721afc2d085a300324dac03681c722da32840a6845d1e11364e18d86cd186e100462f93fd1619363e3ef85d09b1b100462f8d610646360e5f18d6b8efe30da6b0c76b1296100462f886b0aba4dac61b81d70efe014465d8be282b333040ac47b1912624dc3d84d5f887e3182650cc25196a35742008c5f19420cbc8bb4d559aee10b4a328ca69a9f103c6c5422b845615a66858c4684570ecc2b48bc9160a08aa2b4c40118be353c2b44d518802354462f4d4f8766100462f8d4f162135463078c369a9f073c7f18ece9a8317fc5bd8d0b188e0e642008c5f1a622f241d283ad18222f8c69ac339050219dc559894b211a1b6469a847f1a7622744844d3b81ca36642844363842a0d8c69bc0e50bc934d619c8281064612741b2968d042a138c07292e89a63073c0388ecf26d62cc47f14099900e0262115cbc901d649e411591f09a4f3e0442f4c578dce24fc4bc45ff97f62dec2ff840118be0eac5e4839f18220ea42ea8be286a71c741a988d68bab16d42ea45ff8802317c1d58bc9073e30441d48be3188e1c44084964522f617fc3668bae8bff100462f85ff18ad347e19192d89a2b328c6314d1197360cc41ba4b7b98ae100486b45398a722dea686c76d18b1342e2008c5f0c0630da681cc590d4231e21a3c3471f7133eeb2285fa99ef118425049d3878e274a678c81b10cd14260728508834b0c8c24e8df5248206948f94cefa41a3912556c6e71bb60bcc5b24a838caa2ab215ecf4115060af4b038b9e99cb131c38d42bd981e098415e4cd186724222664d3d912363ffa663c8951ffe3344a6d4cc598a216a455b4aad917a298c56d8aac998734c44194539919a4c0c8058933103a14e265dc5a10b46252c2cd936b1bea06940e68dcd2be532de4c980fc99630eb488443b7839e0edc21184591296127a650cbc9184a0e94225832f2336269a4e9c22313a5327e499831b108659fa649c60f187932462338469003211f4030947c977b22047934bb9864248ba58ac32716292ed66b48d2a97630f4c7f04bad8e225912559c3b30b461684b46968292a752a47b148a986465402453cac3196a35745628f55046600f242cc49b10b2127a2e2c94b0f1e0c8c6939240899f2fa43188bea879f196c3ed8ba684c3171ca168b792426171448d826117ee446c9614261880219442d48b79099e22a4041892f0b8a246c46685c728a2229c6ca8787298a37245d88bb51cc20c9c5208a8514a227844a98261079d229e7d98f350802246c2e3892f28a2446c55988a7064e454473048a78b52171c5208a85114e3b7c4a944cf9152133c9098b78899f171448d911b224a2de44978bad119a17145dc85c71566246ca2888a70b8e00c420085a90dce133c5e28bdf074e08245de8d9f1d752ef60188c90899f1b9c2e38031080216a42678605177a08247028a85148232461928329064e0f2c3088e60977346f45bc4bad87aa171448d8d10974b1c1c38280dd2bad02a605483768b8b3ca42e2418983121b8a0e2c1c5020a04d25cec0190b421a949fe49e9804242ba389c35913c227a452089650e26176a1e7c209173a171c5e283cf0efa43e42ed8d2323ae1f843ef86ed019d17162e2915116f129a6267877d1ff917165bc888f129241647d98a691cd217145ec4a69974a100445485c716f224bc466945114d22b6c5d685a90b8e291c7308327224929a64548b791f662e9420085a9119a171c49794512cd629a48df82c7176246f489285c724fa2ed47308327148e290451f887b15d22a1466589f52342254c66d8ab31aa21f8c5454bb58b8e229a5d8cb790b8e22a45d6d1bd15661b9c4534ba58b8e508c5bc48a9acba2de2130c2091455097e12f8261203e0c1c81b4611911e0efc22c861107220e3c213946511523d1c12e47438e86263a5d0c6fd1cca0aa4aca87c9060e09825cec02f0056176a55cc92d1b2520e641c8e98836324b40d88ab897331a3c6ae8a1711f6323c5c38627032e25f25c7d5b100312e2657b8408970b290c3644b7d9aba285c8cb4b79ac0e3f9a45fc4190f7922be04483c48b831c344e843d182ae101a1e2c3c52d122e3a1e2cba107a20f141a08b8f171241ba1e2c3d1171e0f144478ba11fc6170408484d5192a2ebc1c9933f25790f465ce8b8f183a2df45cc8c532c42310c5bc945118ee32344478c7f00620f442d485fd18da2e845f788af170a301a457c23b0dce0e6c45788be9743310c5cc8c530bfa31b47a28b8f971e2e665cc8b9d2c0e2df45cfcb59169240ba5cccb9922a231b25ced1bd18da2e66b0394a117a9290e2b58a42971b23cc38f4b8996f2246c4a28084970313542c58393036637325bfd30b16492df63c6806517aa223c3c6963a85ff0bfcaef41e783ce09725bcc92f188624b4636911b28e50cf619e927296eb1e3485f4b6b877e43a249ecfb3001103564e786ba819f033c06a89c8922b1a1432648e18ea22382488c915127a24425b4c469239929661e49552947713cc7bd49ed90ee0cac196871f00224eb2341c6831bc51646441859092c30ea41048a59061d212644185e48db7098c82b88210f91174e0d081a9026914e69818b690a71100636d83d1913e100463083d10796) (ReplayFast.packedGroup 6 0xc8c04b42e9823a466c07b838082b3180c623409b82b231744a58081100e100462f809917f6350429c819d18b6208c3c091d518c6071c48e809a83b70c9c8bb419d9a82252c040840118be06746948c630d4e20a444a8fc4833b1bbc29c8d410102201c2008c5f01322fec35f8ac515962b0c0018ccb1aba3094a21874b09da345448e8e971e66067c178892282b3252c04088070802317c04c8bfb220a207440d906918c2318c9818c5b038e350448e87730137229474b8ac50d1a000c1748c24810302645fd840118be02042348c61033a05642e28be308e231743f386fd03b6316c3ba809b158a000c6128f8d1be21f1c57b82ab080e47bc64d873c88e302040ce81590b8a2f8c2348c610802317c23881db18b61dd404d847103b6316c040819d02b217145f1846918c214e44a5809917f6100462f8ac515962b0c0018ccb1aba30942458c63122e59fc48086d32315122e3ba93ef0dde247449f8f3723b218c40cf897c83b702040ce81590b8a2f8c2348c61129602645fd840118be1e048ea886310ca076c2d1832118c630dc036891d0efe14fc612814d171243ea238c081033a05642e28be30802317c6b58470845723e4176822a88e3100462f846918c202044a5819d02b234f40e684a1193e318c48e885b0fa614e46a0848b1e5905660ce846918c214e44a5808101322fec35f840118be31642a18c3701362b145438003184a15f462e80830dd240ac0ac8cc117c62474623832318c61ab42508bbd122e59fc67384710da61b3c04589008afb02645fd846918c2020462c854301362b140018c25159636840ce8d41129615f46f885ff054e0a842d085a317220064036830d064621840a68be323f6101c104826918220bfc440823b172917fe6f88f8d18b210044318869061a0c8c5f18795041209a438182310f8e0aac203888123de12fc3b4457d81322fec040846918c2150c61b809b158a361c29c840118be06740018c250ad2318c48e9013150e252c35f8b1f0fa62a5c46b88d5039a12841918be30412467c59681248ad3252c48b94ff2cfd150e2008c5f0ef230da0cec46918c2020404c8bfb033a168c9a78c2500062b142a1809b9a82100462f8d290135150e61b80810802317c3bf8be3097b59b4586419d881e252c25e87d300c2067462c8e2d1a790676040840118be06745f1966d162106762348c610a723504040840118be02645fd877b0412439c56d819d11ad12f6207846918c214e46a0894b0102100462f886310d21dac24a831b2cfe318c48e8d8b091719143714469810211a44a584bd0a86122c369885b0941150e25e894b12a638e447644bd9296359c33e85a30ffa2c844344469929611a46b3867d0b461ff436f849510d111a64a584690916378c42d8fac8917168c4a592d316be218431744699296254c47691991bc50aae15382a10556006429192f30af908ae3d687af0dea150c2b88b3f0a35020604c85ff088a02645fd86bf0802317c0408c6308d23184981891d04561684b4682fb182230947a6800313de2b9cb3b9177134d08ae4a5840118be0204631846918c22474981822b088a02645fd86bf28b221ac3e9876b1a522b145618d871aba32d48c88d0708b2304419391a11f82269a234cd910ad10bee22d90c2810308ac222846508be11a423393b9184a006404089370b423804435895316523dca040cc11126e100462f809917f6318404089ef1cee03d42d08e010dc21b640e685631aea1a22115c2fb0456122c2348072891708ac63182fb01322fec2008c5f06461684430885b17c6006461b92d308ba1dfc6308c25123a14fa115c22b05f61b32115c48909161b8204cc94b0802317c6af8099123a318c115882b10524ee400c81c70dc2168c427936b237108ae4a5840118be357c04c891d18c61aac234846704564ee425e840118be357c04c891d18c6119c9dc84690456252c5de88cd28b2342c36c94eb188e19ec03091a306c91aae2008c5f1abe02640cec91d013743446314099929635042008c5f0132318c3558c1101362f8c0ce8c5b0eea08ec4528acb1586332c65a8ba90d4e245ca998807288631725d4c44508be410c612419d929602646318823033a08ac5d4831b277212f4b3f4ba98132318c0ce822b17523174411894b1abe14e435f8d6110d61e0461b8c5919431ba40ac422b929616842d1801926d64c94233831b2acd026e04c8c6301361ec462d409b986e357c29c840118be1afc3a0877302523164373809b02b3100462f8d41114a2b145438c591d02361c58f8c5d010628c473e815924bd026e04c883518c502664a58d5f0a7235042008c5f19423044559809b1a522b145618d871aba08ac191809928b221ac6c987891b322cc462d8445039a476454b8c5c845732841158c108137100462f8d830802317c1918d610136316c0948d0c9943357c6a0840118be32845748db71a52342c6238d5117c60f1c6988b109b2b31643b68c5a9aa310046b58c5e9943252c6af85391942201c47c8ca5088a30942118d991b2a35426ccc323078e12726cac4011b06317a6c6c151080d35466508807194a3094211840118be357c29c88f9088a252c6a08d291596332c04c8be31b1a35440e38bc90792127a04cc3c70131363683491f31b2932866af85391a82100462f8d8d1a522b146c38ca11b26)) (q (ReplayFast.packedGroup 6 0xaf44478089078a098445e8b1b189222d45f080410072312c06e86e717f20c54193839b1c7659aca8d88b7083a106c4c08a871b0e371c8648a4f1c0a04ec2d8857900be1b1c51189750c16134a01cc78d01120f141308029116a01043a087e703622e84447806502f600e476d417b81120f141308029116a01043a087e70dfa1cdc39c81b1111e59145d0856d07ee089a052c2ff25ea1f42020c029285a02241e28261189a0294b3592fd2a36312402a88bd10360104586957f0fa64e3457340a5905a0292020c02901120f141308c4d036222d4020808d04b61c0c447964528d2206c9df40418e0602241e28261005222d4a1681b1111e4a84b22888928d213dc020885d01224c6a06ec089078a098401488b5285a0cec2118fc904f23c147068405068a03c40bd8161275e03720c2c2ff23b61022020c8870d7a2172014c029077e06c444785b5214e0614020840302a2158a201c5b51c9a019c034888f0e12136c25d84b91f2e54fc2fb85f1211603a49c5903b020e163c35e4041830a223c2da90a700520efc020806d2c7a100c2408563a3de3b4ca344481911e16d40c2804100da58f47f9870909ae149c19d8a3b2a7e4a5c00c81071b76069cadf8fe307ae04d2201c0bb1fe61c242938a1487ef22148f784bb2a05010644783bf0b6a061421282a1080a102444291ef2a0632fc25f8040830b16d401483bf0f723a4c2048a9700ce48040454029877e223c81b80e509020a841538029080622148f783f7069613040368e4d097217c436681848983158c974434b8f8e326c293961e830b4d7c447861109ae326c260806d128e17940c288ad10aa0d2a308c5e11ea6158c2aa87c68983223c26b8c9b00da251c8fb88551159100e44783bf206e06c47f995b30e06100c3ab8b5888070efc2018407206e039424082a1031601b42af85e70902223c1df90370542100c203818b00da157cad9870301ca3fccb3280df2c15100e240888f077e40dc0728ff30542054405d806d1efa223c1df90372b663fcc05d884880530a9c150802926ce4cbc00c8587229a2844201927689030efc81b888f090213047f980bb0819130626083bf206e039444291ef2cc61f42260c3bf24021844260452da69e37c2240c4810a5a18462b185550f9914b61df8481240213069a78a971be112061df90371a6d0ff629991fd0aaa17a21dfc3bf111e16d485343bf877e0bec4478ff30e1214b41fe881f0fa10efe17d80e5111e55bca3484812a8a36ec2c5888f298106c61df8de9068218440d8888f0b6e222445989691ba62c042f38e4d265e2d0c260875524c6162c5a890871d8a2eea5a1c1b10c2200a49d1936308d63f32308c611115d1d5e0729402868f1c2c1a34611877e55b45b581b106820dbc4478dd10eae251c3084ab9868242220d8c1b11bd250b41a0888f077e11648e78d5500722d0c8448b7a83632e542378ab903612e5604483c5172a59ac1308c4f285a223c8a883bf0b924bf41188d4721d21daca0e8c4c972b09848a8951a97133f6c0364b7ba14e1c245a84b3f84c222ba06bc0d706b52cb61e58c2e965359ac64549c98a3214544e44b21863e0b7a58fc3390726342491e4b118ba2496a586c70b1ded02b612081dd001e39d2054c0ad01511e4e6d9832f007a002c3c94a9ba41e1cb4ab54a6f852600ea488c01113ad225637f91ca91170cb4386485b8da21a4435d48438d26379c47b47c584120b9a3d7c8990ebd1b465628ac31b0e357428588f680c70eec03146c191321c0c22282fb105e13e46e0875f04621dac65c46ab8cbe29ba33fc2f112f917fe22892708b9f108c19d836b06ce0f1c11445c58e161c243e285870b0a2a6c706457d91ba32922a1c895126a150c74c882b242d150e49a88951221074619c83b3113a16ec6bb849b022207421c7c3b306720e3a29cd0b523a212f61538e9888f71b0468d4469a2ee244a02ac05516f510065d68bae8243442c7a5409ba3de444204cc8650da2219a040c3bd068232a202ac08112960264420846918c2048432286d901021a3402a8f7f18c50156040809908d2318409086450a7235044a588070802317c48e805501363a5a234c8411086252c3fe8de31ace19fcb2b4159861206cc2c780188243020404c88431296100462f8121123a318c41588292772006444580612371048629c8d410102026442088430fa6252c2008c5f1e5a026c37195e70dc20184b29409b813202042008c5f039a071c69e91f31b29026661b840118be026404d8c6102b20264090854308021e5404d8c61129623b45af85a310da125484641218802317c25e8099013631844a5846911da10a45af832301020c242be85c5033a11ec09081b308f1171604c809b18c2252c23f846911d915f604c809b18c2252c040968d0b1e11a4476847f0339150e04091f3038e026404d8c6108d211c68468b5e88d3100462f81598cf205620cec94b19322d7a04dc40118be31643bc8081100e1afc6a085390136318c48e8d291d2e2b2c5618ccb1aba067462d881b194231720cecd07033e24743bc86e7013e24fc491409b8102208c40e8c5b033a317204cc94b0102201c2008c5f01322fec04d876b0efe1dcc5f18c5b0646208c2e791f310da318c63081c7055e30940018ae71a0e183c22288011791026e2008c5f013631846c88158812f) (ReplayFast.packedGroup 6 0xa4835446b80522fb222fc02918d5102e0148b32880700a464143db80520f6a1fec02918350fde0148c8887b300a462043d7805231421eac02918090f460148bd2879700a463e43c5805231d21dfc0290f290d26a698c0a85eb09fc1e9805085d745ec2308d7700110b5644e81111c2d02d6312862b033202d215ecc070c962ff2155c0e5010e1424a7085e684cf08f47c88f610aee20620b6c02902d9051e074903e81df051c31440bb80960b92044c0291fdd007679a95af158a2a743d68beb18e633d4601401380263974350945a8027004c981881d003901de2629298804f47bc1e8401d80264c0c03b8089004e007438484bd0f91007600e8089002601dc98191ef236a3a6200ec0290112004c02a88bd004e0074644807726060374441870901761ae474c86a7054e1f341fe948481bb1f2415587c68113004c9818077011221f422f89188113004c9818eed0026009c3e380770f920a9c98184730032161400e96451e3d010606d80c6804f1f9c00980772606009c48d8cc6804f1fac0098055117a1f4c03b930310de009c1b7834108de47440208039250101060148c892a0e48d429c40278052004c02a88bd191201dc981802704ce41fc47440278052004c02a88bd183a31dc64493010f2e21cc63f8041004e09941d1823b2b5e3d849fd8ac30aee0bd440c8cb5155e0de40cd807e804f004c02a88bd152e01dc0139302808300a40098055117a322463f8c1d152e01dc981887329a6009e5f7893508be109c19185692a96339a00ec01300ee4c0c22f903680271a849a68013003a47bc0ae82a90e16009c3e88f770a5e0bea013c6a1269a0104009401d8d424d34009815b003a41a45c1401d8b8614c438486a1269a004c0ad815500da007431c906919b90076350934d002605543198a97004d004e350934d002614c42e18d6d01ba190445c8b2905aa35b4298801c80271a849a691ef00260d24203840b1a7e0a8479e8ced0112367400c40899e7a06cc0d7864322d2031a009c0ef0d424d3404488b900521a849a780130a5250bc68986671421022607786a1269a10949a785291a26022450840f98ef2310a077c6a1269a47bc077852f0f860bec20640ef8d424d3407786430c7e3cf41548a6b00c234fa077c6a1269a47bc0ac840d054e5a8a06ec6a1269a14c42e18d6d0c82022400ec01d170502260148c8928424cbca42401d8b1e1c24150950305ba10248b78309003901060ad906880730a9c2358f84806320ac00c40299e523d040148031111e251c82c902f12d23b1c79c872f169203e2014c039008256ac1eb956d00721afc020888f2b560f5c6b292a9078a2cfc5fc8c4d00520f2c04492a12a3624f2044cc4b00520f2c20a83bf0106236c56d8fb313e23b7c5f040419e72223cb33802900721afc020966b057a01541e5888f2c162d646b18b4d0abe513427082eb01120f14089891f2591010668e94172c162d645d18b4880732cfc44f80391892010459480dd282e0af2020d6071e7200a41e582bd089603bc5fe83d5111e2f2cb058b59073a358c2ef80f500820ddc17589ef13e6000c66583c526be48b201ccb3f00720f6462640399292223c1ec93871f66446c66d8b3f178e00a41e588af17f2000c4e18415065224bcb35894900aa0f541df888f270e3ecc4f58c4b17c21c5418a804b074e22dc4f0826d15a20af45208235195a330c01c43d99292223c4b490591d8e454407c960b0cee237c5a443d587aa2cfc61a43d587aa505c49882bd1afe03721ead66b1e52251c01483cb17ee0f6461c896907aa22bc48f800c87b300a41e5888f115e4544909894922ae0af495c8bf712d22f14225800307aa27bc5ef8b61237a30f21dfc0290796227c46588c500aa1a84594437b8d42015213cc35f2cb5098631686490c51094ea0a8a73280d072e3d68b5d0f5506c64428ba482f71a4430d411784a61b3207cc5b50bca2c049a98b5881bb0dbc5d1892d01b90356025907c818707a4aea406581aa0a42014c029128e03e2014c1170052019404483c5010609847a081b1018659ac7d98f3523120af4a1681f3188e2c6c6278c4d17c2312c77f877115163124549921312b22fe208bc089078a09847d980651e82045c6268be118961dc404483c5018659ac1308fb31e8200a40d882bd022e313c6268be12a363cdc9098a931b022fe208bc91b01f301947a081b101bb446c5cf406580ca037459f88b481bb0194a168f41005206c4b2e808901860f14b358b792a364bf46278c4d17c230d448187772839029685793f080cb223c03280230dfe136c0528b4507b22dd2052c0650b6a136c2f38e4d0dfe0dec94b40658b6a223c76d806523de16d401480a52a8a179406e806703163d9206ec0a52a8a03743c6888f2c1a34b4ae940dd814a42bc2da95450bca179c8f78f410362223c3978f3b2d0e121c76340a58b6a3d04447960880cb16d47a08065017602fcb1f40658b6a223c76d40418b6a58f45a385e6807327741724029807259744578261005222d401c88af04c200a4a1681b100823134381888f103625143c3875d0ebe02943b04041807222bc130892f2cd600a44a28c4b17c21dc40d8890316360af4a1681cb24262fe488d8315186a0c9c1cd88b7178e107420d804b022e390c6de89c101f22a443f1928e807300a4a1680550362))) (q (q (ReplayFast.packedGroup 6 0x8c41fe84590682227454d927e85db16dc37783dd1182102c5498ccb1b0e2a7457588f723b22e1c346869300ca1ed473a850d147218e402f8b7512b20f52032c2ed00c90a2e37788c10b66244450d8a35046a3f3ca0e8a930d261a4454e828b0d752e8e1e586ef09020fdc460845f12722ba45738eb7238243242d385b1174611ac1ec877715162e7c1fe4ba3879624e45738d87078a102c3e981290f1e0f544ac864d0d8e074c5d18ba523de2ea41ec860b27e20f4439b80df09ba1794aa180c6975342bc1e8860b07b12e9637f84db0e6d2e8e0358067044228541ec889527e242bc30583d095371ee41cb4675844637e454d873e89272cb424982168ce719d433944938652124c1ea4ba182ba10322c2c58502d92e7ea9080888b0b022458183c50b0a2cb410b8329077a2c141ea458581120c94ab883d5064e0ff41de84590b092dd6336867100da08941c5829d07e222540434aa78ed61e045ba45dd8766124c2ee8aa70d6f3a8c78d889d0d6e28325cac3b3206a4e4423a4b838b6e427a5bdc50d0c710b3622c866d0ce24d3c946806d080a0b3414e889502b92d0622c84050b922d0424e8f9b26b519ce339806c96f3437c1ec4b759e6e0f2a5b5c76f07b12d464a0842916a24ddc47688252d292d7635986af00312d6637492be91cb239447186731acd2d464a0897e960720dc5814b21874e0f42581c70f0b8636441eb48979182203c3ce88971c160fb41f481410f792bee46088fd257e2b9c2d789ff07d62c0c1f44ab78c72361402a49339066176244bc8c1101e20443cd8629028605042a84839949a27fc84e8141218920de22f85fd07b11d6e499967e885f10bc41b8897107213e457d875b19f5272627a9080863f1bbc4058d5285631e3c18f821b10ca0ac41108b2085630c0c158495f949a231c4af8ab70666272405a4b4d9936251a5a4c70909852d1e5fe8f5b07a924de972966d0ea90c5e3aa893708ce0c5c1cc917325c92d161a683ab115a000c5ea4b438b52454c8df4b3f87a612940c38130936f0ca4a9d41b18df606c24c0c89b0e0e095c94e45bb9d1a0c142dd48b98d9a10020f1c87703c50d2e384834a916f22e445b439b87363ad2000c32b000102d643c80b4834b1e240d249458e1246ea042c539010907d603381f481bb2c3406e413f8e0a04fa28fc8990a3d24be44289808d7b22644a243f98d4a0fe2343c899125d185630a86868d13185435e46418c2a1a2200fc615003d058630a81608a6f185429b45338c2a14ca29dc6150a75058e30a816280ab190402a46398c72015231ec63d00a905760ae805482a7054c02a452b8a560152336c66d00a919c633880548ceb19d402a414f829e01520aac15500a9056e0ad80548a4b149402a46738ce60152359c6b300a91a8e35180548d3f1a7c02a469d8d3a0152335c66b00a919a633480548ccf199c02a46658cca0152297c52f00a91abe35780548a43148402a45318a620152294c52900a925d679e80548b7b16f402a45b78b6e01524acc8cd00263f1a464c8cd0026236245dc02b136d07e62ad81f890e70ca446445b9917625620e5c8c703950d2e2dc834a800300044ba40b590e602d20edc39f03b506961e381a490df21bc85c49979172265a41ed209107922f645e914a821b04ec08648bf882e22fa599c3c71a691cae442872a80370ca400d48a19296228253dc8bd229129ce1de94be94d70e541fb41f5831607d251dd1eb07a928b6a8383f6945320b473d4041ac8a0102511c89928a528563c795ce94231dfc6584a078792281a506c89d16a1033e01580ce9383226c53d45bf920a57ea09fc883027d147e2df851e9353250c798495d805e25724c0c6fb2bad2556016895492d31b34765434388c24b1216ac34305a90206b46808092930f2469849478e1228ea4a2c705277d17762ee95b68af724d42bd434586760d1249ec937237121fe1d9933684ab21fc12a49318df64d0a497c7031b8124b64639522924f0f1c9ed49198e064872481c70328910f061e0815891d30b148ae48df8e025002465c899244523164938cf8916b378c8d141c18a86070235ac6fb0d6922ceae2845e915f56e41e248ada0f62cb21bfc37f07b122aea8483c4806700cc1eb489f9156100a394c7291659224ea588b28911f365c201485daa222cb241cc8931071212691383f6905b408c594481d9f3a0f123f1d02d08d51c4625c9408804b0094235463fa3e61f8a0acc1090e2259140ac45f98c7e0152128cd5d1af5056644e82510bf20e34442890509ee4efc0ac85fa8c87190c02a47c382121c44b228baf192a1b3412693cf0f860c041848885120a12fc3e847e38f1237644428f6e8f87227408483c107251e1e442889d0e0e096438287868f731bfc380810e8f5f231447d47958636219a3c6c9050f0f043c1cb4041a15e010237cc7030f5d01e67fd807915cd00a601486f88ebf00a4664475780523312165c02905951d560148a0c8e5f00a45164715805228a210bc029042d00160148004832b00a40ca46b9805239ca350c0292c71070601481c08c9300a488746338052333a316c02927d9186e01491868c2300a46ab45c38052529a2c2c029135115a601493d88ac700a48544539805250ba284c029299112f60149526897700a4a77448180525092239c029231900de014803688df) (ReplayFast.packedGroup 6 0x5f495783eb14023adc2fa869d0b4e21f416c85a30cce4ffc0c18639299e11ac553873685b301b450a82d90ac915f634e8b2d07ee100c321863d0cce062c9b582c908860f5416c8003152617c443e8a150acb345c2b1caa708d512fe1ce83d0859312fc164443b8186252c10b8b2d26b2010c1eb83fd08061f4c2b283c50d7223943e9843b0b52158a21dc44b1652335421d89288ac7291c574887b140a1f643eb88cd0d7e102c3e9856307de0fa40b48143081e15e42e88af3124a33542be8b288ac7233435f8b2f0f3a291c95f8ae90d2e1a542b145659582030a2b1c79d051a32943428af1124914ee2d490f3148e1bdc3d0879f120e591a1e1ca0115d20fac1f4814302821e74146857911fa1a54342406f8f1e19d2021cb7501861f4c4a5804300de01a403585a30cee4e4c36c856501e616dc2c3853a80df1f4c5ba8043018601bc1e188950e7a1cfc38086c32a8a4fc21e1c2d9291e2dfa037cf0f0796252c1fe806f07a216444a488a90e7a0f54235875501ff0c9c0fd81cf160242dc98580c9281e0d6422289e1196a335a037cf0f0796100c08a85b50bce39340648ab5012a0f546ba93f1064e0e74594873d0e6e28540fd876b08d60d646928f3680872dd426e80c312961f4c037804316520f0c700893d01fe0064399882b10c90f0e4a5832106364c2c03693b9024f073436e40ff9296380449e85690032049c25089170da62402021c4dd008603fc1e5801309b6252c1ec83fd080623bc01483c307da11ac3bb823b1e6e2a6466589f515d61a9c39386ad0e5a01b416f86f50bbe158c1ea8755064e335c39cc445094212740e783da8deb252c37a81c7039e0f441d08f55165a0a645c88019108e138c36c472d839a19ec37ac4a10dba111473646ad92960c84430930b1c5a4082353c4dd09b61ce444187010d4e0c84985943b00d91a9e4a588652c3a0c2418184a105be51da1f6c94b11521e3c1918aa500a25874183827e878723bc26e894b0e661cb41e18323154a2854b0e83091f590f0e396873303f623bc1e584dd09b6252c1fe840308d61ddc11d8f371532272c1e188652c3a0c24250849d039a073c9eb83da87870c34190826900da0e641e1875481ff137426d894b0df61e048ea81c707da19ec98585df142a4f5c190821b1fc6129407f83da87db47540e3894b2d2e1b72037c40301862dd426e804307ee1f6c3ee801307fa102c3e9840f269e4dac596821707aa000c57386a700de21d437786f50dee1e643d0879f0796241c31a83ed1652280c6528a4b119e18aa353c4dd00860fdc9b583d5269e2cb40018ae71296100c1bd85b70cca2ca42f2948f21f60f2c8d7868d0c6e45142d08fb51d6217e2037c7d300de2ca435386350d5a1ea478f46358f0218d23d4cded10521ea2037c4dd00860fdc9b583d5269e2cb40018ae7152627bc10b840f12960f641fe840b0fa6225c34685b500de03d42fa85f3113213a41e58ded25ee1634552846a80df0f544a583fd259a047411883990eaa0e743c7832300de0f4244bc44b0fb61f7457d8ffb119e225a5bac0c30fa638c42e140c381862cbe2a18b288f171e3c191878b0e6d24560a0814312292c0e9c184db241a16d49c192490abe1854a74817f043a010255fcee32946165254dc3d90bfa0f5a51ac6fb0f02583c39b490fa3de00649f291a917411e1655f8ac90d6627023b1d1ef1b190bd619182f51ab511de1e287850df60fdc4a084768b7f1e1437d8827049e0c643b188670e221cda2c2c78f10da58744328309060610242028155110a396450a41e98cc6001451c951482af11ac1e583fd080647645748eb70bba3cda061c16d11de161458183c508061f4c6c883f709021f743ed80c3165a055c1e580290b7e07a43b5878f08d612f4a9b8b2f07f916fe1e5848107ee16fc09483d500062b9c8ec8ca5088a0ff43dc925c8b7f1204477846b097a16fc3cac3fd2a6e17763bb83d88b7f221444185dd172907a65d288ef079612041fb845f0e6e0f6426e81e908d612f43bb920d27ae40d41cc828b07660ff2145c44b1ea107a61e588c1081604a450a83d502ca000c2e88ae723b22e1c3e54157965a12041fb86fb1c0e1e045d2815707e616d41918a1514360f54071800315ce1e0450d86fb1132386490f90bd0032219c2df8807194a0ff20abd0fb165a23bc0ab821d0979055e59688ef0f022e940ab87810df622640728ba522ce4f8425e415781ca241488840c396060f143e9828b0df6381c3c090fb269e2e9444c8e1905f642f417681e902ae030c4e041e9a1f61e0410d81e927ca01b40a6840882af22648b38795018702340ab80c308111e568f9879527310bb68f787810df6285450d8d8c851736442408b03078a161422f840300522e8c1e583f70fb61f743e982ed08d60a2c1ec42ed87961bbc1ee85c71182102c3e981290f1e0f545d291ef05da286c053815d146a2ba4573890f148d28d62db88c111ee476434684450c7a101c336934e921f1bbc3ed87dd1182361c54e89590c9a193c4e685b3096612c44874a1b8e023d3a176c3d50fb61f742e3840b0fa62a4c6c391c112b20bb4326800b001e2862145c5b70dde0fdc46087771436332c51f85c708160bb4005800f05150bb64608ccb15d623dc3498b8723b22a4c54e86ef07ba0bb403284b30f69286e3778e851516)) (q (ReplayFast.packedGroup 6 0x148400c40979296025a00fc7d30086030c00f889d269e168c4a580c502ae1b3436c415786360c1c43440c5a69e1724248908c817f1e048ea409da69e168c4a5809d01430c6c1818868813b109415686cd03de1b7c24885c8803f030c02187d308b20d044a591fb080a007c190831b055a3e6c44e8b41072e12640d480190d9a353200fc459129612840e681c7003e0584062889d08b2252c24e84a1038e073404e80a128b2168c036829906160e1436985f4814302441a0929b06060e5c2048161017d02764a58b910032160c59a404381861f4c1fe804302fa0a2c1bd8b2901422b041fb843b02ae108c04e84e30b4e0daa271c6670cd65a040ea436b87a202742c291d51f0e11ac1e5823b08060f643bb94431532272c2b2830d09c502767c3846b08460cec1bd8b2908061dac3c0856307960f6454c823b1396027429d806900d6169c1e8804b074209b40fd836b01e22d8c8d645a78846252c0e783c90aa60bec24f456580960e84137453b8f0202744a584e306420c6c0368585039a154c00c44e38846075c319409d88460cec4a5837b0cce19ac0368321044a075ca66809d01e248ec5b18b91273a25d441d84e30c85055e061817d0516028456083f712960dec594843b07fa100c3e983d5064e18140ab86670cd64d3c036832103aa1dac3c0878f079611ac11d873919d507564a58fd710da0bec317415787fa0f54145837b1652030c0be80a115820fdc21d84030fba23041ee804307ae102c3e98157088a07542b283d10fe6279c6658aa10b0a158c8ea83cb0dde239c2d3869d0c7a14ec58e96411b71158e3c785628b0b252c35192ca8acb252c0e785530aca006435182d90dbe168c9a74565839e252c18d908d19c5154e2d0869f0dbd0756145837b16520ff40ab845308a211141ea80c302fa028456083f71296010c201840b0fa6103c20e864d0d0a159c0ea81cf2316006416cc15b0d46101c443863c83ab252c0ea801905b2071c1ed849e83ab0dec18d849d07b616fc2c241578fa6030c0be80a105162b041fb860507fa0f54193837b165210ec20187dd1182010c1eb840b0aca177420788d1083a3ccc761864d15d23afc75b90f306ee03d40ab83d1145603dc0ea86c682af252c1bd8b2907fa100c0e788a908d6055c55391d502b61a8c2a9460587aa252c1fe8755073a1e3c19183d11fae0becb3645dd864e252c56083f70fba1f4c2b287f307a217060e785878d3a1b722b2c37b165223041ee840b13ce27845508d5d196a23f41ba83770d1a03d429d8a410dde0f2c3c091d502b6071c2a9c45d036914ee2d388750b5a16ac31c850d0f6a43dc0ee85c081430a2c0be80c30fa6170c33480a0896f0b84148428b82fa0a2c1fb922101850b268c580188517010c1eb85a902fa0f741fe80c30806102c3e980830fba19441458b29059211ac25b864d133214ec2b281c723aa154a2bec60507b1159606184b70806102c3ee83fd008605f41ee83d70b52020c328828b16520b24235864d133214ec3e9856523aa2334b4b863308ba02344a593fd0b461b740fa86408aeb1144342456588060ff41ee85a90ca22ca4235840b0aa70f2c11d895f15261774742453b88161e0455383cb12be2a4a25bc28b165210ec061894b059211ac02183d7080623342d488c702fa0ff43e98165096e0f2c377853b00da168c2a985650ed635f41ec832707aa181421183d123161b349fe45658b46252c43688630636401400c858f07b24ff430283d08a77059403583210c8214ec2a9c1cf0c6514ee4a58ce3245e58745c88019108e138c36f44b782ca030c4a5808302fa1f4c3c091d5038e12dc5dc806c896f030c04187d30f0247540e3894b1e1e5a5cb1b443b8186252c041840308161f4c40380290f0247544328863031e0c842d188dd00da059432642c981061e3c021817d01861f4c16486fb0b7e386400c82d98f1e252c19181c71bca48ba164c0830f1e0a2c0be80c30fa6252c1918de52c3a4d3c8c583ed039a5732145c17d1946030a0bec04307ae0ff4061840308161f4c9ac8b2d042e10ec2e183f702fa0dec31a85a907961bbc5208a4913c2292c14582c9064604a470083d50ad24c34b3683d085930f5c1bd85a908d617746be428b901620343cd8915248905f6201843b07ee1f6c3ee8217165a4d6402183d707fa102c594844b02fa194429d8ae90786234420c8ca51ff636cc32688110d2e1a120bec43b0b86010c06187d302fa1e048ea86a30b7a2264953863282fb05f459683fd1652112c201843b07ee1f6c3ee85c3042e4d6402183d701861afc1e580290dde542c8e092bf148228fc43d88d1119e2a4c5288a051eda0fa40cc87a3051e0a3449185750ea63a2c11d846b02520f641ea85050bb612dc0674183a6d6168c9fe417d8186010c1eb869d10ea169c59683fd1652112c21d83f70b86085c9ac840308161f4c0be818310fa22641e5802905b218e431e850d02720a2c16481650c9a1fa414783ef15461ed2164d2af05910a2e2d1855327fa1cdc1e8876b0f1e11ac1d0828a85930b242f942d98896199c335806d142a0c8423582d919ae2d841cc92d907a10b664f789f30006332c1ea8aa72b25060e34e85a70306190c31e8667059217c20c1c69d0b4e252c6f781cd0cd61b720bec69d0b4e2cb4225894b26b2100c207857d0272) (q (ReplayFast.packedGroup 6 0x22841e844678eaa0c8c018839925ca0e7c4508bfc823f224c16587550f1e0c8c018843b0d7e12041cc83d507ee0e741e881c9023e0aec357857d079600a48ec86ef14da2b9c8be8645000614342fc815516590aee222844b09364d3c596411f9dfe15f401440318eaa0e641fe92e506fe047c191878f0576307c49a8b6900621fdc3fc95c908ce00642c488a1182500c649a832324823f5c01842bb86fe0ff430482ba8ba714bc3e3457d8df6386215dc3fd0ba6307448e8755023e1e3c1918bf325ca0e6460982bb039e252c96c8097088a4d3c2be8c0b00062b9cab287ae8ba723bc3aa832306fe0ff45f992e50732162460982bb039e067496c45c380da055431e45a7835225d42c6c52f0d3e18e2238c0e91b6110a621284272725047e08f837f07fa4b943aa839906464b64a8643178a5218e208fc3fd11562fcc9728755081e047c1918789182e1b9c2c68c130576073c4a58445062e224c0ce8013183a2474214864503f223645c5934f15aa205495c8c0b1aba27f452087af07d6066431189a68853252c0e78bf308521a349a8442987fa247422288fb0a262b9c22d8470833b252c6b3843d0852378cae885a3296a4edcb21819c862f4b940e78317277229942d08c912b3d163e2fe8032887718241bf411f86fe0ff49728755023e10ec6b385a32a19047e3aa832307fa2fcc9728399002630742c68c130576073c4a5811f088a299417d8893181624742be800315ce559447d458d86fe162630483fc8b0702340488899245515f620783fd0c8a26a40308c1d10ca24749c2453b86464ff444c85a30bea1b7459f8d671cad144e36686dc8327064c3db44e3820e070c99f85d30d6606d224ccec913d111c60018c0a88cb070c8f9443b92820c8c90887fd1bc6359c5d8440d82aa01521d4c34d07520092200c08901e62afa1c8c087279a237c14b9392870b2274a948384822f22742fb83970be6045cb224385ab6a0e421b5c7b911110cd6352889d1e9617840798ded19fa530218cc78f06322192183c15d0c790c0e485809c83df00648f983f483174884596404d866a0132061c0230e0a13dcb2284c2813b1bec3c089c0808713ec6f688950bce089494b401f8086030c3e9801f03160f5c0f786792616170c190809d0f060c0c05fc67b0cee11d433c889d1cae17d414e890b012a02fc28943038186062c1eb81ef2616010c00f894b0fa6168487182ad8b1a0a7633b867b0cf2227472b85f0813b062c1eb80c303de19e42e183d9008619ec33b847507aa100c1fb87db26160c841598665118e252c20587d3088a119422c968d16522cb404e8fd70876000c20a832907961dac3c78a9307861bbc57d846b0e963f3c9f78a470d2e16c44b941ef8186062c1eb87d31c62030c0f781c71296062c1eb801f00861f4c2e180bf113a3c6436c80f30b4213ea0f7c01f0186252c36e418b803e030c4a5818b0dba030c0e7857d07a1062e0c580c303de0a744a58ad6853b030c0f78f630642010c0c5801f12961284777968c8517252c4368fd70dae05f20f7c18b0b8e007c061894b00861f4c2e181ef013a1e048ea968d038e217c24f83b3038e1e044a581111592297c72387590e7d07be2e1818b0186252c02187d3002a07bc145886d2c3a1b5c67b428b8b8e0c8c15641ef8b8e0c0a0d4c6670cd601b20c5c01f0186010c0d495d10b86062c0f785c7055907be20083bb0f1e025c0288fd100d906a6021889d0b8e007c061894b0fa606a41b581ef0df6270423181c70222375436f8d7714be2b242d18759167107be1b5801f0186252c02187d3002a0a2c0f7840107760c8c02895c12c390a2e230847d2c3907be1b58043113a030c4a587d303de218c43285a10636123ca22801883df1f4c06180430b8e06a414e834d08d600545948029080623041e5836b113a103c4a5900505160c6c18387831bca03141e88b5f165a034c1d383d907ee0ca41ab8777000627840f78ae713fa1a845a7428b803e030c145801886d706a42e380c300860c0e3c782ad9fc6443431941ef88d60ca451289e71542332c20183cb0dde0f640f785a90b5a16ac2a1831f27de2ca401481e8853b22744a583d507662acc791838f02ae079a145c94b1b1107be06983a7136d06a600f80c31296170c57f8d66813b030c2d0894b0fa620944a988630f02170a00fc0c300861f4c00f809d0b8505f6b4684a0813b252c36684610636027496d88ec813b252c6b3867d11c502664d48470803f030c56080c30086007c04c846106361e0c4a587d3113a18cc2da817d0d96055c04e417d808603cc2f089050f810276367889d08c216d4985940f112a33f43c640998d9a030a00fc0c31296010c20187d32d2e0f2c04e968d003e201c404809916520c6c3ad401f80861f4c061894b013a5a3420183f72d2e0f2c37787db0fba004c346840b0d52006418d878310da21941e88ab30d961b4c41583d907aa007c9f58cff09422ca4596846b0732103c001877715262b9ca218e8b063e23f4275844f0f7a1a742b080d10b6226da04ec5a10b1e218a00fc0c31296010c3e9834108b2007c04e82d923f610140aa817d00da0c8414c829d172200644ba858f0b1218e20bec4590682027420282d91296168c05080190d3e1b6204ec4590682252c9a785a3113a0274206815b0d3a16f4062863902ae) (ReplayFast.packedGroup 6 0x67422f87890596230419183d5064e25fc43695411002129440391f30e8e15649ff855b036606ac58088cd0bf200cc23b868f0b522d620cec7890646073c68f894b2cda4b8c45091f307061aa429d418d91260b2c460811f003e00c41ea832706a60f2c01486ef031a2cb40ce88cd05ba000c20a891b0902247c57381cf235e1a3436e864511b6188456e8ad5154227f43d587ad0d420a362b8828d1245067608f80d706a61d541fb8319039e0c740ce966c8633047c1fb8941165a1d5419180d706a60e641bd84a5093a070c18c437b823e117c1fb894105960f2c4498029003e00c420580d7081e239422586ef11821a3c8d78ae713fe2a7441c8f6d0286072a18cc94108fe52d423c88ed2d2a4eda0c6c11f0eaa0c8c1cc818d15a60fda0c6c8930eaa0c8c06b8353119a063448d8481039e59b417d845b2bce2e420c6c893023e00a41e5801f05960f641ea80d700621d540c683c50f1e0c64302845e863306341e283dd0dde2304193840b1dfe0dec5748ae7148e361c54e900f12b20f3c68d92910f5a193c31d83192232275425b8b5c86f73bfc46088f90c620dc434683191a36361c54994430a0236e218cc6450cb20c641eb418d8dde23043b7818d15262b9c1bd944285bb000c96741ad873e14a497f80550c7206b416e462f9f2217dc378870c8bef3e443a6874b047e25ca2f2cb0d23ce59141ce45dd8d9a59149fb88992149174e0ad81b48ad3479c3818b0d0f8e14bc298852905f60064272d34f004d11ee8f79534807f2e9450d80df007d10ee2c091f4873f1c0c41785d286ff1e247eb431d92865404476831d1ec5047e3aa811f081e0e641a9832325b213921bdc37111f10b3e80c82bb10fa1c2485242bb8f8e4a4c294806c823f139408f82bb100e1d5406b92e2823f00c41cf837f0c122ff408f83530b6a0aec3aa8031073e150c604878925ce0c8c1bd880701ae0e640e7945925b201c42d0868100da0b3c3e68e7116021994299870919a50e763668a7e86f71d543c780d70eaa0aec403832310ca252c27243198b6e2e9450d83068577047c6c8875500620e7c2a18c09180e247400980d706a60e6419184e5126e252c0e792d9088a01c49a78b8b1a0e16d43228ae70d022c0436e8d8708861b3446b82cf06120c640418e710f99047e019860306fd035e1a980310eaa035c1bf839f023e2ff44a5858908ce0e7208fc43b01af150c2b4845f07b2163c3aa8353087a15a429c889308be0fdc1ea80130732035c19187d300620dec3f58a97039203a415d847b176623ec207841515ce2cb49c68671023d11ee346868f0b6a19c431c8e7116490dee3aa8353087a15a429c889308be0dec1fb839901ae0c8c1ec83d50816004c45587d300620b2c35c85dd150a33644f88d5d15ba265c23d88f68bbb3ff4390876b0ede07ec1e5827d0206092c12784f72732160e06f80748ad30dec3aa835300620f54193839901ae22ac4a5858908ce00cc0f6c32325b201844a585892cda073c1ec843d00261f4c84688570dc620149a781b30b42214c41a84791b9a09f499581ed0b061a741e585a90dce1dbc84b4467839e01c4233806c86f70e643aa835301ae0c8c262861106f6252c0e792d90b1201c4030893b00d912fe44c8103266617d209fc789113204fc70c922a887b0c8c6f1894108790dee06b83990eaa0c8c30884c5097e16d41bd891b0a721d7c26095c886f70d4c26280d707321d541918611097e0fdc009845f0fa600c41bd85430fd62a5c44981c901d20aec59286450ce223543478e2886f7131406b83d90c22141427e85b5097e44742b4837b098218542f0456986a612fc1fb85b501ae1ae416583d511561f4c3aa8399112623040c68a9315ce3a2c1e58789113204fc0818e19243e13dc99980190bea01d434680df11ee092c6b744bf8d062c021a9c03125ca12fc1ea42dd80324d544814199840625da0c6ca871b0e0d4a08fc1551a7e06344ba80db0a62015206bc7e703321d5401880d7073e150c60492e5023e0e64973837f05ba0e76301803285bb34f407485b5039204c43408e4d10b21cd40d78dcd1ab506661bf8199006600c406b839f25ca34f4304846717f90a2633885e483331f9c01880d7073e1d542a192e5073246c40cc80d700620e7c2a18c0907324b94222844b17ea34f40e4842710b106662a18c090fa60c8c3fb8c07123a341c5368ae70cb2361c5fe88d7081e4b6206bc11f0e1e00c43aa839907aa0c9c1ce83d10ad2224c19187f71a7a1fe43f3801307ee072415d82cb01ae246c24088a900c206643fb83f70ad2224c1cc87550e1e047c1ea8031064e0e7469e87f90fce004c19183d103920aec16580d70902246c40082fb165a000c573878f11fa201c01486fb250a22a44008dcd035e06cc29d41998d1a215a06bc16507a2102c3e9826505ba0bec5968003082a258c99e963315ce2ecc56d819905120a3c1468f331b66279434286bb0f4e26244d88a47041e1fbc05b80d685bb072419187d30936128c2078427107e3eac5d98b2d15aa1a34b198d5d05ba0a1c799801922fe00a22b4c7f7023e15a43aa839906461fe449a95c885bb070c77a810705ba4e040da4589863a0b74a8044718f6e1b22233c06708e110f621e8bb0823f1f4c018875507320c8c3c787f71a7a1fe43f38543023e119c1ea845f073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dec3748eb283970f2c01486ef03951d7e3af8c088ecf18ec02589df05c919ce6c883870ce51d7e5fa892100111d6e44e8557175e325408483bd170119ce22f8d91153510f64a086728133364404c838702da026604c8d910c6502660e7843d07a6026239bc73718051d660e38463094519ce47287ff1bc619cc717475585f612823a9c15520e11d361e481c901ce04da39fd23b14191ce6b4683848b771ac4419892283cf16ec0f38e8c8e6f0eac5e84735831e25f2385c5bd16ba0e0a323c5a90c8e2df2380c5b526523f2a37bc6450c790e0e1c1863d02b6006237ac5bd0c7218f492a94b88da7495431c46c39112094e27b82528d5b388c012403d9eaa238408e80f700791aaeb1183ab17ae1a9e0e793eb11711a6e9ba87ac8d071cec4c886bb01fa2c522dfc23d052a26122cccef30e39081e6578598805f0dcc2df91f8805b1ba43ec82070e3900ae017802b005a491c58546819b8e569c527467f98561dcc610467d981a180c607467982b61a8c31e46758c0e2f3a29ac5350bf115be46186950ade1892334c19f0cfd17c62de869d0be1077e0ef82408ca70824881464d8d46006231ac1530c79187e5ef87c31819181615480268bef16f431c430792ea0c1a2e9c32b1115172e1948833120e2744a8785d88b1f1aac34d458180fe41922b0cc650ef230e22add5bb19c9156638485270f8d14ee2948055019b03340ad90688a0339c492987ce896f16dc79f86388937226458c44979ae21c8a0b1c8330d61031e3be83d880d316d40348339161217a426b810f02be031c8318162891b34ec0364473846211cc3b7941c88ff073c038447788b2073ca45907500e20c843b3928c88cb230c3478e9688772314643443988161ac40028561144e3f3c3a9877709dd0f9643c83e50c4d072e1eb85a9118e1e5c00f840b147e291c95f8aa114c6113c3d681cb0ca610e21cfc5950d8a172c77143838a5e18e21bdc0232032344c0348532831301b40c4836686e30734244957286a7199c0d4936b06421fb41c484a484fb1ecc3d6880f0a350636906935d010d05ee442870b0e124d820a0c365110a221c39e94cf156d04b63289038823f037465340d789ae0c8c3c488670ab61782066c155059e40640ae4033ace21f1a018c5430eaa0c8c018811f01ae0d4c1cc8893006604b400983f7031a0f2c06681cf1a3e252cb36840f02f622ac0e194590b4616849a7807b059e1a742de84fb0dba17c40d4866b16dd01ee1ec876f0dce0f545968003152659d44f78445064e102c08a825504fa28045018a0513e2291c5258ae11d0216a41eb814100f620542fb41418b5e04540a08371031e1a5c00c83010f9a143473896150c510dc61c086b1196e4b320a0c1430282187c35d88db0fc2174213ec3d5165a000c549967513de102c284803502860a1c2fb87cd102a14cc35884a713260e0407e92cc84ab16c40a28df2838759b468f832320d2207c1c186a908ba01d42f993fd27fe523c5aa884704f905eeb36894b039e0634191878f154a00fcab188a120d20e0c36680750be62cfc01084fa819b047c1cc875506a6035c019818d079604b41fb80130f2e224c1ec832307aa102c018845f0a72070c12a876b0f1e22ac373817b063a016c06682bb06e23efc35d85d120261f841058a8886e3035c16785bd023e04b41fb83d907aa0d4c5738003165a2c348f790af02ba031c06f858e859f14c438487c6859737747c884e909d61b1c053853119362d2215dc451102a08fc5b840cd92b22b546ae80cd08a22db2066c95915aa35747df83270dce2b6c5238eb713ca27c432e841d02ca05ec35d86b10cbe0aec34682cb23ae0d6c69180cd0b650b2e4e7879722c20b2c596844b1b7d0b2e2de82ce85771b9c2058ffb11f62cb41b88b0d0576376c38484eb09fa029cb3c870c80b7004c373817b07ee0c9c205864b0d1e044c165805b083a325c3248adb15aa20545238d5d0b6216bc7df80050d760e04101897b139e0a52165c68f0dce0c740bd82cb15b62ba453d8fbf191e1542165c6e7063a27c416587e104161c72165c3270dce291c089863b0bb20b2c4ea8833102a0a54101823d13050c7609d8c9d1d010b2e3478eff11ee0b2c57442558646095443342cb9d6e1b9c3b787df148e3e44499403f8f1e00fa0e1c12d0a72117c1fb880720d2207c16e81c3020e2cb417d849b081e0b2c0da815b0c961a3c32442cb8a72117c1fb868d0d66192c3244255825a0fdc19183d50e8e0954034806b0b3e0c7459682dd100e0b2a18ec32305f60b2c834884b23990b2e3e6901720ae1bf4ae5827c84ab1d1caa0884b0f9a415c13e8af5012506361918789113206745c9924f0afe33c2019c893023e035c1a987550732007c0c6819d08be00cc5a883f704aa0b2c40391f3104e3bfc083845d16ba174a165c3990eaa0d4c06b818d033a047c22f878907b20c8c43382cb0b4a156c2ac8b010b1d0c663838f2e859713e421d4255833a22643c48323038647cc4bf88671196125c24691ef04aa16049f2868902ba101a12ac78923e6095425f403387321d541a980d7031a067408f801f112600c459682cb12fe119401942cb8896117c3c4832307aa246c4a083f705ba105499e81131766201c09c868d10ce59c48fa85f90ab615fa019c0311126047c596844b07321d541a980d7031a) (ReplayFast.packedGroup 6 0x5bc458402d802a004c01080d90b6e2ffc5ec830f158635745658da1158a361c543877b03da2fcc6048b0b180e1d0415f8f2d11ae1914207817505b212f45fe8bf50cb63efc20f82c3005a0b9c6018913103611142b48a9702aa10343df840885b300540098c0717fe0c3c5628d8711ae103c3bd8f2d0c8a2b0c65a8d5d150e2c2c3a080210b8e1afc4a587130dca21dc89986e9234245dc40d8913088a112c5fa856925263e3416c8a970b4e00640e6918a857f00540098cb51aba2fcc5ff8c070e821f4c04187d5103615a45fa92b90896468423440d9802600545ff8bd9061e2b2c6d08ac51b0e2a1c3bd81ed17e630245858c070042036479688d70c8a195432b8bf70f060acc161944b005a17ac15f822f0e462fd4601823120520d1c262881b0d7a2efc06f8b248f07004c3c1841e81b300540098bff17b20c3c5668a79158635743bd81ed17e630245858c070042020c3f087df01b2362c3ce84bd17fa22c43478fbf02de323c3048b848f3b005440d87d31616301c5fb889907f21e7420c8bf50c1e17945df479d802622c43c1c60f114d036600a801310361f4c5ec8bf31616301c2e388d3057a195c2ec8bf7131a22641fc860f177e036445385e52cf51d7e3bc8bf683db2ffc0678bd90ef6005400988a5158a361c5438c0917fe2c2c6038bd90d4e12f45fe875f02760d0422c87831e5a235c7cc865d081e107c203802d02aa07b46014783802a004c60387d301061c0c40d856901ba0af46a791fa8e2705d438e937105861eea37bc31b00311a9e7f1910d225d1a0620d820b21cd18fea908bcc8bdf004c62b437784060012010c37707ae008441b40cf8776033a24cd52107a10f9e69391fa86ef00841c341599796548461340cf80c6056402840cd903615a2010c021073200c431980bd9296073c8868cff11723f8a010c0cd078a033c308801307ae0f2c31986e707aa252c2e683e708d659b44548445081e1a044f7837701923e7c0c383570932008476489e1017a29042d4869d1ef2190a1bbd37f20e603d41bb83fc8b9b0ca41938b2d2a420ff22c2c40520e2220472d8e9e8877004c1ab8ddf11b50f9e00986e7041238141f38a850b9a290216dc41b0416517a096c013102a3b62066c0cf025a312c4f5843b189a2fe43198585002a004c629891d0eda2c6c35f8d29158a2b2c5618d87000616e46658d5d196a404c6118c4f127e03344bc96772a42303a066c01302ca325c20e8a970d3a16f46c580cd0ded05ce009841d1b1605cc679412d8a8604b416d458782aa07b654b80cc825b0c54096891d1d5504b606792d52b7a0c5409681ed114a18cc2c2c031075209364a586a683db2b145658ac30006332c6ae8cb50c66180c3948c450026361c93e90132b7a2a1c6fe86e7127e25e4b3b9521181904b63018c3c80e7252c19183bb0eb255e4834824d00e65162067c12d07ae0f541e286330c2217bc01883fd064e033c1e981ed0339033e1e285ef07fa0c9c1ec846b0412033c43a85cd2036437a067c3c508d6082419383d90c7e1ae400a83d9064e11ac104863f0efa3f8c1fb894b039e033c32286510b0d033e00a86eb0dda0fdc19385850412033c87c8a85151a2a3c65a89651ad2176c8668b570192103c596812f231603d40838bb7003208c434340cf80261f7c06787128c7f004c89c90de8bdf0f04171458584121f8420d915a825b1ec40964315802a35ca096c015002618cc35f812d16362fe46258c5518a618fc48e8c350ef234a45628acb15862a1c6c38dc70b72000c6d08d5d196a404c6278c230f0616145f083151fc6303c3aa919f1b6a3d9c7db96770192103c2bc86851296073c2b3812f23164e5a096c0150c6604b496a863f0c061e0c6218c3b188a2c5c5ef8013123a1dec10485ef158a2a1c6c38dc710e2404c93e919f2c9615e44ae8b8c8f07226440d878912320c642ee47558026076c3e28bda825b0054009863325aa180c44c8c431876223c62280830dd2247467a8bdf0f120f040818c0d26660c9c09686738d3a16f42fa463f806210fc1d440c38a62030a303c01529a9161640d870324062ae49499645045e095c1a34513884e1d5221fc94b06460eec3ac863e887b056c2c290fd0351004e00a8012831728d47238f0e802b00545608672802b19cc21f8d91002a415433940998712128200ac015078a1ae421e83d707aa100c2d4809908d619cc0c5820912e22a145bc4015887a02643ce8513002a150c5f845138f3a150c63c40158f3a1e9400a85130a86321a289c32701320ea446387830877150c62a401581321e941d48673002a144c21d8c18802b315400a8c0e8a27231c33986070f4e488428947a7978223145eb47a58a8630223cec0990f4a1e74ac747a385f600640e3849e8f3b19cc910879d111e0dbc95c86730c66073c08a877b0062230c04c86e92b3a08243c18b1b18463f8c61a879f0f42270c4f78f55023a08cc07a8cc3025e27740648db513ce3364016871f0a0e0b923d0c2090dd22a1c6e3802d0e3e35241ac84cd08262b942f1479f949e29044f789e1023a49ec1ac479d81321e94ac786732442223c31988c30132144c1d4959c8a2719cc0e789432b3a1e7460783bd19fe26a4289479d8f06180c1948c208f3703dc4014799840209a20e5c1cb08051e364908691101e3a5a3c1c5a90412)) (q (ReplayFast.packedGroup 6 0xc649cc86cd25a217d2015c03d005a036419b8ac51b0e1e24191802b0ac20fbc7cc402b80260c8c0678789066e2b146c39013192e2b0c65a8d5d1b8e2a1c01085c7005622641f788d511ae3e64a7e8655081e304c2dc85d1064e076cb3b8c690d761b0440d8919206e159c465822e87df1f4c0418cf11036493c2bf86f8866f004c5628d8720262b0c65a8d5d066e1dac3bc83858026325c0678323129603e446a88d70caa103c58b8a67181a17442bc81db2cee1aec2b3869505f623dc250880711ba07349718a97187d0cde0098ac51b0e404c64b8ac31b8e2a1c01580131aba0084191894b01f2235446b8655081e17442da889907f20cdc34686950d2e17d435d8e2705c2006219bc01306461e2474b88fb100e1114971831900b22d4c12782f481f31e243e9808310364b8a01ec015007a03e4452403d802a03e400a80d9019e30740168337004200f4a7d422f804e006201ec01500262b0c65a8d5d03b659dc5628a9d150e0c9c59b82650e8208bc1c2930b05661fb4ac28c850e3a293c8658203106600f44e886b10522145c3d943858f1216d49fb91ff0bc10cde06c80150fa6033c60e94fb045f0054191878912964b8c4368c43100e47cc3bc82af114a2aec61840d9805a008406c8c79045e0be400a801317ce31dc452853f1e5a2b14614864b1b0e319446b840f187616d444c83f905de0c3e3078bcc85df252c0e7918b073908be17c8021002a004c63b80830e061f4c40d8be70a7e30a43e3850d0f9222945628d87192e4a4c06e91e7158635745268797164e1d041178c650c961a3c2328a7b1af6362c3148c8f138e103c0cb85810a7a47ec2b3853305fe147a117d30b12960fe436692cb0031036600a8013005a008406c8c8d17e220b4104822f19ea3cb424b88770c8a1314b378960845f004c00a8c8d17e20c3c5628a8726fa321c381881b0fa61f1c2868d87233e404c59d8c970c76277c5658da10412171c1728c4500260c3c5628a871b0e467c8098c970c9e267c2ec8a4d1b8e14fc10491d70096174c000896106aa20cc469919c81b300b401080d9045e0be400987410b8e22947968ac50c8a192c5438d870006482446b85b9081e096c5f28bdd17d6206c4a585b511320fe41bd82d9282a17d436c84f72a8a168c2708b2485b3252ca7f86cc84b7004c7968657114a2b1454392090caa361c80985d9144218ec4ef89bd0af217445618cb51aba2b2c6d08a4d1b8e082467a800f05ce21d447996771b6a1aec0558695234a3a5a117c01501b200b44248bef28aa28b4452849710ea21dcac286e90dda1bac56284c512c23aa416c8015019221244528ac31aba2b144ff8bef045e096a16cc015099a310a117c015002621244528ac3196a35745658da117de1d0401082b3082217ac1178c3104620d1c0728b7f18da1a3c55c8c1d2cee0cdc451425b802a004c0b88b370c7615e44ea8a0b0d8e1084055962507de23e41778292848b004c02e854b0a9a151438f924710ea1bb4375919d0c562674055870c81b3004c3e9802d0e8200842e382f9114a09145628acb15862b345438d871b8e36846ae8cb514f200ac06c80830faa1f843ef8003192e1d5438185d1058e2f6c5ee881b2cee479c58680dd12261aec12d84450ace15ac34a801905b22f9432586c90c1a26fa16cc6bd0d9a071c96881b4858f004c3f088a5158a361c64b87df0c76277c18885d9144226f42e887d5158632d46ae8acb1b42371c5438209001e09a47b396770466234c35d88330d2a228a06cc013002a22945628a871b8e00ac5618cb51aba1d04a2a8c1d064e59dc06c84bd18da255c34787d70a96153445188750e3d03660098015183a22945628dc71b6a3d9c0b882c71586357465a967703b62fbc5658da10fa61d0406c8c430fae3214489860f1036538c5ea889907f21792122c01306de1f4c01687410042171c4528ac515962b0c5438d871b8e36846ae802b05b2325c04187d50fc21f7c001863b0bb226f44ef8a13155e2884007838517ca1a3c6bd88431b5d003e10482e7062209a4122800f00021bb481484d30e3d0e164a5881b0e062f741a0845901ba479c3e391fb251a2e44291848f07090b6600a8155097a30c40f6d52128e9055600a8c431fc6183c55840d9802a004c6e38a870b8e254431d85d90dd2277c1728c4323ae012c2e989570f422902016c02d03da302406c878904ca2ffc191875f02a90afe0098ca50f5a0ae420f4155802a004c01085b717e62ffc5858c070e8222945628ac3150e361c6ae8cb5057e235446b864502ea144c5fe865b1f7e0b6415982c32896497c38e8bf5180621dc40d924f22ee15a4036891302aa103422287bf20e1144e00a8013180e22945628d8711ae103c46a8ac3196a35745438bff16161d0401085c70d7e252c38986e510ee44cc37491a122ee206c927891316ee01b42228fac81b300b43c4826503da2fcc6048bff064603643af801500262c2c6038741114a3cb456282bd0caa195c5438d871296235c16c82b30586512c92f8bf51806206c927886b00da1684234c1cd0a250b6600988a5158632d46ae8ac5150e174420f89b9065e112c7aa91771a22090a06cc015005a0c8c3c481ed17e630245ff8b0b180e1f4c04187df19e2206c2c992e317fa0af4347875f002622946c58ac3159a357453c8ffb0d92) (ReplayFast.packedGroup 6 0x1f4c2a58957064e30744859069161a25a41df95f8827f00543cb8bef027e27bc7668155183904fe00a8b37150e371c76f8e05206635242a5841312a1048600a8013191a012448d9455005631fc603933b0042527409f8c3105822a4c573804529964a3c274889d2a4208c478c86cd06260c6c062872d02410b0600a813f186232145f78c7f166e2a1c6e38edf0fae255c1938c1d2a420e52122c015190a31fc76f87d71c0a2cdc6d08ccb008a12a416089ec827f00546428c8d18fe2fbc59b933b199a307409f8a93008a13a47718394827f0ca43738a871b8e410476f8e0524d235241ac84ad0fae104c05785d921b21c32024c015005631fc3738bef180e4cec01095af145a2b145658ac3150e371c6658d5d009200546038bef18fe5154702854b0f2e04fc61884c50fa62cdc4ab8327183a16d4a90890b20d22c344b48a571e8d04fe00a8b37091e40cc4a84049802a004c63f86e7191a24fc096949d1d2e23e4545819f2c4a25f2015c0150056012463b88af123a1ec463c4049802a00ac02485430a71012609f8021009216d41174049827e00ac2a1802105f23f8c024891d18122fc4622839d186616d444c83f90c1e09145eb439d8a86247459d87971236183c5eb85b5039e3abc44c83f9183e0e7417083c310ea1bb424b86650b81125e009854304122d5c4f38cd923ae279456d89e1142e27f420a8b3b0d7e125c87c8a8111b5125e00988cf0fc21f7c48394470c4e18ac22485710b1d0f0e009820916ae279c66c91d713c227f400189c3082a0ca438e871f14821f84283826d05ca08cc4ec89cd0d8e02dca924049802a00ac09f85430042301ca2a8015123632346218fe3113216d41fc80491862183c5ea824588fe0f0a06fc01518622cdc160824512ad012600a83f90b6a226440d87030652183c5ea81cf08fe3abc1ce8c1d011a0c6c02489ef1b8e35241ac840f01921284ad285e680930fe444c85b5073a023440d8f55023a08c407a86bd0ce604bc024853301be2a5c9aa87cc827f150c09f4467925600821bfc23105e904fe00a802b1236008429c837f123a302423387890b6a31143078bd727ee073c40084bf08fe1384354813e88cf321c5f8882d26fa16d45478d69188a4b743078c3317ae11fc44c83f907874d3c177437f802a561464283c3002a00ac29c891b00420dfc621860f17aa1624233437f802a0c8c3c492e306fe209c62185b50c1e2f5444c839c878700546468c07005614e448d802128aa21241e1871d150a2a3c65a8d6918863f8c30785b517aa22641fc910d039e11fc1ce8c1d0636338c6da8c3101923a7408e43c3802a004c5f78b370b8e1f5c3ec8c431fc6183c5ea85b5039e11fc44c83f9221a0e7460e831b19c60c9c61894e30f3e1e844f78f55023a08cc07a8673025e20cc06485d906b2104c4f283c28057150c015448f8826259a208c6cd1e3107064198a4e805700ac0e090ba870b08c40598bb682470084066c69d0cca12da01ec12326a100b600a8a6a805700ac01e802d019a52b2016c03d005600b41c280cd004216dc3c48323019e22641f784110c12022460684bf02061a345ae84f700f2093c90f8e5510ba0bd4442815d26560a92208c0130042171c5918561114a3cb456286451b0e16e4a7e841118d10e16015803d019a0e0e00a94fa866f14c43e840cd804219942db8789019e252c44c869d07f208bc9fb8673097e1b6458e85a30a6900f600a8021005600b419b803d097a30a417c8015002631dc0668c65114a3cb456186451aba32d461d841118e60e0c115c015002631dc4528ac51b0e235c20d8ac31aba2a74796865d0cb62c9c3c686d10a1608ac1ff4383802659dc307863f182903363e980cd010500f600a801317ce31dc2db8665129630ec17c8b0f0a7e2b146148d87007a235c207860f179a073c8a285532316193201ec7d3007a020a19bc015038212f4010802b005a0e0c1c282f90026171c4528f2d158a2a1c6c392092026235c19b841d0fc61eec2ec82090c1228847b84411819a1c2c3f58a9708b60a9c3a943858fa6020c066885c8707005425e8021005616dc016884917de515461888a5158a2a1c1c18a2d21f221dcac284c512c203340648a970ce217a21c1c015114a2b146e38c31166e1f4c0668c850fae255c19381ed83da3072160c015166e0c9c2e98c1d13ba54845ea804b20520b041724337802604ec8cf8be48383008401585b70cca252c44c869d282a17d406cc6d9228a1b7427b85a3039a138404a8b24807b15a48f391ed0d460e0a015c0d9005652b43c480210b6a4fdc61d860f179a11fcb3684bf09c206cc09f402b81b200ac85d8015005a07046438b3b191a00842e386bf188a1de445285b9158900ae01588a50ef21dac01e80d9005a008419b85b511320c8c61c83ef01123bfc1e984bf0206201c2c584f70632160c3444337914a1de43b58013002a0084191894b01f216d41fc822f066e2b5446b8a67081e0bec25081c723e6475400c855d22fe0a644024337802600842da822f187e1ba40678c0d064e2c5c44c80f91aba33a465a8a4103b659dc19b8adb1b0e27946bc8445089659b46108bc51f76016430e84330836082c2f6405980261ba44a583231a0a1ecc40382870aba45fc9a78058866f004c65a8d5d20260e12117c78927ee226440d8b931232))) (q (q (ReplayFast.packedGroup 6 0x24fc191894b05820b1c64b8979031e1a5c83488fb088a0b9c0cd832ba8b22e442d182a70a590b9eb3681fd83fa3082163c2c117ea08d489742c380261f8446b82c30e390b06009876d1a522b0c6ae8acb19962b1448e827708325a4a13bc0131b0e2474a25876d0dce24fc9b789790f7a4772139c0490056320448e827704e62b1213bc02b024d09ce024802b180200740108003185608d46498bce83372a5c33d81cd084e0b6442b4073929600ac01085b503360084015804900e624746408c8718122cec0418f35003a0c8c4a5825b13de31143078bd70baa22a40e7847f2cda08d460f840f088a30cc0858e7706ea03d411e937f167e032403689b708760acc41986550cae176212dc00318660ee411ac94b046908e644e83410686104211ac8a908fe4d3a039c0130092020c01085b500e61db479688a50c8a2b145438aef266101ce0158c7b18022cac01080490b8e01cc5628127ab7a2292039c6bf2b7a16e2024c015003a00846038c8d0092246c0398c43024e2a4c54c8dc713ea183c5ea85d5115259b460e840f088a0c9c73b835701ea03249bf4127802a0084015891b038231fc373876d024e2054179928f09d208fc0608c1c838316d40cdc6650d3a1b4c0cf4127802a0084621802b18fe1db437396751236301c0cd801500261b9c59b89ef0c1e2f542ea88a908fe59b460e840f269e11141938e7718620dd407a823d26fe03241ab89e113fa049c520419b802a004c0108c43005631fc3b686e72cea246c6038b371b8e27fc3078bd50baa22a423f8c1d081e4d3c19383551862293c10181278e323db2090c02106460eec2ea80c12af249540fd80932a9e3482060c89d1e321b3436a93ea815300540098dc7150e1b9c3b68b370cc61ac455485d3149e4cd4419820301823482039c0150092246c0158c07003a00840398a9319962bac05480150cca1a748a283948153005400989ff191a527463f86e71886183c5ea85d5115211fcb368c1d081e4d3c2228327186223f41f58623149d01ce00a8c8500563234a4e8049123631fc373876d180e2cdc00e8021008a4a3c274819f024e04840548ae915ce27c40398f110d2e310c30784fd17aa1c6c2ea88a908fe59b43eb8c1d081e4d3c222832715f630c2090c01505c2558436690d5183902a63b6928f04620484093819b13de02a2093c0150eda049a054c0150eda4a3c3738b370d62310c30784eb17aa1754454847f2cda3074207934f088a3e441c08c31106602a44db419f8cca1a742f89145113a1bd20cdc015251e08c40908073024f0c7c62141218026005434b88fd088a113c2298c31183a0d0444e8e5280e700540098a871e22371c3738b370d621aec62184eb0ba6293c4198d4b173647143eb81710ba1012600a802b180e007401080150d7e31fc3b686e7114a2b0c6ae8c8d1596332c0968049002a310c0668013002a1e5c63f86e70eda22945618d5d1596332c49f812d196a2b146e38a87024e348438f91d70fa6152c090818f2cee1a5c039813f183a23ec13b8273113a113c2e48c308243005459b86630d622aa42e98120824f00540098797149a2a1c63f86e70eda2cdc0fd820300e6197c3588127133e20cc02e84cd26e2293c82080b50a8a1c6a039c013002a0c8c4a596770d2e307447d87c3077601cc22287eb2b91049e00a80130416080c5438c7f0dce2cdc33186b1155220cc3f28a4f0ab6174a090d3350fc9012600a801318fe32344528ac31aba2b2c665893f158a2cdca4e80451d2e23e4274868d033e1ac44918f19113a30741938f91038100760158021009200740908127123a32045f8819b13862a4c7f18c450c1e2f5c8868c1f1452140c721419b802624745f882091902246c5438dc7149a000c76f8b5b1c0a30cc3e988cf11a21f7c0cd83551d4221e4193832b065a307c45d835d17ae3f8c23b412782420074024802b0042049c00995af158a2a1c6408bf104123b7c3e98e052676361c8cf80031866404c6fe8acb199636840cd8c970ba216d44ed82e5077e311409f84ff121628a20cdc5b70cca19e40aac3bf027d049e0248121003a00ac01080132b5e2b146c3901326762a1c6fe8ac31aba2b2c66586bf0b8e252c09386e7127e4dbc0aa83bf027e1f4c54b8f2d1a423eac0b287bb04060d3c0e085d882ab004c6c39013031e071c35489790dba325c332413f929641a443188650b421bda093d33b2b5e2b145438dfd158635745658da10b8e2fa410482e7019a0b1c12d4121803a0124015933b0042302448e8d2902422fd42da80211596332c0158c0126da4cec4a586a7077e28eca7a84e9100e1d749a782d91e3221f4949930b024e3f4a090c049181200ac99d8c011a522b0c5ec8cb51d9a1a9c5f9401d809200ac99d86bf0042171c79a801d024224746438bf1205608245428a8f152232d44e58d6925ba30cc09f9521077104fe64091e9183e580c193823b19ae2a2c0cd835504d217ac405894c8243020c79a933b2b5e33d45628b070b722faa00ec013010600ac99d8c091802300c5ec92e7123a34a49fd8e97003a2b145618239046a2a1c6c38a9d1aba4cc456c8fab1a0a3ccc1ef8976809300540158021180e31fc5f79455191a1b9c024891b024204fc1608a931886055460e941f09fa4bda160c0150b6a30c45f78c7f166e2a1c6e38edf1c0a) (ReplayFast.packedGroup 6 0x1db44528ac500061b9c5438d87058600ac6fe8ac31aba2b2c6658a4d1b8e007401085c726de24fc04f80df12b217bc2ec863b00be193c2bc86931f7e26344dd8a2713aa28e447d8631052a065c0ac81db03be44641208f610962182427741df802616bc325851d0c51076e43c896103b6178a0acc013004200743b688a500562b145438dfd0dce361c161800326de2b0c6ae8acb199624fc04f80df12b217bc3498fbf11f616d422285d9144e26ec52783250ba6129c0b9815904ca077c7b084e909d657f49988083048a537c95c415980260c9401085b511f611140ac8207048b161ca9a82438cda1fac29d4207810633d426741738026192c5cc4159864a4ae42a7951681bf004c3b688a51596332c5618d5d013e2b149b780030dce2a1c6c382c3196a371c2e385b9184e31a42da80df02e6293c2f7863b0af2063cb3b89d520d2304c14a815908b2076c5f28073877600e40af80730031076e10492b11c0a57b425686c681bf004c3b688a5158a000c61386e7150e361c1618ac31aba2b2c6658da1064e304c06f841d192e362c2c386451e8e1c2a06fc327182622740018c2708b20c9404f936f0eda17bc2ec863b031e174c4ef9069094e0c4481b810f2b860e5c3298be4809300540098045001e1db4373801d0a7222945628a871b0e0b0c0158dfd159a29e45618cb51aba2b2c6658a4d0042171c6048bfd26de24fc04f80df10f20124869865d17ea34bc51888d9081e05a40b780ef0b0e47ec5f991a10d76197c0ed89b3143e4464132820d0e3e12b430484d283db14c4346864283b72fcc43c8bd9147608ec1bc84b1016616ca077c0130cba1a3c2d786290d921474304820681bf0054009801d17fa3024007876d005614e44528ac5150e37f45618d870dce01140108a4f064a16d402490d30cba2fd451888d9081e2df4054c587080e0a9417d8b5d009f14bc3214049802a004c5fe8c090eda1b9c29c88a5158a2a1c6c382c3158635745658ccb0bde1a4c7de8e9717ea50e4009801526de2ff43b685ef083e3efc6c58bf30c8a0af438585871e8d003e00a8045003a14e40158c81001e2b14ade8d28801f003c01085c7005600746008c672b7a004c0018c2b1a522b0c6ae8cb50092076c60b95212a9901260098d8720262cac09d89590c9e293400185d1155615e44cc804f223234a45618d5d145e273454e8a8710ea0a4402488430faa400492f827d0ab6253a024c0131b0e404c595813b12b2193c52680030ba22aac2bc8999009e44644dc85d9131a01241218d29158632d46ae8a0f132221e442d891308aa0de4059860d01f9013e0098d291586357434784650eca16c43258c8f102e15cc6f380ee809321e412d8960801f00842e3802b003a30042da8c672b7a004c5958d29158a2b0c6c380031aba32d409d8959202630ac2e885790bb22aac0078be90092013c52786e51e6a1ba447985871086017434686910c86439429481db251a305a02ec0131d2e55fc40380a70a621f4432182a716b9013e59583270ba6305c25383bb08b2057a024c0131aba1a3c3b2864b1086228a007c0131a522b146c3813b202625642ec8a210ba2276c4dc896b0af22b0c6ae8acb1b42371c5438209001e0b946da8327149e23cc0658609009d011600a8013003a14e401580210b8e301c63f8c6d191a1db437388a5158a2b2c5618a871b8e2a746658d5d196a24fc09680490b6a037c43c9335048a0f7405481ed183a468432f866300fe446451c89d5052201143cb858700ba4cc425685b3015e02cc6798e77081e111469f8409014e0a9c2988b5d0c850176009876d114a2b0c6ae86e71596332c49f812d196a21e48d086631552197c504898f158a2a1c6e393350fca0174210835704b718342f14045802a004c6468c85293a01142588e7483db0eec22c889d254a36b44848b5d02223b2a054c013002a1db44528ac51596332c5618d5d025a1b9c49f8c6d127202a47df81ec848b00540098c7f0eda22945628a871b8e16d406f8879266a2b2c6658ac31aba04b4373893f196a27fc6368c311f7a197c03f899f13aa091460e94e31eaa04748ec8d7b047a29ba122c015002631fc3b688a5158635743738acb199624fc0968c6d1f7a197c56285b501be099454e85c706de02b43cb80a922322ab42748ee328e902a62d780a8815b00540098c7f127e1ac44dd866314723214a4e8939015a3a1206fc013002a31fc3b688a5158a2a1c3739041149e30c41938c1d0776116444e815f254a17246d6823102224fec00c8807293a01ce4a384c511d6326a024c013002a32340158c7f0eda007429c88a51596332c5618d5d025a1b9c49f8da1158a29346e38a8718da301c59b80210b8e2fbca2a8a2d097a0214acc87d30a96255c1938c1d0b6a09140248587251a19b429d4049802a004c59b854b12ae0cb443c868f1af6223425580df13d90076233802b0042252c0e08013058e302459d82730dce1db40398797003a0c8c4a580490042096c4f78c450c1e2f5c2ea88a9039e11fcb368235183e4ae42078445186639dc1ba80f5047a4dfc59f80c900da0d5c15989e713c233644fe8a411d0216bc2e542c784e61db4039801d1296012401580211a522b145438dfd058e0702173c3bb2d1a404424e42c780261db4373891d1a522b145438d8705862b0c6ae8acb1996)) (q (ReplayFast.packedGroup 6 0x4ad21e1c01323850e7600991aa8703004c8d043518026404a1a7c01314b90cb600990968657005488e4311802636ca178c0131af10b960098a3e8597004c52342c7802621ea162c01314810af60098a4e854b004c7df42958026370a148c015166d09f600988f684e7004c47c426f8026189a130c0130c49097600a8c8484b7004c47e4243802623ea120c015183908ae00a83f6841f00546034207802a2f520f6c01518a5077e00a8c7e83b7005463641bd802a32320dbc0151885067e00a868a83330054221419380260fa20c8c015100905de00a8c7682e7004c46a416780261eb209ec0130f55046600988d6816b004c46d405b802a2fba027c0151861011600a80130b6a14e4594845f07aa0fdc20587410dce011400f84030052111c027805b15b62b7456a89f11d6e2a846ae90010e3a3414715812d033223da02dceff088e1b9c09d8d2f12b2191431d85d113aa016c34686910d2618e435d850d22fa34141789027153d016e0098631283a2b9c87b8daa809f004c37383290006105416e8ad115262b9ca2f893f1d0a04b47de820316c90116009801516521b9c2da853908be0f541fb85c70f2e01141ee80490d1e013c9c68f991dfe29dc5738adb15aa2b84409881511f627c4340871d0e36080c08c805b0169046600a801307ee3e6456a8a170816150426488bd04c216c40cb8004816b005400983f7081617642e888330d763efc0b9404f8026005422f8b290d1e0f743cb86e70a720fdc20587df009e2b6c56a8adf15c23adc6ae8a79127e04b447d80b500b70464342897d14b6016c00a80130d1e0fdc3258a430d9206ec3094119802a004c1fb841d0c9606dc09e8fbf02ee0ff40688498816b004c3478d5d11f6285c3ef87e10c96017c0398a390d763efc0cb81df1731013e009801507ee1f7c3f087d308be192c1ee879716521d0429c840b12b22364039840f009e016c1fe8459068254848fd889d1f1a10147c082a710be09741cb93c1021e41a45a68018809f004c327899f0bb21a3c373804f14ee2a4c573893f025a23ec58881910d75013e0098a210dce2a1c02790c9149e134cb3c8832809f29346e38a87016a0d441a790a3248d01262da80490b0e0bec357804e808b005400986e707aa0fdc2058b2d0652000c20a8a9315ce24fc0968fbd0d6201fc35d898d13aa011408c88d70c36517c56d8ad522c2291c4fe94d102ce178a08cc013082a0ca43f0807312b2197456a896f0bda27f40b38698808b005400983f707aa2cb420a840b008a01cc46b861b28be2b6c065820b13e220f2039c7e11b1d0116009841506521974068896e8057005463b8c65115e3e62007c543002a01cc0078c7718f200ac6388045284e3cd463980832af602ae009891d1a523a5c7968ac50c321c92022c02b001e31c4abd8015002601cc022800f18ee31e448e802b18e22ffc59380211a522b145658ac31b6e361c6e380031996357465a8c97185238dc61d81190d2e00e460a91b70bfe432435d86b11366064c2d88a4f10de0ffc32a8a831a3602ac05883590e924c4c4744193870218bc47a83748073066c2da890b20d22c3401c4119802a004c4a58c3b033631dc6948ac31aba2b2c6d0891d18e23a5cabf88fb100e111401c8c1501be0c3418d832306421b345f3930b228a08ec5088bcc81bf252c1954039833616d44858969027e00e41df4073808a00ac010805d8cca252c0cf869d0dba1b648a281cd0b4237b427d9297164901261218587269e41c420382a123de01b4298867100a901160078c65005631c4abd80150026003c63b8c79123a00ac6388bff164e34a45628ac3159a361c6ae8a7912b22e1c02284650d1e192c7cc8a7b127220544e385470d9218340c94045802a004c0078c7918ee24740158c711a522b0c6ae8b8717fe2b140018c29196a00842da8b2700e6090c2c38049269e34fc60a91b7008a17fc8d086e50de21bcc35d873b014e07b402e4073802a004c63b8c79123a509c63980831d2e1a4c11540498486161c9464045802a003c63b8d29158a361c48e802b18e22ffc01085c7182a46dc022841b1f560b147b340458026005463b8d29158a293c48e8ac31aba2e1c2ff8cb52342197c88c868513461aec4d9898b1b0e25645668a791596332c6d08dc707fe253432d8ba70a8e0114107825b1b69011655e823b04de1b241bc81190379007619386e70bb218ec41989d5040616fa007c543002a007429c802b00420114007804901be31bc3b688a5158a000c6198a871bfa2b0c65a8acb199636842da820703b609045f88245183e116444e834100e6394c6438231101a4fea122cfc1047e1cba120c6e7041247a20edc01500261b9c3b688a5158a293c5438d87058625640ac805f147218ec5578a1313aa1764510857900062b2c6658a9d0b8e076c8038c8720061c747cc84ad09a6080c18f901483b7004c373876d114a2b1452785b5131a30cc5618cb51596332c6e38a870b8e1e5c14a81db17e201cc60f8241088a0bec1ba8e770ace08f405988191f5e1c32120c76d0482115c1ba8e77047a02cc419870d0b0e090c253847a84831e5c51386e7031e01f48348819206e1d2c7c884b109de20cc36382cb014e2a5c2988671081901ce22c889d2b8604448348072840f0c9c60f860d2a422f5a0acc0130fbe196c79640df8026) (q (ReplayFast.packedGroup 6 0x2b541048b3d015e11aa00ec89912960084332869d0be2036433940058b8e0f5420586bf0456100c2dc8ae71526007c1e5805d0052476474285091d1604b431884e90d1a1a5c3fd8f190d62273c44e83fd064e112c7c890f71066159a000c00f1652000401080450b6a003c1ea83c5129606e40028b2d033600741fc822f0e06206c0ea401d878a0014596822b05b60f2c01c86e707fa0c9c15d801d02e60f7c56d8ad50b6216bc4f88ebf1d6e357438e83810a120dda00ecb2d0f2e08ac20586450caa195c0ae801d07a100163cb85b50456102c20a800528be0f2c104822f08d505764a5847f228a4d3c16c40058dce0ca4001841512c62a4c573945f15b62b54284812d0416080c4f882cb13fa05749b882e48003008402285b5001e0f541e2822b08161f4c4a581b900020fe41178703103611ac0028b2d03ab479c1bd80dd25261b345c880272616125436e40058412000c51e803713862b9c32b87af04e60c44039869720a61aea000c021008a003c11583c503721f7c3f087d30f2e0f5420585c707961b9c14a835100720ff419382bb03aa2b6c56a89e51d7e3adc1658d5d0a1216c42d783810d0a00142bc820306ba00020eac03907fa252c1ee83cb0f2e0f14115840b0aba232420782d9003a0f4411a914521360efc19081d4803b15e415d83270dce0b1c00e89ef15260e121a8c3d50456102c59684bb065228f456d8ad504060b2c4fe82e58b5e158214ac3c507961b9c11587df0fc21e5c20588d30cae01cc2bc8351165a00e41fe8327057622dc235823507a20b1c00e861713de2b9c14a919b0d750b1e16382e5057a27d4665838595ce466c284868486a31b9c0018a9315ce142409687bd0d76093e34b87ae8373252c2da866500ba1a7402486dd113218f4b2f85f482bb0ca41ef88330e32274420640458a860112081cb6b079501e622a8b2907aa08ac03c8413015f033c1fe4045801e0f1402280af018f031c23540af801e00841e2804516d60f2c22f8b2908aa1dac0dc83ef165a12a435c840307aa08ac06783fd064e0f64057864b1f323bfc1ef938d15b6204440785b10b5e27bc57389f10702001410185050e4102be1ec83270456102c0578adb15aa2b7c4f889e51d7e0b2c6ae838106a2040c0ae841b22f1040e115841d0cba3eec21d84ef07a203240fd83d305ea01d4081824f04964e620aec15d0af21a4413743518cb613342cb8721135607ec10184b3070909be46e868508a209ca0aec8990a9209f4222880711ba232c18c857923de057429e9534815f0c9c115840b0b8e0d4409d8d2f12b219142bc826f096a2ba457389f113ca0b2c3908359015e12bc50c44b5854a142c13e82730d2215d2254c8990ed61c0c40d8b930092386406388cb05f60dec23583231232493c272939887df003c1ea83c50456000c4f7896315b627946958b5703f611ac067837f87fa0dfc7aa41b9878a08ac06383ef08d5065e00189ef05ba1d147aa41858456000c57387af00f2111412383fc81770d0444e95c3068656d203ec07d03722c44364404588aa003c594845f078a008402283cb030a007c20186b9032e003c1ea83c50456102c01080bb15b62b544f88ebf1aba4df492f8ffd08d607ec10180cf07fa0c9c1c082c5095a0e143478eff0b6212a44078004870b1e242e38911070a0bd205dc00f078a0f5411584470816008409d8d2f12b23e6431d805f0c8a277c51c826f24be2a1454789f11aba33a44e583d901760ff41938997058a09f468286910966146a05dc00f019e548423580bb07a109be44c85b503f60824235878905ea093c1258b5d0c7a18e4183815b1a01065e22a800f1652117c1ea83c50456102c01085c7165a186c194841512c6517c56d820313e20b2c2098ffd015e12b4067801113ae044c1fe4185801e00841e2804507961154594845f07aa08ac25a80490c961a3c0c28f99271a2b6c56a8ae70d0227c41ec83cb10361e5c115840b0486065c43a871d04c208240b2846b232a2a5cb384197942e228c0cb826e84c327c4740871d0e36176410184c71066174c165418588be08ac325881b0e060f143e983ef161a479c06e87c708d614341048027081e13bc464887915aa285c13040278e0622648fd81850ed21a1c35e939905f6009a25ac00f00420f1402283cb11322ca41ea822b165a000c4f784130f12033c25a83fd04623d521f7c3230f120fba009c0130f19159e009869a8577004c15d43e580260f922b0c0130b950136009804c84ab004c12a41e9802607a203dc01300f5005600a8b02838700540e1455d8026325a2adc0131685153e00a86148a9700543204545802a2d121cac0150729150600987928a7f004c521453b8026229a29cc0131af9122e009848a8a6b004c4ad452d802a1c5228fc013146d14760098a308a2f004c79644af802612ba01dc013007503ee00980fa8a27004c8bb4509802624fa281c013170d13fe00a93c489df004c2f644d380261a82267c013219113260099106897b005432444b78026337a255c0131b1512a60098c8e89330054ae44497802625ba247c0131c5512060098ec288f7004cabf4477802a38f2042c0150109115e00a949c88ab005429c444380261422210c0152995104e00a84bc88230054a71440d802654921fbc01527fd0fae009891287d3005424043df8026) (ReplayFast.packedGroup 6 0x1f9c0f08a1b174a13740c28a150d1a1a3c3388634807f115401f8009010a30245fe8c0117b22fd4063877518064b9c4528b9f0dde3564a7a4085a176115401f8009014e02140ed81df00b603643ba8acb1586332c6ae8503018e097479b8044818f031c02440a790ba029c0728c67116631a45f288a515962b0c6658d5d0915039642e80a701b22b0c6ae8acb1996227c30487e3091630f206fc0df0e5649fa06fd52108b20d0444e85b524fe33f416686ff0f720c1c5c18b4b1f262d72053c0010b6a1bf43f3804924fe097c0638c67116630e46098be526322294193820515962b0ca698da11996357465a845108a612dc1bc894d0cbe09a42b2899503f603f41a38895014d031e00080c715d236dc06cc8a50c121f8c3ba8c3c818f1a3c3f386fd1af609f4062c47b088a201c94980dd044e225481091ef084e101a02ec78f0fce01745d291ee807f269401f8382814b1834103405d8f1e1f9c2b68a1b01c900fe000805d018a031c26e84db269e022422a83d3014a03a40e480d91e9600fc6408c450c8a1f4c3b98516814b1e3c69e8a151436029206cc3d301d207247a5803f10b2191433887d3088a05cc28b8ad504a222ca063c0010f1e0224020c5b50b223934ad4400f86461e3c37e87e703c2003c50d8ba509ba1b6c8f7934f142a0544020840700a2121c14140c5aa2211540018ac5114a22cc3048c45187a02c60cb8c0c8143403c2bc405d80020174048c34108b20eec3c7889d0b6a54840af92a5121215b45d28fd91a7a109c42f8f810811017622a80910cfe0172048c329082a2274044840102122afc322903f0192125a02ec455114a2b14001885c808b476431886691d09003e37e87e70f15000600084670089000602e8001001e2ca4022800f078a252c063809101622cb202ec001001e040c1e24059a5262e2200ec89d0b6a199434e86d30be100060078b290002246c02c805d008a003c1ea83c5045600842da83f91132028459682fb016211ac10483d9018a0ff4193801d003e100c35c937d151e35a41aa840f05de0f441ed804b093a0c342cc401d8b6a0fe406282fb1132206c0cd85e5003a479c36680d8818b0bec44c890b23e600643c3831b07ea096418584f716960a8c08740b180420fe417d88990b6a1e24067823527ee02c406c85f50cee19ec27080950bcd02c63c483230d9a037c71f40a1804201141fc85b5001e0f541e2822b08160ca40018415138627bc048846b04122d5c1ec89e713c233644fe925f23ae100c05083fd089604747aa8f6d032602c4119823702861cec3a8899113aa03f4149804b056a09c2050c7031132242cb4681ef003213dc88b831b120a0e5c418810e8123003c11583d5000627bc44c8021008a16d43c480cf07fa04747aa80f5046217d417a86cd2d2e39545a9405d801e2ca402283d5078a08ac01083cb00ba007c2018029012211ac104937d150a2a3c5488ce91ad23a147458f37091e34ac11884e907fa0a1c59684590b6a325444e8f190d9a0c4c06280988123003c594805d0052100c00f83c507961b9c0008059123601141ea822b081600840488b2d046a0f4406883fd064e0284322930b05660f640ae8a9f15b624b4247813d016a145420e8579139a43dc67584530ae905764f28fbb04c102be168842505ae1b3c2c240a1808a387c17d8045004208d400783d501a20ff419385b50646100c1e2822b01b21b3435480df0dc602840e680af02ba4ba40c8415d85a21cc40ae8408815f02bc01040df8b464f2a050c23501a2036436686e30142055c06f809882bb05848f740df8646103c248957903f63bc492f40d99c3e1b7436c81cd038e168c00c934f00da0a642c240d18472116405d84f3048d02be260934e813313c42044091801e08ac1ea800315263a2c2748e8504622b9c4f78329078a1b9c022840b07b20c7c275807b07fa112c0578f91235e095434b868280f7008419185d5113a0eec0288f192af21b34352846120960b9c116405d801e2ca4000804507aa008402e891b00f62cb40cd83bf027e071c354845d003a1b7203dc5b508d60f141e586e704560ca420a839b15a20ff43e9890b02a90176000832312360114010805d033601ec17d80df20d20abc00e91c880f7024440f8b9080bb003c010804500020f6419183cb1652016448d83d5078a08ac2058b2d082a01741fe80af07a211fc1e995012cda02640e194b500c201ea057c00313de3d5411f86e7152659d4194919b05d21aec2d784c7058a0cb44f08fbb00e502660078b2d04560f5400189ef07fa047407a84150042011419183cb078a073c23f83d3228a59b459f81c30d4a2a5c03d405d801e08ac1ea80031526008402285b506460f141e586e70baa03041dd890b09d241a43a782312af204840fd8bb5151d0166091804480731164775401d92964c2c1908425013100060078b29000200842e3800f07aa102c02286bf078a08ac20185b91386007c16d86b90b6a00141fc8899003a00e4596805908d608249be83d928be3364207841d15ba0bbc69783d10caa1d9a02cc021008a0fe40078039165a0bec00e88990b8e0f5420586bf078a08ac2dc8ae713de0b6c2da8235019e0f441ec83fd064e0bc41c0845100b21074068839c80b31e242198261153e016201cc899004216d400783d5078a08ac20a896328be))))) (q (q (q (ReplayFast.packedGroup 6 0x17c604820f18022fd45fb891d0ee622945618d5d25ae16d42f080f31c3e37b426e853301a653c444e83351e31017e004894b003a00040638c81037a2cec619810b188a000c20a877313de2a4c307860317ae31540798e1f157e11fc2da8f4b0a66006460f805f2bb6032406982e117e2074c6438cd70dde26dc18f844902c5031e00e80090002031c02781b701b2039630181ec81b306dc4a585b50bc203cc70f84dd0a66034c12e80d901bf183c10340d981e616d40ef8abf00be0904666805a818f00244a5801d000224740638729000618cc5628ae7039e34a436e876b0d1a003c13e8f570c0607ca063c91d129600042da8f4b0bc203cc70f80c91bda137400c85330636031c0fe8329000610545cb8ae719e61f4c3b58865100e0c2413e91f70d1a02542f940d380321bf43f3953e818f16d44a58017039e0a6c02f95db0dc6086c14b88470ed61f3404d8d28818b252c33584270aa60b22053c94b012e4d3c454401d8012007400086fb0f0201742de869d1132029c31986730cca2c7431e40a78b7a0c0a02ec5bd1132518c9998672806f1ddc377803715262b9c79b9675008900de6c38a9d02e604f43228b7a803b00dc00e80090c6600f634e894b039e4ff436e85a30b4206a49a782fb1a8500de00e8149003a002401b822b07aa2cb40018ae7152627bc20a832907ae0f2c35f8001007a100c00f80290dde017412d80a707a2034c1ab89e713c22a844fe8167027a134c14640a78b7a1a744a581cf175e1b741fe81a919ae3d542b1832108d608c41e9952c80bb16f434e822b082a0ca4205844d0896113c1fe8baf07a2034c1ab89b713ce27844f285ab0b5a2a844fe8adb03d2059c09e80b50a1e0a3c3308872807b16f434e8b2d00021f9c4a5822b07aa000c4f78329079618cc5d783fd0896335c235878f24820f4c0e14037803a567400e80a30002002401e894b0b7a1a7400e891d00ba3f8c04d88a50ed618cc394888f175e073c1948003082a1b744f78ae70c8a19ac0d484970642032409780f5295e00dc69e8a7110c9026e5628acb1586000c6658d5d18562f742458c2c80bb0024000805d1a7a19ac0e6885680bb0c8c000878f0012252c920961d061259b4319403d801216f434e801d0002026c1078c0117ea2fdc48e87731a522b145618d87196a00f45ec8ecd17e6017405340bb913a16f434e858d0c72495429885fb0222562c087405d913a1f9c37e894b0b7a01744448645035224147358321059e103c1c4881f02f9029e44e9283001d00f63c7803c8137007404d80a3862a07b204dc001007a1dac6948ac500061ca202ec78f0fce1bf42de869d0b1a18e431e94cf0e7a2bdc3e48821108e05e201ec7e70dfa539a00ec009003a0002017c7750ee62f7a00ec6650b6e00747a5869d013600bc31c805d0536495410d803d0be5026e332801d0d3a1bd202fc0172bb61e3c50d405d9a7a060442b402f8cca1a742db95db0de9003e3f3813e8013017c0b6805f005e00040078e0708be2ca4347822b08aa017400480c5165a100c00f934f1dfe4e34403880f10222b9c12184451c0e1e0437d88991c32232c05185a505a601b404d82ff081205440a693e481370dbc39a809c80bb117c1ea822b019e0ff4089805d165900be02f809b1652000400787810df611540178009165a031405d402f8456117c1eb865900021e0437d802f003e4a4456d8ebf014e0c8c1ea822b00021e045968a3d03f622441bf409b8002017c0078455018e002404d8b2c818f000470386fb142a19c42db87811132386490f8b5d0032053c31e405d9c0e4d3c37d8a1506461e0444c8e1900ba487c29b82fb00322bf406381bf05da20fc91740c79c0e1bec50a87811132232c18c8762814f226490f8b5d014d017e02f83868177226470c878505f6243c04686b3014d017e22a805f0012000405d800e813716dc3c086fb0f0a026a062c37315ee3a3a05dc781011221742da889929ae010202fc05f070d029e70c85bd05f600640ad86430c7a07d42aa819e805f206c3f38569005e3a3a02fc001001e1e0437d8e07142a16d404492ed07a6072407493330261003e007805f02d902860f68003184501962de889d2b8602ec03282470f724d3c29584f309b2130a032c4592a420f9a02fc00f070d00fe3de91d8801f00fc22a800107aa003c0048b29165a11ac1e5845f07aa102c11583d90eee017c201801f00521bbc0328ae915ce3adc6c38a9d2886403c0508a4502cd0196596845f04563bfc2da83d5081600042e391d900ca111406f83fc80bf11ac00083d90eee16d41ea840b04561c3c3cb86fd009249fc347864b07fa0c9c02f8ae915ce2bb43058ebf1d6e361c526938d14f2335c4ac8a7b0bae114c22889c710ea151cb3a847080bf1f9c37e827d018a090a007cb2908aa029c1ee83cb08be102c11585c701220ff400783270806007c01486ef1dfe01945748ae71d7e0b2c6c38a9d12b20f3c80780a102ce04f402f89cd096643dc4eb80b306f1019677f86ef064e140c15291d904de114432f80a115b62b744f282cb154244640b38065056e106c1aa40a192b20f3c05040a788be2cb4115800315ce3ef41e58503082a124c2e380850806007c01486ef0c6224e48ec896305ba11142268adb07fa11bc33189e50596091c56784a713ad02162da878f0dfa) (ReplayFast.packedGroup 6 0x43049f282fd243e1c4485f401792961e042be88990df6381c2da804123e6006404e922b0ec20c6c90f92f9002e0f6c24c40418b6a252c44c87810df6071c35486dd0bea4c2c05881af281d003e004804307962ca41ea800f003a0004020863307ae16a42e6805f0eae0af420186e50fce45d45ce845d01a5017e54989ef07b21734a9080a707fa11ac66b87771e6e111420180d30dfa1f9c8ba8b9c80830004004801d001e252c02183cb16520f54205822b0b6a031c214805f0806007c01486ef0132191433d930b008234f404b83210ed6025404d86cf01422a4c2b1874b017e0ff2050c2b30dde361c6e38a9d016a123c09e841d050e145428c82df0bb2174c0fd87331e0e0d6204cc5b50852031c4a58f4b1c3e178400c82fb09ba0c6c095846913c6026202fc5b50fce41a402f8b0d1b624e4c1a580e280bf1bf4834929280870284007801d0012010c22e80c701a6561a021c0a1000200240078c4520ba31142da804300be10a49858321012a3e9a04bc0971a7a01b411083ec8143003c00e800901421174063863301a71aa40e3894b020e4ff436e81b50b4605fc2a540c78d52071c4a580710dba598491740a1801e002400080a1036e03940db85b5008610a402f930b0642025406f40bf89d20a72050c00f0012000448e80a10c66252c0e78b9d0636462c671840f1bca42343b5864509550286004894b000216d4214804300be19ec98580411a7a0c843b58d291586357404a809b0d9e1b5ca2c88071a0e111424e83db055a02fa04dc4a5094211641ed40959296073c96c918b094200643668f0080bf16d4214894b1c3e03cc7a5801905f647bc27d831b025612742348095022e0f6a021c5b50852252c3c782350082387c0798f4b05f647bcb09400f80862cb41ea800f003a002400081c7129608ac00189ef06520f2c59486a900be18cc9fe810701421b742d18323167e152a02fc6a9038e252c1e58b29011a16d448580710dba0ff433d930b21220c84069846a8087003c04780090002252c0218c8118123114301860f18aa2f5c23f85b50d52041c485829b002e4fc42f98c1f00ce13ec6f68a15112a03fc5f84043801e00240218bf52b3a083c48e8c01038e252c0008bf70ee634a42da8ac30d52242c6ae8cb500e21b74a788bf30cf61bf47668a1517b1010e0078009003a0004021805f01460ca448e8003082a2b1469486330a22031c3b9888f186a1bbc2ad405f838e252c046808f0b8e017c0ef85b50d5201c448586dd048219ec9858d3d0642034c02d809b199a103c12e8e270dfa17cc92a84fb29b22252069cd3d0f1e285437e961c813706dc7f180d900b5017e48e8003158a34a43b584150652071c4a586a90dba191451e849703f6032408140438e52013c48e8c2b038e252c04780010cfe34a435485b5158a1b746c386450cf64c2c4648d3d0642103c07e8e27008617ca007c05f165a0004004801d07aa08ac00189ef082a0ca41e58b2901360f5c328863301421e3c00740a188d63f8c848910d07f9026e004894b000200741ea83d90456000c5738a93082a0ca41e58b2901361914020876b0f1e11ac0508403003e00a437793ef063e3a2c31080b509d6096c56d844f059616c421c40a18cf634f4985894b0dfa41a487185a12a62006204dc5b50456105419483cb1e9617840798e1f01921374299835701a6279c4f089e50806007c0148aa115b61bbc4b8813d0c3a02d2007c00f0806007c01481cb0dde188202fc09b036e03940008009003a017c04d81bd041e028498583210cf634f448d81b703be01043c78fe300b6042c20780df039e4434250824108f2537439980fe82171e3c02d85c7009e06f406cc0df06520a4408a910d04823b344f78dc713fe133c6a483571eda07fc0a28743228d010698583210cf634f40078ba510da21947eb961d00821b5c365929b09f60c24028829d0946503c13f83da8143077c0db8773114a2b1406c8603014103664a581df036e1dcc4528ac3196a35745658ccb009e16d433d930b1a7a0364207810b0f1e3f8c02d8ecd2c4a090413987af221a201c34690e3053a1684021410b8642252c007828b0562108206cc67b1a7a16d40ef81b70ee622945618d5d158a27fc6e3832919e6352406481fb0bce040c393878f00b658941398193100e079422b409b80be1914004800101362c2c6048c0117ea2fdc48e87730a2e229406c87d31586300c65a894b20d2180c5528bf917b24c2c766860f21c62fcc5df86cb0b29026e02f86450012000404d8c811866042c6228003082a1dcc4f784ab0c1e180c48d8bd718aa073c2da930b002e0c84020878f1fc62fc47579603183e03d466b93f1025e11142ef940f0e790106985804104362e944368fd7215e1b2c6f685f28137017c04d8008816319ec68b409b923a1914000809b0652105451e8497095607ec064876b020618cc28890730ee602c2081c94b0b6a19ec9858d170bce34f4190887d10da3f5c3658ded1e31026e4a5891d0c8a00046158c210e521dcc33b867b261634a42558d3d0642103c07e809b0dfa41a41c48a1528b2129425085a12d1a0f6a04dc2b1013503f64a581cf2a024b642508bdd077a111495c834881b32474694851709562b2c561841919963574a6189ac818f000c5628d290ee61dd40cb861e80bf007400480011296)) (q (ReplayFast.packedGroup 6 0x2a1c6fe89ff1b0e2b0c1e382650b8e1e5c0068c81183e31bc68186e7065e056486982c3058a193c2ec863b0af244644da89d5041a348438f87d3095e00fc50c840f016e1032006c79708aa22945628a871bfa2b0c65a8d5d13fe361c02b8c7118ca3054a6185031f7a0cbc7aa811d08961aec11e8b731336273c006405780021e5c22a88a5158632d46ae8ac51b0e171ca258057081e10640bd8889064a017c63381eb182e05647de86910a26439202fc8a5158a361ca258ac3196a35745658ccb002e17bc1c08c1280af11544528ac51b0e512c5618cb51aba2b2c66589ff095604642a6805721a6005c31d81eb182e2abc348832f0a26205c652405798261eec0b58f6c80a700040758ee70ce219b44934043804211546158b13181630cc6138c290dce1db44528159158a2b2c5618acd1b6e2a1c6c38a4d1996357453c82c30a120a944bc81650cba12ac28e8d2f081e05bc0b48a97007e1a3c020c0ef0a6900fe00083c702f600fc440929f050214a4a6c403f80020f1c0bd832311123fe490686db0a62536452c9578804f115401381df037a05dc0ed86e70eda22945658ac319963574096803f0056029201fc1bd009e22945618d5d1f7a2b2c6658ac5153a0dbc13280ad00020ed44528ac31aba06f444e8339050240d41a1803b08ca35ec4038445152e1564123403b8cda2d740014027804e00d6044802b8002079c93c4027800256f422a88a5158a2a1c6fe8ac31aba2b2c6658d87076a0ce4013885d004a103caaa8367006a020c79a8031005500d60008215113a09e2013c455004e00045438dfd1b0e0ed444e833908aa0a041a1853d0cda2d7400180831e6a00c408c8c7118f231cc20c84170a1200fa018c0011b0e2a1c22a928718f6321c63482c3002d009e00083b5113a0ce4614828106864a1c3368b5d000630b2012c455114a12ac5628acb1586192c32b8ccb1aba319c5918c6f04ee3192010c34d000100762de869d0352000c2e1401b804e0a9c02b400f889e093a006c293007500262de869d175d001644e83410b6a15b2001c5bd062d00060028003000200c421f80250012388c59083d4801300040188003000a10fc4a583990012073c0108cff08fe3f8c09b81c501d247cc00c806d0b420c8487186e300c24b62002c0010062000c02980050002000c01880cf004a0f541d383d111360e640078781001a2cb41a0808126f2260441289c9020100360028001000600c406783d516521154006400f800a00040018031019e00941ea83a707a20dbc010846f00f2548459640058006000401880cf07522d1a001c003000215ec0184003801e007459483d5000200c41cc894b017a0f441d3846b06461d6402083d500020e6401880bd07a20e9c235894b079608ac01083c501a222b41ec80030ede2a4c00284031d163a14274823100f50016002800100620e6405e83d507a20e9c235802107b20f2c1e2876f0dce08ac06888ad00062a4cb3a84150652048c4a583230eb2102c83480c109d20bcc6ee8ddb11e208c40908a8513fa0b14221803503ba1c62002c3cb078a00040188399017a0f541e883a708d600841ec876f0dce08ac00d8403088e001200dc001073200c405e802101a222b40018a9300a2006a00ec00f003a00041cc8031017a44ba00ec0010732003c4a58031017a1ab41918759003a010602186330f1e32f44b4401d8002003c018894b0d560e6405e83ab040e24745e786ad00422f34068876d115a151420a8a93178a007439b884527a500760008399006202f402886ad004203442a28a93115a0eac5e78bcd0eda081c00dc94b06461d6483480c109d249546ed8231024209ec66c809315ba1f343e98962801f00040188399001e0f5402f801d07a20e9c23583230086591400d834101221d6a00dc00f1652117c22a83cb00be007400d868f0456192c1ea800107a20e9c23588ad082a12f40148601010a0f5a00dc001073200c41ea83d1074e11ac191878f08be08ac02088ad00ca0f5c32c801b03f629f2032c22b00062b9c7de8503082a0ca41e885c7010a100c00f80510dde476408c8791088a113456d81fb048e1ac44f282cb06b6129c06589ae803b003c1e58b2907aa11540008031003a045422f822b06de5484596800d2126000c132844d089e2b9c1d785030d0a27da00ec01d02d9017e0078001006200841e280890b6a2ca422a889d06de0e6408a81090b2a3b8c237858b003a1a2404681a7036604c436284d5071a41dc82880e9068207c413283d924aa153c239806b09824bfc201401d8b2a2d740848455113a54841758b2c801f003c00e961880870924ac0401d801e0072020c45900c9007600083ab179618245e2400f801e0e1a00bcd8721a63ef42f7400f800200c444e839902121654a90839f1dc6162cb4684d5120a051c0078b5d14e600642a7832307ee3bd2007c455006245ec17583a917e900062a180008013252c0e783bd19fe00240478463020a1d6424f81310642061c04081988013226c3c086fb23e6006456390810b42095c27a8863020234f406d813080030004007801d0012005c020863300861fe4354808d0f0215f444c86fb27ee4ff42ee80d309be2104b468e350ec20c6483040438d52071c046894b0f0215f444c85dd01a61b749ee968d0315010600b894b0f0215f444c86fb0032) (ReplayFast.packedGroup 6 0x40d423a8d3d09ba1ada034c00b009e0222030d03508ea19b45ca404d809a1ca202bcdeb00010136026800a809f00041e48b04809b00042da885d279a4e4c112843514b207f2022c0010b6e19b42948ab705ee0da2006c66108322322005c00b014600340058025923a4ef2006c00d008a002c0ef804f037a05dc01281ed04821b9c3b686bf065e22945628ac3057a16a402f400d808a003435f804d18e231e46148b27182a049c5628ac31aba32d402b805f88960cbc6ae8cb500c23fea026c00d0d7e0114005804d1902315459d8c33183e1b9c3b6805f065e22940418ac5057a16a403c404d8016013428840618a260c44030404d801a002c03486bf0eda34a45628a871bfa4dbc160804d010601e6032863280d3002c394406580021a744a581cf07920d4c36e40618702248a022c045001607b40068001076602f43034045801a002c0228c4b00020ecc05e8dce808b002c00680650002002c00683b3008a24740304065989a00041d980bd0ce9011600083b3001a002c022806198aa02f4a0c405f8dce1db44528ac5150e134428b8651009901163b688a5158a2a1c6fe800d0d7e002c9b7804500be000437383b3113a308c05e8bab03f6348c61040458eda2294562936f150e37f400686bf0016011402fc2c100be01363b688a5158a2a1c3738d8705862b0c28b81192662106409284cb0af24d2c026405f8002252c1d987d301060d4c05d404580022b0c6ae86e71596332c3b68509158a2a1c1d9836f184601144a58ab3064630b43ac9069276a3082006c38700170004005800d12920e5200bc94b002d0036000800b001a2474021c9490771005e00085b5279a242c00b968d08c21a9470f8ecb1fa619dc10c943e802f000455983b3113a16d49e6838f2d0601ac2608fd302ae1b32006c017267622945628acb15862a1c6d08ccb196a37f400680431902307c6198c7917e228a419786e704762d6c66b824506f22a2c15e84490aee12c4059894d0d621e643864043801a005c99d88a5158a2a1c6fe8ac3196a357400580410086003c02b8be9182e07ac29d832f194a3d5408e86950a26160411980f70d76432c39d4043800201045618d5d1596332c6d08ac5150e4cec6158bdd1852010c6058949013e38dc11d8b5b031e2f0c4a68565184101064a581c0801b005c01583b90002002c00685b512160ce400b933b114a2b149e683b30086017c6389287008231ea02fc001267622945618d5d001e2b145438dfd005622745658da10582530c71b8be7179a1a144a58ab313b2017c222968d1a0e1a94403942b06e21b8202fc001071e08c483e804b1875010e0008ac31aba2b2c66585b5279a30ac5ee848b185a010654b8154801b16d4332800d1e95005e000800b0b6a4f34018801703be06f4020891b078e252419180271666010a020c1770dce1db402782910d7e22945628acb1586332c6ae8cb5298614240208241065e3fec7aa8381057a08f42dd40419666000200bc001001616d49e680310082005c48d83c712920c8c0138043a96a55e41828dcd0d9a2d5422040318002087c10a930b0919009e000832312920f1c2da859b1b3237dc2d1867709820d8c0e38e1f28b24a6cabc4017ab7a01042da800b002e320463c8001114a2b146c389490646009a00bc8a5158a2a1c6fe8ac3196a357402085b5001600c400b804300af003c1608e37182a5254197844b1eaa150426782e8808700046ae85b5279a305c0f583c712962cf43468fd3110210d4a9740418016005c00083b50b6a242c44e833906860a0436680190cee01a478c859d09e618dc0c64031800230ac6198c29123a1db4452894906462ccc5628d87004f009c2f086452616145c28e84350fa60e24598402780021db44528ac5150e0c8c1e386e7098a4cc438f87d3010607ecabc8e710462415c3fa93fa802f0334005400d8d3a242ca27863c8017008422a8027004a002cad7933b158a2b2c5618acd1b6e2a1c6c38a4d1996357453c8dfd002e00346158c0b18662f746138c291c6e4dbc79b8b5b054a19bc325868f12f205bc0b48040802f4cec22a95af158a2a1c6fe8ac3196a2b2c6658d870062005c6408c1f18de340c5f88a290dce0cbc0ac90d316b62a2c66b85d10aee243200bd33b08aa56bc5628a871bfa2b0c65a8d5d1596332c00b8c7117ce3b3460a40179b0e1154a25801718ce305c0f5815921a63ef419785130d22154200bcd872896005c5f28ecd182500c6000933b08aa56bc5628a871bfa2b0c6ae8acb199630ac6058c3317ba309c614923f04762d6c152850327f625e440381650cba2a5c25582cf081e4834a189516804b11540ef804f037a05dc0ed824108221db44528ac51586357465a82731f7a18342a0400b804e16d4021800b2b7a003622a88a5158635740068c7918ca30542258d7a801b11544528ac5150e37f45618cb51aba2b2c6658d87004a105c20c800d1902307c63786e7065e05643b28245057a176431d8833155e099a006c4550582319c34781ea801756f40008053078e099401384550b6a22945628acb1586332c005800d10fa2204140806b0cda14a401d8055011654fa005ca871bfa361c22a80831e6a147440e80211b0e115408c84170832357454385c700621c6c38e9371064a12bc4aa8579058a002c50c400d8002008422a88a5158a))) (q (q (ReplayFast.packedGroup 6 0x32c81895e1039e24747f180d9826a041c5ce831b094a128c207936b088a07e484640d397e20eb45eb407180c6002c1cc80cb019a009c9d98c0f074a2f1a013c001019a0c8c4a585b5279a00c40139579296a525c6e68023038e01c41f940cd8002073cb368d1f019a06cc23c936b0b465a4484640cd8002060c68f40cb802a018a034c0690c65030e890957881830004a378067011902c600085bd1fc6013c924938321ea138c322866d1ce2494c036851d20d22be2052c001241a14c4442832307c20cdc3e38af903ee0c043f5849910a20a0a051c001050249242af9382813f000444e95b510fd018e0058063225200041c385b500160e640448a0700a64924075938300ea157c9b583f30a9e12e49968f19130e52d4344406380022274044838702125a2c2ca858b1a6500b600086030c1e07b44a48206802b01a400b86328017002c051800b002a00044a4802c802b002c1c1400f8af21ef4031400b802a003c005878100023fa437d964514464bb200ac001013e003c00587810142381c03680ed0c5a16d49c58014813f00042db800b001e1e040508e0700da03b4144405f81163f8c02f408b80021e0435a89d3044610dc1e68d3c80bf00043a6862c80bb208c21790d08087232c155400f8a86003a019c2f90bc213147fe80a4804b00041d9833911320e4c6bb85fb08c6445a009c00111363be2007c043004a00cc02f82f9114a2b146c38a870116002c0218633000203ec17c8fe3079206c400983870ca244340078c5480271914009805d0d3a366a009c083114a2b146c38119082e106454392eb1586357427f9411290611dc3748cc10e264dc40098fbd0af222fc031c8dd04e5017e000804300160f1c3c48323070e017c0318f171142014202fc00112960c8c0058789078e017c000936b070e18cc4a581cf0b4652ac371405f9a3e2cc46cc8051038e52d45c740438002017c48e804308a9017e02f82f90066020c4528517158a2a1c6c38119081e02c40008645001616d424d8ee71e960aac129870080bf0004191800b0f120f1c02f80bf00a2027cac18361018102fe00088990f1216d402383c727063b9c0ce80eb0abe12fc03a925326221a22058c00107f602fa02fc0010b6e002c44c805f123611544a480170d3a19947a593cd034619ca02fc00100be2b6c6db88a50ed60be4191805300a2027c04483610cca3d2a02fc0010b8e00cc041851d023219142078ee7013e0be44528ac5150e022c05f83b9082e00cc04188a5158a2a1c9758ac3196a35740ba800b0e8202c40618c15292a017c152880f1022196c1ff40c3914a2b1454386e90e261afc04440b18162306205fc00105f250f40fd928b24be02961878c3a8117020c975851d023205d46168c290dd24dc4045409f8002002c02381a512960222019c00b0a8602943cb80bf00661f4c04f80c305f200944528517158619446ae8cb50195030e0008a971132206c3818789243e386418c88cb24160064b2280e10295027e00080330fd64dac54b80bf00161c0c1d9838712960734b418e8308c621544e04033817e150c01280a50016150c05f803305f2030c3cb88a51586357465a80cb0e52027c75540cb80161d0462a8c230162303a061c001001600cc05f889910360ce41d9838712962acc05e90e310d23fc4061836524ca11f46bb40c39e0a08a43e682d524da0062019c81b0e0600ca05fc001001602fc54b87ed008e03b487a80c19b62022205fc00b103602fc00085b511321c0c24d8cd10f9233bc17f86bc817f16d43818789064608bc70c8cf1249e1692052c0010016029440d8703113216f406084e7018602fa060c00100161c0c16780bfa41a222205dc2cf029e547c0a940a5815a002a043c0010e0602943e482cf1e0a4834a6680ed053e021a05bc00110361c0c0238032816743d400040b1865e112c289838107d502b600085bd1132206c38180ad1ff233bc35e88cb0a621e2417f8d0e815b334400040a780020f1c053863d0c7203c40a78529124d029e0008975042a3da2052c5b70e0601ac33681ac8143000437d95928017150c005408b804230a4161841e805f00043f386fd059e1f1c906888912ea533c751400b805e002c04580a280af16f437e8056811706dc040860903b500be01793bd005e002c027808128f1018600081cf079204d2026c00107660ce42db8060805f0004026800b025200bc61e877f17d101a612682e2809b022c034804d00160e1c04d809f801e18ca049c0010fce252c9b5806d044a0c843f8955928fe49aca6784df09721b3491d94cd11020f842fd8e2720d1003e48e8d29158635740078115012619f204dc00102520ce444e83b3017a3b7458f964506d5022e6948ac3123a013404586bf00be01a400580090cf9026631e853102a5002600081290d3a22741d9800915662c7c5d58edd141a08940d4919908ea4abc29285f8812f0004011821d067a4834a7480f10c79025629892fe81272b0c65a8d5d158a112c2a08ca48123000403585bd0dfa14a4a9f92ff16ba008c7518e470c710236000936b00da067c112800102820db2045c069070d021600085bd06721d6a034c00b00d2020600085b5279a4e4c0358475086a08944a58d3d0642225416f920d20ae53341c8920f156a1b3468b85df1c3e3a6c9a8407b800204a42da83390766) (ReplayFast.packedGroup 6 0xc406f83cb0806007c014851d23b22b742228aa1080a0a1c2474021801600d422a845f078a2ca41e5803907fa00ec23587710092100c79b8eb715d2002c0318031078a2b6c09d8a9f07961b9c201801f00521474296865d004100ee02380348073044406b845923f6053c01c40358016117c01a800b153500d60058035042e0ff4596845508be2ca41e5803b08d608ec01f83d1008b002c01880eb01722cb40588fe302662b6c07a8ebf259900fe005803100c60f143b882bb0476112c1d08b61090227bc75f8813150e361c5748b5b0276434c7de8550807700d422a800b0062018c13285c716522cb41fe844b07960f1437383d90ede00ec201801f00524764536811315cd00ee00583cb078a0f643b7805300a202fc2db803f110204c407d8531014a41a441086b30076190c084955f035603ca01fc00b017e16dc1fe8b2d078a049c33685290fd6015401f80450272103c54289fd1ed900d604280350b6e03a4093866d113a0d0c5ae809f0a4218e2031c00b081500c6115800b80c602ac095803105f2002a018c03101a602aa018c0630c6600c4055c0ab029903160e680c4815702acade800a81a7018c095400b80c6002c09580d28197054c081873e80df032c3c7806f14c234f4076810e81a7002c03186330157018c0408088803b007406c80df0b0e11b400e4077840220cc162400b8016018c1ca403381be048a005c03300ee32ac00540338066247403183b8813b117421e4083a52603440b280ed152d011e06f815b026a049a018c0630016037c0ba80510f1216d444c93f7025e0604018824b0e0e0c6472a821304fe1b34985884d109e1b62019c063006618ca00dc70301ae0374586801a806702ac0ba8077008e020c03185b5002e40c44528517158a191454380332515011e00580d700c6037c3c481270646011c04e816305f6252c0a784068157002c03b80df01550346949811f161a0bec0b280ed00b102ae38188990b6a05640bf40778a8605340318077123a0ee203bc1731e6a020c06880630b6a02ac63c80d300ed02ae2da818302e63cd404180d100c605e400b903100ee31cca1580aa82f305cc79a808301a2018c0058179007240c20c1c14d0b6e002c0b98f35010603440318039206201040bcc06308aa01dc40e417780e61aea0b9c14d001603440b9845502ab066c0aa414981ae052422e860482e7002c0688063007240c40b986450a3e1f4c0ba8155818e05520bac063011100e606b80391e0a052a0b9c5b5001617847a580ed152e05cc80c82a9029241a20b9c17900da0a84280416188b60a9c0ab40d181a205360318632826b19b40bc40d18a86002c06f80d108aa048e05f814d01fa00c203bc517114a191456280770bc1044e6c3811902ea2a1c38e82c326e2048c327911903b20af2068c13500c6002c06f832302b6049c0a681fb02263cd4068816125f61c7466c817915ba19140b941618a2e19140bc40d181ae116406881608227002c06f81270fd6044a0a7cf8101e504d604187d3022716d4005811300c6037c06b80bf0646056c093816502f6060c93f917509ae149c131894705f601440bb8ff70505040609a814f02020f0412b822880031d34000402180420afa0c4c189000101be0378000830f0d4c000411f823e00020bdc17b0001061624d8000830706340004181855600020bfce45000105f62e2800082f334ec00041779b3200020b5ccbb000105962e7800082c70694000416183a200020afc3b7000105764a4800082b728740004159963200020abcb670001054e218800082a32964000414f93420002094c1290001053613a8000829750f40004149868a00020a3cca7000105164a2800082870fec00041419262000209fc33f000104d693c800082634834000412fa79a0002096cfe90001011e0238000825718b4000412785020002092c92f0001048e01089548243560c000411d8042107a08bd0ff0001045654a8000822733840004111aae20002087c3f10001042e9c4800082134dac0004105a7060002081cedd00010406746800081ff10b400040fda06a000207dcff9000103ce4c3800081df0ecc00040ed81da0002075c0eb0001039e073800081d30ce400040e586ca0002071c02107610386010821081bf0cec00040d98856000206bc4230001033e21a80008197088c00040bf878e000205cc3c9000102a6773800080e31a742fb406380c63f8c000800b2ae2108c1c381cf129601848c581071739018e000800b2ae20f242118d1f070d016e00085bd08460cec054400b8a86002a016c001011616d405b82ab010600b44038eff00b619b469d405b80020a04036835f051100b600087890b6a011c191886701ae15fc14088811fd9002e00080cb00160e6401690312bc23f8c02d8063123a252c0e780d880b7016c1d18240805b0004016800b07321e24045832300e202e44a58051197656c4142886b10da1b3440d91f3065622d4b1440b980e20222021c04300010276412859f10cd01c601680cb00160e640668071070d023e918800080e3022c05f8052804b000419c80bd002e033c038808f104a13e4352809d1ca2591405c802480e3000419c8738805b01c40db802d00e20e0a06dc0011566252c0e78cff01b61b7c33381a926d60c840eb40db8d3e1932038c00100c6252c005839900e2)) (q (ReplayFast.packedGroup 6 0x1a3436e93fd0b46152a008c03100c6112c4a580b9039e018407a8107259a2e744f78ebf06360af4252840f03c500360058b2d000601ec040804f07fa085c22f8455003a0f42004c00b00062ca41e5812908d6004400683e907b21ddc00480df00b600ec01e8403003e00a41fe83d1013a1bbc79b823b0742012c0628a93153234f454e89cb02ce04f413682870a1a07ec1c580468013002c1e58003025211ac594800d07d20f643bb8fe300222cb400483fd042e08ec2258017080600a479b8ceb15320e844fa83d1259a03d403040178d3a16f43f3806501220424049866b012e0264038400d8062002c0088003025211ac2de8b29079600341ee80d700b6100c00f80290dde009c22f869d002d009e005803101be0f5c32c929114da2b742228aa1004e1012006c00b0022000c094846b16520f2c596800d0806007c014802b08be00243ca402b8016018c01886ef07ae19649488a6d15ba2b545508d5d02ce140c14783e30f961fbc1ef400d801600c40318b2d00220f5c001812908d61c3c59483cb0f2e1bf43f3805707fa085c11d844b005e32942408ae707320e846c389ff07a200345b9806508be4a444e3853d011a00ac03380e70262042c04a402f80061f9c37e80110b7a201c01787c7110214bc29480330d3a0194049866b017618f2019c557005702e406040118016000c2de8041009e117c22a801107a100760058003025211ac1d083cb04762ca42259043090227cc75f8813102a36845748fbd00fe0f644ef877701a90046005803100060134094846b16520f2c008805b0806007c01486ef003a29b45d3844515ba055c5508027850e059a00ec03100c61bbc1ee865d0cb600745738d87153a04640b382b902390076018800b07ba18c43468017806e0f62008c0310016000c094846b07fa0e841e5823b16522cb410b844b208612044f789f31d7e204c40a8d8713fe36845748b731f7a25341ec87770ac9000e005801707ae0f2c1e2801100060074235877116520f640138403003e29a43198a85017202f45488f3707f9009e31980d705b205844a580b927fa16843d1401780160044001801d1652002c018815d07960f14235877101ae037c4a586e702aa005c06385b50806007c01483fd025e3cdc5498a87153a52ec800816703f6131414380e50bc24c2c33b838b015e0bec2428ae2803b035c4a588a9006618ca001c00b004e11ac001801d07ae16a4596801107960f143738b2900d20ff410b844b04760af426489ef07424b341e880f51fc60182013c01d002202fc03480cd0c650076005801102ba0f44596894b07960f143738b29002e16d41fe8217025e112c00e846b0ee208ec5b089f31b42332c79b8a8b0806201c54b83d9077e15941868864803b005c05f8026802300c4031800b00060f1459483cb08be1154325868f003a00441ee80df01ae00ac1eb85a90bfa191c5288ad514ea4a4409d91bf0fc204740b7817102d2155c36485db069e548438b8a4d07fa0aec57382a50a7d00ae005845f0d1e0f14373803907fa00ac23587710092201c01f803480933ae413e403f80621a3c3e98a970fda4e340768ae708f6059201ac5b50056035c0b080d110fa1c240bd814502923c1400c817d0f9900ae06b80bf02b605ec041906908ba051c0d080f280230044010c00b02d900460058b2d1652000c22f845507960044235802107fa085c01f83d1020a02a4059855f0a9d0086005846b1652117c22a83cb004200ac1e84021801600c403183c50ee22cb4347864b0dce00d477f827d1e061f843ef8ae915ce103c20c89f11d6e29340a585d929da3f3c3a581fb106615bc70284fd004100d60058031165a1a3c3258813102a00d43058020806b002c0188063102a204c1e287710d1e192c3738f99271a2b6c56a8ae713e2285c7de82431a420f9403b86b08043002c0188063078a1f843ef802115ce2bb46c38a7921a601f40bb40218062018c3ef87e11f7a090c29f810d0f7a2b7c0dd8d44802300c4031800b165a0f1422a800308be192c594868f003a0f2c132801107fa085c0ca844b1ff616c42d78ae915ce3afc6c3938d0276434ca2580730af227e4363823d20860df408d80e2803b002c0188b29080600a477e401181d2049c3f5806b017e16d4191889d01460d0c04f881f0a461f348fc80c28007002c018806307960f143738b29004200d41eb8003003a100c00f802900760ff4024846b0ee23cdc5498ccb150e2a741e18aeb2976400409e81670402132c143801102ae28e4222946104b50126005801d0052007c20180d7129622a4005803107960f1437383d90c2201443b79001150a2a446748e85027a08c42868115008f06a4038403b803a035c06f894b01de47ec06d8b4101e2045a001c00b006a0084594803b07fa000c235800b07960f143b883d700f2100c00f8f3715262a1c53483d88007002c01880631652000c014801f080602fc01d821707fa00d41eb802107960f1437380cd0d3a0f6430880510ede37fc0b5832d200213b427585ad150a2a446748e851f2204f4118870d022a28cc0d4851b233234e2001c03b006a00844a580bf030e03342de869d0c7a000c0538b1d289e042408b85f4807700d40348020806b0104010c00b00622ca422f8455006a00841eb865900762b9c6c3805b0a3900ee06b805b0016) (q (ReplayFast.packedGroup 5 0x103c96c849f1a3e0c6c7f1933f1739003e0e780b9026e01d47f18b9d2cda116c0664001800a18cc018800b001a007c001800701f2206c3e9801b042e2cb47f1854316521c0c1fe8009000a0184000810704621a1ca8e9488801b002c1ec800b01de00141eb80030bfa009422f4009800e0014319869d129602e40e793fd0dba168c0d4810906424b62003c00b02da001600180051c0e1e04050805f00d900160018007000a008c38381310b6a23fa002c00d000e000c4118005001235d4868945d0301003600380050006017404440078012000c0038005002a0fe42da80c705f6006400681810546055a006c4f7289a501a004c0050111001e0038003000a22642da818503021c143614007802a002c003846b08aa117c5968b29000a0f441e2800d07fa085c004803100c60e84225868f1ff62ba45738ebf1b0e0dd4744813b2896434c11980f70af2176441988f3209d0026005803100c600141e8846b07fa0e84596844b042e0f142e38003001202b420186b907b21df418e800f15b627c475f82cb1ffa3a2468884ad01ee2442007c0310742112ca2590d3001e2ba44f88ebf0596497c7fe8e89095a1e6a007c06308960c44152800e801b001c00180ef028216d40094007800a002c01880030f12117c59480bf0646023c0288121005a0a12002c543001600c400283fd02222cb40ae845f017203ac0018b2908aa001c092800d0c961a3c7fd8ae71b0e4e34735851d0fa6103c40d89fb02a100360058007000a0ff4594815d08aa16dc07580030172044444c8075008a3f8c099815923e608c4a4440098016000c3e9801f1036021a003c00b006205740018b2908be02e43c4808f016e007c0298eff100e010a002c0030286033c08040038a86002c031803116520024008801f00523bfc22f83cb08061bbc001812908d600141eb86510b5200341ee870f07b21ddc00b83fd047614e479b833106662a4c54c8a531b0e2a744e580b502ce04f415c85150a3225b400386c70bb627444d885071a320384135401781ae03bc07f815f0195004600680d7000a037c00180211296004483481c7055e32cc3704011929605843f386fd01ae037c3e39293023e2e4417d8489090616842918188800b00c4005800300122ca4002801f00523bfc040845e800b002c006800300de11ac08883d10dfa1f9c1ec804b07961ddc0048b290102001422f845507fa1a3c11d83a10022201c834827d02922ba444a89c524dd004606f87c7023e1d1c17d943301fa0162006c00b000604a42358009001a2cb459483cb0042026c1fe82171fc608ec3198001801600c44a583d70ca216a40e780010022) (ReplayFast.packedGroup 1 0x1800101161e04002813f025a3d22000c00b00620004006800507ae002432885a90c6602e4003894b0a86073c308800f0192176c52a8adb016a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457863 : (runProg 6 (evenMask 217) (s2457863,get4 s2457863 0) p2457863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h96 h100 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457863 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2796,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,Z3593,Z849,Z849⟩,⟨Z1468,Z4057,Z1468,Z1468⟩,(R u44 Z2236 44)⟩,⟨⟨(R u71 Z301 71),(R u121 Z2938 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3773,Z1001,Z1001⟩,⟨(R u96 Z1617 96),Z4157,(R u96 Z1617 96),(R u96 Z1617 96)⟩,Z2372⟩,⟨⟨Z503,Z3243,Z503,Z503⟩,⟨(R u71 Z1150 71),Z3902,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u44 Z1807 44),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z670 70),Z3385,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1351,Z3979,Z1351,Z1351⟩,(R u71 Z1993 71),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2836 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3635,Z884,Z884⟩,⟨(R Z1505 u32 32),(R Z4078 u100 100),(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2287⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3070,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z3806,Z1039,Z1039⟩,(R u96 Z1637 96),Z2411⟩,⟨⟨Z548,Z3270,Z548,Z548⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3922,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1880,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3458,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1383,Z3999,Z1383,Z1383⟩,(R u120 Z2045 120),Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2888 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z3686,Z919,Z919⟩,⟨Z1526,(R Z4110 u100 100),Z1526,Z1526⟩,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z408 65),(R u57 Z3116 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z3854,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1682 65),(R u44 Z2436 44)⟩,⟨⟨Z590,(R u120 (R u96 Z3305 96) 120),Z590,Z590⟩,⟨(R u121 Z1255 121),Z3941,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z769,Z3508,Z769,Z769⟩,⟨Z1409,Z4017,Z1409,Z1409⟩,(R u121 (R u107 Z2106 107) 121),Z2739⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2904 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z949,Z3735,Z949,Z949⟩,⟨(R u96 Z1565 96),Z4138,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2348⟩,⟨⟨Z453,Z3204,Z453,Z453⟩,⟨Z1110,Z3879,Z1110,Z1110⟩,(R Z1742 u100 100),(R Z2486 u108 108)⟩,⟨⟨(R Z628 u69 69),Z3333,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z3961,Z1307,Z1307⟩,(R u70 Z1950 70),Z2642⟩,⟨⟨(R u1 Z808 1),Z3563,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1431,Z4037,Z1431,Z1431⟩,(R (R Z2164 u108 108) u122 122),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2817,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z860,Z3602,Z860,Z860⟩,⟨(R Z1478 u125 125),Z4062,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u44 Z2240 44)⟩,⟨⟨(R u71 Z309 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3778,Z1013,Z1013⟩,⟨(R u96 Z1621 96),Z4165,(R u96 Z1621 96),(R u96 Z1621 96)⟩,Z2380⟩,⟨⟨(R u107 Z510 107),Z3247,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1156 71),Z3906,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u44 Z1819 44),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z677 70),Z3412,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z3983,Z1365,Z1365⟩,(R u71 Z2000 71),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2840 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3652,Z894,Z894⟩,⟨(R u96 Z1511 96),Z4083,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2300⟩,⟨⟨(R u1 Z370 1),Z3087,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z3817,Z1048,Z1048⟩,(R u1 Z1644 1),(R u107 Z2415 107)⟩,⟨⟨Z564,Z3293,Z564,Z564⟩,⟨(R u57 Z1223 57),Z3926,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,Z2571⟩,⟨⟨(R u71 Z723 71),Z3477,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z4003,Z1390,Z1390⟩,(R u57 Z2070 57),Z2719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2892 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z3699,Z926,Z926⟩,⟨Z1546,Z4115,Z1546,Z1546⟩,Z2331⟩,⟨⟨Z421,(R u57 Z3123 57),Z421,Z421⟩,⟨Z1079,Z3861,Z1079,Z1079⟩,Z1699,Z2459⟩,⟨⟨(R Z602 u5 5),(R u96 Z3309 96),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z3945,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1923 6),Z2610⟩,⟨⟨(R u96 Z777 96),Z3514,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1413 96),Z4023,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u44 Z2118 44),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2909 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z973,Z3746,Z973,Z973⟩,⟨(R u96 Z1570 96),Z4142,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2358⟩,⟨⟨Z460,(R Z3208 u125 125),Z460,Z460⟩,⟨(R u7 Z1120 7),Z3883,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3341,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z3965,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1962 7),Z2646⟩,⟨⟨(R u65 Z824 65),Z3569,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1450,Z4042,Z1450,Z1450⟩,(R Z2168 u122 122),(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,Z3610,Z870,Z870⟩,⟨Z1486,Z4068,Z1486,Z1486⟩,(R u44 (R Z2245 u43 43) 44)⟩,⟨⟨(R u71 Z313 71),(R u121 Z3029 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z3784,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1625 96),Z2390⟩,⟨⟨(R u107 Z519 107),(R Z3258 u125 125),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3910,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1857,Z2542⟩,⟨⟨(R u7 Z694 7),Z3424,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1371,Z3987,Z1371,Z1371⟩,Z2005,Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2845,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3663,Z898,Z898⟩,⟨Z1516,Z4088,Z1516,Z1516⟩,Z2304⟩,⟨⟨(R u1 Z379 1),(R (R Z3101 u108 108) u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z3825,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),(R u107 Z2420 107)⟩,⟨⟨(R Z576 u108 108),(R u96 Z3297 96),(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1231 57),Z3930,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1895,Z2580⟩,⟨⟨(R u71 Z730 71),Z3488,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1401 u32 32),Z4009,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u57 Z2083 57),Z2724⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u120 Z2896 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z933,Z3707,Z933,Z933⟩,⟨Z1552,Z4120,Z1552,Z1552⟩,Z2335⟩,⟨⟨Z433,Z3173,Z433,Z433⟩,⟨(R u70 Z1093 70),Z3866,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2469⟩,⟨⟨Z612,Z3319,Z612,Z612⟩,⟨Z1275,Z3949,Z1275,Z1275⟩,(R u70 Z1935 70),(R Z2619 u59 59)⟩,⟨⟨Z787,Z3521,Z787,Z787⟩,⟨Z1417,Z4027,Z1417,Z1417⟩,Z2124,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2924 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z977,Z3756,Z977,Z977⟩,⟨Z1575,Z4147,Z1575,Z1575⟩,Z2362⟩,⟨⟨Z469,Z3220,Z469,Z469⟩,⟨(R u7 Z1127 7),Z3887,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1770 u43 43),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3372,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1327,Z3969,Z1327,Z1327⟩,(R u7 Z1973 7),Z2651⟩,⟨⟨(R u65 Z832 65),Z3575,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1455,Z4047,Z1455,Z1455⟩,(R (R u107 Z2217 107) u108 108),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2830 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3623,Z876,Z876⟩,⟨Z1491,Z4072,Z1491,Z1491⟩,Z2278⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 (R u107 Z3039 107) 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z3792,Z1032,Z1032⟩,(R u96 Z1630 96),(R Z2404 u43 43)⟩,⟨⟨(R u44 Z536 44),(R Z3263 u125 125),(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u120 Z1196 120),(R Z3916 u100 100),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1869,Z2560⟩,⟨⟨(R u7 Z701 7),Z3441,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1375,Z3993,Z1375,Z1375⟩,(R Z2034 u56 56),Z2701⟩⟩,⟨⟨⟨Z88,Z2850,Z88,Z88⟩,⟨Z905,Z3670,Z905,Z905⟩,⟨(R u96 Z1520 96),(R Z4105 u100 100),(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z396 65),(R u57 Z3106 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3837,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),(R u107 Z2425 107)⟩,⟨⟨Z580,(R u120 Z3301 120),Z580,Z580⟩,⟨(R u121 Z1246 121),Z3936,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1903 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z746,Z3500,Z746,Z746⟩,⟨Z1405,Z4013,Z1405,Z1405⟩,(R u121 Z2098 121),Z2730⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2900 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z3713,Z942,Z942⟩,⟨(R u96 Z1561 96),Z4133,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2341⟩,⟨⟨Z447,(R Z3181 u58 58),Z447,Z447⟩,⟨(R u70 Z1100 70),Z3875,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,(R Z2482 u108 108)⟩,⟨⟨Z619,Z3325,Z619,Z619⟩,⟨(R Z1293 u58 58),(R Z3955 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨(R u1 Z800 1),Z3545,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1421,Z4032,Z1421,Z1421⟩,(R u44 Z2132 44),Z2760⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u57 Z2928 57),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z993,Z3762,Z993,Z993⟩,⟨Z1586,Z4152,Z1586,Z1586⟩,Z2367⟩,⟨⟨Z480,(R Z3233 u59 59),Z480,Z480⟩,⟨(R u71 Z1142 71),Z3897,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 Z1789 107),Z2511⟩,⟨⟨(R u70 Z661 70),Z3378,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1346 u59 59),Z3975,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1978 7),Z2661⟩,⟨⟨Z840,Z3582,Z840,Z840⟩,⟨Z1460,Z4052,Z1460,Z1460⟩,(R (R u107 Z2221 107) u108 108),(R u120 Z2791 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2797,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z854,Z3595,Z854,Z854⟩,⟨Z1471,Z4058,Z1471,Z1471⟩,(R u44 Z2237 44)⟩,⟨⟨(R u71 Z302 71),(R u121 Z2942 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3774,Z1002,Z1002⟩,⟨(R u96 Z1618 96),Z4159,(R u96 Z1618 96),(R u96 Z1618 96)⟩,Z2374⟩,⟨⟨(R u107 Z504 107),Z3244,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1152 71),Z3903,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1808 44),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z673 70),Z3386,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1355,Z3980,Z1355,Z1355⟩,(R u71 Z1994 71),Z2675⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2837 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3641,Z886,Z886⟩,⟨(R u96 Z1508 96),Z4079,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2289⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u44 Z3071 44),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z3809,Z1041,Z1041⟩,(R u96 Z1638 96),Z2412⟩,⟨⟨Z554,Z3276,Z554,Z554⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3923,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1881,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3469,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1384,Z4000,Z1384,Z1384⟩,(R u120 Z2051 120),Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2889 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z3689,Z921,Z921⟩,⟨Z1532,(R Z4111 u100 100),Z1532,Z1532⟩,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z411 65),(R u57 Z3117 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z3858,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1687,(R u44 Z2440 44)⟩,⟨⟨Z596,(R u96 Z3306 96),Z596,Z596⟩,⟨(R u121 Z1257 121),Z3942,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1914 6),Z2595⟩,⟨⟨(R u96 Z771 96),Z3509,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1410,Z4018,Z1410,Z1410⟩,(R u121 Z2107 121),Z2742⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2906 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z950,Z3737,Z950,Z950⟩,⟨(R u96 Z1566 96),Z4139,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2351⟩,⟨⟨Z454,(R (R Z3205 u122 122) u125 125),Z454,Z454⟩,⟨(R u7 Z1113 7),Z3880,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1743 u100 100),(R Z2487 u108 108)⟩,⟨⟨(R Z630 u69 69),Z3335,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1312,Z3962,Z1312,Z1312⟩,(R u70 Z1951 70),Z2643⟩,⟨⟨(R u1 Z811 1),Z3564,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1439,Z4039,Z1439,Z1439⟩,(R Z2165 u108 108),(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3603,Z863,Z863⟩,⟨(R Z1479 u125 125),Z4063,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u44 Z2241 44)⟩,⟨⟨(R u71 Z310 71),(R u121 Z3026 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1017,Z3780,Z1017,Z1017⟩,⟨(R u96 Z1622 96),Z4166,(R u96 Z1622 96),(R u96 Z1622 96)⟩,Z2381⟩,⟨⟨Z512,Z3255,Z512,Z512⟩,⟨Z1158,Z3907,Z1158,Z1158⟩,Z1822,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z679 70),Z3413,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1366,Z3984,Z1366,Z1366⟩,(R u71 Z2002 71),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2841 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3654,Z895,Z895⟩,⟨Z1512,Z4084,Z1512,Z1512⟩,Z2301⟩,⟨⟨(R u1 Z373 1),Z3096,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3820,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2416⟩,⟨⟨Z565,(R u96 Z3294 96),Z565,Z565⟩,⟨(R u57 Z1225 57),Z3927,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,Z2573⟩,⟨⟨(R u71 Z726 71),Z3479,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1391,Z4004,Z1391,Z1391⟩,(R u57 Z2072 57),Z2721⟩⟩,⟨⟨⟨Z161,(R u120 Z2893 120),Z161,Z161⟩,⟨Z928,Z3701,Z928,Z928⟩,⟨Z1547,Z4116,Z1547,Z1547⟩,Z2332⟩,⟨⟨Z424,(R u57 Z3124 57),Z424,Z424⟩,⟨(R u70 Z1086 70),Z3862,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2463⟩,⟨⟨Z607,(R u120 (R u96 Z3310 96) 120),Z607,Z607⟩,⟨Z1263,Z3946,Z1263,Z1263⟩,(R u6 Z1924 6),(R Z2615 u59 59)⟩,⟨⟨Z778,Z3515,Z778,Z778⟩,⟨(R u96 Z1414 96),Z4024,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u44 Z2119 44),Z2749⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2910 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z974,Z3749,Z974,Z974⟩,⟨Z1571,Z4144,Z1571,Z1571⟩,Z2359⟩,⟨⟨Z463,(R (R Z3209 u122 122) u125 125),Z463,Z463⟩,⟨(R u7 Z1122 7),Z3884,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1749,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z642 6),Z3352,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u122 122),Z3966,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨(R u65 Z826 65),Z3570,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1451,Z4043,Z1451,Z1451⟩,(R (R Z2169 u108 108) u122 122),(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3611,Z872,Z872⟩,⟨Z1487,Z4069,Z1487,Z1487⟩,(R u44 (R Z2247 u43 43) 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z3036 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z3786,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1626 96),Z2392⟩,⟨⟨Z521,(R Z3259 u125 125),Z521,Z521⟩,⟨(R u96 Z1191 96),Z3911,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1858,Z2547⟩,⟨⟨(R u7 Z695 7),Z3425,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1372,Z3988,Z1372,Z1372⟩,Z2011,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2846,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3665,Z900,Z900⟩,⟨Z1517,Z4089,Z1517,Z1517⟩,Z2306⟩,⟨⟨(R u1 Z383 1),(R (R Z3102 u108 108) u122 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z3830,Z1057,Z1057⟩,(R u1 Z1658 1),(R u107 Z2421 107)⟩,⟨⟨(R Z577 u108 108),(R u120 Z3298 120),(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1232 57),Z3933,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1900 u69 69),Z2583⟩,⟨⟨(R u71 Z732 71),Z3489,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1402 96),Z4010,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R Z2086 u43 43),Z2725⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u120 Z2897 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z935,Z3708,Z935,Z935⟩,⟨Z1553,Z4121,Z1553,Z1553⟩,Z2336⟩,⟨⟨Z437,Z3178,Z437,Z437⟩,⟨(R u70 Z1095 70),Z3868,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2470⟩,⟨⟨Z613,Z3320,Z613,Z613⟩,⟨Z1280,Z3950,Z1280,Z1280⟩,(R u70 Z1938 70),(R Z2620 u59 59)⟩,⟨⟨Z792,Z3522,Z792,Z792⟩,⟨(R u96 Z1418 96),Z4029,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2126,Z2753⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2925 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3757,Z981,Z981⟩,⟨Z1576,Z4148,Z1576,Z1576⟩,Z2363⟩,⟨⟨Z472,Z3221,Z472,Z472⟩,⟨(R u7 Z1129 7),Z3888,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1783 107),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3373,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1339,Z3970,Z1339,Z1339⟩,(R u7 Z1974 7),Z2655⟩,⟨⟨(R u65 Z834 65),Z3577,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1456,Z4048,Z1456,Z1456⟩,(R (R u107 Z2218 107) u108 108),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2833 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3625,Z878,Z878⟩,⟨Z1499,Z4074,Z1499,Z1499⟩,Z2280⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3040 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z3801,Z1034,Z1034⟩,(R u96 Z1634 96),(R Z2407 u43 43)⟩,⟨⟨(R u44 Z537 44),Z3264,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3917,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R Z1874 u5 5),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3443,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1377,Z3994,Z1377,Z1377⟩,(R Z2035 u56 56),Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3675,Z907,Z907⟩,⟨(R u96 Z1522 96),(R Z4106 u100 100),(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2324⟩,⟨⟨(R u65 Z399 65),(R u57 Z3110 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3839,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),(R u107 Z2427 107)⟩,⟨⟨Z583,Z3302,Z583,Z583⟩,⟨(R u121 Z1249 121),Z3937,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1904 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z752,Z3501,Z752,Z752⟩,⟨(R u96 Z1406 96),Z4014,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u121 Z2100 121),Z2732⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2901 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z3725,Z945,Z945⟩,⟨(R u96 Z1562 96),Z4134,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2343⟩,⟨⟨Z448,(R Z3183 u58 58),Z448,Z448⟩,⟨(R u70 Z1102 70),Z3876,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,(R Z2483 u108 108)⟩,⟨⟨Z622,Z3327,Z622,Z622⟩,⟨(R Z1294 u58 58),(R Z3956 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨(R u1 Z802 1),Z3546,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1425,Z4033,Z1425,Z1425⟩,(R Z2142 u58 58),Z2761⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3763,Z998,Z998⟩,⟨(R u96 Z1614 96),Z4153,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2368⟩,⟨⟨Z486,(R Z3234 u59 59),Z486,Z486⟩,⟨(R u71 Z1144 71),Z3898,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1795 u100 100),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z664 70),Z3380,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1347 u59 59),Z3976,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1979,Z2662⟩,⟨⟨Z845,Z3585,Z845,Z845⟩,⟨Z1462,Z4054,Z1462,Z1462⟩,(R u107 Z2222 107),(R u120 Z2792 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2804,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z3596,Z856,Z856⟩,⟨(R Z1476 u125 125),Z4060,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u44 Z2238 44)⟩,⟨⟨(R u71 Z303 71),(R u121 Z2943 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3775,Z1003,Z1003⟩,⟨(R u96 Z1619 96),Z4160,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2377⟩,⟨⟨Z506,Z3245,Z506,Z506⟩,⟨(R u71 Z1153 71),Z3904,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1813 44),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z674 70),Z3388,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1356,Z3981,Z1356,Z1356⟩,(R u71 Z1997 71),Z2677⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2838 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3644,Z889,Z889⟩,⟨(R u96 Z1509 96),Z4081,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2297⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3074 u58 58) u59 59),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z3810,Z1043,Z1043⟩,(R u96 Z1639 96),(R u107 Z2413 107)⟩,⟨⟨Z556,(R (R Z3290 u32 32) u56 56),Z556,Z556⟩,⟨Z1216,Z3924,Z1216,Z1216⟩,Z1883,Z2568⟩,⟨⟨(R u71 Z720 71),Z3470,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1385,Z4001,Z1385,Z1385⟩,(R Z2059 u100 100),Z2712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2890 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,Z3690,Z924,Z924⟩,⟨Z1534,(R Z4112 u100 100),Z1534,Z1534⟩,Z2329⟩,⟨⟨(R u65 Z412 65),(R u57 Z3118 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1076 6),Z3859,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R u44 Z2446 44)⟩,⟨⟨Z599,(R u120 Z3307 120),Z599,Z599⟩,⟨(R u121 Z1258 121),Z3943,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1915 6),Z2601⟩,⟨⟨Z772,Z3510,Z772,Z772⟩,⟨Z1411,(R Z4020 u100 100),Z1411,Z1411⟩,(R u121 Z2109 121),Z2745⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2907 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z3739,Z951,Z951⟩,⟨(R u96 Z1567 96),Z4140,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2356⟩,⟨⟨Z457,(R (R Z3206 u122 122) u125 125),Z457,Z457⟩,⟨(R u7 Z1116 7),Z3881,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,Z2488⟩,⟨⟨Z633,Z3337,Z633,Z633⟩,⟨(R Z1317 u122 122),Z3963,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1952,Z2644⟩,⟨⟨Z814,Z3566,Z814,Z814⟩,⟨Z1440,Z4040,Z1440,Z1440⟩,(R (R Z2166 u108 108) u122 122),(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2819,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3606,Z866,Z866⟩,⟨(R Z1480 u125 125),(R Z4065 u100 100),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u44 Z2242 44)⟩,⟨⟨(R u71 Z311 71),(R u121 Z3027 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z3782,Z1019,Z1019⟩,⟨(R u96 Z1623 96),Z4167,(R u96 Z1623 96),(R u96 Z1623 96)⟩,Z2382⟩,⟨⟨(R u107 Z513 107),Z3256,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1163,Z3908,Z1163,Z1163⟩,Z1852,Z2537⟩,⟨⟨Z682,Z3415,Z682,Z682⟩,⟨Z1369,Z3985,Z1369,Z1369⟩,(R u71 Z2003 71),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2843,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3656,Z896,Z896⟩,⟨Z1513,Z4085,Z1513,Z1513⟩,Z2302⟩,⟨⟨(R u1 Z376 1),(R (R Z3099 u108 108) u122 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z3823,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),Z2418⟩,⟨⟨Z574,(R u120 Z3295 120),Z574,Z574⟩,⟨(R u57 Z1226 57),Z3928,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1890,Z2577⟩,⟨⟨(R u71 Z727 71),Z3481,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1395,Z4005,Z1395,Z1395⟩,(R u57 Z2074 57),Z2722⟩⟩,⟨⟨⟨Z162,(R u120 Z2894 120),Z162,Z162⟩,⟨Z929,Z3703,Z929,Z929⟩,⟨Z1549,Z4117,Z1549,Z1549⟩,Z2333⟩,⟨⟨Z427,Z3158,Z427,Z427⟩,⟨(R u70 Z1089 70),Z3863,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2464⟩,⟨⟨Z609,Z3317,Z609,Z609⟩,⟨Z1269,Z3947,Z1269,Z1269⟩,(R u6 Z1925 6),(R Z2616 u59 59)⟩,⟨⟨(R u96 Z781 96),Z3517,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1415,Z4025,Z1415,Z1415⟩,(R u44 Z2121 44),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2911 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z975,Z3752,Z975,Z975⟩,⟨Z1572,Z4145,Z1572,Z1572⟩,Z2360⟩,⟨⟨Z466,(R Z3210 u122 122),Z466,Z466⟩,⟨(R u7 Z1124 7),Z3885,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z644 6),Z3353,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z3967,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1968 7),Z2649⟩,⟨⟨(R u65 Z828 65),Z3572,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1453,Z4045,Z1453,Z1453⟩,(R u107 Z2214 107),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3613,Z873,Z873⟩,⟨Z1488,Z4070,Z1488,Z1488⟩,Z2276⟩,⟨⟨Z315,(R u121 (R u107 Z3037 107) 121),Z315,Z315⟩,⟨(R Z1028 u5 5),Z3787,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1627 96),Z2396⟩,⟨⟨Z527,(R Z3260 u125 125),Z527,Z527⟩,⟨(R u120 Z1193 120),Z3912,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1860,Z2548⟩,⟨⟨(R u7 Z697 7),Z3427,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1373,(R Z3991 u100 100),Z1373,Z1373⟩,Z2013,(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2847,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3666,Z902,Z902⟩,⟨(R u96 Z1518 96),(R Z4102 u100 100),(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2311⟩,⟨⟨(R u1 Z385 1),(R Z3103 u108 108),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z3833,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨(R Z578 u108 108),(R u120 (R u96 Z3299 96) 120),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1234 57),Z3934,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1901 u69 69),Z2586⟩,⟨⟨Z735,Z3491,Z735,Z735⟩,⟨Z1403,Z4011,Z1403,Z1403⟩,(R u121 (R u107 Z2093 107) 121),Z2726⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2898 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3710,Z937,Z937⟩,⟨(R Z1555 u32 32),Z4122,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2337⟩,⟨⟨Z440,(R Z3179 u58 58),Z440,Z440⟩,⟨(R u70 Z1097 70),Z3873,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1717,Z2471⟩,⟨⟨Z616,Z3321,Z616,Z616⟩,⟨(R Z1291 u58 58),Z3951,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),Z2623⟩,⟨⟨(R u1 Z795 1),Z3524,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1419 96),Z4030,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u44 Z2128 44),Z2758⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2926 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z987,Z3758,Z987,Z987⟩,⟨Z1578,Z4150,Z1578,Z1578⟩,Z2365⟩,⟨⟨Z474,Z3231,Z474,Z474⟩,⟨(R u7 Z1130 7),Z3895,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3375,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1344 u59 59),Z3973,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1976 7),Z2656⟩,⟨⟨(R u65 Z835 65),Z3579,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1457,Z4049,Z1457,Z1457⟩,(R (R u107 Z2219 107) u108 108),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2834 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3627,Z880,Z880⟩,⟨Z1500,Z4075,Z1500,Z1500⟩,Z2281⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 (R u107 Z3041 107) 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z3803,Z1035,Z1035⟩,(R u96 Z1635 96),(R u107 Z2409 107)⟩,⟨⟨(R u44 Z540 44),Z3265,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u96 Z1200 96),Z3918,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1875 u5 5),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3445,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1378,Z3997,Z1378,Z1378⟩,Z2039,Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2886 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z3677,Z913,Z913⟩,⟨(R u96 Z1523 96),(R Z4107 u100 100),(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z403 65),(R u57 Z3111 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1069 6),Z3840,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1676 65),Z2432⟩,⟨⟨Z584,(R u96 Z3303 96),Z584,Z584⟩,⟨(R u121 Z1251 121),Z3938,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1905,(R Z2592 u122 122)⟩,⟨⟨(R Z760 u32 32),Z3505,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R u96 Z1407 96),Z4015,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u121 (R u107 Z2102 107) 121),Z2733⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2902 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3732,Z947,Z947⟩,⟨(R u96 Z1563 96),Z4135,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2345⟩,⟨⟨Z450,Z3198,Z450,Z450⟩,⟨(R u70 Z1103 70),Z3877,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,(R Z2484 u108 108)⟩,⟨⟨Z625,Z3328,Z625,Z625⟩,⟨(R Z1295 u58 58),Z3957,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2640⟩,⟨⟨(R u1 Z804 1),Z3547,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1428,Z4034,Z1428,Z1428⟩,Z2148,Z2762⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2936 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3767,Z999,Z999⟩,⟨(R u96 Z1615 96),Z4155,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2369⟩,⟨⟨(R Z496 u43 43),(R Z3237 u59 59),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1146 71),Z3899,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1801 44),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z667 70),Z3382,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1348 u59 59),Z3977,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1988 71),Z2663⟩,⟨⟨Z846,Z3589,Z846,Z846⟩,⟨Z1465,Z4055,Z1465,Z1465⟩,(R u44 Z2234 44),(R u120 Z2793 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3598,Z858,Z858⟩,⟨(R Z1477 u125 125),Z4061,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u44 Z2239 44)⟩,⟨⟨(R u71 Z308 71),(R u121 Z2944 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3776,Z1004,Z1004⟩,⟨(R u96 Z1620 96),Z4161,(R u96 Z1620 96),(R u96 Z1620 96)⟩,Z2379⟩,⟨⟨(R u107 Z507 107),Z3246,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1155 71),Z3905,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1814 44),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z676 70),Z3390,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1357,Z3982,Z1357,Z1357⟩,(R u71 Z1999 71),(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z35,(R u120 Z2839 120),Z35,Z35⟩,⟨Z892,Z3645,Z892,Z892⟩,⟨(R u96 Z1510 96),Z4082,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2299⟩,⟨⟨Z368,Z3083,Z368,Z368⟩,⟨Z1045,Z3816,Z1045,Z1045⟩,Z1640,(R u107 Z2414 107)⟩,⟨⟨Z558,(R u120 Z3292 120),Z558,Z558⟩,⟨(R u57 Z1220 57),Z3925,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1884,Z2570⟩,⟨⟨(R u71 Z721 71),Z3472,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,Z4002,Z1389,Z1389⟩,Z2064,Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2891 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3697,Z925,Z925⟩,⟨Z1545,Z4114,Z1545,Z1545⟩,Z2330⟩,⟨⟨Z417,(R u57 Z3122 57),Z417,Z417⟩,⟨(R u6 Z1077 6),Z3860,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,(R u44 Z2448 44)⟩,⟨⟨(R Z601 u5 5),(R u120 (R u96 Z3308 96) 120),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z3944,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1921 6),Z2607⟩,⟨⟨(R u96 Z775 96),Z3512,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1412 96),Z4021,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2117,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2908 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z972,Z3742,Z972,Z972⟩,⟨(R u96 Z1569 96),Z4141,(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2357⟩,⟨⟨Z459,(R (R Z3207 u122 122) u125 125),Z459,Z459⟩,⟨(R u7 Z1118 7),Z3882,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1745 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3339,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z3964,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1958,Z2645⟩,⟨⟨(R u65 Z821 65),Z3568,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1442,Z4041,Z1442,Z1442⟩,(R (R Z2167 u108 108) u122 122),(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2820,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3608,Z868,Z868⟩,⟨Z1481,Z4066,Z1481,Z1481⟩,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z312 71),(R u121 (R u107 Z3028 107) 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z3783,Z1022,Z1022⟩,(R u96 Z1624 96),Z2385⟩,⟨⟨(R u107 Z516 107),Z3257,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1164,Z3909,Z1164,Z1164⟩,Z1855,Z2541⟩,⟨⟨Z686,Z3417,Z686,Z686⟩,⟨Z1370,Z3986,Z1370,Z1370⟩,(R u71 Z2004 71),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2844,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3661,Z897,Z897⟩,⟨Z1514,Z4087,Z1514,Z1514⟩,Z2303⟩,⟨⟨(R u1 Z377 1),(R Z3100 u122 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1055 u69 69),Z3824,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1650 1),(R u107 Z2419 107)⟩,⟨⟨(R Z575 u108 108),Z3296,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1229 57),Z3929,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1892,Z2579⟩,⟨⟨(R u71 Z729 71),Z3483,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1400 u32 32),Z4006,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2081 57),Z2723⟩⟩,⟨⟨⟨Z163,(R u120 Z2895 120),Z163,Z163⟩,⟨Z931,Z3706,Z931,Z931⟩,⟨Z1550,Z4118,Z1550,Z1550⟩,Z2334⟩,⟨⟨Z431,Z3172,Z431,Z431⟩,⟨(R u70 Z1091 70),Z3864,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,Z2465⟩,⟨⟨Z610,Z3318,Z610,Z610⟩,⟨Z1274,Z3948,Z1274,Z1274⟩,Z1926,(R Z2618 u59 59)⟩,⟨⟨(R u96 Z784 96),Z3519,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1416,Z4026,Z1416,Z1416⟩,Z2122,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2923 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z976,Z3754,Z976,Z976⟩,⟨Z1573,Z4146,Z1573,Z1573⟩,Z2361⟩,⟨⟨Z468,Z3211,Z468,Z468⟩,⟨(R u7 Z1126 7),Z3886,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1768 u43 43),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z647 6),Z3357,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z3968,Z1322,Z1322⟩,(R u7 Z1971 7),Z2650⟩,⟨⟨(R u65 Z830 65),Z3574,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1454,Z4046,Z1454,Z1454⟩,(R u107 Z2215 107),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2829 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3620,Z875,Z875⟩,⟨Z1490,Z4071,Z1490,Z1490⟩,Z2277⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3038 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z3789,Z1031,Z1031⟩,(R u96 Z1629 96),Z2398⟩,⟨⟨Z529,(R Z3261 u125 125),Z529,Z529⟩,⟨(R u96 Z1194 96),(R Z3915 u100 100),(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1866,Z2553⟩,⟨⟨(R u7 Z700 7),Z3437,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1374,(R Z3992 u100 100),Z1374,Z1374⟩,Z2022,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2849,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3668,Z903,Z903⟩,⟨(R u96 Z1519 96),(R Z4104 u100 100),(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2317⟩,⟨⟨(R u1 Z386 1),(R (R Z3104 u108 108) u122 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z3835,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1661,Z2424⟩,⟨⟨(R Z579 u108 108),(R u96 Z3300 96),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1235 57),Z3935,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1902 u69 69),(R Z2588 u122 122)⟩,⟨⟨Z743,Z3495,Z743,Z743⟩,⟨Z1404,Z4012,Z1404,Z1404⟩,(R u121 Z2096 121),Z2729⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2899 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z3712,Z939,Z939⟩,⟨(R Z1558 u32 32),Z4132,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2339⟩,⟨⟨Z443,(R Z3180 u58 58),Z443,Z443⟩,⟨(R u70 Z1099 70),Z3874,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,Z2476⟩,⟨⟨Z618,Z3323,Z618,Z618⟩,⟨(R Z1292 u58 58),Z3952,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),Z2626⟩,⟨⟨(R u1 Z798 1),Z3534,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1420 96),Z4031,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u44 Z2130 44),Z2759⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u57 Z2927 57),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z992,Z3759,Z992,Z992⟩,⟨Z1579,Z4151,Z1579,Z1579⟩,Z2366⟩,⟨⟨Z477,(R Z3232 u59 59),Z477,Z477⟩,⟨(R u71 Z1139 71),Z3896,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 Z1786 107),(R u57 Z2506 57)⟩,⟨⟨Z656,Z3376,Z656,Z656⟩,⟨(R Z1345 u59 59),Z3974,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1977 7),Z2657⟩,⟨⟨(R u65 Z837 65),Z3581,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1459,(R Z4051 u100 100),Z1459,Z1459⟩,(R (R u107 Z2220 107) u108 108),(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2835 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3633,Z882,Z882⟩,⟨(R Z1502 u32 32),Z4076,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2283⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3052,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z3805,Z1037,Z1037⟩,(R u96 Z1636 96),Z2410⟩,⟨⟨(R u44 Z543 44),Z3267,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u120 Z1202 120),Z3921,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1876 u5 5),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3446,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1379,Z3998,Z1379,Z1379⟩,(R u120 Z2040 120),Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2887 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z3680,Z916,Z916⟩,⟨Z1525,(R Z4108 u100 100),Z1525,Z1525⟩,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z405 65),(R u57 Z3112 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z3841,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2435⟩,⟨⟨Z586,(R u120 Z3304 120),Z586,Z586⟩,⟨(R u121 Z1252 121),Z3939,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1909 6),(R Z2593 u122 122)⟩,⟨⟨(R u96 Z768 96),Z3506,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1408 96),Z4016,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u121 (R u107 Z2104 107) 121),Z2736⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2903 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z948,Z3733,Z948,Z948⟩,⟨(R u96 Z1564 96),Z4137,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2346⟩,⟨⟨Z451,Z3200,Z451,Z451⟩,⟨Z1105,Z3878,Z1105,Z1105⟩,(R Z1741 u100 100),Z2485⟩,⟨⟨(R Z627 u69 69),Z3331,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1303,Z3958,Z1303,Z1303⟩,(R u70 Z1949 70),Z2641⟩,⟨⟨(R u1 Z806 1),Z3550,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1430,(R Z4036 u100 100),Z1430,Z1430⟩,Z2161,Z2770⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2937 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3771,Z1000,Z1000⟩,⟨(R u96 Z1616 96),Z4156,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2371⟩,⟨⟨Z501,Z3242,Z501,Z501⟩,⟨(R u71 Z1148 71),Z3901,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1803,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z668 70),Z3384,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1350,Z3978,Z1350,Z1350⟩,(R u71 Z1991 71),Z2667⟩,⟨⟨Z847,Z3591,Z847,Z847⟩,⟨Z1466,Z4056,Z1466,Z1466⟩,(R u44 Z2235 44),(R u120 Z2794 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457863 ok2457863)
