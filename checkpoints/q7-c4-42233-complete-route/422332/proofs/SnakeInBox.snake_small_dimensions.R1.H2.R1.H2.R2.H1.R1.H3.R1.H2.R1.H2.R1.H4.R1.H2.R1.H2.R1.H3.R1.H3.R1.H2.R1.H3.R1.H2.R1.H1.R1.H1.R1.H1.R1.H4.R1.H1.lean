import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2476230 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 128654135607336) (lf 100617059377319) (lf 100617059377319)) (lf 7121298999747529801888) (lf 1949862)) (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (lf 3288719403) (lf 7315497035) (lf 132507057873101)) (node (node (lf 10330320810210796666888) (lf 3441009) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103915996995749) (lf 12544200348022960848916) (lf 9445818464106941382832)) (node (node (lf 1318945) (lf 11274616839) (lf 1318945) (lf 1318945)) (lf 4362575925) (lf 68725718556701) (lf 69826975227999))) (node (node (node (lf 73733) (lf 3490077) (lf 73733) (lf 73733)) (node (lf 1333091880732508168) (lf 116560447045686) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 55531042021443) (lf 15638241449)) (node (node (lf 10134659219) (lf 3490125) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 6107160603) (lf 3391869) (lf 6107160603) (lf 6107160603)) (lf 11437512784544503480342) (lf 14899937430) (lf 16778936498)) (node (node (lf 2885984291) (lf 16107233392) (lf 2885984291) (lf 2885984291)) (lf 106115557138605) (lf 8523604047) (lf 1153061708313116862))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 7181017131) (lf 119860995244116) (lf 7181017131) (lf 7181017131)) (lf 127557846040772) (lf 109411845445267746617638954)) (node (node (lf 46732801187861) (lf 3440987) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 5436465229) (lf 16175194319)) (node (node (lf 85837127663781805736280084) (lf 1089553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719529) (lf 51133398278171) (lf 8523833435)) (node (node (lf 29139809902627) (lf 14227767313) (lf 29139809902627) (lf 29139809902627)) (lf 8523358271) (lf 1585318752055590944) (lf 1157563659344281792))) (node (node (node (lf 918828892453732484) (lf 3424565) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 138553766936676) (lf 4094009381) (lf 4094009381)) (lf 12175328519691929477186) (lf 68726792478821)) (node (node (lf 30238650343447) (lf 3424613) (lf 30238650343447) (lf 30238650343447)) (lf 3691405347) (lf 14698586323) (lf 1657386792662171696)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 7084382990303170461848) (lf 9224371956382669815962) (lf 1711436586065559612)) (node (node (lf 125905692598437) (lf 100065759117336) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 13134568224772871192612) (lf 3227913)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745419427) (lf 139649252048936) (lf 11745419427) (lf 11745419427)) (lf 9445602264933327044768) (lf 15638241449)) (node (node (lf 1187977) (lf 3473729) (lf 1187977) (lf 1187977)) (lf 3154468903) (lf 6241755205) (lf 130307900350637)) (node (node (lf 10330573015638421438472) (lf 3539313) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103915996881045) (lf 121510599237781) (lf 974931)) (node (node (lf 2214830105) (lf 12214255623) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 121510733455517) (lf 14093884496544902529118))) (node (node (node (lf 1122437) (lf 3277089) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 131953610063926) (lf 92919941079177) (lf 92919941079177)) (lf 15369543875) (lf 16712016041)) (node (node (lf 12013723795) (lf 3244369) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 6376005711) (lf 69826572574827)) (node (node (lf 120407060603027) (lf 3506557) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 1777877) (lf 140754200363224)) (node (node (lf 3422871587) (lf 16912539772) (lf 3422871587) (lf 3422871587)) (lf 139101174472861) (lf 14967070879) (lf 141304359002305))) (node (node (node (lf 6198790635083801870468) (lf 3244331) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361732267) (lf 16644735060) (lf 129204361732267) (lf 129204361732267)) (lf 127557846040712) (lf 138004750246123)) (node (node (lf 99516071190675) (lf 3342685) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 132505178595533) (lf 17114718443)) (node (node (lf 14832345243) (lf 11274616837) (lf 14832345243) (lf 14832345243)) (lf 136901614297257) (lf 104576584816600607743361050) (lf 1007707)) (node (node (lf 55528357437477) (lf 15301640209) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956079) (lf 6778806339) (lf 3219847))) (node (node (node (lf 385055) (lf 3359031) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 138554169589866) (lf 11879686315) (lf 11879686315)) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 10268893331) (lf 3359083) (lf 10268893331) (lf 10268893331)) (lf 12282405043) (lf 1728707) (lf 1657386792527724592)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 4228358171) (lf 8389369947) (lf 141304224768237)) (node (node (lf 8412490009117514285188) (lf 125354526933016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287656606) (lf 128108474179749) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 2040041)) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 14027432139) (lf 132507057823949)) (node (node (lf 7969714099905612644488) (lf 3473779) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846776247694688404) (lf 990910679573217428) (lf 1007667)) (node (node (lf 106113677910173) (lf 14227767303) (lf 106113677910173) (lf 106113677910173)) (lf 8389107741) (lf 139103053717661) (lf 14093884494345342271550))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 116561118134336) (lf 128105521225897) (lf 128105521225897)) (lf 15369609413) (lf 59930565173323)) (node (node (lf 29138736029715) (lf 3375445) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 100949364644900102929465414) (lf 69826572574767)) (node (node (lf 2214830107) (lf 3408255) (lf 2214830107) (lf 2214830107)) (lf 855785096552530070) (lf 1777817) (lf 1153058409375531192)) (node (node (lf 11208532131) (lf 11274616849) (lf 11208532131) (lf 11208532131)) (lf 1135012671898681516) (lf 1144036915530023070) (lf 141304224751857))) (node (node (node (lf 368669) (lf 3522861) (lf 368669) (lf 368669)) (node (lf 128654538801323) (lf 128657491050586) (lf 128654538801323) (lf 128654538801323)) (lf 50033081294923) (lf 1126030764565946538)) (node (node (lf 99516339658901) (lf 3440993) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 1728595) (lf 140203773485231)) (node (node (lf 12684861589) (lf 12214255621) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 138003676373211) (lf 17114816747)) (node (node (lf 88255274378863047984037892) (lf 2031633) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341855) (lf 13060772240729089523746) (lf 3416479))) (node (node (node (lf 1302673) (lf 3506487) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 139654083887216) (lf 11879686309) (lf 11879686309)) (lf 129207314768067) (lf 68727060930637)) (node (node (lf 10671546515) (lf 3506539) (lf 10671546515) (lf 10671546515)) (lf 12282388627) (lf 1744981) (lf 132507057856689)) (node (node (lf 14966595743) (lf 16912523388) (lf 14966595743) (lf 14966595743)) (lf 4228276251) (lf 51133398294557) (lf 139104127525053)) (node (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (lf 1441187619047702576) (lf 127558718357668) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 10920688686960707141640) (lf 16644472884) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 115462278512835) (lf 16175145189)) (node (node (lf 5570207763) (lf 3195211) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 14027432133) (lf 139104127590605)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 14967054487) (lf 13651140118577370775602)) (node (node (lf 864779649745649808) (lf 15301640199) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723839311917) (lf 1826911) (lf 141304358887615))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 8560118009301034123400) (lf 131954281152576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 179225160597510) (lf 61030076801067)) (node (node (lf 46732801122323) (lf 3490133) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446957) (lf 14966972619) (lf 16175194347)) (node (node (lf 2214830101) (lf 3539327) (lf 2214830101) (lf 2214830101)) (lf 106115288719541) (lf 136903762026649) (lf 8389615723)) (node (node (lf 12013854883) (lf 12214255633) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 6376005665) (lf 1157564759124410608))) (node (node (node (lf 1679505) (lf 3260721) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 139652607492186) (lf 7315234859) (lf 7315234859)) (lf 58829979639883) (lf 62129722712165)) (node (node (lf 6641530511650192507012) (lf 3539297) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 434227) (lf 6107586627) (lf 1974385)) (node (node (lf 1302559) (lf 14227767301) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 8191345281055680184474) (lf 2072701)) (node (node (lf 99517413499043) (lf 17046683665) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372703) (lf 59930162274341) (lf 3547567))) (node (node (node (lf 1433759) (lf 3440955) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 1387141674136125460) (lf 48933972254741) (lf 9445818464107210014928)) (node (node (lf 12819095703) (lf 1105937) (lf 12819095703) (lf 12819095703)) (lf 11585104751533024952346) (lf 6241820701) (lf 9445872513899808129212)) (node (node (lf 10846928735012479320070) (lf 105564391079976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 141300197744829) (lf 1949928) (lf 3391763))))) (node (node (node (node (node (lf 548871) (lf 3277077) (lf 548871) (lf 548871)) (node (lf 11745435815) (lf 131952670539816) (lf 11745435815) (lf 11745435815)) (lf 9445602264933595545776) (lf 16175145189)) (node (node (lf 270353) (lf 3375425) (lf 270353) (lf 270353)) (lf 3288719399) (lf 5436448837) (lf 132507057873069)) (node (node (lf 10330573015638421454868) (lf 3457393) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103915996995733) (lf 12544200349672429617172) (lf 9445818463007429755056)) (node (node (lf 2214846489) (lf 11275395112) (lf 2214846489) (lf 2214846489)) (lf 4362575917) (lf 105181121517887267174711324) (lf 69826975227967))) (node (node (node (lf 172037) (lf 3178785) (lf 172037) (lf 172037)) (node (lf 1333091880732491784) (lf 119858981978166) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 55531042086981) (lf 16712081641)) (node (node (lf 10403094675) (lf 3539279) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 8707854109071898132676) (lf 9298240007368015970476)) (node (node (lf 6107127827) (lf 3416479) (lf 6107127827) (lf 6107127827)) (lf 93696104730988573316399126) (lf 14899888278) (lf 8523800631)) (node (node (lf 3422855203) (lf 2031623) (lf 3422855203) (lf 3422855203)) (lf 106115557138589) (lf 8523603999) (lf 1148555359906676926))) (node (node (node (lf 9739988966106397196292) (lf 3522857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7181033515) (lf 125358553464916) (lf 7181033515) (lf 7181033515)) (lf 118761216049288) (lf 109412288176133265261412394)) (node (node (lf 83417800140907063963435012) (lf 3473755) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783081) (lf 7583965263) (lf 16175194287)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 106115288719513) (lf 104576584825608357357961290) (lf 1040507)) (node (node (lf 55528088969251) (lf 14228267092) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211759) (lf 1585318751787155488) (lf 3162371))) (node (node (node (lf 253969) (lf 3473717) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 139653278580836) (lf 7315234853) (lf 7315234853)) (lf 113813212455107) (lf 59930565189709)) (node (node (lf 10256524826167014998022) (lf 3457381) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3691405331) (lf 14295916739) (lf 13577312605488510795824)) (node (node (lf 4228112411) (lf 15301910628) (lf 4228112411) (lf 4228112411)) (lf 9150449853405433495704) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 1603340847750348836) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 1204357) (lf 1204357)) (node (lf 12282290339) (lf 100067638165556) (lf 12282290339) (lf 12282290339)) (lf 9445602263833815416992) (lf 16712081641)) (node (node (lf 1319057) (lf 3506497) (lf 1319057) (lf 1319057)) (lf 4228243499) (lf 7315497029) (lf 139104127639757)) (node (node (lf 101715094462601) (lf 3359091) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163571364) (lf 121510330671253) (lf 974899)) (node (node (lf 4362346525) (lf 12214919222) (lf 4362346525) (lf 4362346525)) (lf 4094074909) (lf 139103053766861) (lf 14093884496544902529086))) (node (node (node (lf 1220741) (lf 3457315) (lf 1220741) (lf 1220741)) (node (lf 97318121824393) (lf 16644489270) (lf 97318121824393) (lf 97318121824393)) (lf 125907840311491) (lf 1925227)) (node (node (lf 12013756563) (lf 3342673) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 7449747535) (lf 62129856929871)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 100617327796375) (lf 16711885013) (lf 140754200363192)) (node (node (lf 6644097059) (lf 17046683655) (lf 6644097059) (lf 6644097059)) (lf 139100905971885) (lf 140202699612367) (lf 141304358969585))) (node (node (node (lf 237585) (lf 3260715) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 1044953874766004360) (lf 131407546245323)) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 16174948559) (lf 16040943823)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 136901614297241) (lf 104576584825607806998102042) (lf 17114833147)) (node (node (lf 55528894308389) (lf 15302008932) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956063) (lf 6778806307) (lf 3227907))) (node (node (node (lf 647199) (lf 3408183) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 139653681234026) (lf 11611234469) (lf 11611234469)) (lf 120410416439491) (lf 68727060930661)) (node (node (lf 100615985504407) (lf 3391851) (lf 100615985504407) (lf 100615985504407)) (lf 12148170915) (lf 1728659) (lf 141303419363565)) (node (node (lf 10805829787) (lf 2031621) (lf 10805829787) (lf 10805829787)) (lf 4094058539) (lf 6241869853) (lf 141304224768221)) (node (node (lf 8412526037914533249156) (lf 128653061865496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019871287591070) (lf 130307497435301) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 125356405981236) (lf 26940786663461) (lf 26940786663461)) (lf 5570650179) (lf 16712016041)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 13758980293) (lf 132507057823917)) (node (node (lf 7969822186296669536392) (lf 3506547) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 972894631594852500) (lf 811091)) (node (node (lf 106113677910169) (lf 14228185172) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 995415378645057692) (lf 115457101795695841518534718))) (node (node (node (lf 73735) (lf 3162407) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 119859653066816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15369674949) (lf 59930565173291)) (node (node (lf 46730922074131) (lf 3391829) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446959) (lf 14027448523) (lf 69826438324303)) (node (node (lf 1946378261) (lf 3441023) (lf 1946378261) (lf 1946378261)) (lf 828762948696850582) (lf 16711884953) (lf 1153058409375531192)) (node (node (lf 11476967587) (lf 11275477032) (lf 11476967587) (lf 11476967587)) (lf 1135012671898681500) (lf 6376104025) (lf 141304224751809))) (node (node (node (lf 630813) (lf 3522863) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (lf 58829040083011) (lf 1126029664986939562)) (node (node (lf 117108525703317) (lf 3473761) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320592) (lf 6107603027) (lf 17114718415)) (node (node (lf 14832345237) (lf 12214902838) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 121510733373595) (lf 17114816731)) (node (node (lf 95119098552483) (lf 2031761) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 1876069) (lf 3449251))) (node (node (node (lf 1302663) (lf 3522871) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 16913465468) (lf 12685025453) (lf 12685025453)) (lf 981897982156300482) (lf 68727060930605)) (node (node (lf 12282159251) (lf 3539307) (lf 12282159251) (lf 12282159251)) (lf 819754100241744018) (lf 51132995625029) (lf 141303419347153)) (node (node (lf 10671579287) (lf 17046683653) (lf 10671579287) (lf 10671579287)) (lf 3422904347) (lf 68725718605901) (lf 1153060609606910172)) (node (node (lf 30239321546787) (lf 139648178307096) (lf 30239321546787) (lf 30239321546787)) (lf 1441187619047702560) (lf 129757741613220) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508196) (lf 138550545711156) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1613893) (lf 132506789388457)) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 14832771277) (lf 139104127590573)) (node (node (lf 2080612379) (lf 3187075) (lf 2080612379) (lf 2080612379)) (lf 11437512784544503578662) (lf 14899937490) (lf 2056403)) (node (node (lf 864779649745617040) (lf 15301927012) (lf 864779649745617040) (lf 864779649745617040)) (lf 68723839311901) (lf 6376087631) (lf 1153061709118554334))) (node (node (node (lf 1122439) (lf 3375401) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034107016) (lf 16644571200) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14564335813) (lf 58830516477995)) (node (node (lf 29139004497941) (lf 3539285) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 16040714443) (lf 132507192090831)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 16711884953) (lf 8389615707)) (node (node (lf 12013887651) (lf 12215001142) (lf 12013887651) (lf 12013887651)) (lf 4362592311) (lf 6241853473) (lf 1157564759124410560))) (node (node (node (lf 1417373) (lf 3309873) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 128658162139236) (lf 3288703013) (lf 3288703013)) (lf 58829979607107) (lf 68727060930667)) (node (node (lf 7822122132367603810436) (lf 3195235) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 6107586579) (lf 62129856946257)) (node (node (lf 2214846491) (lf 14228168788) (lf 2214846491) (lf 2214846491)) (lf 136902151184553) (lf 9224371956933029675162) (lf 68726792364093)) (node (node (lf 125905692565667) (lf 17046839422) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117047) (lf 1603340847750594628) (lf 3383707))) (node (node (node (lf 1695903) (lf 3473723) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 5436448843) (lf 110016824881924623227781164)) (node (node (lf 18143619768341) (lf 3309935) (lf 18143619768341) (lf 18143619768341)) (lf 1387137825643986964) (lf 12544200349672429731908) (lf 9445818464107210014896)) (node (node (lf 14966579351) (lf 1187975) (lf 14966579351) (lf 14966579351)) (lf 11585104750432842235930) (lf 8389369933) (lf 1139548160517701820)) (node (node (lf 96218610196643) (lf 116559507521576) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 15973810342) (lf 3522835))))) (node (node (node (node (node (lf 286739) (lf 3326229) (lf 286739) (lf 286739)) (node (lf 12282306727) (lf 16644374568) (lf 12282306727) (lf 12282306727)) (lf 9445602264933595545760) (lf 16712016101)) (node (node (lf 401425) (lf 3408193) (lf 401425) (lf 401425)) (lf 4228259887) (lf 6241787981) (lf 139104127639781)) (node (node (lf 10330573011789929414664) (lf 3482023) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99517816152213) (lf 121510330785941) (lf 1007735)) (node (node (lf 4362346527) (lf 12080021511) (lf 4362346527) (lf 4362346527)) (lf 4362575901) (lf 121510733455565) (lf 69826975096895))) (node (node (node (lf 303109) (lf 3211553) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 125356540198966) (lf 97318121824421) (lf 97318121824421)) (lf 11953868503918561476612) (lf 136905372803241)) (node (node (lf 12013707411) (lf 3178833) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 10404368998033204142098) (lf 3441021) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107957927) (lf 1777753) (lf 141303956185273)) (node (node (lf 6644080675) (lf 2031751) (lf 6644080675) (lf 6644080675)) (lf 139101174472885) (lf 14967070927) (lf 141304359002361))) (node (node (node (lf 9740061023700435124228) (lf 3162411) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7181000739) (lf 128657088397396) (lf 7181000739) (lf 7181000739)) (lf 127557309071496) (lf 109412288167125515646877738)) (node (node (lf 83418980732527781374738436) (lf 3490139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 7583965261) (lf 140203907735759)) (node (node (lf 10537361557) (lf 10200743941) (lf 10537361557) (lf 10537361557)) (lf 136902151184567) (lf 104576584825608357357961242) (lf 8255266907)) (node (node (lf 55528894275619) (lf 14630469649) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 1585317652275527712) (lf 3187075))) (node (node (node (lf 385041) (lf 3506485) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 131957099724906) (lf 7315365933) (lf 7315365933)) (lf 120410416455883) (lf 59930565189677)) (node (node (lf 10256632915856606773254) (lf 3506533) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 417827) (lf 14295916691) (lf 13577312605488510795824)) (node (node (lf 6375596059) (lf 15704342533) (lf 6375596059) (lf 6375596059)) (lf 9150449853405299277976) (lf 6241869909) (lf 14020088513050138345532)) (node (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (lf 864796144030826654) (lf 130307766132933) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 105565196386356) (lf 12282355879) (lf 12282355879)) (lf 1597507) (lf 1974505)) (node (node (lf 1450129) (lf 3522881) (lf 1450129) (lf 1450129)) (lf 7449468971) (lf 7315628109) (lf 139104127639725)) (node (node (lf 119307817394325) (lf 3391859) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163571348) (lf 990910679573217476) (lf 1007715)) (node (node (lf 4362346521) (lf 12885426183) (lf 4362346521) (lf 4362346521)) (lf 8389107765) (lf 139103053766813) (lf 14093884496544902398014))) (node (node (node (lf 1351813) (lf 3178789) (lf 1351813) (lf 1351813)) (node (lf 101716168335497) (lf 138550679928886) (lf 101716168335497) (lf 101716168335497)) (lf 125908377182403) (lf 61030211084363)) (node (node (lf 7748434236364146507923) (lf 3227987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941189365801) (lf 7449731147) (lf 62129856929839)) (node (node (lf 86871888846994) (lf 3359103) (lf 86871888846994) (lf 86871888846994)) (lf 105015642742935) (lf 14564368537) (lf 140754200232120)) (node (node (lf 6644129827) (lf 17046757502) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 17114587343) (lf 141304358969537))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 129204361715875) (lf 139652204838996) (lf 129204361715875) (lf 129204361715875)) (lf 1663051) (lf 138004616011947)) (node (node (lf 99516339626131) (lf 3375457) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 16174948557) (lf 16040943791)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 122610379350227) (lf 16980599019)) (node (node (lf 55528894341157) (lf 15704342545) (lf 55528894341157) (lf 55528894341157)) (lf 8523341879) (lf 7181459523) (lf 3260675))) (node (node (node (lf 647215) (lf 3424567) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 16644964464) (lf 12684992683) (lf 12684992683)) (lf 129206509461699) (lf 62129722662989)) (node (node (lf 10671562903) (lf 3441003) (lf 10671562903) (lf 10671562903)) (lf 12148170899) (lf 14698569923) (lf 141303419363537)) (node (node (lf 10805829783) (lf 2031749) (lf 10805829783) (lf 10805829783)) (lf 4094058523) (lf 51133398294605) (lf 141304224653533)) (node (node (lf 8412526040113556504708) (lf 131951596797976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019320927797406) (lf 129757943210180) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 128654940913716) (lf 22542605918217) (lf 22542605918217)) (lf 6644392003) (lf 1908905)) (node (node (lf 1812111379) (lf 3211591) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122169894) (lf 14832738507) (lf 139104396091597)) (node (node (lf 7969822190145161576584) (lf 3539315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 990909030104334484) (lf 811059)) (node (node (lf 106113677893785) (lf 14630469639) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 1135028616763637916) (lf 141304358985967))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377247941) (lf 59930564976683)) (node (node (lf 29139004465171) (lf 3424597) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605737) (lf 14966989007) (lf 69826438324271)) (node (node (lf 4093878299) (lf 3473791) (lf 4093878299) (lf 4093878299)) (lf 855785096552431766) (lf 16711885013) (lf 2056315)) (node (node (lf 12013838499) (lf 12080021521) (lf 12013838499) (lf 12013838499)) (lf 1135012671898615964) (lf 6376104017) (lf 141304224686273))) (node (node (node (lf 9887797121271134814212) (lf 3178801) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703019) (lf 16644784218) (lf 3288703019) (lf 3288703019)) (lf 58829979623499) (lf 1126030764498567338)) (node (node (lf 117110136316053) (lf 3490145) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 5704933443) (lf 17114718383)) (node (node (lf 14832607389) (lf 12885426181) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 138003676356763) (lf 16846250203)) (node (node (lf 99517145063587) (lf 16912449553) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 59930162520101) (lf 3482023))) (node (node (node (lf 1433735) (lf 3359035) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 17047683198) (lf 15906250925) (lf 15906250925)) (lf 1053955576194228418) (lf 68726792429645)) (node (node (lf 12282224791) (lf 3309933) (lf 12282224791) (lf 12282224791)) (lf 1482805) (lf 51132995624981) (lf 141303419314385)) (node (node (lf 12819095707) (lf 17046741118) (lf 12819095707) (lf 12819095707)) (lf 11585104751533025017898) (lf 6241820749) (lf 1153060609606910140)) (node (node (lf 30239724216359) (lf 98967321215016) (lf 30239724216359) (lf 30239724216359)) (lf 1441187619047604256) (lf 1062977070777794724) (lf 3260687)))) (node (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920688686960707141640) (lf 139650057355316) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 46734412128323) (lf 16712016101)) (node (node (lf 5570256915) (lf 3342667) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 14832738501) (lf 9298240007368016167116)) (node (node (lf 1946378259) (lf 3219847) (lf 1946378259) (lf 1946378259)) (lf 11437512784544503578646) (lf 122060287918230) (lf 2056371)) (node (node (lf 864779649611399312) (lf 15704342535) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723570810925) (lf 8523604059) (lf 1153061709118554302))) (node (node (node (lf 1237127) (lf 3408169) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (lf 15638143173) (lf 109412288176133265261609034)) (node (node (lf 46731190542357) (lf 3359067) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 16040845519) (lf 132507192090799)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 1794139) (lf 1024123)) (node (node (lf 801734203301724323) (lf 12885426193) (lf 801734203301724323) (lf 801734203301724323)) (lf 4362592303) (lf 1585318752055656528) (lf 1157564759124345024))) (node (node (node (lf 1679517) (lf 3375413) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 131956697071716) (lf 4094042157) (lf 4094042157)) (lf 12175256455500821782594) (lf 62129722712141)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 12470404363979179180050) (lf 62129856716849)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 9224371956933029609626) (lf 1711436586065690716)) (node (node (lf 125906229436579) (lf 92369177608216) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117039) (lf 1603340847750594596) (lf 3178761))) (node (node (node (lf 1695919) (lf 3506491) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 5167996997) (lf 132507057873125)) (node (node (lf 18143619751945) (lf 3375473) (lf 18143619751945) (lf 18143619751945)) (lf 11363464594523139899412) (lf 12544200349672429731860) (lf 8892402629997261095088)) (node (node (lf 14966841503) (lf 10200743943) (lf 14966841503) (lf 14966841503)) (lf 11585104751532353863706) (lf 8389369885) (lf 1153060608667254972)) (node (node (lf 100616656707747) (lf 119858042454056) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744825) (lf 1900710) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 138549740404776) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595480224) (lf 1908965)) (node (node (lf 663569) (lf 3440961) (lf 663569) (lf 663569)) (lf 7449485359) (lf 7315529805) (lf 130307900350669)) (node (node (lf 10330573015638421454856) (lf 3506545) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 101716973625493) (lf 121510599237829) (lf 974947)) (node (node (lf 35736342732825) (lf 12080701492) (lf 35736342732825) (lf 35736342732825)) (lf 8389140541) (lf 139103053766869) (lf 69826438225983))) (node (node (node (lf 565253) (lf 3244321) (lf 565253) (lf 565253)) (node (lf 101716168335525) (lf 128655075131446) (lf 101716168335525) (lf 101716168335525)) (lf 14295802051) (lf 16175145129)) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 5436465227) (lf 1957999)) (node (node (lf 120407194837147) (lf 3473789) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091735) (lf 5973385241) (lf 141303956054201)) (node (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 139101174472877) (lf 17114587355) (lf 141304359002353))) (node (node (node (lf 11342651529) (lf 3195179) (lf 11342651529) (lf 11342651529)) (node (lf 10994736874783114616866) (lf 131955623329876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127557845942408) (lf 109412288176132714901618730)) (node (node (lf 86321931657363) (lf 3539291) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 12396716465226540220432) (lf 140203907735727)) (node (node (lf 12684861595) (lf 10201636888) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 104576584825608357357895706) (lf 1007723)) (node (node (lf 29140078370853) (lf 14630920282) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956087) (lf 7181475939) (lf 3195139))) (node (node (node (lf 647185) (lf 3522869) (lf 647185) (lf 647185)) (node (lf 90673421238059478307651620) (lf 16644915306) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 120410282221763) (lf 68726792478797)) (node (node (lf 87421443301523) (lf 3539301) (lf 87421443301523) (lf 87421443301523)) (lf 417811) (lf 1794259) (lf 1657386792661942320)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 4228358187) (lf 6241869901) (lf 1711436585126035516)) (node (node (lf 6641602578041397330052) (lf 119856968712216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287656622) (lf 130307766132901) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 116560312827956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033730115) (lf 16175145129)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 100344827939109294114947140) (lf 139104396091621)) (node (node (lf 6789122479188201341064) (lf 3424627) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828761849185206420) (lf 8117540287063797563540) (lf 1007699)) (node (node (lf 87045020344130017658339344) (lf 12886007872) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8389107757) (lf 139103053717709) (lf 14093884496544365527102))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 139650191573046) (lf 128104984289445) (lf 128104984289445)) (lf 14295867589) (lf 61030211084331)) (node (node (lf 1220629) (lf 3342675) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 7449862223) (lf 69826572574799)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (lf 855785096552530086) (lf 2040025) (lf 136904768684216)) (node (node (lf 87650737709102135901454371) (lf 10200743953) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 864795044384964764) (lf 17114587295) (lf 141304358904001))) (node (node (node (lf 630801) (lf 3457325) (lf 630801) (lf 630801)) (node (lf 95669055742114) (lf 125358956118106) (lf 95669055742114) (lf 95669055742114)) (lf 43435877294147) (lf 1126030764565946570)) (node (node (lf 117110136283283) (lf 3408225) (lf 117110136283283) (lf 117110136283283)) (lf 7084346957107568115856) (lf 1080978823360118928) (lf 140203773485263)) (node (node (lf 14832378013) (lf 12080685108) (lf 14832378013) (lf 14832378013)) (lf 106115288703129) (lf 122610379350219) (lf 16980599003)) (node (node (lf 88253503491431971867082756) (lf 16107044881) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341871) (lf 7181459491) (lf 3326211))) (node (node (node (lf 9961593105864873607174) (lf 3473719) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 138554572243056) (lf 15906218155) (lf 15906218155)) (lf 129207314800843) (lf 62129722662957)) (node (node (lf 12282175639) (lf 3457387) (lf 12282175639) (lf 12282175639)) (lf 12282388643) (lf 14698569875) (lf 141303419347177)) (node (node (lf 12819112095) (lf 16912449541) (lf 12819112095) (lf 12819112095)) (lf 4093992987) (lf 68725718605909) (lf 141304224522429)) (node (node (lf 8412526040113757855876) (lf 16644243480) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1581121) (lf 129757943210148) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 131953475846196) (lf 26940786647049) (lf 26940786647049)) (lf 13624713411) (lf 136905372803301)) (node (node (lf 3422724115) (lf 3162443) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 15906480331) (lf 139104396091565)) (node (node (lf 7969822190145161560200) (lf 3252619) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307581975) (lf 990910679573102740) (lf 679987)) (node (node (lf 725166411895472272) (lf 14630838362) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723839311925) (lf 1135028616360984732) (lf 141304358887647))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 8560118005452542083208) (lf 128655746220096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670172895966150788) (lf 61030076801099)) (node (node (lf 46731190509587) (lf 3473749) (lf 46731190509587) (lf 46731190509587)) (lf 62125695672361) (lf 16040730831) (lf 13503521126143666798638)) (node (node (lf 6241361947) (lf 3506559) (lf 6241361947) (lf 6241361947)) (lf 855784546461073558) (lf 14564368537) (lf 8523849851)) (node (node (lf 11476983971) (lf 12080783412) (lf 11476983971) (lf 11476983971)) (lf 1135011022027194524) (lf 6376103969) (lf 141303956250817))) (node (node (node (lf 1417361) (lf 3211569) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 138553095848026) (lf 3020251173) (lf 3020251173)) (lf 58829174300739) (lf 1941613)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 5704933395) (lf 9372026984762365821102)) (node (node (lf 8117414157133615939732) (lf 12885991488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 9224371956933029675210) (lf 1144052860663447770)) (node (node (lf 125905424130211) (lf 16912621692) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372719) (lf 55531981545509) (lf 3514795))) (node (node (node (lf 1695879) (lf 3391803) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 139654889193596) (lf 12684992677) (lf 12684992677)) (lf 1053962173398221003) (lf 68726792429613)) (node (node (lf 6715326495144419672198) (lf 3342701) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387141674136125476) (lf 46734814781461) (lf 141303419314353)) (node (node (lf 14966579355) (lf 139271) (lf 14966579355) (lf 14966579355)) (lf 11585104751533025017882) (lf 8389369941) (lf 1153060609606779068)) (node (node (lf 10846892702916925472774) (lf 100066832859176) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1441187618913386528) (lf 16040927399) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 1333088032240467976) (lf 105565330604086) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 55530505150531) (lf 136904835899561)) (node (node (lf 82814444134824463330082835) (lf 3391821) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 15906480325) (lf 9298240007368016167084)) (node (node (lf 6107144219) (lf 3375485) (lf 6107144219) (lf 6107144219)) (lf 11437512780695877238806) (lf 14497235094) (lf 1728691)) (node (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 6376087583) (lf 1153061709118423230))) (node (node (node (lf 1368199) (lf 3424553) (lf 1368199) (lf 1368199)) (node (lf 3020251171) (lf 139650862661696) (lf 3020251171) (lf 3020251171)) (lf 15637979273) (lf 109412288176133265261609002)) (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (lf 91882494649641645491191824) (lf 1712209) (lf 17114734831)) (node (node (lf 6241361941) (lf 1187845) (lf 6241361941) (lf 6241361941)) (lf 136901614297269) (lf 52233044189211) (lf 8523833451)) (node (node (lf 1351717) (lf 12886089792) (lf 1351717) (lf 1351717)) (lf 4362592287) (lf 1585318752055656480) (lf 1157564758855909568))) (node (node (node (lf 1679533) (lf 3391797) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 16644866148) (lf 7315267629) (lf 7315267629)) (lf 12175328513094859710530) (lf 62129722712109)) (node (node (lf 30238247673875) (lf 3391845) (lf 30238247673875) (lf 30238247673875)) (lf 450611) (lf 1745107) (lf 1657386792662171728)) (node (node (lf 6375612447) (lf 14630821978) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 9224362949183415074970) (lf 1711436586065690684)) (node (node (lf 99517413531813) (lf 98966247473176) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 1603336999258325028) (lf 3211529))) (node (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 6241755211) (lf 139104396091627)) (node (node (lf 48930482233365) (lf 3408241) (lf 48930482233365) (lf 48930482233365)) (lf 1387141674136010772) (lf 12544182333624451366932) (lf 9445818464107209818288)) (node (node (lf 8191210140627843104918) (lf 10201653272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 68725718556749) (lf 2089087)) (node (node (lf 11342766243) (lf 125355600674856) (lf 11342766243) (lf 11342766243)) (lf 141300197744801) (lf 15973810342) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p2476230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d12575c3570e5508664b5861104322baa5a2c5250a722d12575cb5f12d508664b5831715d6255438887d5128a0094011802106ae0d2c1af894d12a2252417d885f0fa220f4442821912e61cdc4b787b11732259a5cac5330e592e4e3ae8b6595e6247a5afc7d5128a2c86299872e862f25ac5b287d5128a14cc39687d5128a14cc5af894d004a008c1a5835d06be25444aa894905ae0bec42f87d1107a2d2c3944219804a00843d589670576086418b87a516420fc25b2c96b16ca1f545a7894496cb1f544a2853316be253406e802500460d2c1ae895112aa0b5c17d885d10c221943ed87d30fae24b449288b9004e008c5b28abd0a3a256426884e70a0215944ae4b658b322d8c4b987a50b4e25bc4ae839715d92d8e39183c70f192d7e3ea894516a70d5c5a7c533168f184439747d58faa25aa590c39712dd2c5e2548b6496170d345854add804e008c5ca4adb879a1e32471c38d06ed22ce5c587888fab2b7406e88e30a5e2c5c388870f004600844598109031a255456d88650fae2c8445c87d512b122ce0138023101e1f444598b2116892c5e3878aeb12aa009c0118021031a042440787d1116613fc5a94ad185d61c8249fc8b31246233a471c52f15a11f5649f8027004a008c00f85030ac615dc2b2896f12ba1d3c3bb877306fe0e941d483a70cae253403082ff0d3213fc43189610e261f5447185e0960f21841bb87d310f12b465c98add01ba00940118b0712aa2d8c56f894d12a20b5c5688973162e0c5c17d885f0fa220f45a34ad196c6253456f895105ae009c01280231642256417d88650fae22e456884ff12ba13442d3851c962f2d8c4a68adf12a20b5c013802300421c8c5af8adb12b2217442f88650fb61f443eb892d101e22e40848b170a052c1e5c98add01ba009c0118021164225645a783b9173a25cc0c68109101e1f4445985030aee15944b7895d0e962c1a5cec0dd15ba2e4c1e08b4f96422564013802300420634084880f10221f443e988b3110e140c1f985630aee15941bf8b4f12dd2e562bb850297272b7406e8b9312aa1ecc3db896f12ce14bc5ca4b9b8eaa1c825cac027004a008c56789590aee140c45a88b90fa61f5c49288650eba19ac4b0861d0e5e0d141a88951129a0b5c17d4b938a5e2b7406e8b93172a25625ccc2bb04452e5e19f872e972b009c0118021031a042440787d11166140c2b2895d09ce147a5c9c0dd16412e463488060971f03745674b8d874a1dda421c7d9108520fe48c883e97172bcc46e4b8997021d825c3c4330bd92e1634a870297071a545ae4b81950a21825bfca8511692df646f883c96f716b45bcc6d30f352dde57988cc96eb0094011802102120bfc5b9cb61101d2dc6152807e96df22d42e287d311a12db63e8888507e52dae19f872c96d32d844424b678b862d962558788968f1ca401280210c522d1a5b1c3510e592d86491885e95b700940118adb0e592d7e0128023157a16643968351129a0bec5a4cb4910b9237e49188de96bb1a5c030483b952e20ea409c8d710252b7606e8adc96b718443944b598c461ca256ec52715b92d5e0f88ac4902f246c40b4b558c522bda5a9c9590a562c825a8c78d095e1e2a5a7c95d0e9e1dda5a6c06f024a1fc440cc91d10312d2e012802104460aec305896696931f6c496878c968f087c4a44b4589fe25625a1c2e9067e0cc25a0c3870ec121063ea8840967f16942378560967b1a6c0304b3b8f5a2ce63098b3786b61caa59ac34106692cce35f879c9663163c3b94aef89ce2bba597c92312412cb630285f8965714ac3974b298a561cb2568c02700462b42593c52b164b18143974b2386a21caa590c4df0a3d2c7e2978728963b184c58dc52f15ed2c6654b885c962f16dc3c64b158b3a1e32589c5990a392c46174833906612c3e16f831a961b16a42914b0b859a102a584c6a70bf5219e3ec8866960f169c3cf4b05874e0182581c7d711712c063d9872c95ff238c48288b695d71eb43d98aea95fb0bec57dc8b911ae219257cc92311652bde1aa872e95eb2aac4314af3925e24b2578c91912012bbe2d3852295db15a43b04aeb92e61cdc4b74837922e20da574c7b315cf0d143954ae586ea21d63ed887495c70ce41994ae1804a008c17d4adf868a1cb256ecacf12b12b6e1a882fb12992b662958ad78c0a1ca256ac6850e9a1dd2569c3510f6e1caa568c4d309fd2b3e26f85290a3d2b36174833f06652b2e30685fe95931d2c3d48ac7874a1dd2562c6110bf92b0e40e884b91f2212a560c2d9071a0bda55fc1550b2a12542508652956312545584abd89be14ac28e4abb912e246c4484ab98be217bc24f869300c12ade2e386590c7d2ad60ff86130bf92ace2e386610c7923a649788e89563125c3b94aaf8d8a1e9c3cd4a8b95160022556c0af09f92aae3ea88e29553149428d4aa78fa2217c17c4a998012073454c4aa58b160182551c6510caa09ec24b8060954314c428f4a9f8fe21f2602a87c90fc91f0e3e18008953b11c43294a9b80122a6602a87c312361f8a54bc92f10d12a56346868b00c12a4e23785ab0aad2a4639183cd0f152a3e3358a8d872e1d7a545c06f0f8e24743f84a898fe201ba543c75d150b1f4c4924a83882e193a540c1ff0bf929fe077851e94fb08142fe4a7b81aa144a53cc02b01460514096807100c1) (ReplayFast.packedGroup 6 0x73a0e8c02503a1039601a80e483ef00dc0fb41f9806e07e201cc039087110960138424955f1d2c5574a938eaa2a4a021c0210085131e04384c6808b008402240c38046030a5d8c7510e412ace39b8a8c899f1ce455942d38c3a309a168c02f1761036601e8bbe811f023c267402b8056036206dc02b01b5023604682d0859f0234167419b8116066a024c03b00910676045819c832f022c0cb40f7807a03da107c03f041d07be04682d2805b00b40f741998116066254ec755153910de017843683db00b40f641e9805a07a20f5c02d03d5079e01681e69913124c64443b3805e0eca674c61f0e5d339e023811499cb11bc2ab4ce38cfe1dd2670c46f0d96193a477c90511dd337e579878899b3011c08b48eb85ee218648c88608fe3248c47547e58e6e336c359806f0fe224743f28cd90cd2199c02a4cdd8162040a5aec77516ba1dda340c6810d0601823f7c7ef00dd336e2be839f0ec133663af875d073e0e742bd805499af0a4c148831a99ab0f54669c5a30f19334605d839f05f1333e09f82f88fd7015446587ea999b1c4c2ed4ccb8e72332632d875e998f15a45204903920624144694cc58e6e1d7a3e3c7c70011330e14282830635330605782f8997f011c0874cbd925a1b8265dc73b197315a43ae4cb78a5e1cc265ac5a70f4532ce370875f165e23fa5c8c4310bd91a7e0f880dd06691a4e3498b908d3b1a7402f869e99631ce455b4caf8eaa1942656c205065d32ae16f83cd06ed32a6548878b194f0f0450f4ca584160cda651c05d00b61a82650c4e10b0e1ddc5e283e98aae09ec0a38ab100c10f9e1f4807907cd31066208a90993f06340814c9d8b22163c0304c9b80ba017c1d74c9982fa0faa64bc7ab0e513256187830b02a2036a075c3d901d60cc2649c387146d2436486871883af075c2f74b71807e2dc2648c02b005e144a5b9cb7305f1323e26f8c8d8a561442645c1790a451fbe48d87ee9913105c23a4c87805605445c14c85805600bc28a4c8385b20bda640c7390cc21d7263fc7370eb931f615d86e898f71d745bf84fa916b246445a48e192322382408c919102131e63d6872c98ef0f3418e4b6d878e2db263ac7b716b131c60c682bb07e92db616b8c7117ad24865b6892098e714a46234c71924a21b418e4873911e21ca637c0dd0a4531b639f878a98d702ac0964c698dba0fd2633c01901ee148a632c2e90e41318e273851a98c30b7c5fe4c5f8d921e6a62ec7a70d7e315a4ddc08d01160ee41e689bb0811316e06e8abc98b3248c4908b4098af1d2c3cd4c55920a240a629c1e30c1217c2628c3c10f15313e32c8c068fe71fcc0374c4d8c0617b2625c68f180931265bb85be91ab235c46a4c4789be146a622c7390cb61d72621c73d0ec12f6e39e8bda96831cf45a04c418dbe24b6496892f11f930fe5b28760987b2d943c44c3b965e233a61cc72f068a1ef261bc2d705ed30d61dc86e10d4e1e72619c0cf062130c62958b58917314cc45c4c2f8f6230b63058b1e98571d0c3c44c158e7e3052044c9d3011e0224614c6110a5e1122613c52f0e5d3096293818d0b7d308e05f82fa98430f1c5b1831b126621b648c886c983f03bc08a4c1d87821e3260dc24f0ca9306615d8220982f0aec3704b1996320c7260ac6a90f11304e277812c9167171c32c86a9116617724ddc345137530461bf877a981f0d543954c0d8306170a605c20b0c01302610585fc8fb724b43ed88dd0bb9301e2e385dc962b0f0458a4c058e961e9c3ba4c03878230060c683f2911b1d2c3d387728fb31f644464a85950a23825ffc33f05d20c2a5fec3bb06392fee39c86610aee1d725fcc6570ef52fde39c86610ebd2fd626a84d715352fce2e386630846176a5f8c60b0f621caa434c869125e2032578caf110211f4e18d886d0fa624cc3c54bef8b8e19642ed47c7923a1f1a5f6c18902052a7e54f806e84c3098412d83f697d70b5c18e4be98c8e18fc240845c97cf06141e283f497cb02ec17c4be387020fca5f0c2d907020bda5efc6150bf12f762cc855a8fc71f8c02a4bdb871a1d825ecc0bf09f91f161c6875e8f871f143e14bd7872e1d825eac2d917a702fc17c4a878bb62a1c4704b3f8eaa139c59f4bd1848209142a28543023e048c22d845515352f3e38381cb17922f3657a85dc97970f043c74bc98e1602fc5e3c1cb05f5225e48d88968767105c249843687630ecc02d83b0978b13842ad4b318f6a2f0c582869516612f0e3bb87750b222e0a5e0c7370ec2247c3ed892d15212efe05480f6977b0d041028238960b0ea45824bbb841217f25dcc6c3041217ea5dbcab108e52ed62748bb30bf2148c36186c101ea01fa5d9c01b0bf217f4361820e9763127421b4bad874e1a6434d8bac975f0e9c34b8695175b2a940308bab87521dda1d3c7730eea0e9c5524ba98a5629325d3c74b0e9e29d45d2c59d14a92e8e27385610aae148c053858d02592e860b68179080d2a962c68aa4973f0e941864b9d8d7e17e25aec14f09422d725ccc2cd08052d7e21485f096971d045b14b4583fa0cca42fc6c10bf11f5e0f886008fa3082c199431784ee018210cc31712d61f544a282190e22009401187d70a6622e44a682fb10be1f44396883d06ba0d7c4aa8b4b129122e61ab872c8faf1c443878027004a008c575894d05f621943eb87291172)) (q (ReplayFast.packedGroup 6 0x27741c082d90e5a0d2c1f88c8305f227dc12d8cc3038a0314123884b100536566ca8d8f140936566c98d811b1236526cbc52b0e5136566cb81cb116614a45ad8d9514d9365e6c78a5e9b2b18346bf4d939b1e29d26c8c911122a27cc1a58a2e9b1f14ac5ad4d8d89be14b46c5c0ef0a3936262cc8c729b0f173426c889e9b0b0e0417c4d83990606fc2f74d818c0e35fe6398acf0bf212f40bd85b09afb17c42f6827903cd35ee6a78a3a9af30d0c6bbc0ef066135d61c48d73838e0bda6b8c78d15b60f045168ae7147935be3a686850c9e1dcc3ba8ab11acd35b643c88c117a20dd26b5c78d15b60f045058ae7141935a61e08a329acf05542c94d658fb224e26b1c6170bdd358615d83f08e670d743994d5f926624c449c886110ee1f646aec2f906ee30041f98131012a056c09280c51002206a6adc9310f113566271842d0831355e30185f89aab0ac43734d5392c6272c3c68adb0782289451a83451a7a1cac52d8c150c1629726a8c3d1079e2a7a6a7c96d13a634f45334d4d8c161caa6a5c72d068a0d2c4f14d498a72351e1a5872c9a8b048c54d4d43857629c26a0c5391a7134fe04380830b8534f63a68d330b22163c69dca95160a1dd269cc35d0e5934de43f88e917a218fa69ac7430e922962699c74d0ee61ddc1d48a949a6320243f94d2f95b634b644f89309a57063c3e788289a530b6457c8b61113e0bec64185c90b96030405c83890f861f8c693c575084613ea692c45f0f96226a68cc5c91a3134864be89af1a42279a691c823031d348626985650b7a16fc58b87e91052063c09881390a8a13f468fc8b5118134761e08b491231346e40c8a889a33172c54549198702246268bc743194d34562b48a549a2716b42d780149a2312d42244d0f92d6268c4e88a6d13de16fc2de81890306343626284c3153d342e06b83a3061933d667a89f29a13289c3308a249a0f15a452c4d05886a17ca681c2a3054e06f2104c2090c0134065158adb14e933fe03e84b919fb1954137824e99f718342fc4cf98972106267bc03d0a3d33d656d89e099e706342e04cf18ad22942677c3c1079a287a653c78d15b6329a652cca519db29ac3308a6299d72b6c5148c15144d33560bb812c994b29ac5d78a6298cf19842ed4c2194d6298c51f838717ed2ebe2e385da932f265c532866114b92b6e3918ada935b05ec28f49a989c61c824d2c42708852686186831305d607a24cdc2df0b8e07cc0e18245063e21be0d7886e932f196c3358a5a932725b44e98060931f138421684710a2a193c137855f0d0e29e24c1c97b130619ac2b48a4e92ff1cf44bf875c9317144c0a9850c930f0bb42728720924702242c28922930725ec4bfc75f071a15a4508426984d219424bdc73d17b61d743358a1292f30e3439e866b12762e043af42f385e600f401f8334928f157c4a3896980ba04b24a9c03f0c01251e327826f0d49250e51588c5036e0cba487c1b3121d25064ef834b141524f632885ef0376243a49dc1cb158124be512834b13d1248e2a7858904de018248ec30f061a09dc0f4491b8a6a2d1a48cc2d9122f072c17b491587760fc2489c471083109be327826f0ca924460c683f6921f09ac0f3490d8b82240e48186e8921713a463349058e9e2eba00ec969003923e64ad890a91b7255c48248d792a623e2465c97111b523164b688d6917f25d446548bd929e2312457c947117d22b64b188bc9147252c45748a192be22b2440c943114501fe4a088a0807700a401d4031927a00c200fc01f11010126014804880870204021404581020112021c033008501160198044802b005403f4013802601fa008c01100fd00764d0801c9217264c00e4905931e007247cc98b0039236e4d4801c91af269400e48cb935a0072462c987003922fe4bf801c917b266c00e48af93060072456c9970039228e4bd801c914325e400e407580ea0072039c073003900fe01f801c807700ec00e403180620072440c93b003901de03b801c807b00f400e405591020152004c88100112016440880480df232c03747e991f21fa23e7c8f90f9d1f3647c87cc90b323e442c47fb922e1fea3e5c9170f9520be48b882e9013245c4044801922e20023f0c9170fc1174648e85d09133247444c4847923a211a3ffc91d0ffd211648d88449067246c419482b923220aa44fc9231219123e491848e813f248c04f488f924622fa43bc92310ed2086497882090ff24bc45e4295911e0a52133c88f04cd1fb644787ec90a7223c43f4815911e20523fcc8d70ff1050646b814090a3235c46247f7920a1fda0d7c905035d1c6648a8718909f244c38c482b921e1c62410c90b0e31207e48887188ba3236c2e844dd915e13723fdc8ad09b912c645184b0891f227c24747f99142123a14ac8530529099e42882668fef213c13341af905606ba0a0c82102811fd640f8140813f1fe404f47ed8ff6027a037c7f700dd1fa63fa806e80ab1fb402a47e78fce01523e7c7e900a900263e780088f9b1f3400447cb8f9600225e8c74717a122ce39f88b2976b1c8c6104bb3802a2ed25d1c74f17452d7600a8bb28117022c5ae4c67802a319a5d7c7b5175d2f2e3918cd4977f1d0c5e54a9185de3292075c34301d5038e01a80e2857f021415f42bd810a0af20c7c083031d031601180c488731d0c54841cf804a) (ReplayFast.packedGroup 6 0xbe41f88095024a0a0468d4059855a01643a189db14ee29344dd8a7480b30ab402c83e914e535c60b884069abf0054008803e9abb0be409983769a9f2064423824706f602540924d3b8cfa2f72692c6890be53286219851497bb180c2f74b4988e209bc32a824f12b7083430043e994ea2924502874f0b0e1dcc2708c8507d2256c2cc89d31941270e3428c8892b71e341e08a3b09c2161c64289d31a9e241460a8a6c9193072c2f143e98e9e161c3bb837f09c2321429e89330b06218451d8c8313a62eb40e58a5e80b30ab402c83e8916718146b8458392721f6449888771266218416c83c1070235721f4cd8f149504c602a88c90b05016602c89db1376293202cc74f05b214f402c89c312b627ec4e08991116616642d185a109ce0fa42c58aa51692290c5d6869b14620f041c0813117ba1e2c443888510c221dc17c837706ea02540998b4d851a2d32098c38105b224cc498893910c221dc3ec82f906ee0fc460083f3012a04c415780c510021fca5a4c9c312b622cc2cc84e707d22a942c6858b0e9e2d24443890112662f7432b827b152a2e0c13a8a45148e1aa43c58439182e0ee45108a31068a100a5eec95b13861dd41bf8b0514620f041f882bb185a291a1f4c74f0eee1dcc1f4855a9693072c4ad89c30e9e23844308c8306fe1dd43bb86570b1a2a546038a449167256c4e1874f05b214f44598a43175a28c41e083811abe1e32459c95b13861d3c0e58d1d1462241452388b3148a34cc2c5858d1a7524be54a877480b31d3c16c84e10b0e1ddc3b9827b13760164647892f14f22f72558c4b9191126ee3a785870eee1dcc13d84e1190a32844dd815100c22ac42af80a319a926ee2708587191924be13d837f190a14ac647850d015e054424f83af00c20be44dd8b48855b34d449782ad143a27d450c8dab141e28446928d7b142536ae2928b5a9a4b16744da8985129a349416f8a0b1b5a1e341e08daa9b5b0b9c172856509a624cc4988935126e22d444788d509f615142a185bd0842108c1b9811f06da129c3e188a50fc6131c0e4866f056e1fda692c59d130a2534692878d15b60f045058dab9b262832692c56509a624cc4988937116a20ac44788d509f617242e585c70a8a150c2de84230246129c6924da98d7217e26d3c6a90871368e4298938855b24bc1568a591b4629d2694c1cb1a51368e526856509a628246d18d7b14c536962b284d305b2149c57e8bd90382071c4588af910fe208446785450a8616f408f8123082a11ec54d4da385b2072c57e89f30a661ca4396834b06ba28bc51f83bb12320e045b0888507e2258e15d860b14e10ab64978d35055a258a6d0c5790aea1f226bac2d91ae933d617d8b958e2613dc2ef42ad9a6a0ab45258a5714e6167467a878d15b60f046cc8a2d147a27c41a28b9499eb16742b284d312de269c16c8933126224dc49c88b51056223c46a87d917b2150c2a289f1023e048c09085331b0229843948cc30c2e0f041c083f1057629ba156cd35055a33d42ce89cb14a9367e2cc8d9a9b3b14cc56b4d9b8a5e146a6cac1c1038e2fd267acd350f1a2b6c1e08cf514aa288c6c98a329adf0bec57d850299eb34d43c683c1077233d45248d01147636644f78d2181de0d0c198871f154133d669a87890d4e1e341e083cf07a20b646ca84d30aca33d46cc8cc30a4a14cc4f48d211ade234446789eb1056223c31b85429b33159426982d9017e2f6445888bb10fe219c2a2836905f133d60e5852f0e5a2bf46a58cf506ba345a57ec0bf15fa2f626cac78d07822b6c5188a211b270d14297872c855b24dc46a8931111e24cc45a82d9139629244b589a313a2295426985650b3a20ac5ec85450a86047c0918121089a360452f826714ce1d346b786850eea1dcc329815504da0a8c2c9824f093a06cc2f94267882a24c4447893917a2173c22a84590c621f1c3e187e315120e240e382ad04cd360620a8d1d0b8e172c3e38009104a22740c785c108f6129c22f4d7b8a5e2b5a6a9c4d509ae1f0a69cc5331a71330e394872d18b60d7430289e898b7181451a49cb8a5e2d6a4b1ca07140a27f42ce89fb0aca134c4c0894913620b644b18a01139627e462d88b110fe2bcc41085450a861e343c48123024210541e786a7095a35bc3f989ff0b961f2a62dcc5b0e5a0d744ee8bd98a4e2f6262dc5250a6613f405f89dc939716744c0894905b20f041c0878d126624c449c886d105621dc44787d906ee0dd42a18c01024604840d6841513ba1f1c29988070e5a038c4e3c34b063a27da4b1c981129226c416c8963126624c44158877111e361c2e78bd10a8a150c08f81230242115422c87cb0fce1fcc1c483cf06e9258e60a878d15b6280c1e089f70c162b9c4fc495f8b32316a497c92f1b1e28624a5c4db0f9524be6c98d811b2a252c69a895f14c2272c4b18a4f14be296c2ce852b1aa61cb469e8933127228d4430886d0fb20f041c08c0107e2320c49789b384262c3a4afc9b305b216642ce895f138e295c52a8a510a561cb455e8d3d01ba28cc1e08919070221745b08a97110a0c746008a230696279a4d9c9b31b1e29ca4d9cd351a3a363c6bd494b9b2a0b646c98d8109e234d450389ff1366252c4fe8a010b3a34f44fc83c107021e3449989311272218443688770fb20ddc1ba8c01023e048c4ee852d140a))) (q (q (ReplayFast.packedGroup 6 0x27826e8cdd1137a263434f4dd19a7237264d7897d0d3d364e299873093b71de450244ab8b7e1e242de81810956101420487ef04e6208c1db812f031d22ce2cc8dd08ef315dc5ed892911aa247c579892510c222d41e783cd07a20b641c68c83137635d457082f9038202e405f89a313a228ac4f787790d3f0ab420ec5a11b910ab63f782ad1511014e02989cb14310ab63f1841d0f8d01662e585c90f8d014e16c82ad00b2014c5038a7713b627c434f8a3d0782351a34fca73017e1d0c4b789d5134e0b6434f82f910ba219443a8af31606364c0e581c1038e298445985a30b42373454483cf06ea0a343c54dcd9b422f646e3c4d509ae1f1a6c9c0bf05b214f4539869f05f22194409885d15e621d4293874313aa269c6c9837706ea1e343c58165051a16642d084e7151220646dd810301ba14bc28e4dbb82ca06242db812509ae2bf2072c09b01c9364e1e68d9314591a7e34f81cb1af6298234fc0bf05b20bec4328813160621745798a9710c621041c4838b06fe149c3a1896f13aa269c34f878d0f16168c2d08d93145a0c7418d8cd701be07cc6a1c7ef15121fcc3e587e31b42107234fc3b9079a28b41a28403080a0aac0c0821b0d3e040a694c5fb175b06dc12749db8e86281c16c8a7313b628f41e08b13123236745304b1390ba2d84579878d0b32139c299851d12c603bc51649db9a7229ca4b1c86b12620c743c680dd1625014e02c82d9055a1d3c029870f0e861d1c4ba89db141229ac4b189f3017e2eb44328b61160622145ec8563074e1ddc3b98a3f06fe19fc6a18910975b0be417d837f03962b5453149638e8636d453a43a79b762a541d3405380a6282453a82d91a52258c4f98bad147e351e1c08dac92c7282453a8d39147e0e046ce85330e52298c396891916c222144b18d909a6728fc1dd8a2e9a53282453a82d9175a28fc1c083bb145e34a44f980bf05f22d844428911057630b45384d298a66351a5d6c9db12ea1d3c5d68dbb1a720e9c53189f30cae2a540e580bf14d60bec2e38bcc99eb0bbc17888be932703bc55048a589ce082c29185a51abd1de629284e714fd014e4e58dc700a62812148c081010a088a029c29107720f441e683cf1456014c292852709ce29fc4f7405393a625b46ee8cf51a521e2402986af120a29b2029cddd19ea34a43c48ddb13a2268c29e87ef0ef2218c42e886510822c0c40988d510ea27444d18a89103201bc47d88390fde208c3f9896b05b234cc029805107121adc26a84d7024a1f2c36ec23f06f51ade41085c70b9607e435b82b70435014e3f788a50fba2a246d08dd5132616f40298043098e1b741114d3393a625b41f780c1017e063c2df856309ea208469985c714cd1de63bc8a2a9a5328ac6ed89d11346274c4b6896b0e9e0b642cc85a10fde01bc41c84e70ef2218c42e8865108221d458188131ba227bc4c9825307122a942ad811906f609545f6c23f172b07e410d4993817e1fcc4048a891b42375457e818909ae0394081477993a2274c4b6896b05b226ec6ba8c8305f61f8c1bf80bf08f227bc1a18405080606544c98275074d0a4616c82910a4a149c27389ef0ef21e342cc851a8ef31494499886d0a3e03740778713863a28aa148cddd19ea1e343c585990b42168c27389d312da1d3c16c8779172a217443a829104a60e2455283770232156a148cddb172a218c4328b031026217443a8a9709ce27444d1896b05b214f4694851b0a4613f429880dd0e26135426b89ef17da37541468291035e3762694c9d1134602e405f8d2913dd2e5627389d113460b6417d80b9017e27bc5ca886b1a5334c46e64b959bb627444d1896b11be2e54694477993a2268c4b5874f05b2158c2bc85750ab604643bc885d10ea0ddc1be8389051a2a7a3bcc56313a2268c4b58d75190636841bf8a890ef21ad43588a670cfe29b267acddb13a2268c4b582d9126624c4470886119ea34a26eec1cb1bb537663e687cb103a1fcc0928dd89bb71d3c4b689d3175a297a6ecc28d06f937563f78a890fc6368421185029b8f272c6e38a3a9b9f14c428e441d89aa107427d4dcd9b9e28aa6e3c53d139628146e685a30b420f046e3878b1bb216646ea4dd985b20e046d68dd385b2268c4e88dd310ba2a5c43a831d1baf34c404d83769ba70b644dd82f90172268c4e88d311ba621aa698c31d19ae34c40714dd585b20f041c08dad13de37445154dd390ee0ddc5a683749ba3139c6e7c0ef0a45373629e8dc70f1a372e1e08a3a9b932c5c2de4dc7947624cc4308d7513760b6457089390fb224c443b83c10702113c1f8837706ea320c17c82af034202e409289a31b8b206c40e87cb109636bc12343a78e9e0e9a6e1cd3913d537063028ae69b7f255c5c18a951b7d2b0e0928ac3048d36fe51b86a9147136f61ae834513c136ee3a7858d175536e60b0831c9b6f278c2998d4a998714946614db58a762d6a6d9c6e10dbe0ac46864db1839617726d7c4d50b9a20aa6d6c0bf180236ae5b482f89a372a5442cc24b195d01b61e0806d0f19113e1c0818507e501b64998861137624e43ec893110ee0b641e0838107d20fc41bb837519060be403680950342049440d881d105e1f2c42c87cf03a2108415e8575089e19b4262848e93770b641c580c105f10fa649c87d9126221dc499886105b20f041c0837706ea) (ReplayFast.packedGroup 6 0xf041e68db68043149429e8879124a24cc7008bdb10ba21942b185b30b76204c42d80210ba200d4019899118620402010c02300421f5408045d18f120f041e6853d0ba21abc41cc8390e5a0d146168a3890b70f0442d8e1512b1216e1e683c11be21e2429e85d10d5e352c41ccb59145106ae1e083cd035626f44e089b90fc30d1459441ab87820f341dc853d0356204441f87e101fa00d40198037131a2624083834503021024155822081fb0e3416c886105f202c46688c83038235d4570883f079e0f445b38927123e24a4477887515e62354229878901fa37d43f1837b108a382c3f740fd87820f3c1e683d10af610742df85bd00de03f4686883910b63822229c3cf07a20b641c685a10f0e1fcc54487cb0f92353c22986670b9a18f25b3c38d05b2218417c80af12760f041e68bdb0ac6323c412ca211462290c1a282d28fc321841c682d905f20f041e6853d104a24a446a8df10fc215f409c85bf0b3238442958db68fc3209449488d5123e2bcc4308d7505b22b841e083cf079a0f443f085a1083a2c5c2bd8d2b0b851f861c688611906070416c8d7515c220fc3f4806f0fe62a24414883910b61f843e4818f0af6171468682bf0086381a412c38d10c2320c0e082d905f235d457083c1079e0f445ed8cdb0ebe15ec6fa87e30f921f3c42288251006063c062800101321fbc41585a10c660dec43e885311aa24e45b346338c66091a0d5c53d10f224944998bdb0ac63804431885d10ca2aac42088131b8606ac01a803313220414618c0af191d06ae6188bdb0af60e343af8cdb0a7a202c0d54c31804600843ea810483571e241c6875f17b615ec2b18cdb079e0f341e8853d0fca17443578df309c206ac6188a2883570f041e783cd035619dc709c52b1b2e1cb41a28c5a83571f8c3f5883310b623d415f8679039614ac286841b043606ac2ef45d1879e0f443f48a89103a17426f9c6a70d5e291c66ec60b0bf1202e1e783cd07a20b642d085b70fd22a245ba881d10161f2412c837b024a039466e4dc38782370c6f8c98d132235044be4dc38a7a380442e892517b615ec2b1838d0ebe336c499887907820f3c1e88df31b8637c43c48e130ba238564a28d4112a917465ed857b071a1d7c66d83cf07a20b643e487e504b219dc1bd8125013a0014003c0070ba22082709c3c1146234e44f24dc387820f3c1e683d105b20e342cc85a11512384470987c904b219a41bd8119178a1d546e18a369c27251469c89549c2328846f389e49c0324945ed8563071a0b6457082f91c0237de0578c8f132132864e8838d05b237dc492886105f202bc49d892911aa247c5798875124e23bc41f8e0f194117d621985f49c1f14945248a5f09c2383621985129c171acc1234e058fd22a244018d4f018a026404a882b0c720dea650c38d05b20be41e68a2b194215f4668813913de22cc2df4ca194920e3464181c105b20be46ba8ae10a7a38142b18ca09c0b0f3451589a307820f3c1e882d9071a10743f4806f0fe62a24414883910b61f246a786671c0a16fc60a818f01fa382615f8e0783f20882702c9a30b321e1c6c689ef01621f2c2e684530c7937de5ed856313a237dc4308ca09c0713842884ca185b20e3417c80af1276292452f84e1194137de4b589a30a7a38044318841126621e41c6875f0cae2f6c2bd856319b60f3c1e683d1149225b451584e11c061e2435387e514ce1d546fb82530cee297c4c78721195e0bbc1788075049d37de49987890d4e21e432b83c1079e0f341e8853d05b232bc11e8df706f5380e1e783d105b20e342cc85a115121f2412c866906f6299c08c875517893806499887917b615ec66d83cf07a20b641c68c831aea37d40e087c90fd60dec544884d0b42091c3f287889bff10cc2864dfd990635d46fdc1c1153537e6216850c835706ac0fc4df78f921fac3e7883510ae2a2447a881d0d5e049415f8679000a072c5ca4df585b235d417c87cf012a20740924df1926623444128df1151137ce49988d1103a205c3f488230b4237c658b818f0b85276e02989db141237be2bb8bdb124a218416c838d05f224ec53a80bf14c62b766ce89f293b7014c39e89db15b937b616c8925123e2184415887506ee0dd40d68639048e01440e3812501720bf26e4c2d9071a1fa43f7881d1b922f6c3af857f0b021f8c6f5cd7504b22b96572885c9b930b64492891f10c221d46f0837695bb0b641c6857717b6247c43a8af306ee0dd43c5878d051a16646f28add0a4a318a56ec57717b6247c579878d0b42168c3c5838d05b221d41ba828d06ee24a446a892510c222d4597853d15ba37446e489b113021fa4544881d024a030417e84fd0342371a6f4c0c105f9379e27385331b15372645a8dd10f1a168c2cc878b051a218429e82d9190626ec6ba82f91bc2070405f881b103a372442584e70a66091c4b1851d1b5e03bc4c487ca9bcb16842d1857717b62494430853d071a268c4e88de3951220646f0c2d913760be405c81249bbf0bf427e8ddd8382371a6e8c4d7017213f24edc0530e7a37444ed4ddb8c461cc26e8c38d0aee2f6c49288611ba20f044fc82d905f202fc69c89dc9ba315dc5ed892911aa247c579892510c222d41e083cf079a0f4416c838d15c2320c4dd8d7505f2070405c80bf1ba214946dbcdd91a7236dc6774dd99a96)) (q (ReplayFast.packedGroup 6 0x37bc5268d0717b62494430893b14c62b6453a47d58b3218e22e8c4df14fd12ae2bb8cc681fb000c16c8053071a1cf407e89b1129226044fe85690b3a352c5ed83d1079a0f3c1e08925123e27dc4fc886110fe2bcc64182f90f1228141a280ff165227ea07fc4d3017220ac2a181a5163103f600180530e7a03f45ba8d4b12ba26544e28a5501fe21744338af3125636dc3c640ff9a9627144ca895d16ea25dc16c838d190635d449d81c1149e36744f38dc30f1a24cc4988b2f10ee25fc5ed800106ee0dd424684d10fd637d4415884d00d218ca07ec977079a0f0425580fd10ce24ac5ed856914461f8451940fd92ee12ac1e083cf079a0f4416c838d15c2320c6ba82f91276070407e85690b3a2f6c48f892910fe2bcc46a8cc319a202c4691852501fe17442e080870fa9348e2ce8d3f0c6e384c4c44cc397b624a446a891f15e624ec2788df1198604e669f841d0b7e1fbc09c8d2281fb0f041e684f1132a27145118a331c0235241a289e70e5a149407e44ab87820f3c1e683d1077225dc16c838d0eb229542b48bdb124a247c494886110fe2bcc46a8ae1190635d417c893b038202bc4d189d114be12ac6ecccd10162372631b85251abb10cc4a1c4df0a2518de2ce841d0b7a2a243e487c708f613642a144ab947628ac4e889a30b3a1e2435389ef068612ac2928e0d09a21c6c38f84e509c6150c4158943089a18dc32a8a6692ef0b641c689771a9625744ca89c5148215dc5ed891f10ea2bcc1ba878b0f1a2d4414685a31b91352e2b4859d17b62d943c64b738aee2f6c48f8af3174a1e324bbc3cd07822d9c4bb8a41144228c42b48bdb124a21846f5497787820f3c1e683d105b20e342bb8bdb124a247c494886110fe2bcc46a8ae1190626ec6ba82f91276070405c80bf16e6167426987890a8620ac2568637082a25dc23d8d4b0b7a14946ec497788be227402a89770011352e027847b0b82063c41187ef13122664618c34b05a52dce05f80b90aee2f6c49488d5123e2bcc49288b507820f3c1e88995138a330c34f4b6794920f3c1e882d9071a15dc5ed8925123e29544b589a313a2218443f8af30b3a134c64182f90f12150c41581c101722c66256841515152a9e0b0809b0249276e1c682d910970be40578bdb0ac6323a001c9db000629d45d48b5a8ff730c417c402182c637d2001c9db0a7a014c39e8021000627ec4a489b105b20e345ba87fb0f1a24cc4988861165e21dc64182f917b60ddc1ba8257034202542bd87e70fd61f3c417884d103a07440928bf7103701a412347fb8b32281431cc52b188d000e39e80028b6f0bf404a80c48433004c4624101945604044f7400396ce138429e82d9071a2dd43898001124a247c430887515e62b846418d7505f224ec1bb83750f161e340e08095051a168c092881b103a200442580c5048e18e441587fb0006370c56c89c880032dd416c838d17b61d7c2b1857b1a9600043c68933126224dc430887711aa2b8464182f906ee0dd40e080af0a22149469f87c90fd637d4453884d00d201ac0ad82470cb63822000cbdb0ac60b641c685b7043200044dc852b191e258c0578aa6843308645708b1912a100062d1838d0ebe352c5ed857b16ea0b646db87cf000200d44c4881d063a0494435894590ee0dda2dbcbdb0b6e16cc2cc856305b20e344a28d5d010236346478abd135e02bc06e8b73020d35765ed85b70b66168c2cc838d0ebe352c2bd8b7505b236dc3e78001006a00cc40e8d8d024a25f41bb8107102221e25bac2d9071a3572389c53d05b20e345ba8e0b0a7a0b641c68bdb0af62744703878d126624c4430886d10ee2b841bb8df502c21c4a703c96b1c0d2dd629e82d9071a2dd4705c925123e218443a8af315c2320c6ba82f906ee0dd43c5878d0382025414685a3024a206c40e880110960314123863910561fec00189d11b852dd629e82d9071a2f6c3af857b1a9627445ba878d126624c449b886110ee23545708c8305f224ec1bb83750f921f8c0e080af1bea229c422806900d6056c123865b1c1e382626385c296eb2f6c1c685990b6616dc703894596ea36344a24e07934636da5b3ca4905b20e345b38a211c0a357666d8925123e218443a8d5c9c0b27044ac853d05b20e34702878d126624c4430886d165e21dc18e8bdb06ee05842bd8df49c0b26444e089590a7a0b646db8dc3165e27946f9c4e70a66258a5b3c9911382256429e82d916ce33446e1878d1266160c4308a311bd724ec1a28a430c3a1caa668ccdb170233426e1c5a10b460b641c68db7124a247c430887515e60be41bb83750f1602c45a64db78b42168c16c838d17b61d7c2bd8d4b0f921fac54488f51b6e1e2c499893110c221dc6fa83769b6f0b641c686b5051a1ac41ba867910f2218449d4d4b85b237aa5b3c9e5062a14f470885991a721e342c18a308043276c1e683c1004227ec4fb89f90fc2281256fc92911aa16fa010c9db00a61cf4010485b815e0bf241cc61715cd06ae3f48e051006001406241018b323632010c3c1079a32840d58525004226f456f89b8804332840d5852507820f3c1e683d10a7a0b641c6802110c22b846418d7505f224ec0e080af0202334407f80b1104a1384288856317b6249c48f892911de21d446a85d108a617043eacd0d107117464c6898913320d1459341018a4a) (ReplayFast.packedGroup 6 0x28ec3da8a6d182a1abc5338a890fe601bc40c8da1106e23ec1c481c7056e35d4431885d108221d411f837b024a00145ca423f934625ac353823d047e32bc6e386850d6e297a22bc38b199d0dc60c78d0d0b8501460288a0480a73684544405180a2014c52440e5891a1f22029c9d10b42168c2cc85630a7a1d0c16c8a7312d6268c3a784e70ab60464029878b0d3e28ec3da8a6d0d622a246d08389160e35d2029c9a312d615d42bc85b30b6a16843a187871306372c6d087b5071235d4536886310ba219415b8c5510ea204c40586e480a3292429e805313a216842d1874314e625ac4d18a2b079a10e46e98381071228ec6d087b515121ac453640078e86000c0288d01140a039452485a10b460b6429380bf091629cc4b589a314560f3421c869f14761ed453686b1000e115c54440e5949227442d085a30b3214f43a182d914e625ac4d18a2b079a10e46e984e707020e2c1c48a3b0f6a29b435887ef1a1a208c0c78aa90b8a234445a886d1ba234c2028c53d00060dc40728a0514921d0c3c683c1079e0f443c482d90a4e02fc2458a7312d6268c51d87b514da1abc4c188190eb60e240e38d7515fa217426b8dc710ea08fc1bd805102491d6e4d1896b0a4e02fc24580f91a1e234445a88611b9a070417d40e5940a039452446dd85b20e2c5f240e58b42168c3a182d90a4e02fc24580e50f1629cc4b589a30d3e28ec3da8a6d0d62001c45a88611ba235d44dd82fb03820ab234fc2d91a8d001e3a185990a4e02fc245896b12da274c4d1887909ce168c2d08a890d3e1a9c16c86a914ce001c097838b152a03ec1ba400794ce268c29380bf09162a2440c88d110f225ac29e82d91a1a171400382fb1b7621941be8b03047a3754657868514bd001e423881905b2072c0e082471b8e37341be88b1000e0492245c087010602042e2810910222342072c3c1017e168416c8a7312d6268c51d89830f6a29b40728457916a21845ec8ddd05f503962d085a3079e268c3f98809017e149c18a8457071606244dd87f510ca0394409810288af1d0c2cc85a30b420f3c4b5896d13a6268c4c184e710f21a7c48088d10f0e02fc29382d908ae203c245469f8e9e0b641298389038e2a9457e855b1b8e046436e448b89ce268c4b580bf0a4e1f24686852301ba04143738db3042e122c6b744578e860b6457c8b611ba235d417d81c10d3d0dc602987430f1a0f041dc896d13a627bc51d8343058b139c0778335041a2c3445240fb847a32ba029c8b313dd000e029873d0006287407d8a0f058a28442b48a1906e222f44984371942216741b842c58006014c39e8a1d01f6283c4da8985129a27d429e82c50fc224cc498893910da2cbc43b87f1117a15ec2be897714160b7c1e682590f921f8c40b884512fe0c7458780e101be2a9c0f981f506ee0df43e18a890eb6091c2e686b308ae18f24bfc57d0af625fc4ef4259871e1d7c12c837492ff0f3416f89b5129a365c69c897f141a1f8c1c3831d102e2a9c65549778fb2283c6a489df12ee2ca24dbc6b11aa9260e1e883cf151125fe1c7875f0cee19cc5098617142d25de1a28369141922f6597852b1b2e2d64302897b142d1f8600180530e7a287407d8a0f058a1f541b8cadb0f1a282c1e087e114190db616f8c7686d30f0445342c58006286207dc9b5129a15dc07d8a110b3a134c50c82c5126624c449b8b2f111e23544bf8761168215142a1826509020e44090836d00aa1f3c415889d10521054318845f094e16f42e08527031d0b1650884d30b3a15dc4da8985129a2b6c3c6878914160ee41e883cf078228346e08a1306e225fc3b082c504ca330c1c8836913be1f242a28527151221fc466841c86e3249448f887f0a8a150c0918371095a346441542c5868a26d44c2894d12fe1d844c1826519860dfc1c88a17080a100c3e482c503262a2425288bc927b16646f347f789ce264a07dca190fee03ec48f8af31a461e32453c3871801121e2738de70a66282c16f896281f727d450c87f70aee26d44c2894d0ec21d741bf838f072225dc293893d0f1a24cc49b88b510da23542df85bd090e1f8c4538a0b05be0c7458780fb03e6354c27e48a7929a26d42bb85bd090e1f2445385bf03022d045068345080a0f5c1ec88bd094a37044bd84c6917b26dc0088015002622f249ec9f5143225dc29385770ec20e441c7875d0fee26d44c2894d0b4616845f68a0b05be24f43c58933116a21b418e8b0f01be07cc0fa82ac927b139c2d085a30cae26d44c2894d0d4e2c6454487c90cea19c43338a13142e285430b8755127a1c825f6c577168228341a282d312f6353450b4b198d4e1ac466e8a1692ef277c2bb8b411a7228323fbc577136a26144fa83b907a20f341e783c1141628341a28b19124a249c48f8929107e2bcc46a89770a4e10743f988371a4616fc0c0840508120dfc1558d290fee370450947f7839219dc5f687f69a5315dc29385bf031216f44c289b5129a343450b86231ad5348e2cc8cc789ce366a58cc3c1141a0f345058345079e0f441dc8577136a26144a687610eba0dfc1c783910cae101420181811632149c66187c9151216842df88cd15e61e2435386b30d5e285450b860b0eaa194416582c51a51330e33a8671142620e450b4b19878225de5068d3913bd03f65878a0a8007014c00180fd1412)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c16c8a47133e259c51c83c10702113c1f882f919060ddc1ba8d75055e02540e08dc51bc125c669187430f1a329c1dc83c112ae26fc4b889e293af0b644e98933127221843ec86dd116628c405f886115c226344de88b50a4e0bec27f841b039628d40df8c5b0be1274e3a18d2313871e244c7c6a7064b18442fc405780ae0c924a3c87f1199232e36e8d750f91211e1e087fd87023582256c0c50ffa21143e18d87048d11e63a18a53162a28e2192c0070c2235fa179c7250bf60c9410587211352139401f4057800e13c429e82f300ae12b449985c310da28f416c880908f228b2404c345123512b63a180718a561e342cc8c4680af0bcc270853d000e13c43a182d900061ecc3d8874f0b0e015c3c58933126a170c430886d18aa28e403889e30a72144428680af095a287c18d82fb05f2084c1bf8bf90dc112b629c834b128e1cba038c2d90a5603e42c3874f09c214442868071015e202c17d82f90abe072c1bf84b9146a270c3bd40578b0e1d3c00180070f66138429e84f10e860b6435384ad00ae24cc2e18861137e278c29c8511015e034c17c8dbf1821015e2708587190a1d3c3c685990a56155c5e285110a1a124c20b880b01a6032c53c812d00ae01ec0398d1b191112b600180070f621ecc07c8809095a0d8448d48098b0e1d3c29e84f10e86170c404878d023216645e244ad908e28e2162c9e3137e255c16242f38006001c179893518aa24cc43083c1079a232c51e84ad1235232e1e083d109c20b643d987b10e9e161c6778a391196278c29c834b0a22143439780af128f0be417d837f03961dec2f28a34919713842c3898d137a1d3c6ba82d915c203e436e88471b66195c3bd837f05f202bc64648bd8a6a37fa423c5870e9e138435488bc85e70f041e683b90e86251c17985990f0e211c3d98a2d1bce27c2423c74313c6363465442f389c21e2446586a70a7232444c789d7147a28b43db835d108e29bc2c28589182a018453487550e4209bc17882ef08e20bca4c7c4e10a7232443d98ca7137e25c61a582c4928f0f041e6874301f21f54465c4e10f121a9c4a38585011216242c38971147a28b403087b714de305453487550e4209bc17882ef08e2232a4a3c78909c2211c51e8ca70f621d3c51c8c15117b28dc39082f105de236c238855f1016323a423c6a709c21edc3d98a6f145a305453487550e420bc417788cb131e11c44a38779908e155a256c3450f6628b2003c003000e1d6425687ba8e2719f42f644ad940a0e343a182d9095a1de45248b730aee2f6c48f887515e60ddc1ba878b117a1e32256c9d1134625ac50283ef071a1d0c16c871314aa34542ce8d4b17b60f441e78925123e24a4430887f15e6235456082f91aea24ec3c481c1015e297c4e981390a4a383426888210a86151420a84ad02461f1c4c149d3815e376245ec28d1bc91de63a18b670ef23282389c4f10e8632845ba84f10e8632843894131921e17ba003c131000e29244e889a312d629cc502893711aa24c4447893310c21d0c16c89bb117a2e9452a84d30aca369444f85430a8a1134091812104ce36045338a5f0e9a1a14329890f11f7181c2f748bd800e04c45028a49126621844dd82d9117a27bc499886d05b2139c47d48bd93a2268c4b5893310c222d405f852705f606fc0e58a5f09fe106c30385f089ff140c27f85751b291f8627782f10e4104c6003893310c20b6409885990b3a29cc3f08a548263001c09888bc92ff06fc4bbc6030d1e17ba45ec8bd13de24cc43682d909be23ee550899311f51d6e2b5875a92db299c2e38a5e917b24cc4e980f9009221b416c8acf117a23ee06e8c77145522f65678c730a5205ec07985b1096a12f44d28c0b118922ce1e0882387023002098ca7309c2001c499886105b2161c502813113de14dc2888dff015e2f1c52f45c38e86160a098c003000e14f4278893711aa24d462a893310da218447089310e860b642c18a3b0f6a04c451583cd08f32e3c18e4131940a13842c38c850e9e14f443b88b302621494411413194da35d436e80f913a2268c4e9896b09e21d0c16c8131117a36cc32b877b06fe2c141bb84791be904c653680f913a225ac03481831a1e170c2628130916729b42708587190a1a9c35488b314cd22f653689d11346274c4b584f107a20f3c687813108f212242468b051b6623243bd86a914be1a14533480f85de1c823adc11f0a89001e003875b101e29ca411c7210a1a0bc417784271189203e3a18d010f12000c3c683c114761ed45368c1514ce1d344b686a7101e137c411480f8e9a203c459c74d09c21c8417882ef1692254a423c1770abd208e390852306561802407c4df0e420bbc67f880e890b170c24285be901f16c40bd8ace90170514051802a88af1d0c3c683c1079e0f4416c838b08ae04e417c480985b20e0460083770feb21dc44247e18a5201c6270874f0b0e32142868511178a155c0578145014604b420b849305f201ec038837f08ea2a543bd475b9b12001a22bc2d908ad1ade35385b38c0e17e2028c2d905f20ddc1ba80b902ca2d32003c007174a014452487430f1a366452a423f8aca2952028c7430f1a0f041dc8adb145627bc6908a3a800f000c0038051140a08fc52443898d0a1dea11fc7430f1a0f041e783d10f122b6c29e82d90af229cc4b589a313a2) (ReplayFast.packedGroup 6 0x1d7c1bb825904ce15ec2bb86570fce291c400866b14860fa40df85b687d318742f740578e86352c1c682d900ae1e341b880fe82732e045ed40ff81fe1d0c16c8cd11a9625644c88dc280af03fc16c8cd1071a24cc4988861165e21dc4258bd3158235d45ed875f06ee0dd452381c10af6196c3f58df5109a206a010c38d0eb21d0c16c83d1079e0f0401087bd146233bc4aa89bd131a15dc5ed8925123e24a445a886115e623545e989e300ae10744c18ddf027216642ce8de71465015e1a5852512e100861e687b7004216642ce805707d2115c2458453132a25f427fcde71311122e4e289af1bce26e2229cbdb124a218448f8875124e23bc16c838d109616743a18ac105f235d44dd81c10172114a22bce1114810fa62bb8e110955015e1c682d901fe015c4c883718aee02fc0d6cbdb03572e0417c40ff938215dc05f85270915015e3a182d919a216741c6805717b62494493891f10c223bc43a884b15820be46ba84fe80af1d0c16c8cd10f0e16842bd85770b6a25642e88a4680430f340108dbd035a24a446a82670e86247c579878905b20e344928861109621fc43a83c1079e0f4449d8ac105f235d40e08371035615a407f813900ae290a1b8cb4f12f9099e4e0857707d106ae1c682d910c20be43a1878910960f041e783d10356149422b8371027106ae1c682d910c20be41e083cd0356030441241ab8e861e2416c838d10c2212c1e783d1035602e413389831a9e36bc3e342678d5e099a0d5c3cf07a21d0c52386af03550dc62bd85771aa21abc52341ad87820f3c1e8838d0e862f6c66d875f0af615dc4ac89c11322291c339866b1aa21f3c52186af10521e2449b88d506e2015e2928b2480430f3c1e683d1071a1d0c16c8cd10042249448f892910c221d443f8af311aa212c49d8ac105f235d43c481c1017e02c44e089911442291c5218345182a1abc4c18d511a9e15cc30286370a4a1cba010c74305b233441e7838d17b61d7c2bd85770ad225644e08991148e196c3398d510fd61abc4268789126624c44308877158200840d6400180a21d64003800300ae1ef43ea84f10e861f9400083c119de278c4dfc539069625c6305872e8fcb13c43a187e50003352c3c689310b862cbc51984e100011f963a182d919a20e341e883cf078225544de898d0fca28cc2b48bdb124a247c494886110fe2bcc46a82f9158235d449d80af016207046e48a348fcb1f944abc60b16551f9627083c1137e255c1c682d90e4e1c943f282f9158224ec05781bf146a14442c48ab88fcb1d0c42e8cdf0d4e0f044c689bd12ae255467783cf07a2219c49587e5146e1d541794057800e1f5402b493d90c20be2465c2b70ce61b82425c023004a0bf2405c0850dcd17464c18d5111960adc339886318aa1b9227fc0b10382114a256c53916490fa604380830b810b162b48bda8513021c6864267964a29720d6c37b0382091a036c38d17b6336c3af857b0cee1f8a02bc00700a20e3416c8057126624c44308b2f1095015e003805100061edc3a187890d4e2b6c02b897910122cb451240578e862b6c4048a2880a3001c3a182d90006015c50389b113021ecc4fc83c10702099c4fd806d0b3216742d089fd09ce1a7c4ee85331bce14744fb80dd12c60c745b0887710e626ec02889390f1501b63d989f907020f044c089490e860b643c68933126224e44368877111e1f641bb83751166277403689fd09a6159409181211056150c0d684150f8e201c07189c7169d01b64fc8981129226c429e82d907021d0c1e0878d126221dc1ba89390fb224cc4308c83089e095c0364267800e015c50382670b3216744fe84e10e9e161c2958abd0ab614440b980a71016034c096426789e2015c0018007140e1ecc4fc83c1130225243a1878d126624c449c88610fb222cc4ee853904ce27f414485d113ed0a2616c874307020f0443b83770246047c1ba8bb519060be414481a704ae12b2133c74309e214f42c14057800e1d0c16c800300ae099c4d389d514960b1451e87bd07820e0434f89f109fe16742d185a114ae2c4c273893d0a6626ec51683e90872258c43b805089ff0f0434f89f107021d0c68e878d14c224cc49c861710c221b43ec8c8307e2084c5878a2d06962c82162c96f134e1d0c16c897114ae16742698565058a24cc498893709fe20ac44788d513e21d6c2a1854506ba048c0908d8105a62982162c59d058925c64e984ff13e2259e1ae8b4e89ff24cc43088b512de27544d382d9017e149c36e82fb037e072c27f8a6108f3106c30285f0858b1d0c4e142678e860b643d987b1058a11e413383c107020aec1f88887110a220c430887715e60be46418d7506ee1e343c58b51026607040b2859d0d621aa44ca89c51a9e2a22133c74305b228c45198955137a26342ce84d30aca259c4998931126e22d4415888f11aa2f643ad85430a8a1134091812104ce360451b8a350e9a1a1430e81310ca5259e2ce87430f1a329c6cc8b1488f31d0c16c8a4714a6267c4b389cf147211e42ce84d30aca0f041c089311a3a21dc4478a5d06ea2f442a1823d14ca11343a686850ca50b1629e89d712e224cc498893910ee1f6453c8847058a2ca20c0c18101de14cc08a4b29926621b416c8b15143e2c665ab831a858b278c1dc8cef06960b1258ac9e3160f0d2c5a74a7990c2)) (q (ReplayFast.packedGroup 6 0x121e34c8b3c89030a440e589c888f3137c28842f38e9a24ba0c0c2d9071637a207ec4230cda2322036c4df1bfd000e001806d143a1d0c0c0841508f21edc50683c101fa16642ce8a1105e62d044958b2f0fb20da424342f38aee18e450740fd8f6e28341e087430f1a1edc5068931165e2d042b48a110aee283c2708563070e24cc43683c1117a284c5fb8a150eaa188c35c894f123617ec17981f101f911e620a806d143a11e42404487890e277a240c00303021d643de806d142e105450e848113e913fe1c784ad8ce61d7a240c74309021e34499893110da2cbc27f8b57095913fe48d8a0f0aee0b4c4bd44ad868a03f2240c743136a26144a683d1079a0f3c5058345131e1e244988935126e2cbc62a88d5119612042be85771b66283c3358b27142512063b0897b07222c9468685250b7906060368a1d0006286c20a87b30f62285c0c084798b3216746638a10830328341e087430f1a24e43ec89f505760fd40c283f107060e1422989df126a3154499883f136a26144a681810dce131468687c90fbe010c11081f512822d3a0c0c9b5130a253435886af03022a241448a130f9219b43744453831a0fd220ac06d1431060635386a9142a04c63a686850c0e04c432840b58c0e2e1a036c003000202d45048a75071a1cf44ec897305b210545318979039624ec538886310ba21944338b610f6e2aac43a88131256221451f8bdb19b61d7c610806d0ac6341c2bb86570eaa205c4228a4d09c206044f988a708a60eec2928a2f0a1a109c67a87208303341c2bb8a4d09c21d542b189750a72060428680cb0d721c8454186510376254a229c577031a229c1de8ba91a0e15dc52684e10cee15a42b1873d03021434057841b02062a9c2ef837b0b9618ca20aca75082a219c4958bdb0ac6341c2bb8a4d083b138445e4415941229d41c682d915821074526857717a62f6c4f98925125621b43ec82d306ba0d2c20a8a3e883b2b040df80ff14e910565178481077626ca146cadf17b506062b18e031a0d03fe30e84330be102d60008a09000629dc20e87b30f6228fc53883810576060450487b3147e1ec453882bb070203fc50487b3147e1ec453882bb07020b6417c80af016a1494240888710da35745268bd313e61874169834b145e0eec58781f10bf902d650487b3147e0e0464181bf05b202d42cc87b114e227644d589730faa29345e989f308a6221c441886d095a105445a82d905f202e44dd8c83037e35d43a3828d08f213ea256c4d109a629642998de70a3a28bc06e8bfc88a7282415d8480816b28243d98a3f0f6229c415d8381016a060653181cb1232218c5b08841110a088c48a891107ee36440208a2f030227ca05aca090f6628fc3d88a7105760e0407f80b5149a28243d98a3f0f6229c415d838105b22f4c4f98481110e0b4c436834b145e0eec58c441594d61a141f440b594121ecc51f87b114e20aec1c080b501ff2d844428480816b03fc2928a090f6628fc3d88a7105760e044ec89ab12e60b6417c8c83015e07040378d3514b2323c2b18481110a220c4458877111e235420a818b023e02d43ad85c106ee136426183bd077e2a2a20ac38105b20be427889d9135625cc2298414890324446c8800713e510561c08c8303820b6417c82bb10fe20842a28543024610546fe87cd098a1204401890d031a0312229c0af0a4a134470640ff94121ecc51f87b114e20aec1c080ff16c222144888d91095a27ca07fc4f114121ecc51f87b114e20aec1c089d9135625cc16c82f9015e323c2b185871a6a2964229818b01fe0fdc245c7d911b1114e6ba82bb0702114c24588cd110616f42df83f1098613140c283bd153d122e16c887f0a8620842a28415024637f42628481120616f2229c3811906070416c82f90576136c26c8dfd0f9a131440185bd018a23643ec8910883b000453a43898c0e17b2146c4f5051a173c410437189a613ea146c57509ea1f9c41082678b9a1f2a07fc18b027e16fa038c4df0a521432037c4e10b0e144202bc5290a2101463a68388804301642ee40078a762c92000c0070e860b64028838d000226c44c0802113f615dc5ed8925123e218443a8af300ae352c1bb83750f1a2d443c58165051a378a02bc74305b20f344fb89c30b3216744fe8de717a62772010c00100a2001c3a180030042352c02b8a0300e21edc4fc84f10b85015e3a18d4b00e225244d8838d05b224cc4988861165e21dc5ed8cdb0ebe0ddc1ba82590ac615ec32d866b0fce1f3c3f5882f103a213402b8125000a02540e882fc80af01a41238c8f0342216a010c001000e0f044fc83cd101227da000c051071a001c3a182d9000600040108d4b00ae1edc07f82670aee2f6c492891f125621b443a8af30fb20ddc3c68b510f1605942cc845300de02144de89150915099e07f87431a9628c4520858316ea1e34702859908ad03fe1c682d906e21d0c6a58a3101fe160c3c640578e86352c1c682d900ae099c2cc85a30b4210742bb8bdb124a247c597886d15e61e2c229806f138a26bc6f9848a88a700d401b899512fa0c8c27f406f85b2247c43a8375051a0ddc4928861109601bc3f48a89109a20746f684d71b8e04940e08de8883b015c13385990e86352c520845716ea3812133c38d0e860b643c68933126224dc4308b2f10ee23544258bdb19b6) (ReplayFast.packedGroup 6 0x62c2bc85be929f1b242fc400b8016253a401c00b1005121e005848692eb002c4ba42f380160bca551c00b1a790c5e0058316874f002c1d34a958016357a452c00b114901d600580749247002c4914073801601ca01ec00b007901de0058076807f002c01f4983801633da4a9c00b19391a4e00586928d03002c34049058016325247cc00b1785236e0058b8291af002c59848c580162c12457c00b154922b60058ab880c3002c03048a380162a8a450c00b15291f7e05f818d19fe0e4c0848dcd0fbe0112440c6a70c79124e2498472904b051c096468b801600f4567410d8016254a070c1530b26142c2848442811709ac127407f801600fc03a80770dae1802010c0210f662312010c00b00fe0e9403a80771102022c070834d011a016c13a82f30eea1d2c01040e18016022c03f83a500ea2204070810d0e3a1dd400e82750942023403086a102a6078c189410d801601d401d888106160c341388153011a3274030822f03c60b4424d844481c3002c045807f074a01d43bb89830e3a0234185822f166e2312045c00b074a01cc01f803d00ea038404587770e3a2b8c345408b801600fc01e808b021a0ba4199410d80160e94045840b1102209417980e100fe01cc03a868b0eea121c25086a104f20c2c189871f032e043467b482581c20e941fd808b08151a2e3a583ec87f70e941fd814f02961ddc10ac71d061903861d2808b0805037e0a7819680ff01fc045c351118901fe0058881120a1ed41d28073007e00f403a807700fe0b34165808b180a1dd438d8d188117002c5c1868f03d2268418581530e3a1dda03fc00b0f6a0e94201840b00fe022c5c1871d02960c3203fcc050eea1c7419983ec806312a441240218dae254a00ec01d1189007e3648600803b002c4408a95075a1a14346874d00ea01dc00e87a50eee2a940a98bb7003e1b24405401f861a0c441aa81e8803b002c01f8881152a0eb433f868b0d1a1d3434280750076343c0f7801d003e0c2c68d81e8803f002c1d6803b00ee0d540f4831101ae054c21b87770e4e023c221401d8016195c33f801d0d1a220454a8d0f11b622fc1d6874d00ea01dc38f801f06aa228c0108777154a22845db859d10161a9c465402180161c9c67b401f801622fc3a182d5007a00fc56688d70e460f1c33f801d0d1a01d41f781ef11022a541d68685115a195c01d803100fe007c68e80af01a2035c18288af11f208cc0c6852711460aec22988871112220c470881110da3154579810302122b7c070831b16a2037c544821500413476005803f0076268468dc613047134662d885229a1f002c1d6874d00e600fc01e8075118a2b341a887b30eee053c1f684049a1b069c0fb4767872e1d9a45ec423084222f2680c1c903862a6a67fc1c505b60bea398c6250e6104e609c8ac097c32d845f04cfd8d921e7267ac73d151933763da877487270e4c0e682fe8a3b16a428e42b5856a072410d4cb78f5a32da37bc40508021bdc3dc4cd789be1c82668c57716e61c5c5ec4ccf8e961e9c3cf4cc38f661caa0afc557097a193a0aec15d02be1e32654c32d0a4532861f88c918ebe32365978884851f1cf43af4283851e0a0a0d4c1a9033e0bda141c28307e1321630185f098ef0b8c26b889e98b7171425484c698a31eac5ac4c4f8ade1cec3b04c478e961c82610c4d30ade13f2608c3931ae5096e1c982f704b60fc2603c57717b52fe641781d097df22145978bd697db20dc0fb4be5872e0f1c16b89331272218443687d905ee0c6c5f1c21317492f1e3a68720974b0e5c1f84b99838e37ea5cac3bb17c52e3e3548c6c8a1f137c2874b7588421f2a5b9c397017e15dc29382f910ca2184581892509fa1c3c5eb4869820a21a418f4b678f6e376a5a6c1ab0ebd2d2635987ee87ab1c8c1ea831d02ce1e32256c39d0959038639183d501c20c7259ec4e10a292ca63da8b989633103c22e484f89a602fc4274b15853a0232227c3bf089d2c4e3a183d119a504ee1fa813b07e12bee0c5838507e52b7e1598cd70dc1080610083d706692af639e875c95331afc67d46c5878e0c6a014c74318a1003e39b8bd6801b1b142d6879a8017003c006800b00522312541c5c90b961f0a396c53306be1cb2017c2bb043500a6308802f005214bc2234a79857624524fcc117022605b40cc49f5927e16fa4ebc6290e5d274e21184211535271e410891e93871b2c40549b38972157a4c1c3ab0eee1df438e8279061525ee0e68c0692eb1a24343806092b30d5c311c0d50619112e311844a929f0eac1d68060862f1dd43b985ef02aa0c5a4a6c8730e3125260f185ee925f0e5c0e5890c925b171c35485db0737305c46f88fe830f0e6c0c383f6921b238443085dd12071c5417b48cb977e24b460b442588fa109245ec1c51531222e1ce86770ebd216e19f832e909f0e342b7884b85f22bec27e48458b5a1b4c3d148398f5a34e2414c17301ed20960b48a88903702c416e82f88bcf1edc41c44a38bce17a4251480b8e3a33f2404c42f00e1200e00980150079200635c85fa8fd310d462647e5837e2f7215fc4d30a8907e60fc82bf04351f360d08257048d06960d281d08f6319ac36f4673923e21fc2a1463790a624aa319cb03109d17460e58c4e8b872fbc2dbcb8b1829087e0e5821e8b07021c405457d8e860f3c2b9c6b10f15))) (q (q (ReplayFast.packedGroup 6 0x942727c7b315451a5634a800a9c9b10d4725c1dd0be50dae49989310fe220ac1b5863e849b09340094e498e3e07641d583109a0b39241d583ad1a09392638f871b0622392428284870ef5392638f80d70621391e22a8a9e9a0b01842438d0495db0b840f986c487531cf4576408981120ea2687c0891a1d34860448d20993b022464e4d29811234a2005c0890015121e044848692eb02244ba42f381120bca551c08915450c5e0448316874f02241d348a581122292009c089002500460448010802b022400a4d138112344a4a9c08912a51a4e04486928d0302243404c878112321a5d9c089176523e604488f891b7022446d48d78112235a462c089118922be04488ae915b0224456404981120122030c08900c1228e04488a2914302244504c1f868e307a722c0890b1216140304e4389be390629685129c7f03540a6814f0c461c7c288411b8fce046c3f94c7b8b8e31ea71ec70b122d08660448015043138ee25e8c0a9c731d543274e378112254c3514e35893e128428a4d238112078c4a485f1093e348a719ca71078e28e2718c4eb01ed38b613d8279062538ae068834f1341386e04488a10ca137fe28d85230a6203da69ac4bb199b139c2b08aef0aae05247034ad59c36229a403c2a7041d1ffe3ff8a770e7629623ffc7370e82295a127c6530c9e0a8c12747718ffe201a346c0890e6a1fb46ff8d350d1a1dc400584950d92193a346c0890e921cd43f68dff05e6164452087750cfe38ac0a9812f15aa293c34686570ac638b45118a55199a2684717c6290e5533363a4870f0e1a0d441ab83551466279c4fe83bb0576149c2298887110a238445a886d199a177427e842108461d244ca89c51a6a1c443828d0101260c741dc8cfc9c5b0ba4186833f14a938ae3a48a529bff02242c5858d00160bca3f6c089193a1dca398c089086637fc2f685f11316128413c8060823b0d6c3db8730816f1f243e380b7023a1fb2714c6150bf9389e07983369c4b1b543d14e0782e6381a711c6030bf538862b78c7e9c3f181c2fd48338c2a3442416c8331059387607880729c3732345a04e19926210e261ec73718fe1c8c61e4e17830a0a2270ac02916ca357a709c20d0bf532c61e685b9913e24c43c942578e7230f464041418aee320449388ef1962133c48f887f18aa249447089290cc2171c39c8a8717e6177436f86e10842068412b84c305020a2454488991b8e1f1c22e8123016e1d6c1c885b9028138466af8e0f96ca3072633c5c718cd383616f8a0a938f271c3ae4e0b8ac2155c0a4812c9c13016c2cb4e07814e04b2702ca0d1416277c701c3bb114d200e0448011100512ce2598491011d327e293818d13ea2f620cdc0bf193d06660cc819b0296011c0894e018b5a1b3c3cd46d18da21e726fec047047537ee1538a9581122a526fac4ab0eb91f5e16f87d69be308446f8492d8cb224b2000c2f500012f963918be492f719944bd47d78e461f5a6f9c211000537c63bf8002988b1ce46224d01804a340245ec0251179352e17a800284b31cf412c4d378e7a352a000c77f000133ae3a18cea909f0b644274ce18b8e34da60ec74318391b1639186c48fd31a443f444ff8e7a13fa3adc7490eb5248e2a889228f8b1cf43e24031810e00c256dc74315b532ae3a18caa975b1d54670420186820802212c40f084906ce14f8bac811706cc0454829814e20a26f7c08900220054009810c9bdb08145024b7181122dc254ac013152937ae0f385f2902b205445d4de9870230da6f3c3cd161d37961ab82d29bc7005c0ee89049bc30ba4077833d0665377e1a882d29bbb14cc64b4ddb8e7a0e345a64dd9870e29e26e9c357164137460dc820e961307c45844dcd8e46000a399c7b70e65372e3d68d409b930d7c4eb4af595ea320a6e2c73d151d2f860e58be09b8706cc0f44dc181aa0c426dfc53708f1333657c88df19990a161f983f7050a0af26ddc74b0f522e3218fc2d7063d067e2e5819f0bb936de3068da8999b333427d4c3f987e1e2a6d2c57718fd366629c897090b70ba442d4d95836207a26c8c66f0fc536362b48b4b16ca31fa6c4c23b047206c40f64b4b8b3a2d2a6c3c3971b030b5c17c4d758ade2d026b9c1dd062135be20d85ec9ad72dfc6104d5f8e7a0e1c3af4d5d88e2155a6aac60914f930d661a83f09a9f0c3c05089049a93060c2df4c7b8cc21772543c66b150d311632d8c7a856315dc622429587a61ac415881f50529351e06a85109a7f0b3437d4adf8c122b7a1d4c3a911412f360e58bcd123134f631283490e5533f63a88cfc9a6f196431e49158032036a3fac3bb05be24543fa83749a470c3c18581511a4534a6175830f061617bc2f88151093e348e13d80608ce31d743b0867107221f8a690c35506ae012268ec851126d346626f8d189a3713bc2d4812b0ab53466295850c9a1f12840aa8060929713644a54cf78142144264ec74d11420eb43bb4c958eee1df438d871d0a2a17ac188490391c2218448185de980b080c2fd4bc38b5e0f7c3cf4bb78f521d2c5c1c6d5166f0f743ce4b318e8a34da582cc73159e05ec07b42878f162d440ae828715112b8e17682eb021a0ba44058497082e17e4300820f18a62b7e30786a48bc7009c01285e2959b175448147d7879a10e418d86a70fad26ce27089b317892ae616b831a954b) (ReplayFast.packedGroup 6 0x3a040014c6397b62862619c1f71d4500463038010978b0ba475943f985d23b920d4c38d070e283201dcb411469004601d8755002212741fc817d0a9e16940d4801510062b3c21b403b8c2200ea2aac1f7061900ee1fc85990aaa004401d85871daa158c1dc841b0c1a3b14539875d124a247c4708af31d7a1e3438383e48b570ce418645558b4e0fe601d80110a0e318a1f2ca5f14e62a1c53642a18f6634e201dc01105a200ec0be8ecf1db900ee00882d1087a13b428d401180761d541508011087a05f42738ee0802300ec3aa82a10b56357421e83e5002200f429040118eaa13bc672801087cb05d403984ef0ab50c9e2708ebb0ab506a6154864e827b06a409e403b80760c9c3a7877307f21dea193c5550c0a15541938435085a33dc76a803b07ca17a42d583b91d6e353c1f68e8100ea30cc5e2859914ea1e344988b2f1d87299c5398a6d1d9228625e2c5550bd200ec19384350b5610b467b83e51d6e353c1f68075186601f46448e810772156408c86091789353e1f28d4f07ae10b41f28def1cde01da75bc6030aa930ce0fb82ed18650c9e67b832707ca3b3c1f64e819d8e29d2193c5550c0a00ec1f28d4f064d37be36b8dee9a9f0f5c2d28218864f139c1934bc59daa2f1453b800114350c9e2aa85ab19ee0c9a5e2ca6714da286416c865b1d010c9e76a85e90772180c3048e6f0a462f14196832701de15646a7811914e6105475b8a670cb629b267bc5ab09ce33da755c1f7062133de3a985a719ed0fae50c82d906ed00ee01d85ab07ca0fac76883e70aaa10f42148ec30a3d353e1748d4f066500ee2d3803a87cb01ec6448eaa86cb0b641c08376807716ac3a9803b06ca13b42778ed100e60f921b2c55b0aae05d4644811180fa0f9201dc7530aaa17a42d583e319ee1c7c27684ef007e00ec01e8bc50666156475c812d028e050c1f48311087a1884088836499ef1c842ad855701562f16644841700ed15562aa85ab18ce3b7c21e8bc51dc60fb4270842700ea33dc5674ee398e62f141eb8ee29dcb0ce448e4ee39dc60f5c2d2852b0433004410c4ee389c23b862d288030a3d3b7e6338555178a3b3c1f54edb854a1802761c0f300e92f1603d8bc49d773ae421e85109d6f1c2c7408a1898cf169c75b4a65932e299452e8a391d8631ea4b4cea71d76319a2aac5ab1d9e15544b44ec185d22e7a4b4c3b31d563b044b48edb0b4a155a760c3b31d813b6e27684ef00ed155676d843d0e36155428d4969802a00444b484369db73b3c1d985590b563b6a76ec5a500293b6e0be871b0b4a00540088ed9887a260a76bc7430e8e29aa75cc0a31d713b5639e874714d13b4e16c8e809da313b427780749d9f0a9415486009d9b265c3af4ecb8e9e1d4c53b8a3f19da3af4761ca851abd3af66528a76876b017402f83b48b5716ac7618ebd178b05f40ba8bc50ab21d546444ec98cb61f12762c9971d8a2982763c72314553b16534865914dd3afe5368a5f140a299c496c92d14753a9e7538ebe9d87181c76142a185520a843284ec38b560ecc7558ebc9d83139c2af4ebf9d5229da75ec0130552082275dc8dd15e61e3453a4eab82fa05d42acc5590e36157271dc71d037916ae75585ab087a01ec03e83ed09c201ec00b85111d72302c71d84bb0ab13ae60a2812c8b5716ac75bc43d18c5238e16c88e29d6b18040dc87209d57181c7554eb383ee3ac619c830a9d5f10f428d4ead8aee290a755c07d00f60ecc00b801b086e01740968eab07da3ab42d2855c9d5b1c6c71d85589d571d4c2d5855c98cf299c52f8c6714e53aa639b873f14d1188e1a786229d4f1cdc39c8a6a973b182c5ce4ea58c322e1a6aec75509da3572751c1e3069a0c4a750c1830b7e059c0834e9f859a183c11c4e9d89c226cc644855e842701840fb82129d271b247494e9b8bf21804304820e9d33077c1894e9784062e9274ac4df0a5a351a749c7510f45385e70b83f49d230a7c3004e8f8c1217ea6a2c11f1a89390626f80d51c813a36152820e9d1713ac07885229d130ecc2224e638b5e398a743cc73159e16bc2d688029ca31d2c7284acb8d7e2b2a728c7a71ca13a1635f85b29b631c1c6d84e8385e20bbc34547318c0e1cc21cdc5d10cb20e6a3d0c7a11cf2148a740c38d0f8a18de31b83769cff0bbc0394e7d8aca2f62119c2c3046539ee05f8b4c9cf303d45a44e7781ea0f6419b4e75809239c2739c2051c5139c66398529096a2692737c0f309d6148a736c3d916e20ba419c83d710060cca735c6cd0d96200a734c6c10d86200a417c82f0fcd22fe2d780f507c601e454888bf0a4613ac0394e67817a0a22732c471049d32b6174833b195932ce15d8cb29cc716b454a4cb58ea632d2730c387114e221459783a8846f054c06d41ef847208dc13881ee920b241406d805b03d1397e5978cba9a2709c40464ba58c2a17fa5a4c6d30daa200a45fcd1309d2148a416cde1041620b401f84eb132520b6274899287430bb417588be850f0a6404642838d6a2d22109c0d1061907de1d183a100c104f61cb828307e20bdc12d821303ee20b40e840e5872e1cdc443892512662e941f98ab317ae097c143813d01c939761f88b6905ed396e3db8c2c9cb30d2c1a480489caf18a472ac5351ca70d243974e5191f21a541364c518a6a3142136c7750ee6163c005425184da)) (q (ReplayFast.packedGroup 6 0x2dcc4f94ef396fe3342778cd6511650e9e3d983a69ddf18cc27d46958d2a1dda776c1c502b53bae5258a7713e228f450d8ee999261a7a773c4a10d4931e61a88c789bc70bac6f14ee5836200fa771cbfb150a2eba770c92519893af60608ebc9dbf23a447e4ac387ba0f7c10c463785be1cf41c38d5f077618da140c1e50be5044603d8110828f09dc0a3806082b70fc41f9828102b62b0a69ac7531a692a761358a9c925f11c46ae892f1c0d3b66237826e9dab05bc0bc81149da70d340ea83128aab0d342aa4437868210dc1974ed1858e1002765c73d1da5157602e84a10ab916de39e85b682871a040a140fb870e1cf459788771abe0dd432b80fa98271d1c6094e839d0629a2764c3e10f393afe76a803b1d5a3a0c3308d5f17f628c2489c359081103a62768912807b03a401e4ebd817222f259ececf16793abe259808f096e193a010c3a506160c4c175874f074a1dec45080cd1d9e11c401042339c5a39120fdc1fb04653a460a5814d061935c60be8d7098270b64410455d8aae304c2ae4e65802e036a71cc4e10a1925ee1dc83c1079a28ec4bd8a2a9653021c04185c492f723141a08b28911725ec542888a97eb140c27d80c117e90e3e33b838f1989382603b84748d7b050c35e80129c0f1d5400d8e648d7b1af476441d383a6092c13e4dc388e209ba67bc083010a0fd2677c00b0ef533561358dc299930e541f9446b839631ea1b5c93106d611aa659ce6d06612e4e5c981e5115e01425c9c2770d0a07740058469049d2c56477893494f716042bf87e2925f15840a48974925b0e1c65946f781a20c4a35dc4e114f516de1c682d906e915365c9878a88d72cbc6644213869e084a0a1c46f0d7638e2096c46b002900ae02f8e088023050c008871b1d5d00460a180110056006427684170ac2052470386f702590fe66778d32858329ac50a800f146d050e30881430b4e004458a88af0056101c306858d125e006c00c854d0b32127420d84290c2a0a8c5338a6d14ea24b42db88c505823a0413e899303d6036c1fc42a385463a4258ac143005600442b1841b0c1a169c753842919ed24be213802a904b2a1463d454f925e24920a1c02b0022153c0a1840680231844008477986a20c2a203c5a50b5200521f2c4bd0dad08c62bb8a2082bf1d540af41438eaa1542008c02b09da3abc015841709da0064008874f0abe1de4412877a802300ac20d80110e6a1d4c3aa860d085229cc2138a4902861c1c2bb83e4828716642db8a748023169c015841709da157c0af87790022106c214860d0286185475f8a748287006466a814300b6209420387b90461101e3dc8407162a0a1c3004eb9941e072c4fd45b794ce297c536865914ce297c53685b7175d1bfe25a84bd0dfd057e276877902be154400a4cbd982a1aa465e426784ce1fca707ce0f148d3a8e1cb8cc89d3b28d43308a369d0715dc522420d841a0cba73fcd95076a0c2a71dca2913ee1ff450f4e2780f63ae2015c6110055383e2bb8a6e9bdf383c5a04da38e7a33960d48760995f3a0c3904c818cb61b82586c001142d1bde2738b0c84631bdc118840682bf1d540af4c6781a614420afc46f02bd0cee174833b061500ae303802a97170dd40b181248dcf1b9c12f86de848f0dec1bb828b048d299639e8ed08057139c01541cf905e073a124c2491441260e16f8a2a860f028401e4249877628c2015c249005500b61b1891c805700ac640874f005a00ac640874f060d00ae273802a92d30d3418745518c9e0a8c329443785e239fa168c66b0f8900ae0158249887a0b445d6851b159e16a44018e6b195e180412481b285a32eb43aa82d1086e0ecc02f86530ef20934127402b89ce00aa193ca850f890c1e21b83b300ba10f44b4402b8c2a00aa016c43d0059081e0ef830a80573b543068011083610f46338207005600b42b18cf6805b0c9c74e8ebb0a2100ae183871d040e10f4757851f0b5216942a888030a2202844c182091a0600b402d802b066f264c67243078e3a081c21e8eaf0aa214446a380cf160a29942fb84bd066e0cbc36b803d060e340a532cc0b0219081e21e82d1086e0ecc02e820712d3157c703851e840f10dc02f871d1b46081c01685f7087a106c757851f0b5216942cc8def1a0600f47138a64840f368c2fb8437087a3abc25e86d700f20a8c28f8207002e02844b44207883616645398ed91c7606fc1038a65971629d2103c71d040e0ce47658a6714ca24b652f892d1409368e6d18601087a3a8c28f80f319c93a8e086820b19c9368e21e8ebd1b46005c4c14da387660b4408682091d463ae46d14ebd886e01741d982d112d2005c76f8ea38b523aba4b4c71d00be3b1476a841b03d20c441bf83b51dca3a04757859914e625a43af892511c23a8c75e4edf821a04b41048da3802616942ac437999de345c3a18da306f13b766d183749da30e341bd49838a3e02844c14ec9849a32ba095c12702563b240304ecf8aae3aec2af4ec990b201ca706c2d91c19081e198832f007a081c4014ebb82ee3ae25c5ca5f14ce29cc515866115b62e2c5d748a5841a229275bc9ef0a4e2922759c3cd14553a8e1e68a25144e34245d74c93878228f2640c58705a10c9e2ab832700f6322201dc03b0ec232046494d4f947a286c41189f09a730d441864cf794be299c2e383e499cb) (q (ReplayFast.packedGroup 6 0xe044dd8f0e839f064c48941838d8e3b22094c861186d029e74480a682070eec18c40a78b4e040c0538e6f0f36139c7a0875300f61b3c2378b3f15262c6409485970aba193a096c0bf0355029e13e8ccd08ca169c69a8cb500f6139c7378753025a0f6c0538eb51d35029e7a08a49020629cc53387530b4e139c13e8ccd08ca01ec0968edf14da0ac449488d5124e23bc49288b511c2196c69a8cb507b6113428d852515de0ee425285770e7a27444d1896b14be171c6708dff0a6219143568091014e27bc12282410ab6165c0978d43030617142df84c502ca31ec7718ecb1aba073a13ec5a71cde08643388cb50d4e3d0452481030ea633342268a6714e61f0476f8a6d0562249c47784cf04fa297a081c1031e8e040c73785a70f3729ec10c41038b4e1d4c0818d350f361ea45d141039cde086408180f515dd040e2d387531cde0864338879f0f5228ec65a8ccf14da1a9c53384e70206297c5778ccd01da20a4644855b157622ba081ca2b02b21d1c7a08a49134625ac27387531b9e27bc5778ccd0a4e063406e8829089a156c6708563115e23b447888f304a6204446a87d9020617141598e66974701ec273812d08ca2e8a7a3c46f1999373e0768dce94f73a4c338c17915dd13fe27f8a7b0ce106de0db820e9e8728c4507882313c93b7e35f87af0f351f063d1879f0d7e1f0270bc13b1c2d0ae615c865f0dc13b6e32c87470d5a090c60b8edf156d2bfe6938aff17e53a262d38cc69cdf169c3a98e250daa3b6a705c8ad03c20182704c4b31d1110261c187c8876f18147a6427b8c2630120a6c403081207dc13d814d076d35762108d0118f5339e4da848113612c6603d846f1c152aee3038f428c870d64673427d8c0e09f2320c6410c8529a60c182888913109455d8b188907122424185bc825729a42e38a60824f35742ab855b08d2049c340812a9a4b07946924aa38f522a8a386c71706ed076e0ed85ee8d470d4c691412d8b4e1d4c03e8e091cde04b2320c70d0c8109f67a58c890bda1a8c7a34227858e1004113827c9ec317940084f5f94ce297c3308a729e83169c6394efb83160fca704c6d31df535363d58d4c825b382c0968f531c113b3e0e5838105b239726a3c3971e811aee2708ece846714e42708d4701aa0d5c119853906ae1aec008872e9d9f3b3c2884c058d9a30127aecf4b1e992416482891c9eb71b3432a4ae78f6e2b9a7acc10b00913d5e4368bea97732ee40094f55897a17e2799cf3314c13d4e25d8c0a962b1aa439f86590b8e18f458a8c6c9ea300fc2fe4b398f662ce27a7c5fd0bf20a9c36b4f4d8bfa37ec2fc40e9885203a27a5c4bb0bf134b616b8d2c987f1cdc61f4f498296102a7a3cf430bda125c030454d8e6e15327a2c2d717a53d0e2f882790bd93d0616b81aa953f0d7c67442fd817e0bf24cec05d00b61a924b2c965133a273454f496192c226644e48a9e8e570d6c3db86250e553cfe29789d69e7b189479b42c18aee0b0279dc7030df20a741674ef38aee3bca50ac66114293ab607a88029d0703dc28f4cc58ec2331474186611d590b061608bfb1e7628d2779cef3001d3cee63f800f058219845094145828a287279cc449088e12640474f039a663c0c5264f3786be2c8279ac34913ad051616b81448fbf149c3ef4f3394d2286c51e8a6f0736281a798c659182d3cbe2c688af090e3cb60f085ee968b03bc5a241ab83561d82319c63317b12dd61ae800685c722d441584fb05c60b845ba4f2b991a2442794c69117211a8e02e805b0d453c9e02d81e511593c9630f83551a453c8e2f980110bdd3c8653b89f3072e15dc5b987110ec10ace1e182b307e93c7e6188a2e8c2f185c3894f1d8af206260c485be8fbf22d440888610fbd3c6e15986e09e3314ec6e44f1780563b9a78ac73d0e8629da697c74305be34ba34ac695111938be1aa8e2e9e272f4c4f446d187ba1b425b3c35d0a762d9a788cb6515b527761c082d917a624644ee44a9895e12a43724f0f8fc61f0c05c82f8877f0efc1b24b85899a2e12786c0c10af213f21b5c65b06d50ed639183b48ce313fc3384e2b874638aa666c7531999057e238815e8fdb1d343f64ea38d921d4467e8b7b0f3616bc5b88600816f371c05b4db38b0636ca6b6c7451ad90dae3a3836a92c71c8c4b143b5878e0ed2338c73d0ce124b639e892c80771cf401d4c418e86310239cc7391d45256e36a895a9c57016c7154df185ea37c2445c739111510de1ec84368337149c0cd4ccd8b4e33326edc2d91bb53b6638f851a9cfb1d5476c4a6585b22992471c73d11c538de2698e7c9c37128471b4e018ea238021ffc74d1c350db6391836c87f70ffc1fd4e398b0e38e2760c3391d812c6623e8b188927105c2494d0f84f6343a785c3591bf93c26041808507ed3c1e34285ee9e0b06142df4b938e9e1a145c985ee9e0727cc50e869f147d3c0640b81249dff2d041b4cc8d06d13bde5268a3f143a29dc77b89f28677078c19d4d2983ba34a21d0c1e31a4617c421483a09dfb12742f64843908624222a8c5510116194a77dc1110f453be61af8006876b0b7c1da4ef5867e1caa5feca310492229a49ec2df143e229c4f043b581ca21b45fe4147927a03920a2ca3f1dea2872051c0a3061a0c3c1da81468147028c0a280da955b0b5438b8aad06193bde16c8b729deb) (ReplayFast.packedGroup 6 0x17f25dcc8a10ef52e8e2b284d315f92e5629a8c74958b0f1c16b81468433086454aca9515892c16347888c95271ed467149718c22309a029c96f00a50abe1578eeb16aa0abc775805316ed0abe26f8a9316ee182c4b882af160a14425bbc7bd13952a4e4eb861306be1ca454987bc855f14ac39789f10ac629dc51e8a2d152601246398c290b3236a425f8ea7055e33ca549c60b06aa1cac2958c9714ee1d0c5494b05960a033c1b087b71b2d2d0679c84b708912c6e526857714ed2c665bf8bd695ef05ec7a649ad9eaa26b47a640bd817a13f2577c20b12392b5628c833f01f528de3098a7c946b30a419284b71e9d278e5968807900e17f249ecaa119f603b47344905874a1a3c66e48a7869233a22acc9c5014e2762171c73b145e029c51140a3921a3b8201dcb9d007616643ac851906aa0cfc6398052807700ec28c8d210146182c56988a7173a28fc0c6855905c61702453c03b0a320d5c5ce89f2914b016c2ca403b8a320d5419f87590efe014c1ab860b15a6137c45280a3002a182c569803a914b1dfc1fc873712562cbc3ec893d114a14ac4b189e0914b1dfc1fc8737114e287c295896288130e14204485b94ee167452b455998b2233a01dcda9007514662978970855f2ddc5b141cf96ee2d2a051c60b055e2e5c29580a282f3341c53b40a3855e182c5cb8533055e0cfc5f881fb05d2182c5cb80a30a3216a445283328147182c2b182af067e0ba45f881fb15a6028c2738a7d002a156c2ac87551e9605e4199820b120a00640e7805f1cfd05e6174833f002a182c48e8bb9041605e442d491d923a028448242af855e25be3058b1a92ab2bcc5a542af8ac60abc4aa897106ae323c0678b0492ab14ac1574695926621b41b642af81f6158c05387ab03f61d2c34a40fb985e014e3058dd300922b4c02981fb0ffe03ec1578a3f149a27cc293818d168224a446a85c505c712fc61442af83f600543058dd315a60abc4de898d12aa278c51a8a1f146228cc39185270b3a134c6d48a370b8e2fec12b86b5124a247c35982e315e62f2c3f942af83f6182c6e9816713c2279c391859d1bdd059e0fd8efe81f727c451e8a2d149629dc52b818d0a4e16746248b4a80a7182c56980151ba6139c02982311d4e03ec4928933007628f45168a771b3e2d8a07dc86d01f628b40b38a768463182c6d440fb95aa21b407d8a1f02cf1c8c5ab8b1881f71cf41fc838716822bdc77f8bc1123e1c8c16f836d12fa26bc57988751bde059c5a88dd680a7182c56983f9002a374c78a805310da0abc2bb8231172a28c452682df110a0e1c5978cc50d7203ea157ca2d14ee1c8c5ab8b0e80a73c541fc888712662e545168a4b14ee27c45038a3d055e269c4b789d515de1c8c5e5838316a2014a5cac57717fa27925c8cd0914592d966768a769687293c52b866114a103c651183c7146500566ab801503ba2f743758c2c802b2cb45a180f10dd600525a1c0f10c163bd46078b5c96330fe45874aef93e2300c51e43b79aae1b041db40f18c163d4442f8aef01e23d323b1c3870ec52b5651f89f31a662b5257bca1f145e28b477f89e081e30bb4792807901e12bbe30585fc902b205408440f181e2083c5778e8a802b182c36186c1129200542fe820f176603d4577c17d16852aee3128af690670b5c1c088328fab2d8c1e38f5712651f063ea87c0953b167451147c18e6e14ac26f8a9d015e14442b18ce50f8224ac39187d90c852a4e53b89f1145a286c51e8a9311652a767068743153a221c54988611416361450f4a9d8e86190c3918ca71266218454e8c931a9d2a767068e05071a0be223ac52b099a1e94309872f1e6e0d2423a4a9391062bcc443886d0e46329c4afc95f06d920ce6d58b948c87282c4f088b3143d145e1038060899b184c6cb4475960a2b3c63980a101e201bc2d88d11097a08b45d244458cda3642161c1e500c109b63478ea484d710cc29a8517015e17c40df82fe847f072c335890c847321845ea8a4c831315ac0c44227847e29220fdc4ab14ae15945254147872e051a0f6cd0f04d9073e7a5847481cf01842438b90807f011c1ac8239059a3a7c7858a95032600fc13c826b04ee089c2988ed4807f011c00982cd06b23a7c78581ff007e064c5de823900c207b40738ee5085211140fd81cf081605e40a8810e83f71bb474d40e786b2031c073403f80be13340f684310889004e298801305861482009c0471066011c1ac82c30c86064c0098a93007d004e0ea81fb002500fe02383590586044c064803f1c512a4e274851e900712842c94499832a3362161c53106b2011c30a82390586200c22484b70bf10b0e30a8359008e14c40bc819319b203442248447093207dc76880608473080c1618238887730cc2188c52877b07dc74c806081cf039c0c98cbe855f0abc1de8452822f035c1ab85391c7e045a14ec7030bda0a7421d86f88e0717b421d870294f7134c52c4913874a1ecc3ba48f193ae22be1af835b06920d5478143a18c520d541d047c1994e2d946d1479b872e0aec5f783f08ea70e5c1e3800f01ca24ac430886d0fb20bdc5f186c48d9f21b407246718f8a28422d3c7c5141506e60dc85fc8b2f376c50c455d953a381a267c0a70b4a3d3a134c68304d21bea252c1e50bdd1196304894887b7196c5f98d5d175d07860f088ac84fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f62339c3cd1a6d1556275871b049a19ca274c5551499006627480191e7e14bc1a4851b0a3e05ec741449f893e1e9428b41ff83fe38a2699cb2d156a13ac6724d2d9cc60f92694c2e9100d347e22c8e469a23347c2a1429d8eea326c14e4d09949e134c5214d0792322da44594d0383962e8a056c0ad00e533ce3218a2e98af1e740be8c5699db0b6450e47478e8e1d245284a7b94f6293248bca0b144a245c4fb4317862e1dca138c70304e217ba672c52f0c22366c25e8224973714bc4e586110f7a1e5c39785211cf22d2407683609403139c5cd46198c323ca24ffca010cc227fa5dcc74d1771338e3548c40900f201c2fc4cdd87822f546b28452882f0bac20b46f786a61bda534c5bf14d216f2666cccd0a5e2e5a666c6110a5e2d5464ec0491785322e3d289ca90071ddc401877489db0eb42764c598f4a3a8a61ec35505a52f0e5e18f390a36148403d8e30985314bc30e8c290b6612dc79c4c33885617ca60dc5511e96124a5cfc3ad090d1bc61d288db0d2e1bc47a489a0853b1dcc6b3877484e30a7413882ce813f037404f4b4185d60bb61768072963f034419e830c819b0334039469b8d361292571c52f0b661b4c79c49f585860c2a20bc71d05da093c20b8072938719f46b1408d880a102c14d808c90fb1874073485190a221f24b4c6251ca9253664683f6921717b42f78551121e235e24984bb0ca1202e00d80171dca17dc2f747c787260bec67f82ff05ba0e544e946d789d61c8220fc7c7083e1f22352c2df129a2c3a34ec6510976194a345c6cb0c0119ce27484e70ca2195424b84728c9b34b45b144eb89d613a4039464b8db2192628b861116a614bc0248b410bf115562b28a588a2f145c23a8a4c8a2f13c4281c8af1e7d13be05f818d13ea140a276cca30ee912862d78218893f18a458f446d8b3a30f21f6c2d718450c4e6b58e20860b3a440cb42c78ad208de3398cba8457109c22042258a3e2bdc28d41b39d6e149462c41918bde17b40f2843500c1055e68183e50a350536303810c829709e40f4410d9eaa3d3206dc6c90366007a050c07d0d96306a03fc59d1e2101de531859d149d01d636586cd0431007600980770c2a00741d28075069a01fc250823706260ef40a785fd044a102a03fc3a5069a32745c6871d042a348c06d8ca31d222c2a03bc01d074a0d3417684eb173e0c2c06680a104f2228446d8061094236ec30a807700fa01e47a640778a463d541f282190bf608946b8401d8c2a0072010c4ef09da01ca00ec7b50f5201d400e802100ee0ba403f8f4f00f63d5448540778ed21c82010c34d0e3e13ac6918b9f1946036a00ec7690eda0e941a688a1029a0334010830b0e420754274801c804322843b6814d029603340578c050f6a1ea403b83a500ea0d3432b871f05d60ba4182801d1d02008408685f90bfa01ec353864b0832106c0ab8401055608ac79c85250322240449983ed058e1d0c3c583cd15390fb63538c2b058f1b845384191916a089c2818a4882af05f4645414d980a22841d2834d06260c34769810d0bfa06441128156821b08647ae89c280ff0bac176807e80ef184c1174075869a01dc044849f092e12840a6810d074a0c2c0ea8074845f1ecc59142038d5229b2086c0770112127c250814d18a60d3408681ff03aa06f40ba869d0c9a335a0bac60f059a08d20a6c0cf09ca1452086c0770112127c24b8075821a01ce0398074821b138c20c4089869a342c0fb851680ef0bac17686151ea2109c30a82ed05d63d4438f810d00ee18540448c530d3a0b3417682eb1ea21c7c1a681f7083217e47ae86eb029901de30a808905da0bac7a8871d0e3e0d3446b842718a605d4350827900ed05d624b817480ef1a841638235040610642fc8f4b0dae029c23b407580ee01d410c417585da0bac38f84190d150536205816f0299022604482eb0e3e033c7a884270832192c2fc410d892e1062044c10d045e30140448e3502e908be38f84e509c625a40ea8f5082eb0d347168c330aaa1a9435c8ae281130d34716808912a62e7c769871f05da1a2c213851482af055c0ba8400821b0d34716880b08da043455188a10112254c760831302ae08bc200817507d9043640586090c1e0d347168ee70d4a043424f86cb0c92145410c89870e3e138c4b481d500e5202e3668e9688db183c3048ccd069a0864365810d01122e7c76982ed0d1611b4405410d8c12183c1a68e2d1dce1a94571849f12d214540ea84e509c60432666c34d1c5a064445083bd1dce127c26f8514975b0ea452c41278eaa049a59fc2050c1e2002361c35d1b25052636186c10431050e59f846f0eaa1694273855702921b2c5d6826f028622847734cbf8b5a16bc74b8218996b0cf46bb4c938d4e17f40f887d298df2b6c1b6859918dd307e0d8820e8d47134c4e341b3836619520ccc3530c42078c3518d290be20bb42148f5082e3011c6c580ef183e05c40cc4c5989be1cc259ece451679312601a8037063e2622616c78905261e32601c6850e9a2ff63b985ed062f127418b43e387c608624eec2f507020bdc5fe89dd1d712ff67898a428a0b254c2828e4897f724fc27e4791867e0c323c7c7910e0a1e3a5f8c52b0c2231cc5e1cd111e711b463d686d11c022f0c54a4be38cd632ea5eac59d18392f061d587748907120c27d4bbd8c12) (ReplayFast.packedGroup 6 0x2914682827d08b6150c6ee8076973b277469789970a72325c68449dd899e1d6468d8b4305b20e341d4892510c234bc4ee8b9d1a1134be30589969a37133c16c82f5132e1d640538b6500061c8c5c88d1b0c16342268dca4516e62c1c4f44d098eb22d9426782f500061c8c5c8838d05b214ac397834b13d222cc77f88870ac621843fd44cf932e1d643128d1b16ca34245a184cf0a56394c3e04d1b8eb2029c5a18d098ad20e3416c87470a5e06ac6848a45017e37244f44d09932e1d646288e570f822d925cecb9d132d146619f85189a0b265c3848cb51a11331605f8814996b029c27284cf000532ce0a485f899272a0428f4c4f9502147c28d80ed02192a0654084ea987319a43308960948b29143308a4287af0f5c1ec8218942b0ba46594a139cda138a4f5ca15142527a64f5866113d12e5e1cb8c4e96b7184461c8b5a96b314bc5e1804906b6275a379c2d318520d6c024444b96b210cc05a86f30895111e30285350866111a5a2cb0d01ff06fc07f4b3d867e246a58fc1b103cd2b7e30884e70c852b5e5a087208eef1eac69e41ed8eee07b43f647c18a5630bc79e8abb0e561f0256ac5390e5d0ebe29c867d06be09dc6c98e3900de22840a883af002209cc6fe454f8a9e2a32562cb4106212a6e2978b55009218445cb8bc2831f34140ee80f682bb05740c74a178b4635220b8c3470a6205c2322c2dd01720bea320c0590bba176c0e2841e82770aec5f3813b1c2e1fbc2228c7c83b7076c030416982ca05a41f542678c82191435686ab04cd076e0ed80ca902b205427e4a0180462a6a13ec2d904f927b63918c9285831dfc160464d8e4619324f2c2d91b0926a67548cc489df149c277496f8e462b123e9c7230fa503ee4b780fa930f1c8c697497b985e25ea06dc6c901b519ce3918672925f029c47847638e7a1d8a081c2d902051f861778b448da3149c78e41bd85d606f233ec4e11b3d16be1748b1e89cb25bc56a44e385d232d21d3c4e31bf10bc61d3827681ef138c17840cf85de03da039c0cf00e503ce0798072818f031c03940cb819601ca064c0c900e502ae0558072814b029403940a9815201ca178c4e500e503de1788072812302440394017802e03da2aac5210a3e16bc2d68554882b15947824407942e27b2202c7510da10bb651e818d13e10a8e1dd8e60837b07740de429b949629044f28e61146106e64c389a900e503a6205829b08090286050868909ce1d540748471125e101c1518f5a81d31d545008ad105d9028620a80a701d213843448b3d0cfa3a04001868901d213843aa86870d0a2b7c05081b90e41028634480e9167a39143aa80a100e6346c7a6467d8eaa1f84407807281d3029c3428f150cae03a420a8a73143229244f7838d05b239ea20ac67d082a03a43fbc049185110de2bb8bd8882b19f434280a70a5e050e4eb8d6515ad03a6342867d01d2029c0a181ef9b6a259c3de4143814e10543fb8e8081d31a146dd80e9028629ca050c75508de0282074c0a701d2050c53a40e98cae1a1433e87c5123e2bcc343868915be08440a180e9008e373c56d8a2b068e37b46028dab086e07ba6e7c59909ce373c6e9cc051b5536ee0a18a18967b13843aa8471085a2cf26d5c2190d9617e206dc26f01b50a6e14d8d129b47182400e8948863f037418f4d9f81a61624288446d8ad211b2367c6cf1571364616b8d90953715142a18133081e2a6a3bbc7770b220bca4d0c3ad1341364e29c82770b0e01bc0698bb89b23072c0724a17942e2e22690c7a50e512e263088642961b2e2417b40e581ca0e5c475489191222c3250bcb071e322d3c1ab835d1452285c5cdc611139617e43d28b9a942f285c16b84e714a622445388e330e82324e3088c930bf12b8e499886d18c129761ec8a398bfa04346544891912236445384a038ad225c6382839717ae2e0471e48918efe29b430889710a5e253c24f8b55156a29bc50b84eb1122280c3988ec492e329b44b8891b17e23d64567497194da184429789711406253c4e5872f142e1e946908ae31d89280e17a8a6d0e16291c4b88a030f4a1eb45378a3916e627b4308894f132e3be46d14a03939629b24b8ca6d139629b43d287ad1b2629bc51c892510c2367c501897105ea0e5c71e8a5d1b472e6c2d9497194da14bc50b8971067e34843928357178525c64b88a6c9b3f29b44488b1d142d364e53687050f4a29bc707875c9b2329b43918a291b17184428ecc0909d6190a0a1c533153e1474694814304f60862449c4751acd22460538a53197624ac3ec889106be0d6c1a489ed1472380c5144891814e294c65d8925116a275c29d853513da38dc52344db9122224c3f787c300aa167c26d875a93f303544fc4d6b8a562aea6b3c52b1b2e1cbc6b2c35b0f79357651f8a1d16ca2a32694c4cf0c26138432143e787ce05fa672c5391b911476273853301da1472267cf19099d190e67285f8899f133c39584cf09ce190c6cd8ba50b520522321c0a7163a28dc1fc8e0d04ee07c477b8eeb1d7e2494495886d0fb2190c391831a899f133c13b80a716ed133e1ad8f3e86130bac69440df8816100c0b780de84ef30bc30884e7099e366a0a8c15104ee0c241d747d58e461f523a3c747014e3b5a6a7c2191a6b03b4290475385ae1c8c3a9423f951e0e5c11f892496ff27cc51f8f2116fe)) (q (ReplayFast.packedGroup 6 0x218417e8f1913e522667b080a71e5e21f60178a748dbb130c2cd85bc8c971c7c6b984ea8abb2024462455189d6148a00bcc73159e05ec00b453581ee14a4720807113160124325806089d31df464a849381ae121a244c431071107b63a681ec882b167c20a447d8ffe05e43b08a7688bf27f46f88a1080df006c25d40118eaa3c8c2ae852b09c2029c39081b5014a01bc28987bd00221ca2228c0cf0e41112e2e481231a8a01642288a8882c719ac63f891f15e6249445a87890f1a30b4357816315122264225847d0842117a225ca870a02025402c442589da200a20ec61d0a3a0fec4b3861d16b10fee04584248473235c329408b8c3a2b7c04583fb0fed022e3a68f070d0a15442f68493086210a403e808b097500be017861d047210742f685ef086210a422584891bca07940ee800b009221f406686dd0a5e2f0a244c239005e1874150844b0e9a107456f890a889700bc30e8239054210742f781bf081e29dc58d844b02722872225c02f04720a8430e841d0bda10a42f78b4103ba12245a9844a89131d540108720889700bc11c82a1081e29344f985270c3a10742f68429086217bc0f2806103ba03345a08a770e7a2c6c20d8a7b09f622d4492876106fe34e4212c7bd1af51076017823905421a140f7c1ef0fed103e30e840f0d0a2e1a11cc02f091208e472d8a3e847330bc53b802f072e107458d873d17ae249411c89f31e3e0b5c212441d985e29dc30e84330e261d1c2258a2f05ae1072225cb270a6a3964225402f9412298c2748a1d146a28fc0178c2f14ee250c58d89710005250e2748a1d146a28fc0178c2f14ee0e5c5048a63039614d456e874714d62d946ae85c7124a238443085e105fe106c057894295bb36dc017ca7109d228745048a35147e184453181cb0bfa07c40178ad997c220f251ac611139614bc3db87b303de2d6c64e44e996a613a454d464b8936110a324c92511c236c230bca770a2f3c541c681aa8a072f6c50e44e9985e00ec53b44db96a62a6a25dc6510ca612ec239442596ce14ec30e8c97147e1094244c0151439109630e8c97185e1ca42128617138610cc0df8b1b027110961cb8c2f0e8e107458d8b0d037e16cc3758bdc883b10942b1841d02f110961cb8b4487f714ec30e864a854329c453584e9124a23841fd8a1d084a09dc28b8a090ba2298c30e82a0884b10945048629112610942818a08884b0fec50e8a6b14e213a449288b511c21744531840f149a29dc2128a3f0f7a334456e442596ea1bca207cad915a62dd43de43fb89d224a446a891f10fe249c4778c55124a204447089d912e626ac5358a71131e1d1c58e8a0907f6298c32c8ab719c2192453b8a3518f632941a881c30392103c23e824319021b7c10b84c315d613c424484db08492bae53b89d912e626ac5268b1b02822d1c292853b1d4227ca51aca71182e28fa1fdcb1d1bca012430e8a3485430a841fd4ad395b22c9c3de835b088f012422344e989d20fee4728a4c832f1ecc1a883a50806102c0b783fb032d239626f8b8889d329ac3088ad315d60a864c78a7114d613c453d84e90542298c28b87f70a76192e5a785b31852042c7a784bd0a410a8628b8a090c9628742e8839b11ca28fc58182a117b227ca575ca71056229da569ca6b14e20ac45694a5b94b6387a569c0a704ee29da52dc5350e6210cc07b81b10be1291632d8cb886970d2c56a49ff8be206c46be49f986ba2c824f5ccbf1b3527a61dd82df063221b44438c708ec73764646876293bb2f5c39c8cf0937f32fc63949979de22f5241dc83b1831255e308889292830d44613492180922fc2376c3811cb91aa62958c78822f0d5c29c811713f109ee1c68f44825b18142f641278c26139c13d86b910be04b409382188bff1ae432844498e7e1aa467040e9874a03a41854329959e112419486ed0bfd206e56881b88f232d8456046dd85d21e421d5c953075616444a9848703ca1b741888b41085a17ca36ec95303ca1644243850b0be51b0e02f86991bd50536550853101da053428d45ad991a3762267c66b1abd12864f380bf14810b061eb8d7681f32e5407c8957099e255c50f80f913c226244a889b9144e289436c874700a608441aa8a0b072e06344458a8d124a24ac47088610fb2206c14288570dba190207cc9bf144a289c2e380f900a636641ae835f06ae287c4fb8bcd12810a8e1e58cd284fb24843b040778b5a1282029c7591ebe1d1c13e8b91132e0a8c5b280530f6e3a7403b8b430ad22d2c4988b2f17ae00ec4f54077932e1d647af860b00ee014c3db827d058214ac3978d29099f00ec1b042c18eb23d7c03b899705462d9413e8b910e46182c6728ad506ae000a03bc7591ebe265c02987b71d3a09f45c882a316ca1c8c52284e5196a0b045a18955123d014e1518759132e3d7c305827d00ee27ac6cb80528547265c3ac8f5f0c16029c3d58b4300ee27ac57589e9132e1d647af860b04fa2e4403b89eb15a60a8c74e432d865a180213ec9970c1a09f407a8cb284fb1d644cb860d181213ac28f852f1ebd04b62d485a5043101de4cb860b00ee3a7413e89e9132e1edc1c682d90e8e365c5228577025909f64cb87b70d8501de3ac84cf13fe0e3416c89970e8e346c5a1856907522c34492891f004a098c0e581c110c221fc52d89991392199c69789dd173a) (ReplayFast.packedGroup 6 0x274409689ff0cae07862fd86a70dca08c447f41d3837e17ac0b489d5028a36a44e8821103a6029c20e41d3938a08e44e78751005e000456081390e4621842b789b9124a09bc4e04169828a05a44e48c0303a626f43d989d083a70fbc108814502d227244e88c03185e1e941fd41d18d0a17b4783874d1726306a0b4c14513a207444de8169139e1d34042808303a605e41fa8f0907820dfc0f0855882f305140428081110e222441f8c5502f107860428083010e078432b86e91202242441f87d905220fd40df8137877604da0f0c083010e1dec3ba85630f4a00bc2ce83c10b82122c67b41d3828a27440e889bd0ba608444da8ad919cd07466618e4f05e22ba4117835d138227144dc89b5135e0b5c68141798b062c241104169985e27420afc6b90e9a19fc328864f0df61be4134829709220b3c4628a92828b18444e8413797fe26e2084caf10211032e213851281530ba42d5409d98b616fa017c02f013a255c29788f1005d0276297802f185e047404e8a4d125e2c6c53d80a916fe2aec50e40a9813a00bc31288af164102760178ce5005e14bc5aa802f0a5e047451f89f3031a287404e80a909c2144405780ca813b00bc4f98969145e0b5c6178a770a5e047451f8397031a02745358ea70db208444b989ab13b229640bc815f028a11f413e8b0d017624a449583c3078a1f6426f83f704c2144c15e8d1f0836215442b87ef0f92130433387f8813b00bc297811d147e30bc53b809d0ffe05e40b489f3026e063450e8969072e0fe413e416999ca00ba0afc0af028b30bc0bc87ff005e14bc08e8a3f14ee04dc50e89691a8e28ba09bcd6b005d0276017852f023a28fc05484e10eaa144405786bb08d211c404e89f3031a032c5aa8a1c819700bc4b48833145d027608e8c2f046619f406583b10d02018416481d2804b08c41d48a7503a21e445978231013a1f1439e838d0ec2123443b8a3b0782098c0ce802511c604dc3e7881d14da268c32b8d150a7a0a2c55383b5058a28ac53e8a04813b07441188a6d165e08c43ac87c50e7a0e343b0848d0ac61e441318657004a06fc1d4819d10ee0b6468a853d0516301c66d8a490fd621341628a05028a0b340ba889f013a28ac1a0823503fa17d452f8f5f038a2fdc0af82470122078204ec791004a2cbc3e2873d071a1d842468263033a1f3c40e823110ee0bd4655809d024a2a9c0b483e682eb3a041a0820502e90b160df81cb17ba297a145c28b0c1e2812145c1cb0c06297a100c0f3015907863e7881d1492158c08c8541024a29540ac875502be26cc35e821901e608020e8c2c5165e1cf41c6823107521d6436c87610ac61f1432b82f503c237cc3c882f50eb22cbc11883a90db21f1432b866b0e7a0e343b0856303c212b4665887703a107867408a551d86139c0f041d183a204dc532828b03422fe442441d1804a2cbc3e2866b0e7a0e343b0848d095a332c0ce887705b21f3c3f58145103a20c4426889f03a20a2c04e81a117150a2e39e838d05b20ddc532828b0f99140e4d1896b15150ea6053823114aa0b1659782c4846308c41d48b2f0f8a141c1508c510a0619ac1628a4e828b098c41781448463141c1188b2f071a2eb2150c2a10a0f0ea41188b2f014e145c2838a628a2f029c0178d290c2636a2283c2d114e1140e1628a52880f0d6c674423184622d8459789da87cf1a5456d43a9871a2cbc3e2865716c20ea2118cb2f180e2cbc1c6875907ce174c16889a90462291a1f3cb2f071a1f1432b8b6114860ea63028d8285432cbc3ac81fb17b509665978ab3054209642e9823100a50e863aa85fe84b30a8436c8b2f001e21dc1e088e3026e2acc246865705b209640ce8b6115c22b043f581bf11ea19e43158d6300a50a86597800f10ee0f044718137156612342db82d904b206745b0873d071a0be401180950fd61f8c418884d102e0a841d48a8f190606841d081d08753291c5e984068743003c09b83c105ea084444887390ffa1f3444180690d622bcc092853f177d0a865b08b2f071a0b6400785630ff509be39e838d07521f143b08ccb138a195c2b189cd09c207863aa815f08a106765b0838d05b233041c68b2f033a0ea44e241a58c1e34fa0cec19d13822cbc39e838d09c21d842b18056833b2cbc60341458baa06920a1c4eb132502a605380a90286255c0174143814e00bc297892e8153029c0a2802f0ac602a407d892f0a66029c50e8c2f14ee33b452689f3017e145a054c0a7005e18940a2814309c239142c48d290d7221f467287550d0621641378e7d1246370c0ce8c050e42154c54a80a907cd0516053802f0c26029c53e802e8287158c0538143028a29dc0f088d7005e229c1d082a1014225242f685070a050e86053802f0bce005450e8f37005e0bd44b48ef683c3029c3028a74828b029c2c68899090e04b453a4143814e28bc1d08a75014e00bc30f8f2f14ee185c0a181e1149a24bc29d814483c339142c481e08287029c30b802f0c3e3cbc53b87bd02861cb40a28ba88c2f029c017861f1e5e38bc00a87bc8743029c30b88d7074200ba30bc0a70c2e29d443ec72b005d185e053887d0c2e161c5698a748c2f029c50e8a2f05ae21f44f98563149a02fc30b82f114e9185e053861690fb029c43e8ef911af029c53a4503814e293479181bf143a33b41c68503124a))) (q (q (ReplayFast.packedGroup 6 0x3265a080c8820f03741f340e9874a03a404681070e3a2f02064c0c90619057e1d28bb900a238aa09ac37506fa04d455341278e6e0b8a084c04b003215bc26987370cd608dc3ae891f15e621fc60a81630a89021e5a0871f0a6e021a083c40b04ea0232065cb410e3e021e06a80ca803300644d14085901617f2040c0eb196500de18486191e4e084a01ac5b30c0e1b4c45f8f4c806718542988c4e8033272c00c8adf1329006600c87b3131a1e944d58c2f006a1d042ce861100662a6c4c287d50a3a2622019c0190f4a26ac2ce87410f66263401a8b0716a602144c440198a5e02044d380350032267c3d587b7007626ac4c689850e6e021c4ca803313023cd46948989024e1c8c2b18b6c80671eac4d587b7131a02044cc803b130a00dc019821f04b220f2043c7370102266401b8033006a15a42ce800f0faa24944c4883f1e6a087c4c040198db2021c4c08613184e313c5408c93156a00641ad8e1d0f7a2d244f540878db2021c4c687ad020718444b38b5b16b1021e0408999134e19ac36c803700660fbc3de80a7132a32ec492883f1831020604086050a3902064e58081134e2b7c4ca8989006a1e943d989ab131a1d04043859d010b1f544c2408195be26544c482d30c0a041c4c282d7010226ac3918c4910d621c44368b2f16c2204c49980850e52040c084898d06ba1bca084c73b17ae2e5c6c385631bed040e3db8b4b1319020604086bf1659020604088390de50206040898915be265439d8107130a00dc01a898d17ae24944368102820f0b4c01b8035002a0d5c1a88355133e25f44c689e91301021e1698355130200544cf8351131a00dc01980350e460f1c41d8320810b0b4c3028037006600d4292852b0a661c9c4c8897d10d2041c05f818d130a2c8c4c64083868e1f82040c0a70ad2265203cc6070bf217f422085f1036212dc275822480cf1cf43a48a5680cb1ae43da860d0cfe34fc0af406394a630bc52a404f8c26253a025c0791362274479f804b00f226c44e8808501060d541ad8349136a26f44dc83c70e460fd4443886d16ae2ae2025c0791362274430989d90ab2012c4ea87a50e5a303c4d789b51b2e0202025c221137a27644e885590e7615a40278d4d0095013e4e8807913620d544da8bef0211012e4e7855913a227642b480791362184c02585f8809b184c595404b93a201e44d8808500ce0194031804f0096021c02686a70d92259432d86e5120e2354594852513ad08864ec89d100f22cec4d8421d86b632da0f5c4eb0299067626f85290e6105e61d58515086a10b40058ac482d318840f1830b16be2d0209bc73f0f1904b617483a51d61020604080831382134c2b28527198904261cb8f0880f3019c0328063009e012c026812d12ca01e416a8109136a05e44de89d10e8e067461789d5072e05a47848137110e06fc475419d93a2273c0bc89bd021226d40f589090fb20e04784417993a204244da80790e3e0134033804f00ca012c031812d12ca396c4e7819d0c0a190a084c17900f20ba44dc812d135e042410e89d513a2021413b87b30f4a27144de89d90e46337210ec10900f20ba44dc804d00ce013c032804b00c604b44b28085010e274401d89cf131e196c37288fd04422bcc4de84390f5a2762084c10913a107f6213850c821307f403c871d009a019c02780650096018c0968965010a021c4c78109137a0874371822180f20ba44dc83bb135e24243ec8c70843b195c32c865b139227543028bfc82131844591407993a204b4026804f00c60194033804b00f2258408481bf009a019c02780650096018c4b28085010e0a4441e883f11be240463d89d5185e273c4c786590dc501e61088109043a274430383b70bfa01e4110421d837e0872110c51d183d08764e78607010a02042fe85f903e21a9c10e88430b05074e3038d8f14b61bac05a4109821227420cec06700ca018c027804b009a25842408b7d0ba104260ce89d5185e273c0968109136a0134033804f00ca012c031896503d6240447085d1139230bc10889cb0f4a10720cec12d0e8e04244da804d00ce013c032804b00c6259409b8169137a396c0428087139e263c0ce86e482d30e5c6488f08826f019c0328063009e012c32b83e9187104264e88109061e0c441a8837f137a3c2409b888913aa315401d81eb139d04264e881090a4a04dc0b48351168d05a64ea803b139e07ac48487d903a626f209bc9d1185e08844e789bd03d624243ec8cf702d204da110c3a50ef104264e8810903d607f64e78c2f007627520f5c98f0b0504260bc89af015e0204041810882f32d4c4e8416986fe0e9478489bc828b034434d80e6825b05140968169128227420b4c9d102d22754096803b139e05e44de41e194b61b24207417982f2074e1c38f08825b05a44ea808500ce0194031804f0096021c02681d3139e04b44b0866b0dd205a44ea89b5033b067447f412d83a6273c09689b502d227540a28085010e17bc32b802511fe1ba20e9c12d03a634ec4e441d3936a05a44ea81d303e207840ce883c83c3072c04280810439074e0a28800825b26d40a2821100ce0194031804f00960134096896103d606c40e98801139d074e0b489d5028a0214043866b03c22742096c211121e26d40a281d3025a1c4c4e7412d936a084448781d302d227540a28085010e) (ReplayFast.packedGroup 6 0x362c511800f13fa25740278a330916284407d84da809f396c2978102809b2c1c4f3400f946e01340078f190c2630bc2978f3f19262a045e1851b02f608b42d884bd17490136007877f093d003e02681fb001d0136266804f009a2842027c00f0ac611d42958c8f14ae02bc4ae8f3513ae288c1ad8a330872361c01788610f56013c4928a530e8e2772007c613014a29046cb80ff1422029452080e5185e18943db87ab14ae28cc0178397001e24ac3ec8f3713ce300472a80f081cb029452080e508ea295a072c0a51482184c0728a3306b62caa072c0a5148203fc508861301ca24ac3ec8ce513ce395c7018a2281ff0294520804d86aa0132052c0a51e32279a052c0a50a4e18a407f8a5702ce0d6c661416781fe295c05f8007149e28cc0b388bb15f2219c3ec88cf072628cc031895d093e3cfc50b8349031a288c07882b30b8a145c1444167946603fc52b8063017e001c527821112ba13f43878709093e3cfc1a483f5031a03c444388d112661714634878a81ff18a405f80ff09fa1c3c38b8f3f06b606ac1cb8a3281ff22ec45a8867124a03943958a33001e0e5c0178f450eee288a072c007149e294c3358c7f0ece00bc10e8a32802b0f4c2b94007800e28cc6ef8605142203943028d7b000e28cc3d98a57002a07ec5088bdb124a218416c838d14821eb4017845f17a61c8c6de8b2113cd03966bd800714661ecc52b801503f62f6c492886114823cdc6aa89e704f6288a00ac6050a5635ec0038a330f5a00bc203872f06a20d142ea40079af6005401787ab000e28446f287f7000e029658e8a10800f35ec00a802f0f4a019c6bd8015005e1e9452b87ab14a6039451180ff13ce14cc54f89fd000e16b4052400782ce35ec00a802f0f56294c07f89e70a662a7c4fe82bb01ca288c16b87a514ae0e5c4ae8a4103f62f5c5868d470f3624944938929037e07040e380c101720f0c1e288b518aa235415682890b7a12a400386570e4a17ba0b3cd7b002a00bc3d58a5301fe279c2998a9f13fa0aec0728a230f4a295c0b383bb0f35059e1cb81fb0b76253405240ff802a00bc6bd87a514ae039451182d716e629041cb87ab14a60294492886101fe30da052c52b09be0e5c3b089dd151a158c3a886570a1a323c1d38cd7086a12ec0dd80a481cb00540178d7b0f4a295c58389e701ca29040fd8b1919a10396583852b114e111a00ac3ef12ba1dfc1fd87ff14ae03944fe81670942294c6b480151422179c5838a228bcf1c8c5f284910f1607c43538e2289430fec3bf83ef1af61b643de44918e4612420b3c3fb0efe0fbc6bd87bd03a60fec4f3816714ad03961fd8a5707de257478c8c3d1422179c51180f10e460b5c21c80e501fe12822f3cc3d14223c644f383fb14ae395c7798a4087f70fbc3bf8d33185e0fea2eaca230e46117a25cc75118be33f456184b901b50eb60a983ad061917063018da883131d6c4a381888b6f33ec6398acf0c1a1b0457b45ab8486090427f458392be2b6a0cbc7b31a82065a282c50501ed09d602f88a4832f065c5c6827512a5156603985108a831b2c32a43e38eda319c45042cb91b61df44a982cb01bd0abe64b82ae83c32e1c0f08e1a85870b0c5e243af87c20f8a140c0d7050201820a8c1510be5097642f81491c26086206cc17b01b1089e4ad80768407263c1018a66829b19a43338236816b295439a87f1156e297c43b8af912d61d2c5d38a750a82130c26280b50cae121c31f812f0e0e1c542e685cf029a32f415b825d140a0dd46aa8eb2829b0edc1d740b594aa1c6c05a83891492089c20d84d3029a13ea2a0cba70e9629d452a87350fe22adc52f896b0e3615042ac8935126e315446a86df0cae02d411385bd029b053475b45598fe2223c615878f0e0e1c241e883cf0c8e154e3ad84fe8a83197c37388ff11fa1fc4579863f0e0e30aa1d7c23705920a2c3c782e7126221dc1be42478a96151c1d7856b048d14fe78082368a2f0e5477d4507851608da281c261046d012e02585028897012c69540198032012c22542678096006413344ff8096006468f44c180960064320413b8096006409d44b78032012c50044ad809600646c844918032012c36740e580960064072448b8032012c3a9440980961022222c04b0889107e0258019083d120600c8a6888fb012c00c8b988883012c00c87c68877006402589d288730064025896e828f00640258146884b00640258d42881f006470b43f7809613fa1edc01900960f6a1fac01900961f7a1f4c04b00323af21f3c04b00322fd21dbc019009635121dac01915050a0e00c804b0505046e0258019023505060258019028102de00c804b016d0ec600c804b16610ebe00c894a875300640258d0086ef006402588bc8063006401843418032371a181c0191aa50bc60258da080b3006402c42e3803236ca169c04b00323752164c04b00323542156c01900960ab2144c01905110b1600c804b1a61002600c8008857b012c00c8d6c852300643e5428b80321f0a13ec01900962a22137c01900961fca130c04b00321fba12cc04b0f9d01560258054848f012c3f3423980961f2211bc04b0fc508d600c804b17a108ce17883f9185e282c67983af1c7508c6029875c845f0d340b4843b0606348a110c0a7074a1d2c3d48424843f18546e94209922a0c1a0b1c20900ed)) (q (ReplayFast.packedGroup 6 0x3cf44fb81270396028c33b867501f2288c54e8569014a2c34492891f0e2e0b6c16e8861120621fc25b82fe81f330bc516804f144214e464b8a2f15aa1ccc50f835714160e5c79e89f70396028c32b85d301f220040b383a080df2ccc4a9827300de08841d786ff155d08860378111044208640be8c5c84431b1c30686fa843b0d4c2988cd8842f078c243800b0ded085613083f683f711542b6854282e305c404184ea83df0a4444d41d381260c720e7c1cb07d906ee16b83c712c5013e02781bb0383184c4e5852f1502146c3cb8cbe8377013c0dd81c1009218444e5852f0f562f0a0e0c04f16a6184429d8c97107200cc5cd41bb809e089c02783250da639e41d78a910aa106de60584eb065a148a0b5c6c9176205a660584ea82570ea42ee41039ade13ea027c04f0206182c28e411d95e61e3a081c759036d02965058bd7143d013e3ac804f014a040c20e86111af616cc4f185fd0dd6202a081c611014a00bc2bb84f10eb214bc0818adf064a36a427280070d4e014c2ce846d141627dc5128a1f144e280c12b40a582560bd4017875909e20a844428931023a167456f80a4823b14bc0178adb036e04740198cf282572b7c314812b06b6309a095c0071e3218a401785770eb205a4607812b0f7905a62ce89df141628340e78c24825713c4272411782d2314c21881f6822b116c22a82410a0d011608b8115008a1664663885a822f13445c4411582d627c40e0804514ee28f40dd811709ca286c78a81151b6e2c1c095864d145905ae0e080450376045c272816b1435070672d81bb808a06de297810382062dda0c3c931111e24cc45a857109fa04cc2a241738d6207d43e9411782e6045c503417b850608da0b9c1730e56395c0c3411782e6182c08b89f1022a29840228a7702f628b45738519147a341c50d4197876a177a0bdc31502f6061e0b9860b022e14ac157417b972a05ce02281730c26359a0b9c921022f33945838a2d16a6045a0b5ca3d008a29dc7748a4a822b01146bd852f022a1ef4022852f022a28f430e8c2702d630c419f89f11436074c525817308362b7c0fd885b09dd05ce297807882d71874022852f022a28b41578de51e32045e0228dcd14ed045663a840703dd01160228b5313961eb43d586111e32253c08a811682cf0a7c0db404593961eac3088ccd13961eb417689f1147a1eac5378a1b02ce01145cd41678f5618e47438bf10f2e3a5c0244117931e3cca08acb751735011610880a7000e07ec525852709a6327c05f8e370b36167c40a88bb1e7e01143ec83490fba28b415982608227006c74d40fb85d635ca070c6911df9028603081f702a60852008c0a10021034e2288e80806314b407d80d306b2011c01888a101c215745dc40e18e9a163c0268eaf01c2390c08984270079034e7278aa309be0cda018c0d3006103ee3a685870cfa1aec5dc8469118903c663985a90219032e1d2801d0ef501be2c888da809b163c4a985870e9a092c037403186b21262007c16b02e60452003c007149e003c4fe804d01f6294c0188a570f4a1d2c0658a33057603c4528898f0cb20e6c3708a11121213b43ec811710060dfc48888b913cd045e0188a5701e2294407d8a53000e293c00789fd019628cc026898f0736284432c82bb0dc224243ec87a5022e288c1dd8c7116a6279a08bc52b16d503c6026803118b2295a074c90d110e240461a40cb809a1014026803114ae1d2c3d280cb170601dc31c40cb809a00c452b874b0f4a03ec00380cb06fe1dd465188028197001c52780fb14a6003c026803114ae032c50880f113f9032e3a58913032e03a41104031809a059c202875900ce03ec529800f13fa28cc15d8007149e19ac3ac895d019629040fd8df5124e24a44958c5511aa1f6460b8c7d098a00c408b89e6806330940bd818708a60e6411c82930061045e07d8a53000e293c00789fd146608fc5a98a108197003c4fe8007149e28cc07d8a53047e284402681670ea21d640dd811701aa0d5c29c8ad5019610fc4ac830f0a1e335455f41bb801e27f40038a4f01f6294c15d866b13ce0e1c0bdcf2b0ebd059e07d8a53000e293c335800f13fa263c0b3892d1465059e0b38a1101f6263c528874714a6001c527866b009a1d6400789fd12ba31e4292817b148207ec6fa8141124a249c49488e11022315446a853b18f632044f382171d4105ee02681670d5228420b3c0fb14a2294c0038a4f0cd6003c4fe83270ba103ee00789fd01f628440038a4f185e295c02681cb0272314425540fb985e00ec52b40f194a2072c57a85d080c719ac15d8ca0809b00bc00789fd000e293c07d806314ae05ec5088167146603c4683804c82f703ec0318a570076294a0b3c0a5148203ec5ca8a5281e328cc0038a4f001e27f44ae8a2301e21c8c25640fb814a290436c80fb02ce1ef46c74167800e293c07d8a570cd600bc00789fd02ce284422f86490ce1059e0528a4106a2246a07fc6af04f903ee07d87b3014a363c52040fb81f6288c0178d69001e27f451982bb000e293c07f8ecf142103fe0528b3d148103ee007802f13fa28cc39183c7014a290407d8c7113ce2d4c22f40fb910e220c4368af30b0502960528c2f09b603ea074c74d185e1ecc1a883a501d21fb40a7880281f700bc0078d8b0ba903962078c7c814b00bc52b84f103f6) (q (ReplayFast.packedGroup 6 0xe661a28ca68727186c7054179875605e20fdc4d303f5044e03e811286c7009c20f403f8c2a00fa177c027087508b6177822c86c31c8c6f3435f8672285206dc75101b50d761538d2c86b71b0467d43478e96315a19ac34d0779020e1a3808284ab163c40442058d1212920bec68d00cd020e077808309d6081419a860102fa148a0d3c561000d056e706827b064a0c3c3a18d1707021f545da8931127221dc3ec833d06ea145c1f8809b04aa069c0ad405781ae015a069c3811db9004600880d2816b004405a402d802200b21abc011097105d6008817486ab00444c1404b8022012a1a9c01112d906ce00881b286a3004475b434b8022165a1a4c0111ebd0d160088ec6867f0044740433d80220faa19bc01118c504060088100865f00445d3432d80220d8a194c01114090c9e008896a864b004451d431d80221efa18dc01114cd0c3e0088a2a85ff004453642ed80221ee2175c0110f750b860088a7285430044524427b80222862128c01113dd09260088a5e845b03d43e841c18cea397c16388cf08f616f20ddc07709d632a43d140a78022019c5398a6714be281450c8a45150a11aa033c067014e3c5206fc7410a9501ae008896b14ce048c08f827a809f0eac274404581be1df201dc251045900460088d8b054100be03581248033172c00c401191ca00bc0088a31009e00ea008c1c1005e029c00380110077322c02240119b1600441dd8749037600ec0278569148e283c3cd89fa83830704017cd8b00760044017874307f238344f64247876e091a0ddc60b03761eac6cb860b0376325c0538c2f1b1614cc12441bb807606ec001802f185e0114027803b0e4600441708a0f146200941e08b07110a3d0a170c02f0e4600440dd860b069601246cb852b06522caa0ddc02f03761c8c51b8010837700bc6178045009e1cf401d82e1141e28c401283c1110a24c469b8f4311663074003859909ce115c29981ba85c3395c0178c2f0f82011216ec0a7000d036676c80d9159d034602d80d11341091e12385670a8d0abe28d80d90a3d0a6e31f85ab0c790926022804f04920a6a01dcb530c223334617803b00890ab6012886a8553167472f8d5a8543272c30887b713f22d6214fc1670ca9038e3b880e2853b06141e583f2852700bc53a427b88b6115428342778d5a3c6a09fc4850b7e08dc09f839505f105e628a8179086a17ac67741d3812e074a13ac33d05d2002c2d789f484e7082c2a8426b96820c0461941458e42181c0a2864a83df07bc22e425785ba0a42128cbb700ed04d66868134845b1d2c3d48bb70459092e102868b07ae2cd407a8e6b0c0108ce3d78edf00ee1b1c59b422d8f3e0f7c5bc821884430774642421583ba06f4128830a83fb0ba419c84e31622100407a830483c30ce4174832e81f303dc0fe80f8827b0e5c24882d7027905f6154817d097a086208bc34d022d05b619c82e907ae1004182816d1429076e2be82148193032421580ef142613ac67c8522833f2fb41374183833e0b8418d410f8f4e1d2c0c18077199e2abc1d74007800e2952063c359018e043a0dcc1ff0aa105be303894e824f181c27580f501e610a47ae841881f303dc2ac40e9859a100c5858d3f02de0522052cb410371022e1c182890b890046052808b00221844613836101d230bc01d8a2c81d30044052808b0c22309c6668360814b00443088e5b16b1022e04581c1145d022e0458a29185e28b402787c11441022e3bf86130db2224c510804f145a022c59c8a1e81171dfc36c801101162a6c505408b802227841f786130db2224c51083f90d3d004604585391b6a004439289d71b6a2d4c50580a5143e1edc514808b1b9600443928539160228b44fb8605144a19ac6a586490b4d02966da80110e4a022c29c89d71b6a0044392808b0a722c944fb8011144a029451680e90c1628a2008c08b0a72004439740a593ee36d46178a2505ea0fbc51482bb0f4a0292074c127047d022e5a78a21009e28b404587a501d2367451240e99442013c516808b0e961e9456f835d143e30bc514835f13ee0aec1ab8a0b03960e0407486570539022e510804f06ba287c5168c2f14520d7c4fb82bb06ae282c0458a25014b072c50f8a0b07f23834376401186ba14e43948011145a029405387bd03b6158c07c8357141614e433e86930fca04e2052c35f13ee0d5c505835d143e00445168127014a28a411f8a2514460e5c2b48761124a2184135827503c1004600882210a721ca4617835714160d7450f835f13ee34845178a25046608b412585390e521dbc1bf8c2f14520d7c4fb83571416072c6908a2f06ba287c68c841b1206221c423424b8a723484517835714160d7450f835f13ee30bc51282330e9a1dec02680f70c8508ce5148a2704060e6a116c53909be0f8a110c5391a4202941af841c83b714e4394835d014e138433e85110a1a00443de80f9074e1a4c21a81da81f303e45124011814e0d7c1ae8357185e09dc6c9837f1c1a08cc0088b69122d02966178a2d009e288479e89f70a72288c093873315aa325c1ab8a2f14162a742b480a5123e21fc09c822103962892110c1bf185e28b450f8397024e25444e18a2717ba22b432b812f1c221c243858b4d012b15142a1809508b6115423e40f9985e28b40278a210a721ccc50f8ad506ae282c1cb8c97145e) (ReplayFast.packedGroup 6 0xc9c121824504fa0d04178823901820e2c554884a89170df43238119089a069a23dc32704fa012c11c81c503010dfe197831b08f2083e1498325078216741e985a10b460cbc2cc873f15a200bc19f830f08ee2d0429180dd01be1a9c571878a81bf103418785c70bf2180430781f1041e0ca4352827f1336135c025402f85d211da002c6570636198c33285d30692117c234818b03d213c4002802f04f603a419284f1052607e41748327031e094406f811d878a11da06fc565184a233c46680df02390de61fa83eb043109ce269856517f630920c7c4e3031e37840778c9904e507e617483b9078232b4271832506722c4457781e0805f00bc3538cfa81a71214128402f83f20014149873f0cca198c2e3832706f20dfc23d870909ae13540698793038a24cc498886110ee1fc40c0837d00aa096444e881d005e2fa223dc3d305261cfc2e385b9023a21741f3c99307a309445e483af9ce60ca21bfc48504a238dc08e88b086f31cfc33283270cae0f3c1e8831509a61594242825106f238dc27f8d1086f31594269811b11821d6a0fcc2930cca171c193862f06fe07e41d78657062b0f0419287b505fb0f143ba877307ee23120fcc29306fe0f041928367048a18bc1218635000a1c24094848507820c9418a873f0cca198c32c83270cae094417e886306f221042b282f108f620d442b81f906510dfe122862f0c6a0014149873f0cca198c2e3865701a61c241f3837f07020c943da81290efa158c1bc848518460942242c60d08a90f9e14983e708fa04a4641447d864a1a7c48c825101060ca21f3c11d10b90de64328b0310ba21fc43188ef0b8e0c9c1238bd907a605d64c98250825306fc0e581750651046e06088b510c214042ec818081a713c419385b90f260c0c4998237116a21842bc81810bb2072c1f3832901060d42002c2930e7e199433185c7064e195c19f830f079a046c13d800501a618bc2dc8793060624cc11b88611375034e002827b061e0f3439f85c7064e034c09487930d4e1acc35a81a50652072c1bc838b15ca06021bcc239046e09f4181882b0e3221e44398db906f904a649989311b5e21dc63b828b06ea0e2c11b40d3861e0f3419280d30731001613d830f079a1cfc2e38327000a09140e2898709a60de423e81a5064a0e641c08129126506963da81a488fb0c3c19481f310de2c3a1bcc6a702921e4c0ac89331262218443b81810a7e0df208dc30f0e7e199433185c70cae046c1228987079a134c1e2847915b60c944998931126e21b443b88d515da0dd4194837f0ef6158c61282918066094208dc30f079a195c23e86b30d6a18bc4c3832709a6135c26a8303078a0a4411b847902360c941c2837888fb13c439f8327075e16e43c983c509a20c0c49b8479046e23541928aa515a20a941a8447b8f6a0f144bd83f70ee511e63da8ac6875f1cfc2698565105616e446083cf07a2154c2a141e983d20c6a05ec579017907a616a85d30526171c19381e9064a11e41d7847787a61c821d7c70b0e2e16741d7447588f20c9416c827b0e161c5c193847700161dcc2b183f70b3a11d223cc3250e161c5c193832f078a0ebe60e8565075d11de192870b0e2e0c9c3ba877d065e0f142b18475983a0ebe1d7893083d30d5416c827b09e203a63da83a5015204b4563877d01d20f140a9843b00be36540f48de11cc911ce2db82a088db214c1be437b8e7e1acc317846d10a20dec1ba811f059111c620e8ebb000d103e5588c891c4e103a237c27b1b020c3a0c5c46f054106160c581850a0511ae1ba837d081211aa06fc88f10ee167439f86b30d6a18bc316846d0ad608e413e812101be1c5c1be446f8ba616dc22f42478c8e150c12284d9048d11b639f86b30d6a18b42a38121023e140a235c12104f9119e44788770eb6047c386434785b20f0439f834712622f543c787090c5e18b41ba88510a850d1e16c8877111e0dd41b28235048a13641db400d801a1afc3ce834708cd11a62e9834908be1afc3d3874b0f3a0d1c3d3874b001a119e5b88aca875f1d1444783af08b6150a1d7c88f113e0afc17283b6874314a423c416b82d606ec38d874b036e0e843ca85b315323b120dbc3af0da6089c0db445f86360bfc32c824887c324fc61241bb8376117c5bd83ae8377117c3cc83e1181606ea22fc227108a389445f821888af0c6c32d82fe82d709ec174816a837706ec30044559812050a229c0dd037108ce3a58232854b13ac49e418f9bc20a9427140238e8a008a00cc121003103a630780e881b314a406c40378c0e00da0bcc18f02f107ee3a281fa82271b4c08944518a7a1652223c53d0ead110629e85b0887714f42c944398a7a11da20fc53d08e5001e2af8006883b155c003440f8ab6001a203c585000d10162c480068807163400344018b0e001a1fdc467000d0fde2c5800687eb16a400343f188de001a1f5c5a5000d0f8e238800687bf11a400340218042001a1e9c4e7000d0f2e2708006878b1d3c00343978eaa001a04ac3971885008e0118094838315ec0e0429b8e8a0a6a05ac74f01690f0e37786f081d30d34074417387a605ca1dec5e309810b1e39d82c6804f009c2204379868a0de206cc08701b10aa639d82a8830f134c0c340f181e235fa01bc199006d02063068080874f198477143a1844e1e821cdc34519d5))))) (q (q (q (ReplayFast.packedGroup 6 0xb843a5803704f6001412482dd0cae06743038389054202142f7841b062e134c2b281bf09f61ea445d832510ce37a201bc0050492000414982dd0cae0bd40b58e8508ae00dc170871f0e3a2d0408984290be60c043bd8419092a10e201bc00105260014124845705c21d2c36b8657018d000600282490cae000413d80a9006e031e0ee88fa81530014000827b0492031c05440b58c062d72054c607061100de002800104f6195c124803703ca23ea01bc00506360334150800104f6038432b8249010a0c9c01b845705fe080c170865f0cba0a0c36b83c509a602a446789310dba1e3c1648607025e039a054c3c5064e223c11a80b4806f001401b831b019a0a84000827b0cae092404280c70efe02a4301885f09d606044038f4d01ea0d7a0c0c60310be0bac13882248153092432b86030bda106c36c873f01c21dfc19387590506217c36b83c509a613ec45888b510fe150c3ad81fb0c6202a47778265067e097407a835f064a0f0415e40e18efe092432b85630aee159417083c519de1dec3b9826b074a0c745ee81dd0dad0216042835080030bd4063800504920334150877f006e0c6c193865700020cfc0c080e10ac615dc24685650af20b841e980a9078a1dec3b986d9101e004418e88c508561b0a070c0050492181c3bf80c7000203841e981d708ae0b841e281a50e41075e3bf800107a60cfc12e819581ea06461fa852281c30c6c0028249006e0334063877f00020cfc0c082a10b3a038432e81fb05fe230430188b51c6e1154128418185ea094c12f82630cd2099432f82e105fe25dc301825d03ce2c7c07a81b5152239dc1dc8e5d0649038600282490c0e0c9c18d859d01c20c943bf80c7019a000419f8707000a0924150873f006e195c2f781bf032206541708457071a00945ed825d06f624c44928927123e05643c7886111de21fc1e7818109fe091a0cac5ed067e0c5c0ca87b5034b0cfc38f85f90bfa0d741958522832b302436b41918e361c7452e8d7917460942063c00504920334150877f06360c9c32b84650c1209ec0c8845705fe0b8432f865d0bda031c192831d062e0cbc1e2856501c30e041a340c78efe001412482e50322195c00280cd08ae0b840d282490c1217bc2f680e103ae119413d8037054206fc18d82ff171e24cc43082490c1229f418783ed04a221b42fe81f104520c8c06e842901ce065406341a5860609220c8c00504921dfc0c882e5019a0694181cd55079a0c3a172cd55067d069632b82a1034a15dc124865708ca09ec35b838d187d069616682490c120b840d287b50bda1c0c36083170e360892145c325078209d634f808304a10646002824906361cfc01b8d5704921a9c3bf8d55061e0fe43e981f1177903863048f2c806f00dc066c005033a092201bc0cd03221c2c00182a103220a4c01b87150636195c070845705fe0c74170865f0cba11d2070c005049203841a882a1019a064401b832504a2063438b865704ea07740f286030bda106c14582e105d615dc79d84fb097e2dba145c71705aa0a0c1438565078a00846328354850f0f8427d4283865e1b5a13ac0050492195c5ee40cd84ea033212cc40304b109d600282490cae11920c8c355019a0bd40b5414d89be14a421980711c96262c1d5853500be1142070c0050492195c042c60703d602142d940c987820c92054c05511ee19ea01bc005049202a416c827b01920b8401b845681930d5416c827b06860e94096827503ba0322054c355000a092405480cd06720b5432b8c6501c2342c07b8e4d058503866f184ea80db14940368350815302a4066c2d904f502a6054828305c2115c16a80050492195c19c80cd1a16180c0c840cd8056028430180e081530a0c1708457000a092416c827b015218640fb40a985060b8422b82d5000a092418d833901520c2c0ee814d0cae0c9c17382e5019a0b0c143830706be132436086030df10a1e3f48914829b001412482d506720c2c0ee80a905060b8422b831b064e195c3d7844705ce0b9414380cd825e03340a6840d05150a1e16a833906160774054871b05860a1c48a830706620f643018a38850f0774039819107f61bd425142838e161c5c16a8711000a092418d865705b209ec56483a505260a0c19783c5008a1df43da82ff04063054498888f016a18d41b9854a808b04b40f281e303ba3b0419c83a50ed60eac1d680a1008a245424e83070bda0ccc301828685070b6413d8ac905260ce41d2870b05aa1c4423c877b0406158c1d583ad05420d441618aad07ee22c42ce8cde83d31cfc63686b503d109661fb806083d30a8c5a8827c804f15e406080270a01062e192827b0e7e0c9c3c58b5103161ad40c28cc9046d066e242833e83171cfc15182830f1505ee430833f105613d467f8302824b13c449e83508237094429180dd033500162e9818b063611a4149873f08be0d2433286630b8e0c9c32b81e9000a1664197859d0b4616841e9837f04f60c540bd886108f6046c13e8243024a20ac1f3833e824b171c26b84d50716015412c889d103a2fa4092846d11e50e2e26a84d70b8e0e2c0c08375038a21ec00488ef113a2fa208dc86105e208e408d8181038a0d0223dc8610e7e171c35a8781105636bc26b847a82f709ec1e9831b0e7e0c9c43c88ed09220dd4245838b02f5124613d83d30636) (ReplayFast.packedGroup 6 0x53c49988610032092400b82a1012218ac13d832505260f0423e815a81930a4c3a182930b3a0f4c064814f12721f6449888771266218400c827b0492005c1508325012218ac28b815105b20e041b2846f04b60bdc1ba80b91dd9053e0a7832505262efc00c814f064a0a4c00b80c90e86054a064c0c90525054e2ce83d305421e2c1a2815182a609ea00cc14f0492005c15082ff064a0c9c048831d05261fb40be811f0ac6134c2ce8151126224dc44788d5057e150c063825100660ca40c788cb061e0d5411d866f02e600620a8c293063a024408f859d177e0c920a7c01705420c9414986a7029e05440b889331262223c1e088b5052602443a1827b002e0a843a681570aca134c71b854304a211343008bdf02c20a7a0abc27b012218ac149815702b70cfc0ad417185261d0c13d801705420c940a882930d4e0c941e0832505262d8c187801705421e3438481570aca327c12881619816050a0abc01705420c941e981538d3e05d20a8c27b0f021e1c001869f0521053e04882930d4e005c15083250e9a0c743f6817d023e158c269859d02a224c449b888f11aa150c063844d04a2193c32a88a11a1e054c0a785af043a059c3004151823e1a9c3a68b4b061e05a4632411f8fda100c1fb800b05e5024614982030122047c499893510da315400082ff064a305c1948d551c5216cc19f83f9061e07c41ae845306410246149831b0406000400b82ff064a0d4c124811f126624c449a893711c2315446a8f3106521cfc3f8863d089a18fc1508baf0bba0ae413b86df083610840d084a7022600cc0ff809106a2012c17785a31549047e00b82a106360a4c1018325022a0f045df832f0b3a0f4c4c982510d3e00bc13d4115867e0fe463640f985d20472071c74d1142064a049c09b02c2099a00bc19d002d01be16d8256809b1d2409083be802f024c442804d002e09ec19283810e96038c3d38b3311f20ee40378c01111a09446438dbe81c701343a582ff0376005c13d8325012622141c0830f077629e46008251019f00cc1944093809a1d2c0dd809280d301a4356829a8127005c026827b04920b64192838116c20bdc0e281cd05f202bc48c832910ee0b743a483270e960c3c1dd833d06ea08f406282ff01260d4c2e48acd0bae1b241db86550ace1314226848e818b317435f8cbe812721dc00b804d04f60c941c082dd0e920b6418783bb06ea08f419e82490e96021c75186c90ca21db41d04087823e048c09087f1064e000418d806b0486045414486ab04fa0d8c11c8567091d00363d3800c80af16fc2de86dd098a0612026c29309be005c278832504f609243a183c100ae16740438933127221843ec891911660ca412881710099021e1cc80870f1d015e294801704f60c943a18401005a14440578c730b32015c499886113c9021e3538071959e31cc4c980f518162f7c2208e7501e5015e1cc8bc7019e013e1f18232809b167419283c104f60e043a0833f07320c3c0268997126624c449c87d510da119c3ec8093018a113c071404d864a11bc187895510b9005e12e8016805b0f2c0ef8510802f005c016808700ae013c2828bb0805b005c3a6804f0a0a319402783ab12a6013406c802c809b005c02781ed0eda01342c8858f0e9a142403980571ca23abc364822b07fe180430a816680af005c0f685b70639013e00b8057177100f67a98540802f005c3a5803d010e335a01ec0170e9606ec01e801702a239443a58071009e254c2c7802d1682109c20c80d584be0b72027c0710ef6013c28a40718e3e075407b404f885e109c3508b41005900f600b803d0b1e141402782e9188d013e3a582dd15a201cc12f8232807b094c00bc01701aa14dc0438dc1009e254c28281d90a26109c01e8ace809f3a5400bc017009e01c44a985050a52144c2138b41062200b40ec80f3159d01c61d08017802e142c2db852909be060430a8224802f035c12a80610a52137c03880f9084e07645a080170b6e055c60540178a52005c07c404f809e09b418e41df878a0f2c238840f0a1900b618881d90622077c016425f887204444224179892605e20eac311061a0754196405789be015a12ec2550015094e26f874b0a522b4407c415187561d2c0bc80d7090e33bc3bd843502a103160e980c4849b167c13e424798e63a1c36a8cbe822b1d143158001064e18f408a863e84770c3c3bf833f06aa32c2119c427083108a61f8841c83c7181c40341b18c0e17f40d881eb04a213ac2d982a7116a21840f181270a460f941bc868f09a6159408141e3837e0c3c60f83ed03c609ea112c9ad0a3505de029829304920c6c4128da4800f1c74003841d02ee31aa0f3c56f0d45075e1cb83e30c9d06960128e1882ff03b41ef824f000e10740bb817e81ff1ac407f40ed8d9603b20c9c64f07be0182023c0470c4e362413c823a82ff08641268f5a81db0fc4327400f81da064c76a800f07ea05fa01fc03f0c4e0b340d286fc807f1b0401f41a5899600fa0c0c52900e2390463980490886126c25a808e82d7083475683308227006c275841881cf180c12e40e184660cfa066c2490c3617ba063cc25064900de2a189470b7d001616e856509a61d142cc8077057e150c3ad827f024213fa000c005049200041498e8500020a4c22b82e1006e02a63a581ba806f0c3c000829308ae)) (q (ReplayFast.packedGroup 6 0x5e6d1800a801b30240a5400b801a006400f8c4b160a055400582dd002e013200fc043001a006400b801f06a2149430385b30bfa1b4c6fd835d1a69010e006801900160b7400b804318962c140aa804d993610ea021c0190152007c00c800b04f60b7400b82a109a60c3c16b83250aca015c17f832706360e041dd884b1b5a02e41288043110a29e4067404387021d142b284d315f221dc447804d06ea09041228243046a166c212402783e20c7a00fc00d02de0062006c01900161d2c00b800d15320a841a8827b05fe149c16e84d304920c9419381bb00660c3c19482d703960aec013883d110a23fc10d822317ce07c40fa8043003e1f740008261098631f2013c1cb11be2be45b080fd004e304417d8645046e13e40cb405781820e54425401b836e089c749400b80321d2c00b801b0a4a002c06f801b002e006402b83511b6e149436480330c02036c2aa816709660ecc1ff84430216034202bc30f0036005c150832500320d441aa803300ae1afc62e81630549015e19483bb06a60c6c0008249064e0b7417f807905763b6c1c2838300ae221447f80e480af149416e84d311be223c2ed85dd17e6001427c842103860ea429083b7013d006e00c874b0376003400c874b01aa00640068e8505fe0d5418782dd002e0a842b284d3064a02ac45888b711762be400d88e9152e21d443f8c550fb2233c194841507762bec18d80010e920c9c53c838300ae1c1c2e7809718c20dbc035809280af0c9c034828918f9006e00b82a10032003419282dd15f2233c20a88bb0fb20c3c1dd8565064e119406980c5090e094417f812f031a0fcc159808a801b00643a581bb061e006416e80170542159412484d3064a0c9c3a5800d1b6e1b2417f8749077600dc19482bb0c02036c0f88167089a0ffc328805d0cae006c749859900ee150c13f88c11186231c41f8c550fb20ad4072401b82223a3400d841e806f1b245ef400d80321d2c006835306360004187801905ba005c15085650492134c192832705fe0d541dd803706523b6c57f807907061024043805711a6233446c8c5507621f64355813a810f166c126407985760eec18d874514f21fd444282450482021c4a24037861e0c941dd835505ba1d142b284d3064e00cc128818d00f20a1c0c48c25006e108c467845910ee223c3f8823500d211aa03cc1ff05ba134c2cc859f0aa203745ef8e290d4e07c418c886b15f21fc405e829a80170d440cc80790c0e10c4184800b0289037e054801881ab1a1436484650ca2059c00f40d388ca1a6410b40ab80320b74269874b09f613f420d80af01561b5c5a0811301aa1a6424a826b0ef502ae07d8b9f1c95025e3a285490c760df200cc0971b6e006204bc019002e025c3478085002e02ac1928019012e0a4c15084d30aca167418d873f064e1a3c626841b09f60f044588af310ea21fc5ea878f03f608d438586b50d6611aa055c019012e02d405540cd8aea120a055c3250032025c34785d3067e02ac499886106aa034c13d800307020bdc0df80cc81a7034c04b40ab861e0c6c149873f064a025c00c8b630b320f4c3478603189a047442f8c89015502d61e9819501cd02ae4bb81b5078a10740d3840307ee02ac1c980b481a70064347860308ca0326184811c818707c47114097802e0d4c061809706a20064242801701920a8204bc0170542030c2b284d30526167418d873f06a6006419280c9012e034c13d8c9f03360942069c2930b3a006400b82e9018e063c12840c7854215942698325031a09cc0638287006e02bc467841b089a223c089860d057e302408c84eb0401025e00b82a10192159426982930b3a0c9400c809704f6327c0694097802e0a842b284d30526167439f8249064a006436c82f5183a24cc4988937030e22d4415888f11aa349c27e8543018e025a064c4d3052616744c3830e8187005c150801901860f4c09240c386a60c6c00c801705420c94061870901be032408dc27b05260f0413a8002819309ec15087170e121344149873f04920c941fc811b026e24cc49b893910c223543ec825b019221841928327031a031c0bd813e82370c3c1fc870909a20c942cc893d0542046c291880d01ba2a5c5f540df802e0a84061870909a209241a9831b00320004149832501f2037c60e8933126e238446a893d04a2031c2798bae81bf0c3c1fc801705421c241498325064e006406f886b126204540f486a706822bb4194860f0bf1037e26880190fe224f414985a30b4216641fc83c509a2005c1508ad10e121cfc12480190a46037423b88291682069c06f844d1101030e12483530032005c0008293064a030c1a283d301f209ec0a7888502a2020c5e6832882a309ec19288b304a1053e12482a116c224f41e840c386360d4c06183d3078a0a4c39f8325183a24cc41582d50e41030e1e28019002e0a84149832507a6030c1a2878518ca09ec34f80c9927a0942061c24906a60c6c00b82a105260c94061827b01920f04609885d08f9032613d82930e7e0c941fc830f05ae227c4108885126222c442e825b1a4e062a061c31b0492005c150820f003102462e386650121025e2de809708b2131c0618805115502460e485dc8033024418e80190c0e300a00cc14f1266218445a801904f6092400b82a1064a032471b82510066246419440c98192) (ReplayFast.packedGroup 6 0x2e005800f002e024c19f82e9025a00340ee84eb178e0072006c0170016003c049833f05d2003426f8cd701c60f14197801f0772078407885f700e10036007800d002e024c19f8013001604b414981f9074a006401c801f801a003c12480170016024c19f812d037e0a4c383800104061f6c3c74019801e005c0498293067e0cbc2ce802e802f024c00b800d00320076007833f001a16cc3038f4f181212f40938550802f002c01d800f002e0944005833f068603bc0a18aa104161c7c1994017801e005c150827b0492004c19480930526072c006870b0e0e1c1400c820300020c6c6d887db11ba239c63988e910ce166431f82f706ce1e3a00bc00f04f6004c194824903962f3c000800f04f600343858ba305ba0062006c00f00161ed40708017074a04b419c800d007a2412006c00f0016038400b833905d2015c00640178016003c070848504a20074124826d001e094400e8017049209ec38582a112fe2e8a00ec473001e09ec009832903961c2c5d18016801f01040078093003e0a4c00e859d012e10041d0401d801e024c149801d00620c3a00fc00f033a003c049802d06360924009800f00820a4c2ce801f05fe170c20d8180803f16dc007c041001e02ac020800f0126004c00f86070191007e15084d30aca1d1c18d80130652007418783270526167402282ff003e01444c389311272048c09085cd0b9e223c2a1823508b20a540254045803a003c022804080a31cfc2b2859d057e347460a400f8542004c194801d061e0c9c00580410492014403282ff00760a4c02c83d3023e1d34009800b00f2057c1a787210eda2d04184804f03ae10f421f800f00e901663a1856509a616744c38adb126224d44478c550eb61514091812100b20ed407f84450dc20adc171405181260d4c18d800104920a840098329003a0c3c19382930e7e014417f820300d60d541e68ce31b4e2c5426184c5126624c43ed8daf18ee070c0f7406b8e7e0a8400e84d30b3a08ea028c73f0542004c194801d061e0c9c00b856509a616741aa823b1056207c35a86b3118207ec3ad82350a86151422d81230242012c1d481f3035d0116009897703ba078a01ec68f03ca1df4050849d1899007601e801d05d2002c19c8057074a1ed4028868f120a1df402280eb01cd015e00583a50f6a188c68582ca80a300f400e800d80160ce4096801301d20f0c006401d807a043c00e40498a4a29fc1a840438b96177201ec01300160bfc01e8041074a0ba4096833901260774149804300020c6c024859d182a24cc275882d18ca32f4155816d00f60c1420587690ed6053403681b10541012607c80408087010401e800b025a07940ee833905d20e943a680510152034c12c4041801600ec00e403d801600ec124801300160a4c00e83a5025a06fc01e820300020c6c1a987db18da0ee40fe809f03c100f600e8013001604b41d280398e9a00f200ec0030027004c0498e73067d004e009860f00160b343da81ff170a13ac462801d02921c0474b84cb043100765d08d710a45005e00587b5078a0bf434b88db04b22eaa009c039002e004c01c8e730085004e0058039003a0d4c01d82ff04920a4c10182a100260d44128831b0e7e0c9c739830f06aa369c4998931126e20ac3f888d509a62adc1e2806b0486090406585990ac61b44240401d801600e401d829304960c3c009801d17be38a43a0859d0d4e07c43c4893310da0d8201cc00b007600e46aa8039003209ec18782d705260c6c39f82031c5207c418187d280730a4c0248e7300320c6c01c835304f60c3c16b82a104920a4c39f82ff006618540ff825109d602fc02b83c501be0d4429180dd1052069c2268e090892010447688110209015e26985650c6501267398344807339cc00c8039005b10040164039861e0a4c2ce8031820e2b3a00cc0310032000c3a680d507a60044214804e8063006413d80570062000c1948249001600e41a181430112058201cc70b0e121c1c15081cb0c560a4c17f832704a20d445e780bf1746308c57e866d0cde218c42e886510ce15e41788237155631545798b0311aa225444b85df084200e423080490b4616842da89b705a50126024878f0592130c25840498db6303407f403180ae00643a6800b09be00c40248caf0a520954738808f1349015e00c833f00050066005824b003209ec019833f05421d34149825100ba1d042ce8e3700ae22c2049c03b001500f619c82e9007a024a071c74d1035017602e861501bf0fd408640d58d0a1d34303813107123c1c36584310852243c20f865281a7002c1d2874d0d0a014412783ad092a10ea068c0731ab2118c062c3d702d502ae30381d081530eac00583a502f21dea04fc2991a2500f601e82c0812f002c1d280d708022ee2049c33905d200f41eb816d041a344a01eccd50d3a00f40a5408b89d605a4044c22d00e901a613e826f103220dc034407987a61c845a0830907c6044c21e82ae80d70f4c1e2800b019607fc291840307ee082419a40698e860d841b682df079a04d200ec74d003a0174366837880af2bcc02b405d87a607fc0dc821f105238741f181a680af1e243538bde803b002c1a683a50e9a007406581d708062d0410380e2809f0f4c1f18418805b14a4016404d8796013a021c00b04aa0364044401f8b3a0e6a00cc61501e1))) (q (q (ReplayFast.packedGroup 6 0xa023c00307960e5c4ba80d70a2a10b4052401580060b7401783cb05d20ce400982c3080e034428a400980060f2c1cb804700ce00545688008802b000c1e58d250502005428a406780060e5c2f785ed040a077420b86d6804b195c012406580060ce4174885f14ba05aa02fc0030c0608ba02ec3970066017202cc00305d2335a026c003072e0f2c0268ad6808f0f2c1cb805f080e05fa01dc00306720ba401d80c48083137c56780f500ea01c201dc39701d900e679380028063000c1748080804b134c081401787a60e5c0074009800610d421685e90011004e001833905d2016c1d18e9106760232007cc65000500265a080731d55000e00182dd001e09ec01380130ad2002422b8cbb124a22d400b82a109a62f6401682508013000c36485b30025000e13d800900060cfc013838d033a0a84018802504a100c605f8577188606b44928717116a10da001c003001209ec14980271aaa0c3c0d280270d4e3a3c0f882ad06c100b630381eb0b6614c45dd86d300ee353a012c60708a9008e2b78abd123e21fc01c400f80263a14007401980161b5a008c0c306c1003e00980190e121c2c19f802704f60a4c01685690b3a003c19281a9012a06b4033891f037e21fc0188039089a04cc00882a11b6e0a2c18d80230651004626f8d591a76002c008400f80320a4c016859d067e004c07380f502b201ec13d80270e161c241f782e507ae0ca454884eb002e0a840078125004e15a413d8327066e009409c884f051a249446781c7089622d4066402d80320cfc05a8012803b03d41e9819080330a4c13d8327004e004c2e98017054215dc00c8325012a249449588610fb2007408d830e8033005c0018027054215dc00c8001059a09ec01380130c060d2c09c80bf037e3c2c12840298d4e0aa200fc3d31279006635c8bde802f06740094015880a0182009c017004e002416e85690492004c00c806d124a238400c80010e0e1c2c26f827b0bb6106c00a80268033009c16e827b1b6e0bfc3358be3124a23846d882470651005e00b82ff00120b740098019048e022200cc01304f6002400b87510d92009c12482ff05ba2f8c492886d0376007c1874017804e002416e85690492004c6db835300da24944708db70002176c20d802704f60b742b482d9008e134400ac38d0a52005a004c27b0492009c193829300120c940d4801905fe19ac6e28065124a249c495832910c231543ec829d002a1c2c19f804105ee020c0e68251180202ec3c183c905121ec200ac24900120064009832504f60bfc01382931b8a247c579801480331b64004802d004e06a4192827b049200ec442893100521c2c19f801904222cfc04180010636094467a804111160634058892501760a1447083bd10ad00661928249004e0ca4501801900b100ee012802680530024192829304f6004c00ac06b004e0c9c16c802500520f0460e886b110a12bc41181470202074c16240098492002413d802705fe0b440128979124a21ac498832911c239cc14980270cd60cfc1878b130afa0052004cdb700020c6c1a9829304f609240138327002613c41a582d9071a1f14051892502520714470803b00062ebc04c84111ce6002426e8673061d003600680c6812700340f3400b8016111a047c00d0381022600580a680f300340b9406f80162672031c00d00c501b6006823080d700341514067801a2c32032c00d047d0166006854e80af002c78b405380160d22015c00b005501460068ecc808f00344e34045801a1fd2021c00d150d01060068b4c807f00341ea403d801a2d4201dc00d105500e60068544806300342a1402f80160bb2016c00b05d5009e00582e0802f14342898563015e005a00fcacf004e180200ec3c70279006632b8053072e1ae4306865104d21bec14b82ce802b00341e6836116a2060c0cf401380160034150824905c2004c17f866b0aee1d7449288b504f6005416e8e37003e003400582e1061e0b5c00782510cd615dc3ae8925003a0064067401580160034149824905c2004c17f866b054215dc3ae891f15e6249c62a8925116a238413d8327003a007c19f830f05ae2f2c00a401f801a002c170824904f6004c17f866b054215dc3ae8925003a00b41d7801990c223840e58043003d005600a800f003208e41de857f0846135c05c8500805b002c170866b04f603041a5401f8396232432282ee803b0e740e6890c8033003413e80ff162e1ec2009c00b001a0b84150857704f6092400981a91b6e0c6c16c81ab161a0fa41d34013953209ec150801306a20b64005800d05c215dc306812508aa36dc268833f00020d4c4e3401380160034170857704f6092400c82dd1b6e00041c6884f0eca0944492801310c224ec194401980160b8413d8019065239cc19f830f05ae003c6db801c8027004c01f401d8016003417085770492000418d835302ee0e9c4e384d706ed0066005800d05c215dc12481cb00320cfc18782d71b6e00041a9823103ce24941e98861127a073c12840198016003414983ef05c215dc12483270db236dc00083530462249448f892911c222d44308af311aa178421084230032066c1e84019801a15dc00c82fb09ee271a00cc00d0e2e01bc5ec8f0d104e22a40ae809c802f003417c8b810ec9004e1668359008d003e006839f0b0203040d5400d80ce) (ReplayFast.packedGroup 5 0x3dc20680a300e602b2003c02700260c3c14980070b3a2b6c4998931116a2cbc72f8657004e006c303819d05420214012400780120e5c00d801d07a611dc05180a7009e0f8c2f280a100b600ac0034009803600243438975013201ec20280a9008d004e0068027005e0a4c00d819d002e0a842ce8013064a35d448f85b315e61a9c5df4013801a006c00980ab12ea122200dc011004e003400f82490cd60b742b4801d0652006c1878763064a0d5c01082a109a61b243a8860101b6059c2268651058e01bc24b859900c2228c749827907ba0ff46e880748043007c3a8801b00d6335a00fc293003e09240148031004200441938027054209243358e21124a22d4470856f09a6007419480810116264c02482510b3a0c4c1b8808f0312042405984210e0e04aa014c011004e0a4c124801d00520ca2018c01f0526004401382a1049219ac6d28925123e21b457980310fae0c3a018c00d07a60e5c040803b00e2015c1f5822880530c941e0838700c5007e026829304920104010401d806e009c00f8d5500ce0c941878293003a36340138011003e019c19283871aaa0cfc1878293003a08441478e150c6e3844492891f0d621abc0b2886d10ea01a200fc01f04920a4c7398021861e0044013807f17c5007e739805c803b004401386570cd6027c124400f89d6003a00cc0111ac20c92008c2ff001b2a64013800d0c0616dc00883251b6e00041508577157a247c579892911aa217c149831b19f63d34353811508aa0074128859d1849004654c8027052616dc1508577001a017c30180a70022007c0108da5124a22d41b8841b01621c4c00c4021801a1704000401f801a180c01c85b7010a0d4434880968023009c006805f0c06029c14985b7054215dc23b83d3072e0194000830f067e0f346d2854d124a1a9c4368010801b0084013800d003e2a6467d8293067e00a2006c0311ce6183403b801f0b6e121412883511812003427585990a462ecc079403181020d6c03840219b6e014a00fc0270b6e0b7401083251b6e0a842bb806d003e09441b482928043009c01085b7054215dc16e830f05260f4c6db806d124a247c4368af318dd008604080770c1a302401080310b6e39cc03883eb013a148a012c56f004a2af2001c181000502c61108002815f085400140ab8586000a054c0fb0005029e184800280e701cc00140a5837a000a051cb410005028620b8002813f1194001409d923a000a04cc1f70005025e1098002812b378c001408d9bc2000a044cd0b0005020e629800281030ce4001407b81ae000a03bc2e9000501d6185800280e3000c17480c480d703640014067822e)) (q (ReplayFast.packedGroup 4 0x1c000802700160cfc14982030552009c0008007001a002c19f829304060c3c1e6854d001e15dc150400f833a001c013832700020044004800d06a60924005833f061e0a4c1018da7079a24c41b5854d162a2cbc209847f00a20e3c1c88055113a11742538c408017009c0088009052600546aa83290016020419283c1070e00646468cca8017001c00a801300160164007820b011a025200ac00700120c9c0068001004e004c1a9800b0526080c02c82a109a615bc710891f0b3a0ec2009c00700220004013800d0526080c0098d550652005c009801501020f4c03883eb0a4603bc04a8126802b00340038011004e00046aa83290526080c00a8017925a0c9200ac00d000e01dc0408089015610d4038801500fa082c0574013800e009c006800900220a4c10182490026005c1508007001a0c9c0088009004e0f4c040807107d6148c07782510a36149412482930406050415885771876285a009c02700120044006800704920a4c1018013002f0c94267892718aa3cc41d74013810201c41f58c728013001c18d40018002001e00d816f0022009c193801b003a0ca41498013061e0cfc1aa83cd000e0c941c382bb1bb201e40228887110a220c11e886d165e21dc5798aed18c21b14655803d007e03740f881190136076c052804b0542) (q (ReplayFast.packedGroup 3 0x1b449288e1116a134c353800504a20d4461080bd01660f6c5ef8328800b001c008800900160004013800f064e003415082490ade01b449288e100261c2c1a98043084231ec5f9891f10fe24ac26986ad006614c4194809103860edc00280230a42021c06e80b68027003c0138009000e0004008800d054215bc036892511c2092463d83530126068c02184211252235435686ab0d4e009c00782a10ade0d541738161009609441a8859f1a91000e0038011004e003c1a982490006106c2b48042801b00240008013124a23843538249175e106c001c00b001a26fc00140138022009c0078be30491003e16e800b801a) (ReplayFast.packedGroup 2 0x1e002c0048011004e00040ce82a10ade134c3038035005a16cc0d986d50bfa311420d8083183e17c2000c007004e003c0008009064e092400182a10ade01b40028353123e134c1d88009004e0c9c008800f0b3e0502001c00b1d0e1b540014005800e003c01380110012003415082490ade)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476230 : (runProg 6 (evenMask 217) (s2476230,get4 s2476230 0) p2476230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h48 h52 h58 h60 h64 h100 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u99 := (R u115 (R u107 (R u100 Z1780 100) 107) 115)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476230 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,Z4043,Z929,Z929⟩,Z1634,(R (R u115 (R (R Z2646 u99 99) u113 113) 115) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3613,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1113 7),(R u6 Z1915 6),Z2782⟩,⟨⟨(R Z548 u28 28),Z3828,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1300,(R Z2142 u58 58),Z2910⟩,⟨⟨Z739,Z3945,Z739,Z739⟩,(R u29 Z1482 29),Z2348,Z3228⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3456,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4066,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1701,(R u100 Z2689 100)⟩,⟨⟨(R u65 Z396 65),Z3677,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1150 71),(R u70 Z1951 70),Z2802⟩,⟨⟨(R u29 Z596 29),Z3874,(R u29 Z596 29),(R u29 Z596 29)⟩,(R Z1347 u28 28),(R (R u107 (R Z2221 u99 99) 107) u123 123),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3972,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1518,(R u48 Z2390 48),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨(R u29 Z1013 29),Z4114,(R u29 Z1013 29),(R u29 Z1013 29)⟩,(R u100 (R Z1846 u99 99) 100),Z2723⟩,⟨⟨Z440,Z3737,Z440,Z440⟩,Z1191,(R u48 Z2013 48),(R u115 Z2838 115)⟩,⟨⟨Z656,Z3901,Z656,Z656⟩,Z1406,Z2283,(R u57 Z3117 57)⟩,⟨⟨Z847,Z3993,Z847,Z847⟩,(R u29 Z1538 29),(R (R u48 Z2459 48) u64 64),(R Z3316 u112 112)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3566,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z4151,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1877 u5 5),Z2758⟩,⟨⟨Z480,Z3778,Z480,Z480⟩,(R u57 Z1231 57),(R u121 Z2096 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1422,Z2328,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z884,Z4017,Z884,Z884⟩,Z1578,(R Z2566 u58 58),Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u115 Z937 115),Z4047,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1638,(R u115 Z2677 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3617,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1122 7),(R u6 Z1923 6),Z2786⟩,⟨⟨(R Z553 u28 28),Z3832,(R Z553 u28 28),(R Z553 u28 28)⟩,Z1312,Z2156,(R u57 Z2921 57)⟩,⟨⟨(R u48 Z752 48),Z3949,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u29 Z1486 29),Z2362,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3472,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z980,Z4073,Z980,Z980⟩,(R u100 Z1722 100),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z408 65),Z3691,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1156 71),(R u7 Z1967 7),Z2808⟩,⟨⟨Z613,Z3878,Z613,Z613⟩,Z1356,(R u107 (R u100 Z2251 100) 107),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),Z3976,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1523,(R u107 Z2421 107),Z3294⟩⟩,⟨⟨⟨Z188,Z3521,Z188,Z188⟩,⟨Z1034,(R Z4120 u60 60),Z1034,Z1034⟩,(R u100 (R Z1850 u99 99) 100),Z2728⟩,⟨⟨Z450,Z3749,Z450,Z450⟩,Z1202,Z2040,(R u115 Z2843 115)⟩,⟨⟨(R u70 Z668 70),Z3905,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1410,Z2301,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z858,Z4001,Z858,Z858⟩,Z1543,(R u57 Z2496 57),Z3320⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3572,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z4160,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1886,Z2762⟩,⟨⟨(R u107 Z504 107),Z3801,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1246 121),(R u121 (R u107 Z2104 107) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u29 Z1431 29),(R u48 Z2332 48),Z3186⟩,⟨⟨Z894,Z4025,Z894,Z894⟩,(R Z1583 u93 93),Z2583,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z4054,Z951,Z951⟩,(R u1 Z1649 1),(R u115 (R u100 Z2681 100) 115)⟩,⟨⟨Z368,Z3632,Z368,Z368⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2791⟩,⟨⟨Z575,Z3839,Z575,Z575⟩,(R Z1320 u122 122),(R Z2166 u122 122),(R u57 Z2925 57)⟩,⟨⟨Z768,Z3957,Z768,Z768⟩,(R u29 Z1491 29),Z2374,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨Z995,Z4091,Z995,Z995⟩,(R u100 Z1731 100),Z2706⟩,⟨⟨Z424,Z3707,Z424,Z424⟩,Z1170,Z1979,Z2815⟩,⟨⟨(R u6 Z635 6),Z3882,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1371 u123 123),(R u107 (R u100 Z2258 100) 107),(R Z3103 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3981,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1529 u93 93),(R Z2432 u112 112),Z3301⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3534,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1054 u69 69) u93 93),Z4135,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,Z1854,(R Z2748 u113 113)⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,Z1212,Z2064,Z2847⟩,⟨⟨(R u70 Z676 70),Z3909,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,Z2305,(R u121 Z3142 121)⟩,⟨⟨Z868,(R Z4009 u60 60),Z868,Z868⟩,(R u29 Z1550 29),(R Z2511 u51 51),Z3331⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3578,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4164,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1895,Z2767⟩,⟨⟨(R u107 Z513 107),Z3808,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1258 121),Z2117,Z2898⟩,⟨⟨(R u71 Z721 71),Z3936,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u29 Z1440 29),Z2336,Z3204⟩,⟨⟨Z898,Z4030,Z898,Z898⟩,(R (R Z1609 u28 28) u64 64),(R (R Z2591 u113 113) u122 122),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z972 u28 28),(R Z4060 u60 60),(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R Z1687 u99 99) u113 113),(R u100 Z2685 100)⟩,⟨⟨(R u1 Z377 1),Z3663,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2796⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,(R Z1343 u28 28),(R u107 Z2203 107),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z789 u112 112),Z3965,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1496,Z2382,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z4098,Z1002,Z1002⟩,(R (R (R Z1770 u36 36) u43 43) u51 51),Z2713⟩,⟨⟨Z431,Z3713,Z431,Z431⟩,Z1178,(R u71 Z1999 71),(R u115 Z2833 115)⟩,⟨⟨(R u6 Z644 6),Z3886,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1402,Z2265,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z832 65),Z3985,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,(R u48 Z2444 48),(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3548,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),Z4139,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1866,Z2754⟩,⟨⟨Z468,Z3764,Z468,Z468⟩,(R u57 (R u29 Z1223 29) 57),(R u57 Z2081 57),Z2859⟩,⟨⟨Z686,Z3917,Z686,Z686⟩,Z1418,Z2324,Z3158⟩,⟨⟨Z876,Z4013,Z876,Z876⟩,Z1566,Z2560,Z3339⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3593,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),Z1905,Z2776⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,(R (R Z1292 u28 28) u58 58),Z2132,Z2906⟩,⟨⟨(R u71 Z729 71),Z3941,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u29 Z1452 29),(R u48 Z2342 48),Z3208⟩,⟨⟨(R Z924 u51 51),Z4035,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1617,(R (R u115 (R (R Z2641 u99 99) u113 113) 115) u123 123),Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u115 Z931 115),Z4044,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1635,(R u115 Z2674 115)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3614,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1116 7),(R u6 Z1918 6),Z2783⟩,⟨⟨(R Z550 u28 28),Z3829,(R Z550 u28 28),(R Z550 u28 28)⟩,Z1301,(R Z2143 u58 58),Z2911⟩,⟨⟨(R u48 Z746 48),Z3946,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u29 Z1483 29),Z2354,Z3229⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3469,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4068,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1710,(R u100 Z2690 100)⟩,⟨⟨(R u65 Z399 65),Z3688,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1152 71),Z1952,Z2803⟩,⟨⟨(R u29 Z599 29),Z3875,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1348,(R (R u107 (R Z2222 u99 99) 107) u123 123),(R u57 Z3012 57)⟩,⟨⟨(R u1 Z800 1),(R Z3973 u60 60),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1519,(R u48 Z2392 48),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3515,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u29 Z1019 29),Z4116,(R u29 Z1019 29),(R u29 Z1019 29)⟩,(R u100 (R Z1847 u99 99) 100),Z2724⟩,⟨⟨Z442,Z3738,Z442,Z442⟩,Z1194,(R u48 Z2019 48),(R u115 Z2839 115)⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1407,Z2297,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z849,Z3994,Z849,Z849⟩,Z1539,(R (R u48 Z2460 48) u64 64),Z3317⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3568,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z4152,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1879,Z2759⟩,⟨⟨(R Z496 u43 43),Z3780,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1232 57),(R u121 Z2098 121),(R Z2882 u52 52)⟩,⟨⟨(R u7 Z700 7),Z3926,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1426,Z2329,(R Z3182 u64 64)⟩,⟨⟨Z886,Z4019,Z886,Z886⟩,Z1579,(R (R Z2567 u52 52) u58 58),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z939 115),Z4048,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1639,(R u115 Z2678 115)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3618,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1124 7),(R u6 Z1924 6),Z2787⟩,⟨⟨Z561,Z3833,Z561,Z561⟩,(R Z1317 u122 122),Z2161,(R u57 Z2922 57)⟩,⟨⟨(R u48 Z755 48),Z3950,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u29 Z1487 29),Z2363,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3483,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z983,(R Z4074 u60 60),Z983,Z983⟩,Z1725,Z2700⟩,⟨⟨(R u65 Z411 65),Z3696,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1163,(R u7 Z1968 7),Z2809⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,Z1362,(R u107 Z2252 107),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z808 1),Z3977,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1525,Z2422,Z3295⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3522,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4121,Z1037,Z1037⟩,(R u100 Z1851 100),Z2729⟩,⟨⟨Z451,Z3756,Z451,Z451⟩,Z1204,(R u100 Z2043 100),(R u115 Z2844 115)⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1411,Z2302,(R u121 Z3132 121)⟩,⟨⟨Z860,Z4002,Z860,Z860⟩,Z1544,(R u57 Z2497 57),Z3321⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3574,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z4161,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1889,Z2764⟩,⟨⟨Z506,Z3803,Z506,Z506⟩,(R u121 Z1251 121),(R u121 (R u107 Z2106 107) 121),Z2887⟩,⟨⟨(R u71 Z714 71),(R Z3933 u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u29 Z1433 29),(R u48 Z2333 48),Z3187⟩,⟨⟨Z895,Z4027,Z895,Z895⟩,(R Z1584 u93 93),Z2586,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z4056,Z952,Z952⟩,(R u1 Z1658 1),(R u115 Z2682 115)⟩,⟨⟨(R u1 Z370 1),Z3641,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2792⟩,⟨⟨Z577,Z3840,Z577,Z577⟩,(R Z1321 u122 122),(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z771,Z3958,Z771,Z771⟩,Z1492,(R Z2377 u112 112),Z3237⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3498,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,Z4093,Z998,Z998⟩,(R u100 Z1733 100),Z2707⟩,⟨⟨Z425,Z3708,Z425,Z425⟩,Z1172,(R u71 Z1988 71),Z2820⟩,⟨⟨(R u6 Z638 6),Z3883,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1372 u123 123),(R u107 Z2259 107),(R Z3104 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3982,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1530 u93 93),(R u48 Z2436 48),Z3303⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3543,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,Z4136,Z1057,Z1057⟩,Z1858,(R Z2751 u113 113)⟩,⟨⟨Z460,Z3761,Z460,Z460⟩,Z1213,(R u57 Z2070 57),(R u115 Z2849 115)⟩,⟨⟨(R u70 Z677 70),Z3910,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,Z2311,(R u121 Z3143 121)⟩,⟨⟨Z872,(R Z4010 u60 60),Z872,Z872⟩,Z1552,Z2541,Z3333⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3579,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),(R Z4165 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1900 u69 69),Z2768⟩,⟨⟨(R u107 Z516 107),Z3809,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1263 u93 93),Z2122,Z2899⟩,⟨⟨(R u71 Z723 71),Z3937,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u29 Z1445 29),Z2337,(R Z3205 u122 122)⟩,⟨⟨Z900,Z4031,Z900,Z900⟩,(R (R Z1610 u28 28) u64 64),(R (R Z2592 u113 113) u122 122),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z973 u28 28) u52 52),Z4061,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1693,Z2686⟩,⟨⟨(R u1 Z379 1),Z3665,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2797⟩,⟨⟨(R u29 Z583 29),Z3866,(R u29 Z583 29),(R u29 Z583 29)⟩,(R Z1344 u28 28),(R (R u107 (R Z2217 u99 99) 107) u123 123),(R u121 Z2940 121)⟩,⟨⟨(R Z790 u112 112),Z3966,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1497,(R u48 Z2384 48),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3508,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,(R Z4099 u60 60),Z1003,Z1003⟩,(R u100 Z1836 100),Z2719⟩,⟨⟨Z433,Z3715,Z433,Z433⟩,Z1181,(R u71 Z2000 71),Z2835⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,(R u100 Z2269 100),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z835 65),Z3986,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u29 Z1535 29),(R u48 Z2448 48),(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3550,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z4148,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1869,Z2755⟩,⟨⟨Z469,Z3767,Z469,Z469⟩,(R u57 Z1225 57),(R u57 Z2083 57),Z2862⟩,⟨⟨(R u7 Z688 7),Z3918,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1419,Z2325,Z3178⟩,⟨⟨Z878,Z4014,Z878,Z878⟩,Z1567,(R (R Z2562 u52 52) u58 58),Z3341⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3594,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),(R u6 Z1909 6),Z2779⟩,⟨⟨Z528,Z3824,Z528,Z528⟩,(R (R Z1293 u28 28) u58 58),(R Z2138 u58 58),Z2907⟩,⟨⟨(R u71 Z730 71),Z3942,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u29 Z1453 29),(R u48 Z2343 48),(R Z3209 u122 122)⟩,⟨⟨Z925,Z4037,Z925,Z925⟩,Z1619,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u115 Z933 115),(R Z4045 u60 60),(R u115 Z933 115),(R u115 Z933 115)⟩,Z1636,(R u115 Z2675 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3615,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1118 7),(R u6 Z1920 6),Z2784⟩,⟨⟨(R Z551 u28 28),Z3830,(R Z551 u28 28),(R Z551 u28 28)⟩,Z1303,Z2150,(R u57 Z2919 57)⟩,⟨⟨(R u48 Z749 48),Z3947,(R u48 Z749 48),(R u48 Z749 48)⟩,(R u29 Z1484 29),Z2360,Z3230⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3470,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z978,Z4070,Z978,Z978⟩,(R Z1715 u36 36),Z2691⟩,⟨⟨(R u65 Z402 65),Z3689,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1153 71),Z1958,Z2805⟩,⟨⟨(R Z602 u5 5),Z3876,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1350,Z2223,Z3096⟩,⟨⟨(R u1 Z802 1),(R Z3974 u60 60),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1520,(R u107 Z2419 107),Z3291⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3517,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u29 Z1022 29),Z4118,(R u29 Z1022 29),(R u29 Z1022 29)⟩,(R u100 (R Z1848 u99 99) 100),Z2725⟩,⟨⟨Z443,Z3739,Z443,Z443⟩,Z1198,(R u48 Z2025 48),Z2840⟩,⟨⟨(R u70 Z664 70),Z3903,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1408,Z2299,(R u57 Z3122 57)⟩,⟨⟨Z854,Z3997,Z854,Z854⟩,Z1540,(R (R u48 Z2461 48) u64 64),Z3318⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3569,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z4158,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1880,Z2760⟩,⟨⟨(R Z500 u43 43),Z3782,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u57 (R u29 Z1234 29) 57),(R u121 Z2100 121),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3929,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1427,(R u48 Z2330 48),(R Z3183 u58 58)⟩,⟨⟨Z889,Z4021,Z889,Z889⟩,(R Z1581 u93 93),Z2579,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u115 Z942 115),Z4050,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1640,(R u115 (R u100 Z2679 100) 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3619,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1126 7),(R u6 Z1925 6),Z2788⟩,⟨⟨Z566,Z3835,Z566,Z566⟩,(R Z1318 u122 122),(R Z2164 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u48 Z758 48),Z3953,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u29 Z1488 29),Z2365,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3488,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z985,Z4075,Z985,Z985⟩,Z1727,Z2703⟩,⟨⟨Z417,Z3701,Z417,Z417⟩,Z1164,(R u7 Z1974 7),Z2810⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3880,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1365,(R u107 Z2253 107),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3978,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,(R u107 Z2425 107),Z3297⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1043,Z4122,Z1043,Z1043⟩,Z1852,Z2735⟩,⟨⟨Z453,Z3758,Z453,Z453⟩,Z1207,(R u100 Z2049 100),(R u115 Z2845 115)⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,Z2303,(R u121 Z3136 121)⟩,⟨⟨Z863,Z4005,Z863,Z863⟩,(R u29 Z1547 29),(R u57 Z2505 57),Z3323⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3575,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),(R Z4162 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1890,Z2765⟩,⟨⟨(R u107 Z507 107),Z3805,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1252 121),(R u121 Z2107 121),Z2893⟩,⟨⟨(R u71 Z717 71),(R Z3934 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u29 Z1434 29),Z2334,Z3198⟩,⟨⟨Z896,Z4028,Z896,Z896⟩,(R Z1586 u93 93),(R (R Z2588 u113 113) u122 122),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z4058,Z954,Z954⟩,(R u1 Z1659 1),(R u115 (R u100 Z2683 100) 115)⟩,⟨⟨(R u1 Z373 1),Z3644,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1132,(R u70 Z1940 70),Z2793⟩,⟨⟨Z578,Z3841,Z578,Z578⟩,Z1322,(R Z2168 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z777,Z3961,Z777,Z777⟩,Z1493,(R Z2379 u112 112),Z3239⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,Z4095,Z999,Z999⟩,Z1736,Z2710⟩,⟨⟨Z427,Z3710,Z427,Z427⟩,Z1174,(R u71 Z1993 71),Z2821⟩,⟨⟨(R u6 Z641 6),Z3884,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1373 u123 123),(R u100 Z2263 100),Z3105⟩,⟨⟨(R u65 Z826 65),Z3983,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1531 u93 93),(R u48 Z2437 48),Z3305⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3545,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1060 6),(R Z4137 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1860,(R Z2752 u113 113)⟩,⟨⟨Z463,Z3762,Z463,Z463⟩,Z1216,(R u57 Z2072 57),(R u115 Z2850 115)⟩,⟨⟨(R u70 Z679 70),Z3913,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,Z2318,(R u121 Z3148 121)⟩,⟨⟨Z873,Z4011,Z873,Z873⟩,Z1553,Z2548,Z3335⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3589,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),(R Z4166 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1901 u69 69),Z2770⟩,⟨⟨(R u107 Z519 107),Z3816,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1269,Z2124,Z2902⟩,⟨⟨(R u71 Z726 71),Z3938,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u29 Z1450 29),(R u48 Z2340 48),(R Z3206 u122 122)⟩,⟨⟨Z903,Z4032,Z903,Z903⟩,(R (R Z1612 u28 28) u64 64),(R Z2593 u122 122),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z974 u52 52),Z4062,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1698,(R u100 Z2687 100)⟩,⟨⟨(R u1 Z386 1),Z3670,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1146 71),(R u70 Z1949 70),Z2800⟩,⟨⟨(R u29 Z586 29),Z3868,(R u29 Z586 29),(R u29 Z586 29)⟩,(R Z1345 u28 28),(R (R u107 Z2219 107) u123 123),(R u121 Z2941 121)⟩,⟨⟨(R Z791 u112 112),Z3969,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1499,(R u48 Z2385 48),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3509,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1004,Z4100,Z1004,Z1004⟩,(R u100 Z1839 100),Z2721⟩,⟨⟨Z434,Z3733,Z434,Z434⟩,Z1186,(R u71 Z2004 71),Z2836⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,Z2276,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R Z840 u113 113),Z3989,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u29 Z1536 29),(R (R u48 Z2456 48) u64 64),(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3563,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z4149,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1874 u5 5),Z2756⟩,⟨⟨Z474,Z3775,Z474,Z474⟩,(R u57 Z1226 57),(R Z2086 u43 43),Z2869⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,Z2326,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z880,Z4015,Z880,Z880⟩,Z1569,(R (R Z2563 u52 52) u58 58),Z3351⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3595,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,(R u6 Z1912 6),Z2780⟩,⟨⟨Z538,Z3826,Z538,Z538⟩,(R Z1294 u58 58),(R Z2140 u58 58),Z2908⟩,⟨⟨(R u71 Z732 71),Z3943,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u29 Z1454 29),(R u48 Z2345 48),(R Z3210 u122 122)⟩,⟨⟨Z926,Z4039,Z926,Z926⟩,Z1620,(R (R u115 (R (R Z2644 u99 99) u113 113) 115) u123 123),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z4046,Z935,Z935⟩,Z1637,(R u115 (R u100 Z2676 100) 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3616,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1120 7),(R u6 Z1921 6),Z2785⟩,⟨⟨(R Z552 u28 28),Z3831,(R Z552 u28 28),(R Z552 u28 28)⟩,Z1309,Z2154,(R u57 Z2920 57)⟩,⟨⟨Z751,Z3948,Z751,Z751⟩,(R u29 Z1485 29),Z2361,Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3471,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z979,Z4072,Z979,Z979⟩,(R u100 Z1721 100),(R u100 Z2692 100)⟩,⟨⟨(R u65 Z405 65),Z3690,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R u7 Z1962 7),Z2806⟩,⟨⟨Z610,Z3877,Z610,Z610⟩,Z1354,(R u48 Z2236 48),Z3097⟩,⟨⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1522,(R u107 Z2420 107),Z3292⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3519,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1027 u5 5),Z4119,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 (R Z1849 u99 99) 100),Z2726⟩,⟨⟨Z448,Z3741,Z448,Z448⟩,Z1200,(R Z2034 u36 36),Z2841⟩,⟨⟨(R u70 Z667 70),Z3904,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,Z2300,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z856,Z3998,Z856,Z856⟩,Z1541,(R u57 Z2493 57),Z3319⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3570,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1079,(R Z4159 u60 60),Z1079,Z1079⟩,Z1883,Z2761⟩,⟨⟨Z501,Z3783,Z501,Z501⟩,(R u57 (R u29 Z1235 29) 57),(R u121 (R u107 Z2102 107) 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u29 Z1430 29),(R u48 Z2331 48),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z892,Z4023,Z892,Z892⟩,(R Z1582 u93 93),Z2580,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z4052,Z945,Z945⟩,(R u1 Z1647 1),(R u115 Z2680 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3620,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),Z1926,Z2790⟩,⟨⟨Z574,Z3837,Z574,Z574⟩,(R Z1319 u122 122),Z2165,(R u57 Z2924 57)⟩,⟨⟨Z760,Z3954,Z760,Z760⟩,(R u29 Z1490 29),Z2372,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z4076,Z990,Z990⟩,(R u100 Z1730 100),Z2704⟩,⟨⟨Z421,Z3706,Z421,Z421⟩,Z1168,(R u7 Z1978 7),Z2814⟩,⟨⟨Z633,Z3881,Z633,Z633⟩,(R Z1370 u123 123),(R u107 (R u100 Z2257 100) 107),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z814,Z3979,Z814,Z814⟩,(R Z1528 u93 93),(R u107 Z2427 107),Z3299⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3531,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1051 u69 69) u93 93),Z4133,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1853,(R Z2747 u113 113)⟩,⟨⟨Z457,Z3759,Z457,Z457⟩,Z1210,(R Z2061 u112 112),Z2846⟩,⟨⟨(R u70 Z674 70),Z3908,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1413,Z2304,(R u121 Z3137 121)⟩,⟨⟨Z866,Z4007,Z866,Z866⟩,(R u29 Z1549 29),(R u57 Z2506 57),Z3327⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3577,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4163,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1892,Z2766⟩,⟨⟨(R u107 Z510 107),Z3806,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1257 121),(R u121 Z2109 121),Z2896⟩,⟨⟨(R u71 Z720 71),Z3935,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u29 Z1436 29),Z2335,Z3200⟩,⟨⟨Z897,(R Z4029 u60 60),Z897,Z897⟩,Z1587,(R (R Z2589 u113 113) u122 122),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z4059,Z963,Z963⟩,(R u65 Z1673 65),Z2684⟩,⟨⟨(R u1 Z376 1),Z3661,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2794⟩,⟨⟨Z579,Z3854,Z579,Z579⟩,Z1339,(R Z2169 u122 122),(R u57 Z2928 57)⟩,⟨⟨(R Z787 u112 112),Z3962,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1494,(R Z2381 u112 112),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1001,Z4097,Z1001,Z1001⟩,Z1744,Z2712⟩,⟨⟨Z428,Z3712,Z428,Z428⟩,Z1176,(R u71 Z1994 71),(R Z2829 u51 51)⟩,⟨⟨(R u6 Z642 6),Z3885,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1374 u123 123),(R u100 Z2264 100),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z830 65),Z3984,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1532 u93 93),(R u48 Z2439 48),Z3308⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3546,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4138,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1864,Z2753⟩,⟨⟨Z466,Z3763,Z466,Z466⟩,(R u57 Z1220 57),(R u57 Z2074 57),Z2856⟩,⟨⟨Z682,Z3914,Z682,Z682⟩,Z1417,Z2323,(R Z3155 u93 93)⟩,⟨⟨Z875,Z4012,Z875,Z875⟩,Z1565,Z2551,Z3337⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3591,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4167,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1902 u69 69),Z2771⟩,⟨⟨Z521,Z3817,Z521,Z521⟩,(R (R Z1291 u28 28) u58 58),Z2126,Z2903⟩,⟨⟨(R u71 Z727 71),Z3939,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u29 Z1451 29),(R u48 Z2341 48),(R Z3207 u122 122)⟩,⟨⟨(R Z921 u51 51),Z4033,(R Z921 u51 51),(R Z921 u51 51)⟩,(R (R Z1613 u28 28) u64 64),(R u115 Z2627 115),Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨(R (R Z975 u28 28) u52 52),Z4064,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1699,Z2688⟩,⟨⟨Z391,Z3672,Z391,Z391⟩,(R u71 Z1148 71),(R u70 Z1950 70),Z2801⟩,⟨⟨(R u29 Z590 29),Z3873,(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1346 u28 28),(R (R u107 (R Z2220 u99 99) 107) u123 123),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z795 1),Z3971,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,(R u48 Z2386 48),(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3510,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u29 Z1009 29),Z4101,(R u29 Z1009 29),(R u29 Z1009 29)⟩,(R u100 Z1841 100),Z2722⟩,⟨⟨Z437,Z3735,Z437,Z437⟩,Z1187,Z2011,(R u115 Z2837 115)⟩,⟨⟨(R u6 Z651 6),Z3900,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1405,Z2280,(R u57 Z3116 57)⟩,⟨⟨Z845,Z3990,Z845,Z845⟩,(R u29 Z1537 29),(R (R u48 Z2458 48) u64 64),(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3564,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),(R Z4150 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1875 u5 5),Z2757⟩,⟨⟨Z477,Z3776,Z477,Z477⟩,(R u57 (R u29 Z1229 29) 57),(R u121 (R u107 Z2093 107) 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3922,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2327,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z882,Z4016,Z882,Z882⟩,Z1570,(R (R Z2565 u52 52) u58 58),Z3352⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3596,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1110,(R u6 Z1914 6),Z2781⟩,⟨⟨Z540,Z3827,Z540,Z540⟩,(R (R Z1295 u28 28) u58 58),(R Z2141 u58 58),Z2909⟩,⟨⟨Z735,Z3944,Z735,Z735⟩,Z1481,Z2346,Z3211⟩,⟨⟨(R u115 Z928 115),Z4041,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1623,(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476230 ok2476230)
