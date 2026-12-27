import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2314365 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131953878499386) (lf 155653) (lf 155653)) (lf 4228309023) (lf 7181492323) (lf 141304291852528)) (node (lf 47832447000599) (lf 58829979607107) (lf 137454927306954) (lf 3506487)) (node (lf 4228112407) (lf 119861130461395) (lf 13577312605488510992464) (lf 3506547)) (node (lf 7583703085) (lf 9224371956933029609626) (lf 8389615707) (lf 12482723857))) (node (node (node (lf 368657) (lf 128657088397396) (lf 368657) (lf 368657)) (lf 1144019321196232862) (lf 13208364209916567371814) (lf 3383707)) (node (lf 101715094462613) (lf 14832738507) (lf 15906726093) (lf 3227975)) (node (lf 270367) (lf 52232641372183) (lf 9445818464107209818288) (lf 3473789)) (node (lf 1396149973036711974) (lf 68725718556749) (lf 16846250203) (lf 16643981329))) (node (node (node (lf 1695903) (lf 138553095848026) (lf 1695903) (lf 1695903)) (lf 13758963909) (lf 57731273269289) (lf 3195157)) (node (lf 120409073885339) (lf 14966989007) (lf 69826572574767) (lf 3359067)) (node (lf 1333122667527872520) (lf 8120885321) (lf 137455464251602) (lf 12482723845)) (node (lf 94905178124558541550665754) (lf 6376087639) (lf 9445872513900345131196) (lf 136349643374616))) (node (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 126457663258823) (lf 1925227) (lf 3457321)) (node (lf 12684861595) (lf 941365585509941392) (lf 140203907735759) (lf 3441003)) (node (lf 3154468903) (lf 104576584825608357357961290) (lf 16577650871) (lf 13422362631)) (node (lf 499741) (lf 140202699579599) (lf 141304358887647) (lf 109963377180726)))) (node (node (node (node (lf 172037) (lf 116561655005256) (lf 172037) (lf 172037)) (lf 69823216705591) (lf 1941737) (lf 3195139)) (node (lf 84023517438318590189256710) (lf 129207314800843) (lf 62129722712109) (lf 3440955)) (node (lf 10805829783) (lf 12544200348022960848916) (lf 13577312604388730732592) (lf 3408249)) (node (lf 483379) (lf 6241869909) (lf 8523833403) (lf 14227767313))) (node (node (node (lf 1679505) (lf 139652204838996) (lf 1679505) (lf 1679505)) (lf 175926021685280) (lf 131407277777095) (lf 3195149)) (node (lf 720660063086346376) (lf 14832738501) (lf 139104396091597) (lf 3342667)) (node (lf 88521290481808) (lf 1108007568553951430) (lf 1007699) (lf 3383707)) (node (lf 11437260579116744491030) (lf 139103053766869) (lf 2072701) (lf 17046683665))) (node (node (node (lf 139273) (lf 136354877866086) (lf 139273) (lf 139273)) (lf 1630279) (lf 66527500509225) (lf 3227927)) (node (lf 119859250970779) (lf 16040714443) (lf 69826438324303) (lf 3178845)) (node (lf 1342130966160048171) (lf 696345) (lf 2072821) (lf 14630469637)) (node (lf 137451705696443) (lf 8523604055) (lf 2089087) (lf 12482723880))) (node (node (lf 1677893651) (lf 99135754491495030974873608) (lf 59930565173323) (lf 3309867)) (node (lf 14832378013) (lf 5839167571) (lf 131407411994799) (lf 3285391)) (node (lf 7449468967) (lf 122610379350219) (lf 136905775456441) (lf 15435874311)) (node (lf 8389107757) (lf 1144036915530088606) (lf 9445881521099734106334) (lf 126456051843126)))) (node (node (node (node (lf 319495) (lf 128656283091016) (lf 319495) (lf 319495)) (lf 105015911309487) (lf 2007237) (lf 3260675)) (node (lf 118208171548823) (lf 1679437) (lf 68727060930605) (lf 3375425)) (node (lf 12819095707) (lf 1098999269653364932) (lf 141303419363561) (lf 3539321)) (node (lf 20670021682) (lf 51133398294605) (lf 114248139091603012690067514) (lf 14630469649))) (node (node (node (lf 385041) (lf 131955757547606) (lf 385041) (lf 385041)) (lf 5033746499) (lf 135255501365446) (lf 3326221)) (node (lf 1269787) (lf 1695823) (lf 62129856929895) (lf 3424597)) (node (lf 56628540203047) (lf 1108007568553853078) (lf 679987) (lf 3506559)) (node (lf 135252279746710) (lf 139103053717709) (lf 1711436586065559612) (lf 102264782405656))) (node (node (node (lf 1187977) (lf 136355146301546) (lf 1187977) (lf 1187977)) (lf 56630687883331) (lf 136905372803303) (lf 3244315)) (node (lf 4093878299) (lf 1712209) (lf 110621361574202983892762670) (lf 3514795)) (node (lf 7315267629) (lf 991305) (lf 16712130791) (lf 16643981317)) (node (lf 1548349) (lf 69825364451407) (lf 1720444884831944766) (lf 14630469672))) (node (node (lf 5704458261) (lf 8560226109437932765320) (lf 109412288176133265261412394) (lf 3424565)) (node (lf 8117414157133615939732) (lf 6107619411) (lf 140203773452463) (lf 3441009)) (node (lf 16040583343) (lf 121510733373595) (lf 9445854497302812360888) (lf 16912449543)) (node (lf 16912982202) (lf 6376104017) (lf 9445881518900173848766) (lf 138550679928886)))) (node (node (node (node (lf 79791760533807327459983364) (lf 139651399532616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 140200551866527) (lf 61029942616103) (lf 3449251)) (node (lf 117658348617879) (lf 7315529805) (lf 16175177963) (lf 3522881)) (node (lf 14966841503) (lf 9003002017000365523092) (lf 141303419314353) (lf 3375485)) (node (lf 20670021652) (lf 8389369941) (lf 16980598971) (lf 15704342545))) (node (node (node (lf 1302673) (lf 126458467762266) (lf 1302673) (lf 1302673)) (lf 1613893) (lf 62129454243913) (lf 3260687)) (node (lf 10404224882845128286226) (lf 6375989319) (lf 69826572574823) (lf 3424599)) (node (lf 1333122667527872550) (lf 8120885333) (lf 2007251) (lf 1187845)) (node (lf 16644513974) (lf 1135028616763703452) (lf 141304224653533) (lf 119856968712216))) (node (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 127007486189767) (lf 16175145161) (lf 3309863)) (node (lf 6241361941) (lf 101553901283135817486237712) (lf 132507192090799) (lf 3457383)) (node (lf 3288719403) (lf 12691900401952093700120) (lf 17114783959) (lf 10200743943)) (node (lf 8389107771) (lf 140202699612375) (lf 141304358985967) (lf 16643981352))) (node (node (lf 10470228117) (lf 1663051) (lf 1126030764565946570) (lf 3359031)) (node (lf 4228128799) (lf 6107586579) (lf 1974385) (lf 3359091)) (node (lf 3288719401) (lf 120410684874907) (lf 1153058410180968632) (lf 327697)) (node (lf 4228341807) (lf 6376005665) (lf 141304358969585) (lf 117660227125306))))) (node (node (node (node (node (lf 548883) (lf 136351925076026) (lf 548883) (lf 548883)) (lf 8523341879) (lf 6913024067) (lf 141304157634800)) (node (lf 30238650327059) (lf 12175256455500821782594) (lf 1941613) (lf 3522871)) (node (lf 6375596055) (lf 1744981) (lf 13577312605488510992432) (lf 3539315)) (node (lf 7583703081) (lf 9224362949183415074970) (lf 8389615675) (lf 12483436602))) (node (node (node (lf 630801) (lf 131955623329876) (lf 630801) (lf 630801)) (lf 1144019320927797406) (lf 13208337187768711561254) (lf 3178761)) (node (lf 101715631349909) (lf 15906480331) (lf 139104127639757) (lf 3408201)) (node (lf 270365) (lf 12617996332616565440534) (lf 9445818464106941382832) (lf 3506557)) (node (lf 1396149973036711958) (lf 68725718556701) (lf 16846250171) (lf 16644186232))) (node (node (node (lf 1695919) (lf 139652607492186) (lf 1695919) (lf 1695919)) (lf 14295834821) (lf 66528037642313) (lf 3227925)) (node (lf 120409073901723) (lf 16040730831) (lf 69826438324327) (lf 3391835)) (node (lf 58827831877675) (lf 5839069209) (lf 16980582645) (lf 13422362629)) (node (lf 94905178115550791936065562) (lf 6376087631) (lf 9445872513900345000124) (lf 138548666662936))) (node (node (lf 5570224147) (lf 126458200178887) (lf 61030211084387) (lf 3522857)) (node (lf 14832345243) (lf 1080978823360118928) (lf 140203907735727) (lf 3457387)) (node (lf 4228243499) (lf 104576584825608357357961242) (lf 2039929) (lf 14227767303)) (node (lf 1024061) (lf 140202699579551) (lf 141304358887615) (lf 116560447045686)))) (node (node (node (node (lf 565253) (lf 117661166649416) (lf 565253) (lf 565253)) (lf 69823216672815) (lf 2007273) (lf 3219847)) (node (lf 84023517546404981246148614) (lf 119860593524939) (lf 68726792478797) (lf 3522875)) (node (lf 12819112095) (lf 121510330785989) (lf 132507192107241) (lf 3424633)) (node (lf 417811) (lf 6241869901) (lf 8255266907) (lf 14228267092))) (node (node (node (lf 1679517) (lf 119861129461846) (lf 1679517) (lf 1679517)) (lf 175926021586976) (lf 1108016365787996358) (lf 3244301)) (node (lf 828746454143238280) (lf 15906480325) (lf 16980484301) (lf 3178833)) (node (lf 30239724216359) (lf 999917328870719638) (lf 1007667) (lf 3408255)) (node (lf 105015777091735) (lf 121510733455517) (lf 68726792364093) (lf 17046839422))) (node (node (node (lf 270353) (lf 138553901154406) (lf 270353) (lf 270353)) (lf 56629748359235) (lf 16175145191) (lf 3277079)) (node (lf 1286173) (lf 14966972615) (lf 69826438324271) (lf 3318163)) (node (lf 4094009387) (lf 8120868937) (lf 16980549845) (lf 15435874309)) (node (lf 1126004373065261210) (lf 8523604047) (lf 69826438225983) (lf 13422362664))) (node (node (lf 46731190509587) (lf 128106595147913) (lf 109412288176133265261609034) (lf 3457325)) (node (lf 12684861589) (lf 6107603027) (lf 140203773485263) (lf 3342703)) (node (lf 7449600047) (lf 138003676373211) (lf 141303956283577) (lf 15704342535)) (node (lf 8389107741) (lf 1144036915530023070) (lf 9445881521099734106302) (lf 128655075131446)))) (node (node (node (node (lf 581639) (lf 131954818023496) (lf 581639) (lf 581639)) (lf 105015911309471) (lf 134156258181316) (lf 3293443)) (node (lf 118209782161559) (lf 5167996997) (lf 13429734148749316948012) (lf 3408193)) (node (lf 14966579355) (lf 990909030104334484) (lf 141303419347177) (lf 3162491)) (node (lf 169328817618964) (lf 68725718605909) (lf 17114833147) (lf 14630920282))) (node (node (node (lf 647185) (lf 136353804124246) (lf 647185) (lf 647185)) (lf 5570617411) (lf 135255904018630) (lf 3162383)) (node (lf 50031738724379) (lf 6376005711) (lf 69826572574827) (lf 3490133)) (node (lf 10846928735012546469894) (lf 9076798001593970114710) (lf 1666398938913718322) (lf 3539327)) (node (lf 135252682399894) (lf 139103053717661) (lf 14020088513050138345532) (lf 109961363914776))) (node (node (node (lf 1319057) (lf 138554169589866) (lf 1319057) (lf 1319057)) (lf 56630687948871) (lf 132506789404873) (lf 3277083)) (node (lf 6241361947) (lf 7583965263) (lf 132507192090855) (lf 3359079)) (node (lf 7315365933) (lf 598041) (lf 16712130775) (lf 16912449541)) (node (lf 499771) (lf 69825364451359) (lf 14093884496544365527102) (lf 15435874344))) (node (node (lf 5704491029) (lf 1044945627757707400) (lf 109412288167125515646877738) (lf 3473717)) (node (lf 1302559) (lf 5839151171) (lf 8855513644349823500462) (lf 3457393)) (node (lf 130854635831471) (lf 122610245066955) (lf 1153058410315284664) (lf 17046683655)) (node (lf 16912982172) (lf 6376103969) (lf 9408965512754617893054) (lf 139650191573046)))) (node (node (node (node (lf 10201727113) (lf 117661971955796) (lf 10201727113) (lf 10201727113)) (lf 140200551833775) (lf 61029808365607) (lf 3482023)) (node (lf 117659959279767) (lf 7315628109) (lf 139104396091627) (lf 3547567)) (node (lf 8191210140627843104918) (lf 1098999269653250196) (lf 9445818464107210014928) (lf 3391869)) (node (lf 1499191) (lf 6241820701) (lf 17114816747) (lf 15704662122))) (node (node (node (lf 1433745) (lf 128657491050586) (lf 1433745) (lf 1433745)) (lf 46734412128323) (lf 62129454243881) (lf 3293455)) (node (lf 10404368998033204142098) (lf 7449862223) (lf 62129856897103) (lf 3473751)) (node (lf 10920940892388331929608) (lf 712777) (lf 2056439) (lf 10200743941)) (node (lf 16644513944) (lf 1135028616763637916) (lf 141304224522429) (lf 126454038577176))) (node (node (node (lf 1812111379) (lf 139654083887216) (lf 1812111379) (lf 1812111379)) (lf 127008023060679) (lf 16712016073) (lf 3375401)) (node (lf 85837127663781805736280084) (lf 114912858317001) (lf 140203907735783) (lf 3506535)) (node (lf 3288719399) (lf 1794139) (lf 17114783927) (lf 327687)) (node (lf 68723570860077) (lf 122610245099679) (lf 141304358985951) (lf 16912449576))) (node (node (lf 14228324501) (lf 58829979623499) (lf 137454927315179) (lf 3408183)) (node (lf 6375612447) (lf 14430150867) (lf 62129856946225) (lf 3391859)) (node (lf 7583703087) (lf 9224371956933029675210) (lf 2056315) (lf 1187880)) (node (lf 4228341791) (lf 761889) (lf 141304224751857) (lf 119859250413626))))) (node (node (node (node (node (lf 1161964988953313284) (lf 138550948364346) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 8523341871) (lf 7181459523) (lf 3162371)) (node (lf 47832446984211) (lf 120410416455883) (lf 68727060930667) (lf 3359035)) (node (lf 6375858207) (lf 51132995624981) (lf 13577312605488510795824) (lf 3252619)) (node (lf 11879694480) (lf 9224371956382669815962) (lf 8523833451) (lf 13422362641))) (node (node (node (lf 9887797121271134814212) (lf 136353669906516) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228358193) (lf 13208364209916567142438) (lf 3211529)) (node (lf 101715094446217) (lf 14027432133) (lf 16980517101) (lf 3162443)) (node (lf 270361) (lf 122609976533143) (lf 9445818463007429755056) (lf 3539325)) (node (lf 1396146124410372118) (lf 105181121517887267174711324) (lf 16846119099) (lf 16912449553))) (node (node (node (lf 113261375897744) (lf 128658296356966) (lf 113261375897744) (lf 113261375897744)) (lf 14295867589) (lf 66528037642281) (lf 3162391)) (node (lf 102265185861787) (lf 13893198023) (lf 61030076833871) (lf 3440987)) (node (lf 58827831894059) (lf 696393) (lf 2040053) (lf 14227767301)) (node (lf 105016045559963) (lf 8523604059) (lf 9335178535360133824700) (lf 139648178307096))) (node (node (lf 3422773267) (lf 1646665) (lf 67627415085163) (lf 3162411)) (node (lf 10805813397) (lf 1080978823360086160) (lf 140203773485287) (lf 3309933)) (node (lf 7449468971) (lf 104576584816600607743361050) (lf 25233924200) (lf 14362001415)) (node (lf 8389107757) (lf 1144036915530088654) (lf 141304358756543) (lf 117659958689846)))) (node (node (node (node (lf 73735) (lf 119860189937736) (lf 73735) (lf 73735)) (lf 69823216672799) (lf 1908933) (lf 3227907)) (node (lf 84023517546408279781031942) (lf 128656686547147) (lf 68726792478765) (lf 3309887)) (node (lf 14966595743) (lf 117112149942421) (lf 141303419363565) (lf 3449251)) (node (lf 3959873587) (lf 8389369947) (lf 8255266875) (lf 14362001425))) (node (node (node (lf 13691486352) (lf 126458199326806) (lf 13691486352) (lf 13691486352)) (lf 175925887369248) (lf 135255904026855) (lf 3260685)) (node (lf 828750302635278472) (lf 15906611405) (lf 1135039063399416012) (lf 3211601)) (node (lf 56628003282983) (lf 1108007568553951382) (lf 811091) (lf 3441023)) (node (lf 135252682408119) (lf 139103053766861) (lf 1711436586065690716) (lf 10200875032))) (node (node (node (lf 401425) (lf 139653412798566) (lf 401425) (lf 401425)) (lf 56630151028807) (lf 16712016103) (lf 3162395)) (node (lf 2214830107) (lf 16040714439) (lf 69826438291535) (lf 3375457)) (node (lf 7315234859) (lf 5704851481) (lf 2007253) (lf 15704342533)) (node (lf 137451571470490) (lf 8523603999) (lf 1720444884832075870) (lf 14227767336))) (node (node (lf 5704425491) (lf 1044949476249747652) (lf 109412288176133265261609002) (lf 3375413)) (node (lf 14832345237) (lf 5704933443) (lf 140203773485231) (lf 3375473)) (node (lf 12819243183) (lf 122610379350171) (lf 141303956185273) (lf 16107044871)) (node (lf 139100906021021) (lf 1144036915261587614) (lf 9445881521099733975230) (lf 131953610063926)))) (node (node (node (node (lf 1122313) (lf 136352864600136) (lf 1122313) (lf 1122313)) (lf 140200551866551) (lf 1892455) (lf 3350935)) (node (lf 118209782210711) (lf 7315497035) (lf 13429788191944845393964) (lf 3440961)) (node (lf 12819095703) (lf 1098999269653364884) (lf 141303419347153) (lf 3187075)) (node (lf 20669939732) (lf 68725718605901) (lf 16980599019) (lf 15435874321))) (node (node (node (lf 385055) (lf 138552827412566) (lf 385055) (lf 385055)) (lf 6644392003) (lf 1908841) (lf 3211535)) (node (lf 50031738740763) (lf 7449747535) (lf 62129856929871) (lf 3359063)) (node (lf 57727649128487) (lf 712789) (lf 2023669) (lf 57349)) (node (lf 136901614297241) (lf 1135028616763703500) (lf 1711436585126035516) (lf 116558433779736))) (node (node (node (lf 1450129) (lf 139653681234026) (lf 1450129) (lf 1450129)) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3522845)) (node (lf 4093911069) (lf 7583965261) (lf 140203907735787) (lf 3408231)) (node (lf 11068532865974057410602) (lf 991257) (lf 16712130743) (lf 17046683653)) (node (lf 8389107771) (lf 69825364418639) (lf 1720444884026638398) (lf 15704342568))) (node (node (lf 83418980732527781374738436) (lf 1044949476249747592) (lf 109412288176132714901618730) (lf 3506485)) (node (lf 2214846491) (lf 5839151123) (lf 9372026984762365821102) (lf 3482023)) (node (lf 1450033) (lf 122610245066907) (lf 1121531563521933496) (lf 10200743953)) (node (lf 1564735) (lf 778321) (lf 141304359002361) (lf 109963645616186)))) (node (node (node (node (lf 13422952585) (lf 119860995244116) (lf 13422952585) (lf 13422952585)) (lf 140200551833759) (lf 56631493189671) (lf 3514795)) (node (lf 1253401) (lf 14027432139) (lf 132507057873101) (lf 3457347)) (node (lf 1318945) (lf 1761367) (lf 9445818464107210014896) (lf 3416479)) (node (lf 30239992635415) (lf 8389369933) (lf 17114816731) (lf 16107044881))) (node (node (node (lf 1695889) (lf 131956025983066) (lf 1695889) (lf 1695889)) (lf 11953832472922519257092) (lf 66527500755017) (lf 3326223)) (node (lf 102815008792731) (lf 14027448523) (lf 62129856897071) (lf 3490135)) (node (lf 1333122667058085896) (lf 991319) (lf 2023635) (lf 327685)) (node (lf 1531963) (lf 1135028616360984732) (lf 139104127525053) (lf 128653061865496))) (node (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (lf 127008023109831) (lf 136905372803273) (lf 3408169)) (node (lf 10805813403) (lf 132505178595533) (lf 132507192058063) (lf 3539303)) (node (lf 4228259887) (lf 52232909840411) (lf 16577781975) (lf 12214255623)) (node (lf 68723570860061) (lf 140202699612367) (lf 141304358953199) (lf 17046683688))) (node (node (lf 14228357269) (lf 58829174300739) (lf 130857723322570) (lf 3424567)) (node (lf 2080595991) (lf 14698586323) (lf 62129856913457) (lf 3424627)) (node (lf 3288703017) (lf 8191345281055680184474) (lf 8523849851) (lf 12214255633)) (node (lf 8523341883) (lf 6241787937) (lf 141304291885304) (lf 126456320278586))))) (node (node (node (node (node (lf 73733) (lf 139650460008506) (lf 73733) (lf 73733)) (lf 8523341855) (lf 15906709701) (lf 3187075)) (node (lf 47832447049751) (lf 129207314784459) (lf 62129722712141) (lf 3391803)) (node (lf 10805829787) (lf 5704818709) (lf 13577312605488242360368) (lf 3375481)) (node (lf 450611) (lf 1810525) (lf 8523833435) (lf 13422960712))) (node (node (node (lf 1286289) (lf 138552693194836) (lf 1286289) (lf 1286289)) (lf 175926021685296) (lf 13208364209366475784230) (lf 3178765)) (node (lf 6789122479188201341064) (lf 15906513101) (lf 16175177933) (lf 3244363)) (node (lf 88521290514576) (lf 135804653068439) (lf 1007715) (lf 3359103)) (node (lf 1396149973036613654) (lf 121510733455565) (lf 9372081034554964132026) (lf 16912621692))) (node (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 116561924391109) (lf 62129453998121) (lf 3211543)) (node (lf 119857371906203) (lf 14966972619) (lf 61030076833839) (lf 3490139)) (node (lf 1342104577880981547) (lf 991317) (lf 16712114389) (lf 14362001413)) (node (lf 104466222637210) (lf 6376087583) (lf 9445872510601273245884) (lf 12214255656))) (node (node (lf 1220629) (lf 4899528713) (lf 61030211084331) (lf 3244331)) (node (lf 12684894365) (lf 1728595) (lf 131407411994831) (lf 3342701)) (node (lf 4228243495) (lf 104576584825607806998102042) (lf 141303956299961) (lf 14630469639)) (node (lf 8389107741) (lf 1004422578034032798) (lf 140203773386943) (lf 119858981978166)))) (node (node (node (node (lf 188423) (lf 126457259802696) (lf 188423) (lf 188423)) (lf 96114251522628260181950494) (lf 1941701) (lf 3252619)) (node (lf 100615985504407) (lf 128657491869899) (lf 68727060930637) (lf 3350935)) (node (lf 10671579287) (lf 134704470204565) (lf 132507192107217) (lf 3473785)) (node (lf 3691405331) (lf 6241869853) (lf 8255135803) (lf 14362484822))) (node (node (node (lf 253969) (lf 128657222615126) (lf 253969) (lf 253969)) (lf 5033730115) (lf 130857454854342) (lf 3293453)) (node (lf 828750302635262088) (lf 8707854109071898132676) (lf 1957999) (lf 3375445)) (node (lf 56628540153895) (lf 1108003719927611542) (lf 811059) (lf 3473791)) (node (lf 1107989974287310998) (lf 139103053766813) (lf 1711436586065690684) (lf 100065759117336))) (node (node (node (lf 663569) (lf 131957099724906) (lf 663569) (lf 663569)) (lf 56630687899719) (lf 15638257865) (lf 3195163)) (node (lf 1946378261) (lf 16040845519) (lf 69826438291503) (lf 3490145)) (node (lf 4094042157) (lf 8120868889) (lf 17114800375) (lf 16107044869)) (node (lf 137451705688218) (lf 69825364451415) (lf 1720444884832075838) (lf 14362001448))) (node (node (lf 1946361877) (lf 936859236700815496) (lf 109411845445267746617638954) (lf 3391797)) (node (lf 14832607389) (lf 5704933395) (lf 140203773452495) (lf 3408241)) (node (lf 16040468655) (lf 121510733439131) (lf 1153058410315284712) (lf 16643981319)) (node (lf 12685099164) (lf 778333) (lf 9445881521099197104318) (lf 136351656640566)))) (node (node (node (node (lf 40134926082057) (lf 138551887888456) (lf 40134926082057) (lf 40134926082057)) (lf 140200551866543) (lf 57731273482279) (lf 3416479)) (node (lf 100066162573463) (lf 5436448837) (lf 13429788193594314162220) (lf 3473729)) (node (lf 14966579351) (lf 1098995421161226388) (lf 141303419314385) (lf 3219847)) (node (lf 169328817618964) (lf 68725718605853) (lf 16980599003) (lf 15436226662))) (node (node (node (lf 9961593105864873607174) (lf 139652339056726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97322144410151951708749891) (lf 66528037642343) (lf 3244303)) (node (lf 50031738707987) (lf 7449731147) (lf 62129856929839) (lf 3408215)) (node (lf 1333091880732508168) (lf 5839167561) (lf 2056437) (lf 139269)) (node (lf 12416630936) (lf 995415378645057692) (lf 141304224768221) (lf 117657945423896))) (node (node (node (lf 1712273) (lf 136355548954736) (lf 1712273) (lf 1712273)) (lf 118211393167559) (lf 16712081641) (lf 3227943)) (node (lf 6241394717) (lf 7583965257) (lf 132507192090831) (lf 3424615)) (node (lf 1433647) (lf 8120770585) (lf 17114783975) (lf 1187847)) (node (lf 4094124061) (lf 122610245099727) (lf 14093884496544365527102) (lf 16107044904))) (node (node (lf 117108525703317) (lf 1044949476249731208) (lf 131407546245323) (lf 3522869)) (node (lf 2214846487) (lf 6107586627) (lf 9372026984762097385646) (lf 3539313)) (node (lf 62125695688749) (lf 122610245001371) (lf 1153058410315186360) (lf 10201735192)) (node (lf 4228341815) (lf 778273) (lf 141304359002353) (lf 116560715481146)))) (node (node (node (node (lf 237585) (lf 126458065109076) (lf 237585) (lf 237585)) (lf 860289795624386718) (lf 13208364209916567371846) (lf 3547567)) (node (lf 2214797335) (lf 13758980293) (lf 16980484331) (lf 3178821)) (node (lf 2214846489) (lf 5839151127) (lf 8892402629997261095088) (lf 3441021)) (node (lf 34638307581975) (lf 8389369885) (lf 17114816699) (lf 16107315312))) (node (node (node (lf 1433759) (lf 136354072559706) (lf 1433759) (lf 1433759)) (lf 117111747322053) (lf 66527500754985) (lf 3178773)) (node (lf 120407194837147) (lf 14027448519) (lf 69826572574799) (lf 3178841)) (node (lf 10920940892388331929608) (lf 712729) (lf 2056403) (lf 12214255621)) (node (lf 94905178124558541550665770) (lf 1826911) (lf 9445872513900345131228) (lf 131951596797976))) (node (node (node (lf 5570207763) (lf 139654620758136) (lf 5570207763) (lf 5570207763)) (lf 117661570236615) (lf 1117024664621465800) (lf 3424553)) (node (lf 10537361557) (lf 132505178579145) (lf 132507192058031) (lf 3391851)) (node (lf 7449485359) (lf 50033349713947) (lf 16577781943) (lf 12482723847)) (node (lf 499757) (lf 140202699612319) (lf 141304358953151) (lf 102266795671606))) (node (node (lf 1237015) (lf 58829979639883) (lf 137454793089226) (lf 3473719)) (node (lf 6375596059) (lf 14698602707) (lf 62129856716849) (lf 3473779)) (node (lf 62125695672361) (lf 9224371956933029675162) (lf 8389615723) (lf 12215001142)) (node (lf 4228309039) (lf 1585318752055590944) (lf 141304291885296) (lf 128655343566906))))))
set_option maxRecDepth 524288 in
private def p2314365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65433786170cba18f42a2856f0aa2153c3a587550d6704bc10189088d47135445f46458a8a15ca31ec007086a24aa30ec4130b720c420cfc4830a0900063a8819f000109a630b866f1199067e134873f033e155403f81b086b316742a042698012061c0ca866d0cde188430b87270cba1a4c0458755026e1cf20cfc08d0e7600240da85670ada1cfc39e8187032a19b433786210c2e1c9c32e8693026e1d5410189090b9e04bc257842d0e9504de00385f90e9e060c09b819f0bea18f4113408b87922502000c7510e8e18742a985450aea000422d83450e8500063a3807f0ea2154c3a288c70c3a15142ba86b30e8e01fc3a885530e8a231c04682fb065e0b2c12484350016001c00087350e7e022c32286070d7e0d64474866f0c2e1a8c134845712a523a62a988e90e8223ac0d746b38012061c0ca866d0ce2188430c87270e3e256230ec08d0e7601fc00481b50e7e061c0ca866d0ce219d431086190c3a1c9c38f86b30aa6002c0048959118e0cb43a282e705fe0c241c4874892b30efc4a087550bea0f643a987491297078c47849418406174249fc007025e110409e46b98e1a1ae235ac7290d6924ae495813c9277001c21d893983060502489c24f083d243617e85408c7b078c3a942b38566256230ac0370c2a18f2476c2ad0059239e2d28540912b13342e647378b421502331c1870329023619f893900fe1d1c046889506a61d0c04e86630e6d22562a389408e6f154c2b9896b036d198e39b86630ea91cde2a9893b0ea60d242c087450e920f6446346638aa615ec2be85870ea61d242a1865f85fe150230dc4a70059023604689388277187c331409f8932147a046c13b0e7e023404f460f8e1a197a04fc35306921d0c3a2854712d5023609d873f0e8e154c04f807f0012000439a861b02020234324860f0c6e1cdc3aa893b0ea60d240f187450332231c33883d90c321d2438f88f08e6f154c39b8735040a07f401b8741056223b230dc0090c36244c3aa461b8aa60d4c1a4897b0e861d140c488d304ae23b43a0413b8e8e154c03f87390c3624fc0fa819f03ee080c3a087550b3e239c2f685eb0e960f8c1f08045112a0d24271874d0e8a1d3c20088d3049204ec39e461b8e8e154c04f807f0c3607dc10187410eaa167c4a5413b800e24340c1813b1176108a30dc55312fa1d5447385f90e961d3c39e8007121a04bc30d497d830e25ee2a9800906921d1446383bf11de174249fc93f121125e61e585d492ef090c2094975894a1702254c4a9005925ce26d842c90e721cc33849718a8e25be22d8574926b085449a496d879217424b5c55512ad25a61f0896789de17a24b2c25b0855258e2e688f70d9925862b081b292bf185c3498228921b1514486495d88a215ba4adc9550d25256615a85cc92af116c2b749558e3a19ba4a9c2d70e9d2546444865a929f154c46348fb90de12e447d494d8b3e073a4a5c3490e8a198617d85470a81186e09e81830cc2186c115494988ba15ba473c3530692239a4a3c4c3084d251633c87290d21250e30c870a883310642b2464d8e2a19324a0c3490e8924fe1a98743119e1d2c097873c927b090c188491392761d4c0f1822912261a4a49dc5f512730d543a849378ba20aec2e749358b3e072a499c2031263061c0d0492f83c608a2496c037017618d4327c7170c9d24ae21a8007025e05043a5818308a21d3a494c4bf0b99186e30d8696924f1c3c4568420924b0914016492383aa16c2490c673027a247e30d8660923b156c0d9491b87620ecc01649198b62245e38489158e3a1c6a489c6170cde0662488c8f70cd9243e2a38574921b154c21a843b0e9e242e2fc856e921300240c381950342222433649078b2e0dfa482c6170da9240e1e285d092030efc19648ff895e10b233bc61f0ced23f630e86b291f7173c47cc70711ef1ca439348f58e161c3437848f387b20cca478c38d0b61195e382865691df1c9c310866d03291a16310868491db06cc475c7390426084402248e98312237a473c7450e86239612d88d291c71164470c24304ed237e004819491bb11342b748db893e16542e048d98aba235e12d88d091ab096c21846a18c6e1c1435048d385f60cba468c44f086122c6458866e919f157412d8455086123360c481d90321232e39486d2919303bc1dd82a1055a11fa45cc2a11171231e17d832c91830b3446048c589e20b3402248c38aa21502460c171008922fe2a785f90bd122f609c88bb8da61ca432d48b9854616fa45bc3ad075e00b245ac5490a8122ce378850291631c7438448af8cfe22b637a86d8915704c443bc877000922a60338194914f02040d148a5825e0682451c3df07ba0112450c1ed0945221623d88850901227e24f847a913b10dc44dc56511331c2444bc6170cde064244ac4ed09d60112449c6350c1700943058628912312c421046058c0a0012447c005004a181438a8626911b0684445c70711131ca433c4887895600b2442c2a30059220e060802c8947128c016488185120f741bd487f8a96171243ec2090b9d21ee0f185ae90f3096c1944877806e182438b863490eb18d401b48738c321c7a438c093065d21be21b856490db090c407486b903e10dc411486990ca0c441218867867a0d44405486590ca0d1c19e881a90cb209419a883290c7037c06280390059) (ReplayFast.packedGroup 6 0x1e4c1b5802700520e1c1db86370f3e28bc4708a1a945f10d45178797089e286a517ca2f0f5626e625c89b8945f164c4ee8a2d867a1e3a4dcc05700a2161c1e285cd0e5a1cac386871d0dae1b0c1a88787048609bc124841f0a5a10041b0879b04f226e2513ca1d0f260dac510879f14461e6c2c58a2d144e10d422d844d0f0e1e5c3bd84b105ae28c45178a358b2617a2517c79f08b61e1c16b877b086a28ba519c1830a0d28c62fa8a2f8f560f142e681830e5e141c379c6f50de5289e5168a1d0a920dac01380290ade16e41db8a2f061610b4121803d04c20ca4513878e945f15242094a2d943a288c3cd8a210f3e1e4c02b8051004e00a42a785510aaa154c3d587970efe1e3c2598401079e0edc4d2872d0e1a1b5c5138a2d04ee1e1c21c8912945b10d44da8420944f090c50a4a238b2a227a50eca23143a1e8c5138a2d0b2a2892516c549007600f427a84f30aae17d446e4a278a9200ec01e85b9093e13d4279855711b92876511805700a200ec013803d0052289c24f84f3076e28741a88787089e09da513c05700a2289c3cb8a2d0f1628bc1a5878704ea096c19c878e945f113c1a58786945b15241a887871457113c4bb4a27807a288c01d841509ee289c2794a298ab20ca2513c593144b00f4014828b08fd288e2a480270052129451087a3076e0d443c3845912ed2886252805700aa17ec50fc4570a4928761218a1b86a21e1a50cc2fb0651285e0fe85ce93bb15642f4463780ae01544ee45f18c6e00da2f7c5ef0a7617c2503c44b0825278e2ca854093ab11342b8489d894a2672367c6d10d9d21e617d88788c3315fc24285ac8bb7176c2cf81c88c2f1c2443745db8b76009c0f9436d830e22721b5c5db0efe0dac5038039004e07cc30b8783126a0db40634617940e1e9c0f185db0efe185c3d189e30f1e0e1c49181890e3e1864338805300a20cfc3bb81b5015e26be03381928bb7281c3d3836b13c60e1c01e8039004e26bc2f285db07ce0db40f981e3030e27fc49189d4935f26bc4f1878f0c2e1e8c1b5854f0a8e15bc22d8a1586761e1a509c9ff0b61283e30c86710321185e4f1878f135e283c38d86170e1215941a08a11886a23843c34a0f940e1e9c1c3897506d60e1c50387a712461e0c2cf857f0b021e6c3c98369141e16d60f185b4941f120c23f4a0d867a1e8a491c5831245238602b805111c1282e22b856e941314ac0d04a0793c626bc01e803907520f9a502c5530a8e15ca501c8cb0e31280601c80a1012d27fe3928677032127f639389fb8e521bb24fcc9410c431c9c310871912e927de32285b093df16b432285cc93c7278c1b5c7ab13de1e9c2be83bf070e00f401c802703e6078c2d887190c421c9c2e881f503fa1e0c1f5836d06d6072a4fac5a30a8127ce029805113e3024c0da80ac93df26bc01e803907520faa44bc8970d2527b625889eb8802107a4f4c1870321279e0fa84af0bd5279604988d293c7009c01483d90776164c4d789e18a96277e2ac82fb0a812776252852093b715842a049d980ae015429185b90a3d275e228852293a315742a049af8052009c1db836b135e0bfc4e889b693ab072c3c149a58b0a26924e9c49f08fd27463c583470f46150c4e7c5530a811a8612d879684ab09543508036939b015c02889cb84b6115413a49c980e206524e3c12f0841241609785330842241437d49c5830e04bc4e1c203128227060d089bf8e5a19f6386867c937b1cb44ddc70d0dad26e62ca849f08f126de01480270779029e0dc80a6936b04bc3bd49b3825e26c60c1813e935f1e3c4d6c3350f1526ae03e80a89353166c23d49a78306140a4d2c4b30b99268e1d4837a934316642cb87830f26267e0fe8902933b164c2fb85c091e71564479499b8b2617dc2df46998e6608a430fc61f0d312666261841e932f0f242e649958b3e17aa4c9c2d70a01264616b8508931f130c210498d825e108a304c7170c11262e092822c9127224c01b4989830e068a4c3c47508da0a54141408d8b0a130c046498582420804115498380de064a4c0c1d3045125fe0c481d30321189e313802492fb07d40e4497b8c2e1c6c4ba4607851a0dea302c6070c0925d60f185b092d7050c1b18361016602dc140827b111d174e0fe85d28d4b1c54352495985fa0dfa4a9c2a7054a104a49fc4df085918f612e863c9277137c291492b916e16fa484c5930b2e217c1e2883e91df0964215473b8a9625d2359c453085919be2c389408c7b13742154137815a02ac072807c811b080c2e7400180021d44046873b026e18f42aa85510a9e1cfc3a587550d661cf231ec52b001223ac0ca866f0a8a185c2b9865d036a1cfc31e873c91d715142b74137800214ac3a88009026e15542a985510a9e1cfc3a3874b0eaa15f410183c90ea617ec3a784b911de175209bc751000214ac0048137032a19bc30b865d08ae1d3c226874b12761cf209bc75111d21d44000852b011a1cec0048007036a1cfc39e81950cda19bc31086170e4e197434981370eaa15f41018753121217ec097874f0e96060c218842d028212bc22385d50e860f2412d874691d315142ba46bf8b5a191647b871880031d44000808d0e76002435f86450a6a15542a8873f0e96061c0ca866f0c2e19742bc845b0e8624fc39e4645811a1cec32286bf801206d439f873d030e)) (q (ReplayFast.packedGroup 6 0x1bea35ec71d0d851a1e38e86868c731ca431c469b8e521b0206dc69b01b51a2e34d868a8d3b1b44363466b8da21af211bc6f5046d055637a81548b231c4c2c845338e0614ca32ac7010a6518ee37e85328c731be429946318dfe14ca11bc69d046d0556335815481b7195406d40378c7600da316c639006d009631880248c5718ac01246138c5a0092002c6130009184630880048c1b18340024ad78b4612024b5c58d12d522162d18884934315ec4d0461d8a921872455c011115521a62b18868958b168c0e445db8b3e176a2e9c5890ba5251e20089469413155c5624881889e2822044c00f011101d6004807490fb162443e4133802204ca11ec00b047900662d08880800f001c00c42d9809e0b6256ac57d10f52b4e2be85ce95a3116c55148c78aa6231a540c05715011a8e2cd86a2813f112c04f4acf8a8e29c2472c55d11c90b9602b82e485c3015c17042e380ae0b8a0c2c055030904a60298128824f014c0934a87853e0a32542ca8715092b3607781f2959709742194ac9851211e2563c51d05861492562c4db13291b8e37a86e2957f0fbc2e6463d8aba18f24b2c55d12c919c638686708dbf0f3c40e46358e3a1b7a314c57d1582132401b86350e2e18a455f848d09160092561c4a108f20a7c209449d893a00b2319c633006d27ae12789ea95830e7c0f5c1eb0b612afe2d785ad03d607a41ce802482d305ac0b481a0957b083455dc3cd0ba118be01286cb0c5d2ae62bf8ab7890a16ba55ac38d10392a6e54d8500956726943228618956301fc0d24aaf8afa16ba304c60900092ab606f807c95571604554c38d0b591c6e38e871b0b5d2a9e26185cc865714f41954aa583a20642551c55311d12a86242882093f70f642f946d393f61b4a54fc2f110392a762818a9b8b5e2a6648a86ee952f09042094885839e07240708884952b168423d4a9385fa0ea42e1895915230dec07088b90059282612c8430918f045408c88c68db3157c21846d7884a1b5c36c870d0dea1cb433f8a090b9d2a3e10988c0951b00ac0f74a8b8aa606d404981b09217153c4854a8985ae12c421c84850a012a1e2ce85a5100d2a16421859f0ff52a0e0ea87fe95030a9c1704a7f831a29f60fb81a08df71bec2994a7b89c6085c2f549498aa6252253cc3e3008929de252899a94eb086c0224a738312061c3ef4a7185f60c52537c21d07c617b2536c54f0ab220ca535c28d070118ce38a863294d303ac2544a678c0617a2532c189032126de10a81b2935b0d5c31b89ad136d298e0e98a61824a08a252fc5f50a9e28d252ec187114d265e2be899694b715f42d64a15830614224dbc357136e276450a4a598aaa150252bc5550365027e02b805509a6027a52ac71f12e91ac638686b094a713942f44a458306262a4d6c3a913590dae12f843086af18dc3c783570f460dac1dec2ff0aa6150c527436b870e18dc1ab87a30f4e0ef43bf836b0f1e154c17f832d00fe26dc2a385410b4a1e0c522859d0f5529162be82091489292e1018a45830e29444ba495f8e1a19c40cc43bd8f1e0d5c3d185530c6e0bfc0138029070e0ef42a3895f06b21eaa521c4570ae9257e3d389f30eee04942a3855305fe15042d28783124607540fe872792be1c6a1abc78f148a0d5c2b0863705fe0dac196809306aa1dda1abc02700520d5c1de836b14950d5e3bf8a430f56080c1ab470b8a9a15021abc7970efe290c3d587a70afa0d5c3cf805700aa294c38f87190e1a1ca438587270aca173c0468435095e027c3cd4a538afa0e1c4ba4a518e3e19f40d146838d361a0a527c5970a8129262cb865e948718dc5218a48949b1c3c37a86d9083e09241944a49804e00a41de854d1491292e1a888790f0d292631b859d0ab2197a523c5850b9d176e1b585db0bd926d617f88b48cf3158432f43578c6e0dac1c38a450cf20d5c3cb82ff0ac20cb404987770f4e21bc384871d0e3618643cd85a10a8215341a7878a8d4312bc23d43578cf20dac31b82ff0ac20cb404987770652096c1ab87868cf329143d386a10c6e0dac1c3877f149226d43cb85650e121c1c38e87290e3619e430c879b0b4218643cd855d00fe1dfc52387ab0afa16c40e88923030e1e0c4be81a2948f139452649b58efe292403f86a10c6e0bfc1b58a470652292c3d5859d0aca1c1c4da8729095e19e4526c5f303ea26224dac249136a1dfa525c2490efe12e42b289b58e1e1bd436c89b50849291e20a8a450f4e1a8427c803b007a14ec2ac8a46949329143d386a109f218dc17f836b007600f4196853b0aba15643cb8a4789ee1eac25c85650afa18dc1c387090e161c74386871b0e5a18642d685b10b9e21f43cd848303a207d43c1847906e30dc40e54a458c6e290e1d48a41868e1e2a51fc561116928f6258879a8d43110c350878690f3157443c4a3b8bee136c2ab8a34947323e42e64a3780ae015425784c30a42126c3cd4a318de61a5a4aec55112b928764de85cc8c6f009c01486370775245e48b8564943713d421649e1889a10b24ecc45b11c118de50e8a270f4618dc3cf89d908b2286a4dcc8f90ac91a8602b8051086a10dc35082748c6f28c43c386370f56289c3d18a1d0f26009c0148387076e238421a844f13721e5a31bc6370b6e289c3d1802700520edc4f08a2c9463289c517c3510f4518de51387a3143a) (ReplayFast.packedGroup 6 0x113442c8b7510952dee38b80f58e66187c39586870e5a19c40c481fd03a603d2595cb2b0f562e044144b2b8a862dec496c78b16560efc1e4881b05fe22dc548416582ca24b2066c1930382089c530822900b603340bc80750c8617c2548c5970b862a441bf4b2b83120d6c0fe81d3165617425c1c4a30b812dee5bd8b818a86165c1d485c30b7e0bf4549849f095600b45bfc0e101d60e0c18c8b7d858e2a1a5bdc5430b2e0ea42e181bd004e07ba5bcc0eb03dd2dc612d86d896a3100c43b4b1589a610aa587c68b0e65171e2e38b15161e21844148b51068e217a46dc54911b52d4641487dd0a8619cc5a5c3490f8919ce2a9856f0ae6113422b81b5109a19cc42d4b0f8b8e2c5457f8b71161e2d2c1e28b4d868e20725a5c34716e2209c5bb870711ee1c342e684af169620845a684c3103e112c5a84b778aca10d421f8449103e20242ae88d4961f2bfc587884110ba0f1438b85530e66187c2a2856f08ae07f40e9822703062162587caff165e2c3c1e2883f0a86154c2b7844d08ae20e441e8b758972285a5b9c59513a528ce16b8a3296e31f6c3e68b71068e1f625b8c7d10f9a0e2417585430aa60f143ad873d03120c740fe81d30ba21cb439587330cfa18ec34386bd0c3e07041b08a61016e02d411a87ad0c12191c2b98089036a068c3e34b6f877e01fc4a74b6d85f218325b5c09311c921c62b0887096d3151c5b24b6785ae12cc2804b658aa615ba5b1c7950ed2224a5b0c98b0d961f140da87f296272c442b24b0185f61e4e049832c8b8f2c041df85c7162a2c4c1e287d10f26210441f8b3d10762d7c43c8839087e130c20085650e1e1c1c45688f7083e21f412487e70ac228625afc35110192d7602f819496272c041df85c7162a2bfc42f87550ee61ea43d587dd10c2210c59e83c3078e21545ab8879109a10fc2b2870916261c3a5adc2f70d812c4e456818908021b0417c82f7162610842638876962704b443b4b018b8e2c54589885f0f5621841a88b0110312d66224856496af0d4440c4a399472159259ac8ff0b992c062a682fb0486246c18845c78a9a2c5457f85530ade15cc22b844d0b8e21043ed886110b2212c1e28b3509721fc42e681b50e661f0c30f81d31489171e2a685530ade116c2268457086a2bfc2e383bf1432092458087ab0fba216c4268819167a0b5c42a84010962107c46586ed14652c061e28793107a20e425c8b3d1076100420f88ad0e5e285a513c12f131d19ce58087f28b8f06242a685530ade116c22b8a270f561f7442d881905ae246c2a685530ade1134426845710b610d417d83110b8e101c33985bf0de6165442a84b11465289e0c48aff0e2e1cb433885c7144e246a5aac84f05ae20425a0c44d08ae2cc416b88468b8f15342a9856f05f62b3c1888067080e064c0e885c6962b2c545a08b53904e0cd441a4b41968221925a8c7e3169f157c2164b4d904226944114b4b8a92165424f84790b7e170445c8b4296832d045a4c837066a20a2362c6890d8a2d1e4b581be968315245778aff1682206c41582eb03122d1c5a2882f165220b42a8856e968f116c1a2880a96832d045a2854915de2bfc0c48b1d160a0cd440e881f10420bc45944b458a92165424f85bf0b82104c1548b4381de0eda5a0c45b163b0cd419d8808962b2bbc57f854d163a2c5441a87db10c20cec40b845b160a2d044258b350fe12d062aa856e967f25b45308b3b8c3e1cca59ac70d041204bc59d4b158a9a2c543d5883706762cd440c4b3d8a9a165424f891b0b7d2cee4df8aec96732c8c2e84b378412229259ac24308b615bc29e84130dea221a599c183044d2cc6226845b101d2cbe3968b2d8ce225fa595c72d0e561ccc33886870c3e03d60c981c114c208a4066805b01ea02ec03a86430ca12ca620084c30d822c9e39585cc964b074c4b68b238e5a2c863388a64963f0b3412f4b1d962a2c6e42f833d106d2c4658887089633090c40c4b178306264258acaef16272bfc586cb0d162325544bf4b0f95fe1c5a586c72b0e2d2c162a88b0496171554584c1b50ae52c1e05b888e960b11542b74b038f260112580c1d30d8f060c3634571836a15c257fc5890b1e210a57ec23d0c0a1a7a57dc6490be12be6360872a95ef20bc272882c95eb193c43a4af38b12161c3fd4af18b121c4a577caef078a0f244154aef906e0f044214aed831a0682575c2c1059609d2574c2d505a6224a573c3510f952b9600b814095c70e344214ae1893a11ea56fc49d08f12b762c1857f0ffd2b6e09283fe95b316042bf883a931f10044c74729871a20ea389c7170e251c7653087bc8e2f07f42e84715896211aa389c9410fbd1c3610485d087d30f9416783eb007e045c27b8429065d0f961f4804107c91c162c1857d100d1c0e08b80988df71bec380c35106aa1eca37dc7c106a6205237cc6fb0df10076028801c8deb0c5c0768310874f0e9c37a46ff83b216ba37ec5810b061fea37dc33d06aa1eda37cc833067e1f0237ac3ab00591ba62a386d188aa15d2365c1f7044d1b1e0c681f7025e0684361c945044d1a3e2af81b2800f01240068006804b1a3c01240378d9600da002c6cb000918b6374862c8c271ba430946118dd21842306c7050c19192638286488c871c1432146418e2e19022c8c7150b21199638a86648c771c3431d46c18e3a))) (q (q (ReplayFast.packedGroup 6 0x1a5431686710ca6075c0c980690175033620c830306b607f443180f501992fce2d08bf185fa2eb62a388c2819b1e943b882fd060616240c485d112da24dc1df83cd106a154c4a7807f175a1f0c58087f1034619cc48088890d0e1a440664bad8b1217441e689370b9e1e943b8835b0312074c5ef8bd30d2a1a4c338868703ae064c5d681be90c707f420c835b060616240de80f505fa151c1d485970ba20efc4314bed877e0f245f64bef803a02ba5f6c79310692fae17e8acf179a01e44ac837d00561684162828c97b32f641bd44198b8e10642d485fc97d312642094be7871a2e425bbc34716ee21925f2c665029127962b089e497c718042e34717871e1c5a5f0c7330c3e2f7e0fe8a6288332cbc20c40f58b1203d238bc0b306c510662c484190e2d2f7635e836697b712bc3094bd982260e0a5ebc55f0a812f5624d847a979706ec0d64bc78b2a22d24c1c595178d10664c18589031206f41df83c508321f6442e883f12120ea44ac80b103fa2f2c5e9c18903a629840e08bd18d0e1a4a5e5c3c5107e0bf41e48833077e2ea45e5866d12aa222433981a10aba04bc4244bcf979a0c5220cc35508312f3606f807888330f241df898306a210643ed87c3106a205c58088790fe2212c59bc209087e04bc2b2888b15d910661a883c9078a0efc0c481bd166e1f443e787ad15ce2f2c58088790cda19dc3e387d311121c44104887d0832068259bc3bf166e159421f8bcd15de203443c8838979b152c0de82fd0b2e0ea4431c95910c60dea59bc3bf031206f4384870712aa22245e58aef0f72203458088790fce2cdc41c4bcb8a960bf42cb83a906220c544ac837b00ce037c062829f0326010401c81d1051a128c43f486386220c5414f886292cb113c4b241658312064c0e081bf00da03fc0b249838b12260c38b83c5179320741a3883e978f152424f85c497170a6c3054a9383a607024c1c98317822f1c549834906aa2092549c3c907960f340c48a930f121d8c41287e31036082443e8b770e121c1c4aa888915f6068c02c819495270f241e583cd06b616241a387ef041221f40e98b8a93071624549871707920d24413881b0b2e0bfc1e48a3f1035075e0c481d71305256e0c4895a95272a4c5e3c7d9178b0d1c3e64bc38e1e22b42124a938b122a4c38b4bc18b121c5a549c589079a0f2c1e48bc10f121d8c412881b15262dda5e0c3bf177f0d1c43287c117770bfc5c6414d83b616bc0a681be976f15344bb4bb183aa29825c2c5450e6d184e225842c8b8f171c3098bb103b22b8c5c24ba383fa2e8a5d9c91512452ad61cc8ab497470e341e289230c8a17425d0c81f0972208a5c2cba11245184e5d18bb110520bf43d4875506b606242e381d9037a1c145d98b851632217c466866d0cee22243428725038206fc49185af029a0e7430986531776068c3f98bb7177b151c5854bbb81fa018405d4bb9870e0c525d9cba31762171c0ec8ba110520bf458c885f124620a45d98bb78f8a0e1c49e8bb586a620625d9c54716162e6258cc829031207642a68bb30e3e19c40c9806706a22c6418b4bb39052248c1c38351127a20625d8c5c7175f07f40de8705175d2ea63f78ba90f812e160c481d917092ebe0ec8ba103b22ce41f78922970b2b0438f87190ce21a145c24bad80d205925d5c4c310912ea61df83c9160220ca5d3c067159d2e9631786e509252c062b08b008e031c0449ec54d12792e8e5cd85c697432c8438f47938aaa0bfc3c94b9f8e1225545324b9b87322e464918b898e3e2c9633888cc925b165c5c4445388a625922b8c5550ae1171e0c4892d0b8e218459287c303fa256a592c5890fb60d1c42e81fd03a62e445928834972315142a98b090ade1fc422b844d10b21b1c42549018cda255447b896d0ba220d41df82ff0aa60cb433980930fe119ce33d872b0346174403f89008b8f24b42e386730b12163442a834710be150c5c8492b8a8624aa5c8c7ab1257165c24f892a8ce72e440c48b9b0ce61f144adc1d312b519ce3ee834710be150c3398335106d2e76174883697370d1c42f8543066a0d2441b87c516122e660fb87f29613154c5844b978abe024c5cac25b065d2e4e024804d02812e460fe81d3161a29944aa8693171f0fdc1144b8b83121dbc3d08b8b0cda222434281a315f601840e04b8b83122dec0c9806d0ede1e8457d8b8b0cf52bee0d1816915f602225c6c5610f252e2e34381c102ca06fa4f9c77f0eee27cc3c74b89916e170a176c2ed080a18ea4adc07114c2256c0c94b8785d218ea5bdc18903ae2cae039819282b31ccc30f872b0d0e1cb4338818903fa074c0e081bf0326089c02d80bb02b22bd2496c5c7125a15ec2c4858d10c220a442a83a90a96127c2df492d8b8e2cac496886106b61f6c5bd885c970b064c06781c096ff11b414a847496f71e943b8882703fa03d44b685cf0ba220d415d83bf079a2a4c2b2843f0892212c43c881695271c2438889550d0e187c066492d837a165c49687ab10520bf41d4854b0b8616fc548849f16fe07ba496ca930a9224b2066c18903fa074c06646418c8201d2549c54b0b2e0ea42df82fd037a2dec38b83bf152625641bd8029007a218c18c849f150d2dee2a585970752170c0e88b2296eb064c03383149657171c1ad8b2b104e21842a38b7b079220d45b280f508ae) (ReplayFast.packedGroup 6 0x12a265ac14508e92e3e5c783ef0b612e3e392861f171d057e2e7893701f6057c43a4c4b85fa312c4ac4cb3835a06c408a8098912309dc4488272919b20b446687f8996306044494caf8b0e0f3c2e64cad853e0a2a655c0e1018932a607180c6994f061c44d4ca58aae10ca274c5a309d211ea651c4e50bd532860878098993f043c0634c9d879e269264dc09519330f6c1964c97812a06ca64ac4af1529324e10388929923161c1e785d0991f164c2fb85ec991b100c3064c8b86f60b3c23c4c8989d60f742f940fb81f203ec2e84c878be614442f64c858306078c54e4c83922a1a4a640c57f0b61059e0b3815b044d0bbe0c782ef0d81223e02c888e98ff0e4c2c085b098fb077c0c84c7b89aa180a63cc39918b531de2c0897492f725ec3494c7582e2088a610c1e3030e3082639c1e3044d31c60c38201010e068a595c1e1165531be2cc85c498db0474054498183ee2602635c4b3148d083659085ae820708340d181030ba12d860f48b6098d30bf418c4c678a9e17aa632c53d0a7e17a2631c0c3039d318631c8706924f04bc4938c0498bf12c4482c401120925e625f897881ab08ac06a822698bb080c0d04a178b12285a62dc57d12e93166097813898af060c3654c55849e27b2629c109024d314613980bb04ed313631c871898970b1c1c14c45894200b253ec12f08060694042860c9257117413b4891857e098a2b4c25104a621da2b3c551109a15543f98553106e15a42b3853b0a6a1eac0c38a7d188a1f740978c4b10520ba46268819048224ac42a8401189e221c252885b0876224436a86c10b16210c496858d03da201a627c5c10b7e2d16077802c925724ac5a24c4d866e20a2625c84d0fe61f7409781870f562e0442182f1167a090c42a88190802162c12784410d821b542114c4590c215543f981870aa2213429d8c449893078c0c84c47893211ea53ec5550fe6061c2a8884d0a7629f44308c458fba04bc0f181910cda22240d081f503ee201c621c1c91883073c61fc0e103e529f62aa87f3030e154442685690ace14ec29a87dd025e30fc403841314fa170c3d588db125a129448d885510862bfc42d882908020bac360843b09621b542104a7d825e061c0e881910cda222453e4c3f8a6a15a420987ab187e07b44434c3f8a6a159c29d87ab0b86221c61ec0e3039930ee29d81ce9873075436348f58a0223d42b24c378a8e0c6a0b0c161028d30d60c184450a0d2946101818714a22b52619c52f032130c62cf8215039130be009860b185b0ae40828874924b0c5418b80ef1249224642a884d0af3100444845778aee14d42bc4c2b87a22252614c4d30859309e1978c2585960982503c245140d308e1758362916322c40c94c21941e1cb260fc2ff0e6d30762c486890e5a06fc23385ce8d171a2c3924c1b82f6089a60cc55111b9305e027804d0a0d305626085ce970716545c14c138c66188e3118006982310043604c0f81261a3a606c55f0865302e2c481fd0c5a302659d85d092c3024c4b04c0785f624f2602c4450ac9300e227842c98030b141304bff8aa210b25fcc1db16c312442d740cd8aa2033258cc459176d25de092822a919b04bc57646778ac2235a2e3c0690b8e25dc42f87ab0a8a233433b872512460e1c571839910520bf449e881917f20d4c18887c500ee24924bbcb91068e20a457182fd1631171e03485c710c22d844bb4bfd821e03125fdc34510312d863ee85fb10b6060c0e9897f12aa1a4c365898b045a2d843f987c5023a1554431801d103202b419d8093106d2fe6567831b106e090c5bbc33b103125de4bb80690fba217c5888b7697ef10143064be3954a260a4bbc06910be21842a58be3094a2c442b28351086a25dc40c4bf584862fb617d831097cf057409f4be191520c5a5e9c54b05fa0ea418a4baf85fa0ea449e4b398ce2064a596c2d70f9501a65d78068964321cc0c94b0d85f60bf45774ae9870e2e424b7c243062d240635c832288332f9c41e41d7809e2ba20b2c5a1139d05662268aa280d310642c4818900d21de43ad81fd03a605643e6896f077e0f141e583c90fa21f3c2a982ff12b61eb43c9832d0f8e01fc33981a312aa1a1c3418b7b02ca1ccc2e74159883201a43ed8543037a25bc1df83c507921f443e782fd0b2e0ea44a7837f062a043c5e68077018901a620c85890312171c03481d70ee21e9441381fd03a6256c3e1896f078a0f341e583c9108220d448082ff17da154c5bd87f102b221f4339868702c925be0fe81d30b122ce2431c54512dd075e2fd8863161a16240c48823107a1db43a7879d03ae0f14175838903fa074c39586870d7a06fc4b58361109e267e13c8b7290c7218c597899f161b07f40e98183044e2c8434a499f86b616240c488230eda1e743df81fd03a617444b685cf126e0efc418855305fe1e4c3f6867312aa1a1c5bd816490c72cb434a8bde819b115421640698b1203340348841078a2c32374c5510dd11b3634d86cc80d32cbc034465383fa18b60e98b3280d301a42e384190bf616240c481d703fa074c0c185d1044e0efc1e28aef0d2a1ee44a7867d160201fc0d187e683af16244cf883c80d3171c20c8be100d103d62a3845b048609dc2098273054e02ee15f82e280d317ec0fe8589031217442e78937078a0f343b38791107a074c5ef8bd30982)) (q (ReplayFast.packedGroup 6 0x273e2aa89cd836a218a4e4c5270b9926be0238483148226860148bb70f0d23fe0238abd090628b23cdc0290f0e11643cf8cbd0f3623fc23d498d863a0d5c0148bf50f0d18a62c989a10f5504d621a84128073120c47f8a3d0a0500a601489cd0f4e078c1a887a3131a1dfc2aa81351392287c2fc87ab0a8a00ec01c803d0e5a1cac338891514ca316c3c1838d19ca18a24c6c9cd0f4e308401440558ce21852014c9cd0f4e0d443d181351392287c2fc87ab0afa015402b84570a3e12bc2a289af04ca00ec01c803d0052285c4cb85cd0b9e1e0c3c783c504062634581877f0b4a276a4e6c135144228ba4d6c203025e24c24c6c2fb048d04d61328039007a26b44e6853f0a760d443d1813504c226343d3859707d60cec194878e931b26b43d5879f139a15ec01d8039007a2af43cd85a10b462c0c5d18782826b273429d89ad007600f422681350bfe165450d4135931a153422689cd0a7609945b28134939b26344e782fb1399273e4d68b671402263466388950c02153419d89cf0f1d28064c6854d135a2d9c3cf87a70bfe2af43cd83510f46306450049ad935e0994014824716ce26b43cd859b144a0d443d1854f0a8a26b43cd859b0a812dae2cd89de944b0bf451249ad96ce1e7c55e87a7145e164c4d685f511292d9e20789ae957b12140234a1f80ae015450f4a2d8f3628462d1847a940300ec01e84f708f527ce2fa856e935f26bc4e6c33b0f1d26a627289a891ff120c24f88fe8e73156c39c49c98906129447f4921802e24844e449af863a0d5c1a887a316da26361a2878a91ff011c3d348958a9216fa434c3cb12511d5e2238b66841b15f40454047808e1e2c1cc8349066a1e3c106871f0b691ce610a81ac8c6f0c042a0462991ce2c0a106c31d0ce208343d189f30c2b061c62446078eee014c0288345066a02a43c3878f13e601fc4e681a50ef604bc3cb420d808e29020f2c58303b208320a7c1d518ad02b61e58894813f155c66f40478ef6011c04f87a30892284204fc77b008e02b43cb854d013e1dfc5ba81b5135d04d601e836a813f1dec02380ad0f2e27643c384470f3e18543d5809f0f3615fc21a819b03ca15440a7842d095e1734399861f026a080c639414f808e10d43bd80ad0f2e27643c384470f3e18543d5819b03ca154447f814e83cb26b41df83c90f1e2b3c5518a01129d053e3bd8047015a1e5c4ec8787088e1e7c30a87ab013e1e6c2bf85cd0e5a19f43bd8047015a1e5c4ec8787088e1e7c30a89330f5502b621f84410f4627643c340478ef61d5c0238739015a1e8c0f287970c521dfc09785650e121c3c3838915123e22b444486070c6e263421184250b5e16b4297814f073a0e7c0d281a10c1618ac0808a7d10d21e3c2ac87aa8c6f18a43bf85650e0e23dc387891f0e1224540978757008e1ce431b878f0ab21eac2be8a5b157a16bc1ce839f029e182c43485cd15a6082c61648698eae011c26784cd10e9053e0a781388c6f092402b8051049e1e1c121826e8c0f02b430387a28c5318a4303c6370c0d18a62b08a2c8c0f15343038541007600e401e85650e1224542d785ad03b20e343c185a51605079605687a30a9a0794314863785f628b2314c55f0f46150431b87830c5216742e346378b4a18a631b8b6b10d1181e2a6803b007200f431441e5815a1e8c2a6803b007200f42b28709122a07943d585570c0e16b4314c57f0b02160c3cd8b030f060bf44fa460783ca1eac2ab854d007600e401e838d19ca0d6458141e5815a1e8c3bf85650e0e23dc38489150eae011c39c857d14b62af42d7839d073e181c3cf8cef19aa21d40f2860a8c0f00e401d803d071a2c0c67283870f461dfc2b2870711ee15f455e8709122a027c3cd8629013e15f43bf803d0052173443e83bf0f06169430346298eae011c39c84cb0c5133d62268bfe96eb11342a88574815b1dec05689af8eee27641a98786815b26b42a68b750f3e115c48587ab15aa078c38f8671015a06d43bf89af19e902b6056857496eb27643c389ad05ae15340f18a150de21bbc338891510f616d42958ce516e933de2a185be99eb014c0288039062a33d405448f385fe23ca67ac2fb0135339601d8039007a0e641c68ce50f1533ce0c381a493af074449a46158bf2275a268c61509a133c60fa821514c61e0a359c55709b61aca677c2d3097e23d2676c1a512a3254409e4ceb93ee173a674c39914b5339e0a8815304592dae1a3835506a21e2c3bb8b6b0f0d339617e8b0299c716644ed4a3789721e7c2fd8a368cdf0f143374ce1893616fa66fc59f0a8126be0c389ae99bb078c0c3819299b7245443d4cd9890a21ea1d1c4af188d079e0f383a30b6102b62a98555015932c60bd8cb099af12440c0850293af015c02a84db13ad3356260820b15a524e6223801712711bfe2c186fe99a712cc50b4cd18406229a667c1830459333612f843291f323e45234ccb80e20662664c151044d331e1d48636998b0ff41164cc387321862660ca89073232fe37789150c3102b60298051007202b265ec3c9134902b604d80ac9947155c2cd8ca2931b149c4c64cbb8fbe201c51387fe8d9707dc0c686cb17a32f440df46eb8b4611fa30ac6150dd53056276847a82bb057460a4cb98d3a1cc25b6c2fb0a8e0c425a2c2ad16890bde17b8b6c996f16642e185bf03da) (ReplayFast.packedGroup 6 0xbec48187f90a72246c5898d091062266c2e34d0985f6240c3fc87cf0a7e246c29c8b130b8a074453289550e123012589c4a51625340e04781ba96271f3c4188445162530b62008c2c99e310cc216844f04bd317e27885ea92070bec17e882b0f1a1d943a3853f19e21c24383891511ee317c41b85871a06074468481f50b9e24dc2e88903095e0f4c41a85af0b62120c14d839708f620bc24684cb11253426678870711ee317c681853f1a1233c438489550e0e23dc17d8c5f1a06074417e853f0a7a073c063810f0366342a686c1c9039a341e08880c69a070bec17e882b106e161c68181f5161a1742681c53f0391317e29f8d0703920bec681853f05fa341c678870912aa14e410a87e518be33e44f481e31069341e17d8cf10e1225540e88d07042a342e4f487e49a0f340c683853f005a342607081ce9a0f0bec17e853f0a7a00ac3c3882d198e34240e88ca70fca08540d98c9f039d340e17d8cf10e12245417e8d031a0e20d2684c1c9039a08640634d07905634162c0894a9a070bec4188cf10e22187c38786f30e12255417e853f0a7a14e43e7891b088a060c68185c503a207b4113898b13d207d43db87e5039e06cc04780c69a07120c24f84090a0620bc25784b1085a20b2680c1ed005933fe2e185bf03da221a67ec53f113d33ee13d889292070bec41b82fd1056161c29f8aef1282240c2e687e503ea12bc0e481cf110a07b441780c70986043c347882c99f317dc6304cf18aca10d417d8cc7105a14f4218842d059a097c678853f00a207240e787cf01c2301430d883099e307d417d8cf10fca1594663882d086a0bf4415853f0a7a10b421884af1182086408888370b0e173c3968671039a07444f44cf185f61594663882d086a14f436c842d151e159417d8cc7105a0bf429f868f19df0724672c1cf1993038464f4cc785f610fc3e74cb7821e073a652c53f0a7a13bc2f98c89859610ca5a2c153199123c61ad86fd11e1009e0138b4498c3009c65b4887804e221a622c02718892e0e0138b82989f009c6274925804e2492548c027152124b6013892c9703009c5c04b3d804e2cf2570c02715c12b7e0138ade9237009c48d461b804e186a547c027151d1276013849c94d3009c53444a9804e12a2462c0271189230601388c0805b009c01644a3804e128a450c0271141317e0e68111195131662a4854510b9223621f812f111a15921d3c027074d315617d8316985b318443748a38b4211e21f1c0271145011601383e307c20112615c027123612b25fcc20310b52fd629781a497cb14f447647838f0615925dfc5490b2a2b0a53ac0270bd617a43bd811914e923be0fb8782916f009c2cc81ed038a00b445b8287070106c6013855f036210c4477842c9747086c0d94b95888a1f4a5b3ca990a012d961648b6385fe0e14479837b1653038c5fe4af18406175255ecabd10c216044214abd8afa161c4204a7b90b215f442d48ed804e090c49e84130dea23b253cc12f0882108a520c2c5051528f627885f2946f0e4c52d4a2f8a6e11ea516c53701820732515c027116d289612b832894430b4c28047838e22187c38388890e121a1c48a858303aa063449186ff0f062bb40e081bf0536034c242862702ce2f9250fc4e10bd1006e013801a93df15f44f74a1b8afa296c3228940941b04840eb4a07942e191437f4a018a6a10b2441c027050e220a4ecc645178126be150828c935731342d649a1870a0dec07180c493330d243dd429d857a0a74171498d81220cb2442c027110925a607581f291ff086c47f492787c213ac2f448ff89da17aa47ec17109e523be08a88c091c3009c10e8a748f570d243db47a7804e29e23d1c43b18bd1e6e181879a8f0f15343c343b9804e037c01643b5876a00ac1dc479f887e249a2b4c0130ad105362c1814c80d31724034479b86922efa3cbc58516511e3e3a58b628f1706f45784787894e281a3c1c58317f11c5e2c787168eff10044cc477b8ab225a23bbc43918a91c362618a468daf168464446d18b0e30aa314c55d1729176e2a886d08acf15144ab43578b121c3211cc59f14f5014e2728ca480a3153451540478a8a306201ec54f0acd00ee4778039804e0112014c7f10a861fba013c0270a8a153411c402780521e1c023843508b6116422787a30ef61e7c3cb818310de1c3c48f802718b21dfa013c03b0f5600a43c3804708b61e8c21a84590f3e113c3cb877b030621bc38786f300721c4430f870711ee156c0138777131633c40e881e303a61e9c3c186290bb61712013c0270f1e00a43c3804708b62832013c05300a2009c4c68093135500ee0148787008e116c3d1843508b21e7c22787970ef6060c01e803b10de1c3c37980390e0e23dc2e485c70c0213dc3c188ff0f4e18a444a879b06ad011e02380290f0e1b5c3d189d914021e2c1a487768daf00a43c3834711c21e2a33ac55b0a81181e2b08a48808f011c014878711c208e652087a2808f011c3bf40578aa62922023c0470f4e28843cf80290f0e27643c5805700a20cd413a878f0492096c2a9879712ae17d43bd87ab087604bc1018a370dad011e02381e309062684209878b04720e641a489af0efe061c4f4866d0cea19c444488fd0e3e0d1c2d887a30a520c240338606935f011c24189a10f160d243bb8a01135e1e8a500c0290f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c142d881d518b6201a53fc12f14fd36c629385830f921ff4400879f0fbd26f66d889bd1bbd2cde3ff87d5166e1faa70dc1ad014206ca70cc5d11c1f37742618e0e9c2f12142814e1580d22002709c0690ffd35f66be880303aa21725cccb99100d384640283990fed383e0fe87fc9c1b359442f4b9d973a20a2705c3570b99371e50b8dc71009322e2d08289191538261e487f89c0f1e8c3d64e058f6a29143e641c3999e1f4a0a4c1c30382058c0a44ded8b0637b2701c7f91bf6248a700c7f9119b1f940fb88cc9bff14f40d94dfd90061f64424885718721fba6fdc399103537e60fb87ec9bef07dc3f148b1916215921abcdf709721fb41ab88009bef1ff41ab87e89beb00fc27b4d4d8aae35326f9c535036537c610187de9bdf14d42f54ded83b2070a6f5c82f1bba25b26f4c2090fc5379e08980c49bcb1f041a488249bc70d443fa4de1900a08243f84ddf900a212c42987f1098621f26eec1fd0ffd376e6ed84b9096621126edc8470986213a6ecc55d0651375e42287d51abe1faa6eac70d0916132c3c74d898fe6061c6c44dd3906a1fc452e87c29b9b373442e4dd1822a00e26e7c7eb090a1fb26e6c8510fb2212442b857f090a372e2588c849b93177c2a04dc7932e1fe21b4c3690bce228a6e2c9231005370e5a588289983202c417882d198220c26d0c9231b4216b26e0c7f700d220a26dfc82110521c3440f4dbd82e217a26a4c7d91a92215a6ddc1d3100a1fc442588590d8e1f6a6dcc33d106936de4c181ed005a0a7c23f4db58b4a19e26c7c80310a221746c788569b67159442f4c1d8e1a1ff40c481d9183a1bfa6cec5c71b3a20126d8c8530fe2212c51387da956f16c41cc8821156e208a65dc7fd19761f226d7c8031b5b01a442f4dab80d2201219bc337105136a614f82469a8f200c4288857031212146a34da78ffa12e44004da5900a01a443048cd8fca23343e74da3900606240e0433790320cdc41b4da18ffe12144004d9f90aa121442d4a9383122a4a6cecd9b00d21fdc3ff87f50ffa33044004d9b8b8e201a6ccc043043d365e09785789b2b36542c485850ffd3656403858d10a9364e56e88050b1a214a6c8c347104d363e24286fe9adf085c10c80389acf359c6b74d8d8e0a16244024d6d8ba2173c6b584b91ad9362e0b8847a9b131f74426885f111a1fca6b7cd6f10c1361e1a3882886fb0df429f8380818b037c0624d858b8e360e3fa833b0ff136064338815067620ca5f5cbeb143135fe17f8561065135f642487d91006214442e858d030612c42428a9c9af71004210495b9002256c3df4d799042100440f4d778ab6299a6bac7f905d21fda6b9c59d07ba0e026b8c24f0efd35be2be858510a52eae5d588508e3b1c1c38888f70c3e17442c2871c9adb0f244164d6b90b60f244184d6990b6211c604884e9acf15f42bf88549acb0f244194d638c0216fa6b0cd61066a0cfc3da4d618f56206a6afc1871119259e2ab89669abb240c49e4d5b8aba0cba6acc0c101d607326abc8ab034132de08a8cb69aab043c04d4d5390960e4c41c4ae18b462b826a8c12d098e1082625c2fd18962a1c1c14d4f89ae136401c4d4d89ca3532346c5ef0be6164c301420f8d1a083a6a6c59b0be52836506822a960f02cc5834d49890a3212476c54d089e23b253acd4914ea17942f08d4b83660c942194a7594ea35241f084f10f4d35266a485f31a721a3a6a4c21b043a2b2a6a3c1d90dfe1a2e34581c09a8b030c01c4d4383c208b26a0c21d007134fe1c68d3d83c6284a69dc3170dea01e269cc0951a3934de10e8c969a6b0974699c211042600e2698c0ed00f134be26e86129a5b09e41b04d2b859e04640b8803889bb137426f80389a5306142914d278c36147a692c18315392b2e01c84ef159527ee2ce89fa971f07545d88b8f0d25348e2cd84eb0be5348601682450621347e48a8aaa9a3b13bc27880389a3708542cf85f295ef1534476496392c60ffa198c23915ee17aa195c32b066134661c983649107220c1bf4b8b85fa2564441c88306f5223e143802c82bf15f4101841b0806223a0a8c1e30afa1a5438f872d18e608a456a897502a2057c06b8b8a9a2f225c1134d15836a006a50cc5531431344e2c6858b0ff5344622e890a911f078c0c385cf0e5a1cac338867d122a068c4ba887b18fa064c06c829b111d343e2a18d098b321502663c55f043606b25a3c1fd168d30262618a1d131d2d1e17d82fd168e20d40ea8c08991311342094c098b9220ac2c781bd15de17443958b8f922a23c24bbc18312ed2d1e17d82fd120620cc5c785c91056163c2fd8b46971f0bec48188330a7a14e42b7845705f6172417e882b0b1e2d1e41887cf0ca62bbc6044b1f885a2c7c21849738e3223dc50b490385f625cc41b8903162701a43fc4af789c200e2137c01b04dd1e0e0fb878292e72bdc17d8b13106a240c3fc81d50ac60bf4415860311e225cc48b4af785f62c4c41a89030ff2075417e882b0a7e14f417388f10e3e250c57b882d198e159257bc82b0ff2075447887190d361a141c6858f0f1a1d943a38415191217b42f481f502e22bdc2778039043a1f940c68b8f168d32263fc882b1a120f9c2778c889a130efc20a858f0f1a1d943a38117023217ac3478af70fca25ac0c681f7037d25ce17d853d086a331c4b9882c9627) (ReplayFast.packedGroup 6 0x1ff43e487f50ffe159426184010e121c3c3838a3912aa22b41e683cb0efe354443a824b0c12062c5ae8638829b1294142820a81b3036428b814c857307645cf856484ab075469240d981b2145c03488028207100c20f40d98a2e03645138da500d210d46c6840b1c2a1ff425c85650e0e23dc13281030cf2265c58941039c2a29cc2b2870f0e0e22b447b888900d21d7c3c087fd0f921f7c25c879f025e335408185cd08060694212832105720952513c0d908bd27ae071838491372eec37d471d9b1a36940348e131c2a1ff44378dcd0e11036628b80d9029b2184403818903b2217c21a889a81b3145c6c6871d093213e44f5885d100611840fe8a270ce23254401818903b21e843a885cf0e56245434381971b8a053455780d905362e92513c72d192a173a4f5c51708b227aa50fc1e3116128762e387fc93d7171c6f149b9825a2f9a38ec4350a2e11646cd871d1b5e14862b285211b26171c38788ad0fea1ff43ff84c30efe28e44f58249077e35fc3fc45218aca1c2438787071286245445688f7197626e429088449373148459b471d909621742efc80510a607f44dc870c8a4307f460e45178812042a1bcc37714f615f442587f109722bc21bbc5d10b9a391c25c8e4485bb376c2e741c59cbe217a0dcc40b05ba116408581b9038a07cc06081cf0bbe150417f8d80838b0ddc10b81c51ade06146b984e1057a14821bbc377039d06e620681b90392073428b85df018215040168379055d0b7620582dc86df0f7450f42dd82160b7456681cd03920dbc6e442dd82162b340dcc1cd0392030410b8d6f005a061427082dd0a41042e08581b91456181e4c181ed06e700b414386ea850b144454a420b945622520dcc10b0a9206e45158d628373042c2a4840d086a06e442f8a2b112a171428b85110a3207440f68ca7005a1fcc15782851a66082a0dcc10b0a92116421a81b9109221443ec88150986161419387ef1b6a359450e8832864f04bc5138187115e31720dcc40d0216152422c801d086a28ac44a85c50a2e144428c81d103da00b41578285041607d40e28d4502320efc1b983ed116a181c19381b9062204dc38e85649a8b25644be420b839e05cc6a2410b8216082c375828705122a5401684f70182362c0e7420b8216359c105885f10c2215442d8dbf1b9b245466c4dbf886a1c242b246bf8d7e173a621c3870b59248642989ed10b10dde06081f2841710d40858c431b9a07d46df410b8216082c26c879b08fe0ddc01c88a38232073a085c20b08b210d4451879b09b200e4061847f050e00b473c81cf1ab22e2c65b82130216029c4904e79805a03bc0e648a38416116445188669bab318c01c48a388b21e6c54a8261065632dc6a744d989b22a523cdc28909ae228a105c20b08b21e6a6d9c35110bd082e6d9820b077e359c22c843510ce212440a88511066130c50eca1d13d536ce10583bf1ace116421a8db30a9a375442487d910a230240978db50fdd37566ea8e6386a2203a6eace6b098628e26d9c97d104a22a61a2881484171164105879b96ae217a105c4591b0211643cd854d1b6a0c746b3843511521dbc3d088490fb2205442887ef0802061c0978a2718121b5436e83cb079a1b043418cf30342018c10585f10c920d4c04448a988b21e6c2a68db5081a10d42b2870912aa36cc3f481870a9a22a462a4db38a9a36d42b2870f115a2b9c7358351144e1f826c4c3a712b125f61a38e628f37219422c843505fe1e6c1bd837f180203046c483288f37116421a879b1052217c1a588188f3725f46d981f51b7e1e6c4124dbf8aca1c1c4a188f71b7d36ce56681c892fb0e1c4be88490fb2217442887ef1b66289a4becacd0aca1c1c4a188f712fa36fa490c849104a1f6440a87ef0f82061c09789209b7f36fc38687950ed21d2c0a8884a9b7f1e643b5874d02a2214a6c4cd670ac207cc0e481f51b12375c6df8dd50aca1c2438889150c3e2d1443d4dd790961f6c42e8d5f0fe136fe6c48dbf1bab212442887ef18421c326dfcd890aca1c243838711122a23dc30f85cf1b7e24dc0f3892f1bae21ec07d8dd49cef07f45cc40a7803a029a73ac7cf105a20bc3f2812f1af539ce16b8808973b21545ce8e4c9b671b5445689150e1e316c6d94e718f9a04bc3f14e6f9af6109412788109cdb10042114e6b86a22042734c7f50f96203c53f87e09ccf0e643f14e6590a61ef45418ddd14c1398e1a8880898bf155c62f4e199c321732730c5d11cba26947234e5f84061fba72ec9410fd5396e2a785ec9cb3153c2fc82389caf150c2e248838b4a220a72ac2e90f2d394e6ed85cc9ca3080c3f54e4f85960b3c2194e4d90b61f743f98e4b830e1e8a5fbcbf70be1392642c84b310c1391e5fc87ec9c8b080c3f4408d901e02343f04e439c42208a720c63508d9333e4278ccf0fa938fe1cc88209c5b38b44304e3d937e24c271dc807109a216c3ee86c70fe521f65398805109621643ed87f11bc204bc25c89c110f938e619d87f49c6f12e42124e35937e06a24dec9bd10c138ce02080c49c631fac42286c70fa938be2d0847e9c5b201c426885b0fba30e43f94e2b945616fa714c8111b2e1f2a713c4ed0071389658e8e2390160d1440d4e1f9c3e207a6fdcdfb106938861cc88589c3f0e644254e1d8c3e18b24ecc9d9124525ce4b989229bbf)) (q (ReplayFast.packedGroup 6 0x37a43fb4ac9865230041374a83906e130c41748b39022130c40c46799042130c41445338672208a1c0c4ab075a2252137c37b16520e120dcc1d5134e2a642d940bf8372006405f826f086a35f442b426f83721f64137801901b2152405f880310a2215c2ce84350cea0e02137c0190372215c06c8183017e200c428858d10921004173826f1592117e0c4862d0c3e14ca1c0c8490fde087c4578d9684df06e451582fd104a0bfc06c85491092006442b80bf10a212c4401858d0802167421a851304de0b241c08cab031217145418483116509be2898a2b0a9210242e28a8d195629aa05fc40d0372200c00c8857109203642ce80bf0a92127c20581d308be1f643638a9508fe1fbc27682870ab619e401c8263043a2cdc137888f811e06ca05fc0190372036442e80bf0a7a2d7427584ed007237f410e81ad1a0606ca05fc0d90b3a2d7427584ed00722d941bf837b017e223a5b2c0d9003206e442e8b5d09d613b401c8b65104a12bc40181d50b06215c42487a10ede1d4421a83870b621c7c39087190ce21bcc66b8b8710660ba43ec8255091e06245bd81930c7218ac0368c8c970f006406c859d0ab22eec24e4b658b3a153433a8dfc96bb06e442e801901b216746bb8dfc959307d40fb868d0ab61fba345c18d0b06075437f81f70d152a0e5c38832837306e417e8a7985fe2192483c801134e1f2239dc2c9051906e60dc80d90e76241a512c84713f71fb453f87d693d721143f58a7f0fa9241e2a4859d120e266c07084090b89266e2a4888703de17124acc55b116922a609287bc914f167445a489b8082366239dca2b03711c560fb88a68bcb1f8c1a487ae8a332a0c7184513808200fc279440b8b3a13ac564424f8b3a0b345b241b98816093c0dc8d90849f06e412780d9095e006421a85190ab636c42b28709122a144a28cc1b901b2167432f88648a2727ac4ba449d8c0617b20dcc0d90a9a12746dc80d9049e06e42578019086a142c2ad85651b621c2448a82fd12ea0e1c49e450b8b3a1534486449d8b3a277a127c019049e219406c859d0c062772127c24f03710f8e2008714849f0bf41d3893c8373006422f41738ab2289200cc0d908b20064062c3d91b01006606c80c5133616740b9850b08b2256440a884901b203140b98b5d1066093c4cd859d17ce1fbc42e87d909c2319400c8851037210042bf84830c3629e406086d506fe2454621417381b2266c28940c588b2256440a884901b203141ec8833049e0f8c27188030fb205cc68d885108022e2c69241738bca14641f184e302e5087e6708848818b2564062882508b222a2062c0d90b3a03142fb873a818b256442480d91a362144200880308b220543ec859d10ba087c24e87ef018a2d74419824f14f209a436a40c592b203642ce821f093a1fbc4248d1b10a210044018459102a1f640628833049e226a24ec55b093a3504643449d8ab6086c64340c592b2200c42e80d903aa144410f8849081a346c42884010b1a153417e87d90b3a10d42ac89fb03ea03145dd83870072086c3f7818d14fe19ec33f89150d0e22b42d981bf08ce271a10fc0d909c2010c02089591092103468d88510802200c22c88150fb2087c419824f093a34963f7889b94fe22bc53c449d8a9a16742ad849d190d087e2ac89fb1136087a4acc0d913362562285c1b90a1635bc2f7495981b225642ce84090371144e06c859d0a2606e24acc0d912b211641ec88669a371674634499b8a9212944cd495981b216744ac8c8701b2156422c886695db1fdc7388aed0fc526be1bf89af070931a626a8c4692b311644ac897c92ff25fc40249eb84d238424acc0d9081a16742a6849d874e03164ac8c690222031200cc59d051212744f58018893b12743cd4ce194fe1fba66ac55913f529a62c68a68866308542ad833097cf08545f3419d8846067431c4c959c7e214a649c55b1a352d762ce82ff07b215645ae836f190e138c5dd8038983b086c2f54be78ab6321a5ddc3d9022a15641964b9f842e221247fc55b11fd266e515899a971716742ad85eb06de23825aec59d07b227725aac8351bf6248c3fc46998d321c32516c4a3075e165c4508a2d0b852cde14e82e3058611e252dc48f073a296a589c05f00e929a60c486388e770ea42a5873b19c216fc2548a6901c2312c63446ad85fa1ab2553c585154d1c760c487f88d5b152c18846ab8f3613322efc3a1174913662d085de899b136401c42d98d5a0b620a6c57d0e3e0544102814c84a71334129841e85b321d416c812107fd177e1d38b8a8a431aac16c451780260044211414d83ce324a085c2310505036608580d90b2e218442f835b150a10d415c410b81b216946d7810b01b2165c2d285a10e39042e22c80d90b2e16942d084350a42177c42540d9829a217c42680d91626216c28b849f0216201c588886e8a2f0534589885b0fba060c42f884d10aa12c421a886f0e1e1bcc28184830a2d2c4e0a680d9094a145e0858d9a850b285c0fe8e1d0e65053606c8285029a127c515860111290a1614285171b5d226e44d8d80944f213c5aa8500850b053428b80d9086a376c6ca82850aca385451c81d10e1e1c1c38886f311ee187c50b87c9030630d41e5c3f904590a162a486011259082e371872e829b0364252810b08b210d40a68d950b8e1d043af87811006) (ReplayFast.packedGroup 6 0x120c2428821173e102c6b786a999c200e2334c5f5125a0e04680462f891e0b541ce850109272a642da417d90461cec4138ded105215f41e4817d0e5a265c5cd867882fb208c6f685a502fa12bc623867882fb208c6f688290e76209c2be81e3037a0d6c4cb872b0e66245431a861f18b62b54560839d0f9a30843f1817d08822024129c9cf1ac105f64dd83c90f121d1419d8253101205f44e7898b0f69094e31780250cd21b943548493080230243bf825302c209444c34ded8b4a153c1b7ce590bf20dbc6b7803907be396a24ac62f0c4e1b94302849503161e5a6a1c1231a8537a650a850109621f526e6c17b0a0537162d28e2a99c3030c6a24b9b8ba217345bdc1f5095e22125aac57d030e080c6704b0f8b4a030c1bf8acd03992a062c1858910c10da61b488648e07127c42a415f82be31722bbc56f007a15da1b4cb0f0e0637241b48dc11736171c1b4c3df07ba16742a7840106d22a042fa8335105e00e424f84ed1b1617aa540c369139a358419a8b5503a61c7c6e286711a15148e2918715950214721b4c3df07ba16742a787f71af200e42768d610e2a209c2fa83688e2b167401c87150a9e23345bd47038e0637264168335103d0da624f85eb06d233da6e2c81b068a36de4e7880a96f717e427185ea8e0727342e38b0f16f636dc381854f066a20d42fa85671c4536de1df88231b6e20a40fe8bc10e66187c31687cc9b6f1c0c413854f0bea159c7124c1f896220825bdcb0f0e0636fc39d8804919b12646c5473788ae242a381c9cd0b8e1c0c39b8db71c061c7c33e83451016273c4664703983e1c0c38acb7b1c490a9e15382e28e070f742ce854f0e2a151438188e11bfe15025bdc9cf16f5307e6df89cc8e6f160c0c485a9183e0ba46fd87369b7f171c6ddc4570a8a242a6dbc2e9183d36d6371863096bb078c5ae41b98b0606e26b6c5c91ad92e3e0de8b8e94eb157453a4d9d893e36726a5c21b1a9530262c28c089b2f10ec6cb4db189e22d3a68cc2eb1a312d8e2ce8b62977713e45dd48ff8b3623fa493c559124d355e0d18087010a355a362c58b0d89351e2e48e6095bb2b746a3415f8022057a6d0c5a3039936762d18db69ac716646b14d998b3e299a549c589152533662bf8cd89b23152c5eb4d4b89e2352a5f7c86317dd313e2a48c4e8663167c1984d5188023542565c55b159534662c08d1896c70f645b141e583120792492c54d12492e7e2768b9e977710545dd4d8d8abe06b21b7c59d06dd35fe0c48dec9ab316946ac4d378ab234da615c2ad1855249e2cd8926947b155c51e4be58a6a2f926bac1bd1ced1ab61d486ac8703165c1c04d458b46073a692c5471a212dd62a28b74925b15244964c1f83120e642c18c4d12452cde025804d0459059e25e816708412cbe25d8874961f015c43244c7898e04c46bd4ac987922a9a3cdc4a5112916f624c879a86b331344ba405786b20ef41ac80570a86165c05f85bd1497127c69245bd949616f41ac8057183e150c2cb80bf093e104c1208b371ac2321c54a847f095e0b241318275002a273c2e387f90f921f7c1e4818315e223dc50e843b0cb605024adc95b1001292e2de8d9a80af0d642a18597017e015c2a982ff065a0ca456482571495015e02b8b2f036a0d642a180bf0aaa15d2549c1fd142e2c3c5494b2f8b7a29cc5a48d45183e16f45a48ddb165e285a02bc3590a86015c6b04d458ffa1fe46ba8d4492b707f44ad4d738aa615d2563c525158e0b8260fc3590e77150c2fd8c1e8b7b0d642fa85970a8635cc49683810e7616f46274d7386b2150c2fa8c1f8b2e0e042528c4e9497292c13749458b3a2b223c9c5531ae50d664a282ff0aa6151405f856f0f260d642ff4a4b950e35941464793928a154c2a280bf0ade17e460f8da5128a0bfc2a9832d00fe292c3c98b4b9b8601a45a587f694971c146cd85c71c22292c3ef4d7d9afa110421c87d69afb204c21d87ca9697340c5a583991bbe1c9430f8e65098625cc5b24d778a8a15026b9c2ff06b135961518412835310740d44d458ffe0f243cb4d4184a21f924afc07112bd34ee33889e8928b2d4c4a28e1f17221ff2692c4131b5211fa4a2ce25128a346e2e389cc97370cd43fc4945928a27363fc83350fed25162a78945139a35824a2c94517362dea5d8c89b0be51c566fb8714928b151405f890a8e2b206c3f187b5176225140c687149a07266440f4ce18c7605425aec07116732ce40a8473792ea1c7c31d82e90f5502fe05f87370a862d7417e83a9081a0c4239dc5970bea0e042a1892d1cb6297c67b849f110e1cec47e80e11ae5256e4ad8822997713ac4704b5d8e6e165c05f845b16ba3382550c59d0a8e2a82646c3a7062126f637885068e6f02fc2a289bd0e6e1674550c54f1219095655082548d871b0c4984b6586921ec24dec0bf08b61cdc6468e248e6f02fc2a2845b081a2d9421a8d0305fe1cdc5b68b5d070e15ec2d08d3b0f2626f46cd80691b42280c65d47379a060bfc05f85530a8a116c5b287371b39340e05f845b1b09338622d8e24995736ec4024c8d8b3a02fc2a78ac8990f385442d4c4390b212e44304be7808237d25ddcddb096221525d9cbb30cf5146628c87fe97170cec40d4b8796ce16b212ac58304aa1f325bdc8230f9a30e43f14b6588ae02fa5aec55315930bfc564832c9653))) (q (q (ReplayFast.packedGroup 6 0x153406282431bed11be237847084e3006c1384dfb8a9a277a550c443194d22ae5e9898301d703ac0164669840222aa062c3a70189142e2a68314818b142c2ce80c5154215643344aa1954236026fbc2fd0621031655080c4916f0f642ab859d116e2ec2237c52708dd37d642c89a70fb528c65188c5699f31f8462b87ca97fb152c67c450b8aae142a137c26f051a26bc0158bfc9bdb048c1144bb189de2ec245fc4db117d22de45b89a09bab0b5c6e2479383c61e4a6e5c45b15ed3716423889f142a1f4a2bfc57f1b952ee60338bb881cb049c07280e9062935962bf84b1153534ee17e8d89074e2f3a675c5470add32362068c8c8da71b4c5194ccd8a8e24324abc54712ad318e3fa8801088e1f22614c5a506e230a410c8c629853015c226837118520f7402b8551007213c42164c2986e2169402b8a3d089a30a251ec217147930a602b85510cce00e2590c9671add29ae33e8988927f24fc01c49f78afa27dc2e648a384061fc21bac2cb059e10aa1b8c37106d6169402b8ceb05fe0dd445185510072073c460817108aa33320b7c16f08590dc61b580570aa2393a1b5c05706d611442a8866706e20dac59080570aa2114446080c3185216940e68acd14d6342e01581f298530dac02b84510aa230a2587cc210b9d0dae02b85511a160daa45bc2c9058a30321b5c057089a0dc445b80570aa223041b58b0e96672ccc3ee436b8bfe015c17f85510ace0daa460c431118210b245bc057089a0dc42a18057116e2ffc515c17109e9082e2c2846b0416291a45bc5a5116e28ac2e281cd0182128a1b8c37100ae11442a8866700ae11442d28551127e3752590c5431641342e226866699d7169402b854511853206274803886e3169402b85510a8a197c02b844d0aa2199c02b855106e217fc2b38c8086e3015c22685510cce0dc2660c2c9058a10aa333c42d059a10c21b8c057089a15146408371089a151451585a518c203044438413198217121b8c5a50cce127c67585bb06e211fa675c49f1306104c660c2411a01320602b844d0aa20daa630c37d14d60a7c6b248b39166203a5c2c40108d92dfe21d89a68d87213442d87f30fba078c0c1812f0d851496425886110b21fc429287db1886061c33f843b025e22b42108527094d2d7621d8c8495f3061c57c4b4b825e12e42534aaf8afa17443228aae965315f467549ad8cda27a2449c413054600b23d5ce4d10a91e662be86be81f703ec1144793830e0dba0bec5a5039d015e2a2817d0f26015a39dc2ff13e919e633c881e8d571d343b5879911250d5e15684ac80af1eac02b83bf06ae1aac39d8da51b36171c38287df18421c4a355c17d0f56015c1ed83570e761aac6d289ad139e2d2a4d6c7ab1b4a05f400e88a916951aae24c86aa8a4b212c3ed89ad0fe1146e292851b02de0612590c5fb1b8a3184254c3af09512bb648a8672944b289472285d095872a0c40483490f652a0e1a283530f6928b60c38b5c944b2a9c72e495b8c36104a152c27504e60a9417143bd944a20021abc35702fa154c2a28567149217fa1abc7ab1b360ef43d58057077e0d5c396867d1cd20d1440f8b2915d91e2e10181a286af0d5c3c58df10ba90ef60be8553077a17fc2b3801d0f56015c1df817d0aa60bfc4548b851b86256c6ed889f1b2a394c39786f30b8e27063fa8a330f9122a604981b5026d0ef61de817c913f35f442387d3088e203a3d5c17d0aa615142d2865e85df0bbc72282ef154e394236bc6d31b2d1aa6379867e8cd30bfc1948c0106f5199e5168dc48c0f15144fa44a79382173a1b7cb210b610da64548cce85df376c2ea4247894e2a5a0bec3690b4a05f440d82470a9e19a46fd883503c60bbc3f286d7105e320438f89bb06de20bc41688311b2e1f3a177c669106a153c10a86a91bda33044e787aa848f05f440d882d0a8a0da42d2883705de37ec41a8c5b03c61c7c33883490f6e181c2578a83097220c422b86e51586091c4e78d0a8c0f20d46fd8c5b0e3223dc2be85cf040634ea177c17d106e206c41687650f1a1d1c1b481bd113e37d410181870c0e20bc20085850e1a1cb439586710cfa0bb431a82ef165624c463e81310c1a199c315814716fd37d60be8d3b84a61f92303ca2b0c0d094e1298e248c0f127c3034cc58676203a1fec9e90fd1067e1c38227045607441fe819f0b89304e10a8884971734ec38f489f895e169439d86691716216c44f8dda971719a425785a5096212e45dd870308f51b5e3548d6f09d60a2456b46a9973e1b5c3544b5583c2182a58ec1e314892bc63f889cf102d094640c89cf0fe5040e1288102932f06d439c49878f96273c3e346e58a8a115c5f4417d866a05f20afc18702be2d52205c2190bd905f61b4881f02fa1b9434a86f10e3e1cb44cb84b9105219a420588270b6a261c0f187cd0306331450a499782fa1f3421d8183134e141c7398d61139e1f8c205882907922bc2205c66908151b961b4881f02fa183c33e86e5130e207c25d84bd0f9a060c58e8d61013a1f343b1878904ca273c3f18e7118e2304c09f46e586d2207c37288291716202433e82530fc639c449946e58dca05f21f8c1e3045a1a4c34b89150de616d41f885048dcb1b944c3c43b0f991b96334840b104e078c4dd833b10121f344d38c850dee149c30f84211c0a273c738440b904e) (ReplayFast.packedGroup 6 0x217a73dc8351056309c3db87cf0b0239e64ba8c83163939de418833f0f7d39ce31e853b0a7e137c1964e678a7e10d457b4e6588b22bda730c00f002233cc3ae416b8b9a05ac2e84e5f85ae0e345c34e5d8fe632bc3f24e4d893e165444a8413189f0aa46274e3f8b3617aa6f8c4fb0459307e60f88229bbf032409480f085570aac18842238086088a6c9c5d51b2617426ccc33f0f79364e2c384b9107930461d4837095d7096c22a887913732bac15245cb878a2f02296c5310a5a10fc4e385cb1119188e2588b7e8203162c60840818e0e2224097870f115a10fc210852f034a06840808403084a247c1a08081010a15a43028623137135d625185c49a9b173c59d8c7299e3166c2f4468b830e1a2a66ac203030e25ea660c92d12e1290e60e8a4319a211446604cd18bfe011a521c93b0aa6151c3f88861040606dc521852499970c5c1548ace9983151c49d8553192b06dc2ba493b906a1c5619f87c28a4720a41cc8860830b061429144df812224fa0b7c93b02de137c38a43258aba0c942184629803609da229c62908a6024426e44c584fe131423549199232159263dc5810fe600643f34c65824603441164c618fd21fcc25c83c50b0e1732629c861078a2102624ca4108f12b8e5718860984f20d41c6882a983b1f0c5f2c349104d2f460e681c9022231d254fc1f503922e62174ca9f05d2206a5cccb991aea37c25d8c2030fcd2a7e1748a9e927705bc49d4b6f808606125b1c5511c7d16ce0ea85b2967302bc1308041012d25a64b481ca824f039c083812694d725041018a6b0e591e2e1e287e68e271a4447b86950cfa1c4c5b7878a952f285c6f885ce952310343564a6d8b0a161c41d4a6786a61fd2057c2fb0aa602ba529c041022e03a61308a18815f309c4a740ab815e02ac61b80e918a5283e2528b1890ef090c2a3831b00ce0662126c671199620a2125c24b049a21da4d0cab510820e24413426b84d600724bdc1e31671259e660828c928b045c1f343ed8a9200b44438a9687cf0f9c00c83ec81b3006406c42e985d60ba4415492d88b62f9245ec12f117a271a47cc2eb108523ce41488370aa62db42068574919b1c4c3228dde917f078c0c1897b044d22de0f18203141e0542345c20319a2197e33e8150823717842f1811a8b3b080c47c8564849f093c40a40f781f203dc0d1425584aa208a1ecc55714a50e862ad82150bd90e064188c050f9d0af624783a10b6909be38f8943018b21bc60287d28033031400c805704de09c62a784e513c109be2ce80190a9e151432f80c50032094c062801900ae11342a28c2904de16741ec88bf04e20e041c38c9518c202c47218e11057a399c242868a8703031400c805704de16741ec88bf18520e046c982bd1b9e12764ba841180aa1c7a1c0c0c50032015c137859d07b222fc6148d93057a16b438f867114e6312215ec80510b21fc43ed818d03ee060c0e98d1684e3153c0628c2900ae16745d8425584aa209a137c0c50032015c1ec859d0bea297c72d896709ca09bc0888543089a24b41c08c61004e313a137c0c50032015c1ec859d0bea259c466424f888e1f620b6c6d3138d006660e855905fe0f642ce826f0032093c45b80bf02da23cc5b18093057a15044a2841104e105b61ec82ff008216740b6424f87b230741378019049d05b616289a0803330741ec82ff0ab20ca424e826f183a156417f816d07b2167416682c504ba0afc6cc83850032030430d81850a3d22de02082ff116d093e127889b19a929364078a330fa509be13783d902da307417f8559007212742ce8a0d022a0cb24d7c355068e1ed24a2c559128909be60e83d90ab216744d782ff04dd26be1ec816d183a00e4061859d05fe26ba506c5f318f617b24dac12f027d23360b68038914f214c42c84371af521ae45689c68b1b136c2ab861289c7035450641818302122428144a983a606242c681f9028a2f4431643df891205fc281421b86721d920e0c443088a1f2a0b6c3d9018a05b402b81c1089a35320e0c16d07b2070417f80c50b3a30a42a7804304dd070602180c502da015c278854f19e105b627183df02da29b41ec859d0952086c0b680c509c6209442e83990b3a0f641ef8a6d0952085c40189230e321a140ea858302e2299c41981f50fde06340e080b1119a167417f8043135d12a62f684a90be5138e0b683df14da16744da883282db03142ce816d09da138c43288cd19a914761a387f689c716741ec816d09da031424e83df14ce15641a3881a82db03140b6804307b221942ac82ff0b3a09be137832c893b30742ac82ff114d05b6062821702da138c66a886482db05b410b83d9018a16744328559093912a6271860282db0d1c06283d90b3a28f40b68b9f07be206c40f88211af2208c43582ff0ab212c4526886e87bb078c653416d8b3a138c00c85f707ba17a4632816c87bf0c7460e416d82da14d428e84a915210f7627185f70bdd0f661ee83df07b200e271fc44d086138ae21f87cc9c4711143e64d57887e1f5a60ec0c510c919a62ad8c1c87b30f64062805709e2153c4f042f585ea14c43348d5687b303141ec88649c3f25546194e1d886e2e526a6c03f0aae23046a64e138c362c625d1c55b1745380e4c587b09bff214c42c83e3109537f628981110be537de17e893c88e3329c3f840c5874e)) (q (ReplayFast.packedGroup 6 0x34fa2b5cb7515163884023885b0ad63bcc41e8f051c293c1e525825e9e0b16944e84ef38fda2fe40c3885b0aa2161c33989551de61fb2781c97519aa0e1c5d34ef390b638544e885991e0627a2710ca8b0fda154429f82ff05f620f40c38e21119e3bca710c047104617d442c8e210b0234f2781c1e310b13c0608c88c09d1f273c3f64e578b3629ba68dc45516e1323602b854705fa32342ba4c99954e1dfc1df8249143110be26e842e98230bfc0488c98949323dc54b43718b8e3b7c6cd425f9822292468d8e57026e06d42fd80570aa200641b881ad1d1e097c5158432826f06d4049801d026d395e00c8d1b0bf630441b88b991cae171c76fc7ff10021f243fa84b318d627f47594e57982200641b88d9a9a37304400c83711a36304446780569493304402b85510a8629246b08c118d5a30441d485970a86312c72b80e103dd395e1d48597081e1712608c5970752395a36bc6d70032359c6ca8c110af630a472bc2fd0a860c4462580c1048a221c6808e568daf15ec6898a6d1d123b7c36b4b219642396a76fc77b0a8617d42a78eff0c6d3a2656c8edf10a51b5e53685450a9e344c2bd85fb0bea30c436b88450fd63c044e58e889e03344c5368ee38bea3bfa36bcd1314da162c2bd854f0bf617d461887e710721b5c7714eff923633fa618c2150bd6144c61881cf03da031a36bc5670dad29b653688550b16210a744c5fb082a015c7718e8910420d144084e89882a015c36b49e78bf620f43eb884f030e04040978327080219ec36a885b114a10842c985f513cd1b5e2c584b1101a1f4436b8eb29bcb204475987d4938b13e445482fb05fe14fc2a985f51de627141a28829103a207c3f181871bc9271640688190f963a2440787e10b0e2712636c06718d93bce7798efb97f620a2779c9e1095e3bec7798efd868a204a779c3450f961f840c381830406345c2e381d11de61fd277dc823101220743e687e31d6627f43374ef98b8e37041a287f49def102474d48a99dae00744544c3f9a8a30fc5624ef5830e2af40cd84150406149425381e31ce204bc59483930fa13a66226884c97a3088c5e88e989de72f444f04ef187261272777ceed10b522a617d88a89ddb061c45b4eeb830e080c68b4ae595ca1f42774c53f05ba173c2578e9904462212773c393117d3b9634986529bd301a43d84b2d96fe2cb46f44ee3907a162c4274ee187c213844ee4edf8b16210276ec7c31db70d4c40b4e5f8b02397a76cc53f1d313b5e17d8ac29c4f13ac7134ed591c209746064ed1836e2dd2703ced1104130061a487ac96e71ef470387ba95cb060c75986f10c1e2b924cdc5530a8617ec2ca849f1496113476a8057115617d44e983e916e63a6c23d828b09ee00ac150803f02e2031c6a2899a93a7165460089d287d30ca4197811707d20fac16384789dab154c2a18ed49497154c2a18a4b1dab0bec4f14a4b8a86292a769c3c5154d33fe2cc8cfe9da30d243de477b8b3217d43bd4ecf96ca1fda67dc27f19f53b361658c0c9d970d4c3d84eaf8b822a345a14de58fc637947574ec9878a2072763c83905d6207a762c7d105d61f326b8c7d50f9635c43e74a358bd6046451a4ec38312201a689cd130ffe163c41d48f991f220a2760c82d079e20e22fdc4a508ae17ec2a18413189e14ec2b74c4f989e225275fc45504b60c92123c459048d3aae03487c89aeb16546ba4a6f924e23fc5378038915722ac7554ebd889a2c7a4e5c54f12cb17d42b349398c1e24e2161c45b1396096c4b282c3054932e665c836295ff111c57f4ebb82320f9a525c59514952d0e67b8b430b813ae64578d7a9bcb19f46f24eb7830622f275ac8091d67111c5194757997a27f43ab4eb18b2617d4167ce5b0bd6144c16783e69d5f1f8c7388c5c9d57165424f88db19ee03bc0164ea99d5216546148eab05153aa62ca847e95ff28cc4fe8a1693ff16542268a4a9157165445c89d28e070b2c08b8038861f11842a38577061e1c0c24c85fe861f151c2098245061e21842ca8ead075222aa187c8070a8e27fc5c88387062a151c187841293ff201c17e8aff0a7e06242a28ea910c20764756848313fe16bc4304ead882611fc6568eab859211ea754c53f093e104c23f8cad059233f201ec03d08c215144fa82fd1d4a3a9c38188609d4f151401e89f505fa3a9442185811d453a962098e9b195a1baa751c1e309061264622885b10f61c9430f8b331d4307d474fcac51d3b03846a245738aea15cc22e85fe861f0e1c2d48ae3061e16946cd430f861a0c3c74e80770f8a0d5442f85410aa60cfc41b4e9d861a0c3c69042238082088a74dc53f08f60b2423f4e9985fe0a8e23d848105460a2a57ccaf912813a5e2f485eb0472046401c4e958b4608440e74e9380ee03bc18a43758aa609741ba8a189d230c5403b8d2091e715141c388f28da712c43698d969d1f010402182209c5f38bc746c29f00593a2e25c8cae9bcb1cb43374c5f8602230a3bdc77b1ade1e9e3bd8e5b18be1e9a6ecc3c513dd356e071802c9943359c7294b5b88062d6a084cca101320424078497390ba217c4b98802864b356c1928dd8935f26bc6f24e83854629047414e89878a2062743c6fd0b5d13d6216866709e93a1625988569d0711dc2154e81904a0e4c41f4313862614e418d4e7f8722189a73ec85d13ee) (q (ReplayFast.packedGroup 6 0x1044d0807b01e229cc65586fd1a7907c63f487d318ae1ff2078c40901e1042622d8b410b6a2a646e240f1808203c408441e5905a10ec3e740f18b36153c2a28165188a1264207863701e213ac12b8ad7053a09b2078cb9f007235bc07841098a8a153c24c807b0aea06dc2b5849f02ca01044d08483113e04240f288410fce10442da41e583ca0d1440b41e595561c7c39086710de618543e38b170fc10426413881d1de61f8a064c54f01570114205803881371604778407b82ca15142cd804100f60c0433a407b80820594622849f013622a44e7807b042a3a7a03dc07b076a07c469b8dde8083166c2a289df0081026e2cd854f1aed01062cd854f0a8a150424c849f0a8a026c131854f02ca31142418041080e0c2c1868575036a35d438a80c9182607c408481b3043a377a020c09b04c60074622804100ee06d405540418136098c204804082531c7c30789b0819312bc27684eb11c200e407881e3113e0322078c0bd1a89010624c889f0b36153c2a28165188a128424f84830ade35d438a8041095e13b427585e3007206cc65b81e301933a1c38f87210ce21bcc53289068083166c240828b00820b1c0948c9303e20324166838701e2019c1c681e50ff50b3676e8b9117c1098e4e7811588b60376121801b1121026e2cd854f0a8a059462284a10932026c22d8cc104862bdc0db82fb00ee0c6c01380e31b420b8c1368a4104c60b34240409b8b3615144ef8165093e12642418d7d0ad6026c41a882d0f9e309c40582d70926309204dc499093e31140b28d7d00ee007424180dd1a76355404d81f11ba603c438f8387186e32aa04dcd55013604546a240dd8932127c62281650906039c06e8da11956078c743871f1ba719f419d8e689afb35ac6bace7b106135ae19d8d59867e1eca69dc0770151348e61c8830971f07dc5c74ce990b220043df8df9171e20f261cc7e5106a20b43fc8c390f9d30de37e85ac85c70b8c160889b1a4528de1e782030fc9286e50d84b90b9e1cac39789150de62dfc3ed87cd146e1f4250dc84b0fd2207c6a98ec11435309621d8a1497e7151417d8b69080e1bd250ec3c50fa11c066a9881e877b16b435f871f0e4a19f430f83bd09721ff43f4814f0fa50eae25c8ec082cb0eac0b28bf30e010eae380854d05fa31141d5801906d6366c6f483551b5d1c063808165093e12641b58a1d14ab006452a8545150317fc5824a55803236ba50ec36b00323be2380c36b0a3a0fd600c85c682cb006424f849906d631140b28701190e28746c38da513ce120c25c843703c616bc54d871911ee0fd42e64701874e0bf42a686ff0e01059600c836b188a059452a854d0dff0bf41d541658032127c24c836b13ce16842418a810a9a0bf41d383111a7624f420683bf0df6059418789251c161cb4395867d122a2f8437f8de11ba52f8676587f4950300641b58a5580ae36ba0b2c2fd02c9279e5408705100924962a28a5886d70dac4928c2886d700641b5848313ce249452a885f104a33a42be871911ee0efc5cd4a55988a0dac1df89e7124a0d1c060801914aa20a253ccd451a562b5a52ac5a10906073c0e681f503a22aba492cc450182168449249e7893e311406085a110ba0d1c413892585fa07346ac892486d7311406085a1003236241b58da101de29e41bf46ad904e20d419c885c8aef0c741e08f0f1ad50ec6255824507620aba2b5c56b104615dc77e456b984a1fb42b5884713ce20f400c8e4710b61e743b6874f0d5a216432f812f0fad1ab62a389e7107a0bf41d586ad04be128c71749e797c230943f681870a8e15dc409856b108e0cec41880af1ae62da405087d713ce2b3c097885914f60e1c52a88130cfa33cc19d807f015e20c21d5c07707560c525f0c40d0d59279e2fa885b0b0e0f1471e46ad9d1e2164612856b13ce19ec4aa86ac93cf1fb43eb8847025e151c1de89311dc62fe2356cc250fda061c2a38be11d1e21643568c250fda15dc2b588471afa061c2a382e70a7a279c48d8c3700ce01dc0c981d11ae93bbe0338cd49d1f16a453d8c250fda151c2bb88131dde3a3c3c9806718aa3c4619d88309ddf30943f6879d0eda1d3c7774a7b90b2160453d8f0f803220f2612c5770ad63c3c418887185f62e3461288709e1f15dc19d88129e1b024c057490192021cb2784c5a314b137661c68dd89d1f00641c6883c8aef273c3f685771d1e0064784883c9e170e345094e8f8fae15ac42389cf0fda04bc2bb879d0eda1d3c42d8e470cbf197c498457790b215dc2fa8c871e16061c7474f0b90b215dc2fa885b0ad608fc41e83c50b0e1f5c4e78e3d90b6211c3f68e4706ee26fc452423f80ae1ab45e9823f1a0115de2bb88311b27154c2b3457790b215dc19a88228aef0c742bb4b838b32150c1d988a1123633da1d9c5c307662e0a57cc58715f115de2b58847139e2ebc4e587d70fda391c42d8d6b025e38f46c9456b8ad620c4785857710b20cec19a8813104616e602882430b72221c03b8c368aef3c2c2bb85a90bfd2f4e2a3825f07522f4c03b8d74935b18e44d645778aee3c2e2b589d58aa211342b38b1e932f15442a289d48aef00642fa8577132e1fb441e88591e130e34779c581093915de2fa88591002006420c456b889a15ac2e48ef30bea150c2bb4ef395161fb40c388590ad6006441e8e218b02) (ReplayFast.packedGroup 6 0x344417a8806874b077476742a7900a076c69e427f8fea0774130c3450fed08de22d8bb683bb098400e82370f9209fc4008183054e0bec0ee80190ff60e94402859312490e960f188f10e4a187c701822d065304744f841dd8f9209fc40081830ffa09843fa8441046e201c25c81dd138220142ff86f703c62ef430f8e02854f09846c1427f88ae098411b85550a8a15d40da8be084c308dc4e7823b0486116c00d827704e60afc1278515176d093e1538bb6846f1ff43e4823710021f7c127880703f712e421d81fa849f29cc00c87fb049e17d440281db1a7d093e12787f9047638e2127c23b0fea172411b87df05f6093c2cd826d124e09845148c150089093e3fe87c9100210ec36987fe846f151422b890b0bf620143fe87c90fbe04bc11b423b925a255a11bc8070fbe1d043c0875f1732197a0eec2370ff61ff440087c90876060c25c81dd0e5e1bcc28389c105a2116c4e782430c5108de2aa854304be0bf44f141fb830e080c09788a5094e19fc293886a83bb2bcc1e28070816702cc68941db900a279c00c86fc82ef18cc36483a482ab0f141e088070ff217e44a441458982041610285ce81ff03fc2a2880281ff0d1c2a687f6816700646ca406b90ae10d446688571146217c2c9885d0b3621442428019107e12cc2bd8e810b5a1c8438c806b10a22094175857b0d360d8413f827b05020d8c05b80b50f421dbc3a8896b10ae2174242860d160e17c40ed817702a901ae42b88a310be164c42e859b10a212142bd80191d0216b438c869b0d0a1c84392882503f612cc07f83bf0dc6217c00c883f05d6215c2c9885d0b36214424287510ede1e842bd806b1a3202dc0598105028605141e1853b0a7e21d4304860b0652101411d8249046d04162378473096e12d45fb406b90be164c42e859b10a2006441f87510ede1e841ae8d7f06ba09fc1408143028a21d467d860903ba01ac1fb80da81ff228c42f859310ba166c25981bd01fe041456e41fb90ae228c42f859310ba166c428824f0af600647408825107e20cc25987d9031212142d687190d361c7c33882f10ea21dbc3d088bf095231f459581fb19f60f041b048cd8a7e1f642238af71029228e2e48dad0967228c259824f90ae399c12744b39006215c2cc885d0b462144242859f10be12cc2bd8c850fb1228e40185a5107e168c428859f10be166442e88571d02186438c88f7078a269243ec5f50b26319a389c19b0e250bd638288cc85e70bcc17a47bf803230c21bbc5c906ed1c562978a7c8da317ec75846c38b9232822d9c1131bf915fe21d857e898b100426245838b0616ca0b9c2fb02e5095640f87f7183e095235fc7d107261f322dac2570655124e1da8e9a881f1efc3d6862d0f61102e2ac832b065e0f8476c43bd90de355c2b243b58082127c24c848310b221744258437061e159438786f31bea310c2cd83bd03ea0ed46eb43bd9886156425786030bd50ed624c849f0ab2166c3018a6e861f010424f830b9b72217214ec56b1ced00f601e830e80f701a43fd40718b9a2f046d340418932127c622804100f61554038826d02ca2af424185ff177a255c5f9829d12762bbc5cd8cdb0e550a765f98d8480e309b424f816500822af46228499090601c442c884b0fb6310c6d2843b1bea1bb447b8ea10b9d01c6136807b0082126414e89cf06162664038829786921efa038c9cf0a8a059462280cb093e120c03483b500e210ec60040718972273c55e8ad503c6321438f8719153a2a6c3bc873d0eb61f443d686b111ee0e4c03883090da2173c14b820719610ed617382eb1e121fea185c26d093e05940208abd0932120c411881f0f9a12e45ae429d84da127c0b28041157a1264241889f0616208c40f829d0f990c2e24c807b093e010418543ab8ad61efa18dc5a30c6d0c2e185809d15850c2e18583450f650c2e2a285ff161509b603d804104da3bec13688190a8a311418584070dea22a4186c33b106d0c2e2aa85450aea09b440c81b5059b0d4c3e2426d82ca210c24f8861157a120c22d826d19823a9c187426d939e1f144308829072616b40f1824d0e3d098e3e88b4b107101ee24f816500822af424c848300f6227c131826d17320b8c751849f0082120c24c816500f6227c131826d05c6391c55e82cc84db2af429286c304da1d3c3b6879d108e1f5c3f6812f0cbd09b6361826d0f8e1fa414ec4b9190909b656a8a5103c61c6403f8aaf11ee0efc2e7894f0755098e55e8263053a14941368525157a0c2c3f387c71dce1f8a185c30b0972061c3b487950e9622da185cabd0d7e3bd4380429d853a0b8e4518860853b2af414e82cd9c8a12e410182c796ba1f1a14ec7730eaa1ea442688430fba1fcc47c8829072610ec0c38793040232140ff89ab00da12ec5a8426d90861f74773882884c71d3c3b6879d10b2216c2b587bf0fda2fe414e407b8906126424f816500823114078807b04da1494131874f0eda1e7442d856b0f7e1fb414eca2d1045098e24c849f00823114241816501e201ec2a2826d0a4a168c55e82630aa6150414e81d117a22b1214ec5af0e321c9447b861f1dd22cca136c5a303ea3a7454f42638906126424f816500f62af42928a1b1d4501ee03d8c8681e324b42ff895680f738b443e81e317322af46e085af077a354c38c84b9149101060b2849f0932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c2cf84ff03c625d43de871f0ce2254448781b513d21faa4a8c1090d0a278c35fc0190d7d24be34284b10f7a04244f180190d921b5c73c87d487fb21144978685108a121408489e300321b2436b81e312ea1c7c39086710de60ff44e78dd5139924be084868513c6006425886c90dae1eec73c87d28e53053c64185828d931ca41c684b110711aae4ba8cd90e5113fe4ba87230e4a1b3c30f84af03c60494497822d03ea13fc2f983bf07fd1a1608480170756216c00c868510b20a7435583491046151c17d84190b3e2962355c6d7002e042442d868510b2006441e838d093a1fb2342c5430a9e27ca248c1b7121d05fe223817f09222642084c6851bb5005e00b844d1bb5005e3348109095e269443e854f0bea164c51a8a5f002e0f9c44d85431dfe11343648017108e116c35546c9802e0a74258882f0676116c4084017889a19a408484af134a17d42c984351292055422d89cd0d9227f41d587d70fda005c53f812f12a127f60e989fc8d93113422d89cd02122694257887d0bea164c4a481550cd207d436b8847108a2d043f487d30306074c31686cb0d2e119c37986c893fb12c471849cd939a204a334c9a5021217d42a18b0b0cd11aae4e68dc9068a307a334c109095e297c2fa85930cd2011422d844d0d563c4440946ab939a1aac25889c39b3220ba355c33b10590426226845b1bb626ac4e189e300321aac4228839090a0e3408446ab8dae12c439487d5030625d40f187210e4a1bcc30f822d0246048435549e3977621324e6c80f096220424e0c9c10755270e1d5845b13830d4c40949ab909621642588852934b216c5dd8e98931b310c425498797220552265c5c702a907a60f48c3282f305e410284cb1a990f4667d836506c202e41e88af492d32f344b44419883205524bcc15500d2216a4b5c5a517e230a24afc587097e0f4451c45e18f8e3acc3f0432d865a024468e89e0865b011c2ae832d0bc227824aec78712af34ec01649498ab227742f58217008924ae2e38c2902a922be45788a492530d241d546bf83c616a474489290afe2ae43e686bf125524a62d48e8909f2208449487d5117e078c41d8c7f0e4a187c66780f90876246442887210de61c7c3388e0702461aac4e786150fd51aae3ea843b030620446f28991097612f424784910d5524ae38f894310de1c843798485080215fc76287d906922a243d68987030e26aa494c6bf0726101641e857f10750b7616e87c70fd21fac6e78cbf0c450b761018ddb05ba1e6439684850cfa26ec42284050fa9241e641814e8a4b0b8c29248e983f62112466c15500d238b22bfc4850afd228e25e8b2e90d707440ec81c902a905c60b88dd0837312140dc47019096211c2d488450e0218623d8c9a713fa32ba3bfc559008a05cc4c68038899f081c55d40fb840e03ea082c4cf02091c9e39385b08bb717e472c859f1dc203222dcc48d154e1c34617877e83d70e5c0f542c18bf215442cf8b2105823a5a26fc53b192d0fce12e855d09bd0f4e2a880570aa6153c426884b0e02376c76089ee836306c40d642a787a6081c2e8426183c631fa0bbc1b50bb505560bb81550fbe273c1f987b082ef1fd4153826082ab055422685b902aa233c0bb880502aa15442a1856f0bea066c5cc857514960dc22dcc2a7139905de2d481db030e05dc69e457582aa1d043c0875f08a217ec402854512160fcc40387b11dda055422885510fbe06d447444b589b627821f9c2a706921fda153c2a702aa0fcc00d8be10a8e257412180510a2a24aa1f9c2a7003605543d88a6704b31134121827304ee096412742a782aa12d40bb8a73054e05541f984738b7208aa1f9ca7302ee0a9c0aa847307e6201a239c5fb0fbe05542a382031dbe1654226849f1d5a11fc20986ff1d1905de2ba87df02ee20042fd8805071a1fec00c880708e61fdc17e8547070e1d043c0875f1dde0c522bac177100217ec402838d0ff6055422884730fee0e1c2a8857515162fac1ed86d389ba10b22bac15502ee200422884730fee0e1c2fd8805071a1fec2a882fd127a2c7a0bbc4730fee151c0aa85510aea201c4358177073a20141c586d290d711cc3fb854702aa15441cf838f100a1b4e3fd82fd149d1b262238a148aeb055400c87fb071a20141f9c5f5008d08ae2a38b0482ef172427c84730fee151c0aa85510aea1fd422a856f0bfe05dc3d884f902aa006c575833f0ff105de0aa84730fee1ba42e481b50f9229cc3ef8b9903061b240bb82d3097e25e439786f30a0a120c028417788e61fdc3e481830b521d043c0875f02ee08ac11383f303a2077c5e9860b15e621d409589c282ef1a54348867d11ee3174337812b02ed1b260aa89850d2a19f463888cf0ff115d62ba815504ca13e463189c10d0b12bc67a45758dee187c13285c917c20fec19d87f90f922a2c0c18b99045512d60da8b7488e70e1c0aa8303071238443fd825f08e612ce2a189fe89530bfc75f447384be17ec400898303a2006440387c903063bac3ef89cf0f62380c4af869487ab154458f41dd87aa24a20aac1dd0fee015c3fd838903ba1fdc0aa8b64880b10ec1d2c8a50a5e271a13fc59b1d59055613f89cf0f92055440389cb100a076c5398d3c82ab09fc4e787df02aa07ec3fe415584fe077402b87fb0fee151440085fb02aa20141c983a5139e) (ReplayFast.packedGroup 6 0x381c494899904b31664200843b083e09244dc832b04ea0a940d582db04a334040e4424d8e5a26642e683c5107a20ec0cfc72d0de21a5421d80ad1da62a9c60b83df0ece1d243dc83cd0306188c0a28a4510ea141c14c8b5481ab35844958aef007a151422d84cb0b3204ac08486d704ca273c2b58d470e5e1ccc379861f01aa09343f187cd0406060c0cf424d8ad60e243e88263107503562a2845b1256132c2cc812b007a042406a412b893e3ab206ac9cf0ad624ac577803d0dae351c396872b0e6619c433e89bb0d7a187c06a833511aa0cda06ac2e90fc61e2441087450ec61f3440d881d0406061c4988c7103060d8463e812b01aa33ea0bbc41301470904380403d8fba028c42d803d08b6151412c82510306165412684130482056475481551d863ab40e98d1700ae2e640bb8dc284a300f422d85450146096412684130482056443085231722055461485a30e01093601e80a304b21514136849f1501056622d80f1093e2eda051c5fb10c200f413281e302b2148c05189750e3e09343e28251030e0bba0acc5fb10c2116c2a2824317d21b5c0ac87f3030e0bb20acccc1048608ec22d8d1504ee145411b40a387a21c1201ec819061a0b34545890f1052028c43085fb10b6096401e81591706292c54883e882b305540e98e3a807b17ec01e82588147187400e82cd121e20a43f98187125e2e642d482fb02b2113402385ff064a0fcc47c8387159e028c4ae48f98b52279c0f188f918da1c9a497c61d0b521fcc00e82cd121e20a417d8547089a011c01e85ff06ea3c144e886d7064a2b8c73983f30f260fac479c067021a02a230ec7f3059a243c4148d9b0fba213409782fb0aa60c74497861d070e23cc56780a1814202ba497c54713ea1b5a30ec18712ea1c7c33e861c921f243c181892f18522af416681370fe6148c24e8860925f0c0c4878523130e2182487c543060617ec42d82591156292c226805707d3292c226849f0b2a17ec2a989d3138a0fa247cc15513ce07641b742cd859a2062197cb3905f6154c1978a19022e025a3d5c393172100f6226803d16e91e5657483108dcb168c78487011d361b92380c47b08fe0b2414546e59a160f4a2bac3cf13ed10ae2578109189210aa27ac06902a90f4e69981c885df151422d890b0bf6078c17786e50486148c5c88a130aea0f466148abc85df078c2fd86d705da148c50942ed9a7a0e1c6fb8ae282af0bb4181815707a60bb4181815704b2005c4e782ef1b9e13d43f342ef84b215ac00b89cf0dae0bbc1e844f59852281c0aa43d3908230a46d243d18fd6394458742ef840633643228a4685db09642b5801701e20bbc413881d104212146ec42dd830e1e5a0abc2590ad60f4c0ab83930c321c6447b8c9d05da273c2b586d705b90bb612c8017139e116c3d58e5d0f1a1d1c3b28eec82af09641e9830305d6005c1ad89cf08b6099436b8af10ea61dc43d2818705c6291c396872b0ce219f417689150d7a040463e8b2b13121c04467855109ea20d40ab8c71010a01a43028e7f07a10f4e00b89cf10a60e4c728837183c62ca2177c56300ae30a452a426384be096436b82ef101a273c3f38bb1030e098c467833510550bbe18182ef139e04dc71242ef87a609642a185a9002e1b5c17788d50fc2080c1b883350b32202c4e289d085df0e241e282eb05de1cb4395872f0e6619c44dd86bd0de6187c1b183610f2a365c13d8281080210ec28b8b7f0efa1cfc0c183df18ca12523cac74b0f2a1da43f48e45030e129c0c1812b130a31f45958cfa91ab116c12c830304be150c2a887ab00d225440aa47ab8aa223521e9c25f0a8609641e9843508b62cc440683c5181204bc3f08b090ae30cd440543d384b2097c2a186d70ae20f4c3d548558ace1f823d5c80d0fce2c140c38bb104c50f4e2b88259002e1b5c1e280470ade154c2e6872d13760cd419bc1e51ce909661e9825f066e206422d8258866f0cdc42d87dd088e1c84379801714650f4e42a885b10c2121419b87210de6005c1e988190f56111c3ee43d390c2215442d84850dae03c447c85550aa62e741e948f98bfe159a3d5c99310b509663d582588d7f1b74341861d956202ba19bc6d7002e216c19b825910c2215424287dd0c3a20642238c848c3b0cdc12c80f11051096641482590c3a1f7442a884d002e1afc41b8b7710aa005c132885b087610040c188bd04a11afe426840110b61afc374c0f50a8e116c1218aa3014a315235fc84d087620640b68f0d0fe518763e28bb50d9220a212cc829089a097c2a8861d0a321f1400d86bf04b22c7a35fcaeb176918762a88ceb0d7e0bec2a8890f0a8e06dc75f801d0c3a0dd437480a112360c52374c245129e0fac08689568d7f154458f86e908e606da19bc855066e1afc49787ab97f6269418188f90f56273c6e147ab909a1b5c3d549a597f6154446a85510a860c0c6cd89518b3218da497c85b1986218235fc85510b6330c35f433786061b5c226845b109a015c47c83370f56206409b8a828e530cd441346c9803603d235fc01904be2182342c485155114660da890e87fb12143944017895e0ff42a88017085913fe2a189f287fb042434289e307fa26ac2a2854f002e27ca1fec3fd09fe1a1425880170212278c49786bf0a9e243c0da851889ff1a14258810913c60064364854f002e)) (q (ReplayFast.packedGroup 6 0x15044ef876304c233f43b841e98a9215343b882610ec50346027876f01a222b438783d081a3013c3b784270846255448a804f0ede0ef40098011128e034439a85170a9215343b88763003e149c0f38c5b10f607a42ef4423809e1dbc38483d18aca013c25a43bd8022004c21b8e3682a70044009843709722f0c437413d809e1dbc094c4270ac903460098011009e1dbc2e485fd01a21d7473081870cf619fc33e8955115a1cb44a3866f068e1dac3b3876307522f8a068c5c9009e17f43b780cd01a21d8c48180cd0eca171c671875e81a3013c1a3876e809f0044006875b009e1dcc00c85f50bf21d9c3b8876d0b020e3421d812912e9013e09e87710afa17243ad8545019a1d942a984150022004c068876d08ae171c0aa804f128e1dac0208be90b4611ec23f84d70e7632b2027c0cd0eca154c2a2877103c6105436a86dd122a255434189751cc20e3402787671152239a068c011001a004c068413d8eb6004400680130bf61db4068c4b90876109445d89b0819b04f40688773019a15143ad843b08821db46888760827b12d406640d1819a12d41de876705e2003c00983cf06461ae439686bb115a0f443b685fb0ee200444a386b70d7a245439a80d0819b0ef43b382f1082a00440078735002603343b7813d0ee20f0419186b70d76245435e88ad0846109420084af0ed6010429187730972034600f8581071a2aac2d8836106c6054c14a80d11749148e2c0859b08f20e34696413d819a1dbc1de876705e204f400780130bf6150c3b685b90b5a1dac29189ec8b7317ec3b683bd0ece0bc418e800f002617d43b98aef12023a2a2d6c13d0435148e36d866b0ade0c8c2a783cf0ee5086e2a48e4c819b0c7410d876306821d8409e8243019a2bda1dec3bd0a130cf43b744b58ede109e21f875a877b105402b80190ee604f41e483bd0d761ae4456872d07a21db42138431867e1d62213c5fb0ee20564106875c87a3004400984b91392109a1dec0190ee60f2420a8057027a003c00983230a5214c419f875902b21d743b98011001e25041018e3482b3155428c413d827a1dbc22d833b0ec104f61a0876108b210d43ad8011001a04f448f870f0779033629c831d082a22442098539082a0044006800f00261d6c00d833d0ede01044e7876b0eba39840c3867f19da22b421d89470ad6242c01e404b91b20cf43b240498dfa163c4204033907a17ec41f401f803e1de2018c4db140100be21b84b111e9008e2428d64804310fc2b2401f80921e840178031004200cc00f802300961e3c21f83d0809305643c28049068a1e22024c43102b200743c2802f00620084019801f0046012c3c780cd0f4a17ec3ce843b0a860cec3c680e50efa07ec02487a90cb617d44448eff14fe1e02072c2fb160227c408680e4886305643c283530ee9056606687a502b21ea42fa823b1b2614220acc02f00620084019801f0046012c3c780cd0f4a17ec3ce843b0b9212e460b86ed11ee04245d781590f221b5c026c3c51ca501260178031004200cc00f802300961e3c0268049136903360f18b370d26245434a86710c1e16a40178031004200cc00f802300961e3c5c98191088214ac3c28975009f0e1c43b80571341012e02580cd0f0a10c43d084b50f3a005c2238b93009a013c30789bc896b10c43d084b50f52012c36b855113c212bc2fd87a503c62cdc3498691122a23dc55f8c5a896b154425a4431819a1e1422483d0819b03345b187a10a461574218452391a2033612d80cd0a131e2419a878c819b148c3ce825b0f1a012c026804f00a2120c61585090f42005c11580cd127a14fc17e85050f221bc4376867111ee21dc65787a90bea178c43587a48a13014424185230f3a013402784451726183c37885088a47096c3c685230f42143419a87888a1b08ac066850d00a1148e12d8431867a1e321e8c3d10ac90fa606684e502b1012e29187a507d2013402581e309a61e742d6822d0f421a5434985510ce209a430a87810efa168c216866708620f4c5478c4089a7126426985b9145e2fa22dcc4d308f62a5423e853b053e290458a45ad888a0f44602452387d212cc2a48e4d093e1654095801908f6134c30044b38a9239342ca85510bf617d4095890d021212ca28ac2a108fd0fa62278785089a10d43d08b5907a31c3c48f8b9285db0594176431b88963c02186c8e103590bbe48b85ac81b3006401e80d885db0b6c5db42dd97b20f9c1bd42c390b60b0c6d9881910c2217c1a38b1b10520bec2a6824311da24f462a884d070e019c21b8a1f03c614ac48c42db889e0362161c2c31b350b3648d82a48587180442f85491dfe361a152c5a30b7e22842e142758a9233fa136c48b0b7109362e6824d0b9d098e55e8c2913cd067e3ed885910a6392c3f8410981aa04240cf42598c3220ba126ca371761067e2ff8d931ac1055e36f881a8213042406a8157119e15142a884cb18520c6a084c0d502ae273c22d85450082015c46680a38826168c05140d588b6151401e892b0996166409580d50212273c467819f0fa628743e38ec505ba1f520cfc8cf0ad6273c132819f04c623a43f5419f8fc607ec467881e82132b442a2845b0b3204ac08486d7003606dc161824d104620843e6881f033e26ec12c424d9802151422d859902561b5c0848ad100360b0c0db824d1376) (ReplayFast.packedGroup 6 0xf862f087ec82e70f840b94577825e05a22aac6f31d65154e27384808aa315dc418454f89b2364229bc07507ce00e46de8e5a881f05540fe8bdf081d145648d83128a070efc1e28909134620fa26cc55f097b0bec58f44958a362b1c5b782e087d3202c2238830871739dc2238d5910150c66052801a82d319bc4df8c5c82c7242c521415d976e0fa46154079848a01e418c415b8802161425c815b0e5e31ac0ae816302d2385a0adc4b90de622b4281815b131d05f600b817c86471d543a584c30e9905f674288508233030c0be85a5018604646c442dd897a373216dc8331c1a0f0400c883e841b090c42e853f0a6e2bdc16d883f078a217c2cf8795100505a672086ee82a714bc3838889010214540b4842680eb154c03a815316a601d40a98323067624b440b415f8406057a0a9c3230a9e01d416e8abd02a600f4106872b122a0e2c4a5854f00ea0b7455e8153007a14f429a874912ea2ee42dc438b82a6153c01e8323041a1cac48a807505ba2af41bbc9a112e90c8e2a7807505ba2af42a98aef02a600f461389f910690c7e020817680eb054c0c3854f0aa60b7401e80750b0e20ac18f833b125a203218fc2dd0a9e00f403a85870aa606a64158335103901d62fd854f0aa601d4042c1091c4901d62aa85fb0a9e154c16e8aef007a15441bb87330c3e1cbc379872b0d7a1cb433e86710b52054c18f863b00ea1d1c415882d10622d6c25c8203126624b420b8c7d0c16202c4c98495052a0e2c1b040758a9e00f40a982030aaa153c2a982dd15de00f42a883770e5a054c18f87330c3e153c2a982dd15de054c01e856300ea000453540758c7619f4338854f0aa60b7457781530aa201d4042892d1989021635c867d080611f404281a9064501d652e83030346021431f860b00ea065218fc3770e66187c39886cf0e5a19f4338872b09b20bc45d8831f131113663a3882b105a20c45ad82f90406262425c8c7d08fa1364325860b074e0b541c5896315b60484044460b83c237b21d2c8cb11120e920afc1510cfa057a304c47d074d181621183a6803f007c5d2426d803e09b2006c00d003e228a2f8c01f001a33ea2efc00d003e197a2e1c00d003e3c0a125c00d003e092a040c00d003e0202268c01f001a13422dcc00d003e33522d6c00d003e25ea2b4c00d003e22da29dc01f001a1a2a179c01f05e5138e00684e28a67003457e4495803e003424a415f801a007c0af414d801a007c0a642d9801a007c16c4529801a007c5834151803e00340a84523803e1e0a28bc01f11dd0bde00682f68a2b003438a4509803e15a20ebc00d03ad13d6006801f15f50016006800489b3003430844d7801a182225ac01f001a1b12254c00d0c1911f600686048863003400f8874884f003400f85f08847007c0068632806f003400f8036804b007c01243d1803e18aa1dec01f0c150e9e00f8626870312bc2ea434d944e211421c881085bb0b742a880570a9e00f429d83a7069a312c122802d018213d21a6c53d0a6a0c4216ec5530aa2015c29e8165074e322c29d82dd050e00b42a784cb09b2030475d8d4483d30cd43f1415382a615543f185550aa60cd43f241db8882244a0a9c5550aa61f94496833b0fc104ee00f800d0e8e20d477687e48253007c00688170e863bb43f040d18a2a1c02066c5a30dd60a8438040498092076a045c445087e211a027c5331061012e3e78445106100461c083390aca1f342228822801f15f463d400d80223984007876f0eb600343b486830e222d6402587608023003c3b78011009e240c3b2800d0ed20d441aa8761172e1d62027c00f0a11004e12d855711a10046007876f0ec60d2c3b080110eca003446c8768801f013c3b2800f00230cd43b1400f81161ad40278765001e004c008877300321d9c17883c1064500460668761001a1da404586b51112115402787650022003c00983c906460cfc2988759034a05643ae408b8e3203343b0804f0eca00343b48011001e004c068875d030e0694340867d0cd61cb419a8763045604a43b983c9011614a41914129803217d43b38d050ee103460688763019a1d841a489cf0eb103460068769019a1d8422a804f0eca154428c8430819b013c19d8764809f013c006876915161d642268b7106a61d82027c00d0ed2011c0668771009e1d9c3ae800f0bea1dcc2c383c514d5033602787670eba398433d891512aa16044ba826119ba0e1c5d38762809f00343b4844d09523c1c3b88e610cf609a44b58154801b03343b280d1009e00346c9876108821d6a006c0cd0eca03442a9804f082a0044009812908021dac020800d084a12bc09e877309721db422b813a827b166c2f589dd1b16011209dcd930a8a2da42098da908f904a628b800d8dba1a0c00687631cc2034402780cd0eca364c3b0854516120d343ac400d8276034402780cd0eca00440068b6908ae1db44d8875a81a31dbc0668765027a1dcc2ac804f02521c3c45680d10eba1d6c21f85170802395c3b540d1884e004400780d0827b04f40a9876c827b03341a383510ec61d844818e6481a31c3c38388ad11122fd428b404f809e1dbc068877300321d9c0f484370eda17dc3b8838d0b0225d438f8943027907a6068877300321d9c06687650ab2013c3b7801100261594384870f122a22b428b8425080212bc3b5859b03d2))) (q (q (ReplayFast.packedGroup 6 0x1d438543a18b3e0e821d2c13d0f9d02fe05f82ec86ef060c1f842ed80ea23aa12cc82f027b0f241e0803d003201ea05fc13d15de0efc05f8aef037301d42d28ccd185104f622b825902aa006403d838d078210d41df855108b6202c16b81b90442121441783d9027908865b38582837301d4110413d82aa172421a85a90f9e348c09e8669037220ba12cc01900f60f0403a83bf04b2167c41685ed0bd20e8410c84af0fca14dc27084eb0aa220bc20082ed08b6202a176c43502da1f3a12cc59f164102fe22680be807701d422a803a81a30cf42b188651206219c732856310621f3c432890310ce090c2a6893d0dea0e1c6028709122a096448d8915070e20d413486190ff220bc2d182ed01a109664438c4504b220d2174c39d073e1812142c4bf086109ce0f081d6846f01d42578e3f002d08862578cf1002d07ee17d8545029f01d44fa40bb882609dc05d8953095902ee209827704e6128405d407b829e1b5c03d8033007a17d4024857b0a4e17e441e87d1035210d4226845b10720104239880d0fce1a840b641a98a8a01d44fa8ea500823a0c2a984e5054505662cd80750cc1053e0ac87e700f600cc01e85f51082078c5c581590fce01ec019803d0bea21040f185f9107a16c4355887b1342120c11b87d1101a060c02a86950de2053c1138eb316f605520acc15910562a2c3dc82e9006600f454587b900f617e400d80f50965056619a881d03f6090c0d4844d044205643dc422180f600cc01e85f9107a151422684d9044229620fdc335103a01ec019803d0bf220f42fa88410a8a06a42268c8902b2120c3dc887b0e4a187c58e87d083530cd440e831d00f600cc01e85f900ea20e40d487b9050a07ec406845b12e2345432f41fb80f600cc01e85f9107a10e40fd4285895e005c2cd804108f507ee03d8033007a17e4572883c835320e403d8033007a17e441e85f51082273c3e8880d0afe20ec2cd804108e60554134847b0dde12bc759403380ea17240198abd108207ec142883d08ae14ec1bb83a50fce056454581a8874b30845ed85ce86ef0a1441e845703f61f4401988410a8a20e42d383771ae606d41d245a7850a20f422b81fb0fa200cc42080750a320e921bbc5c900662af442081fb050a20f422b853b105625b4395891506ed14ee2a28bb1036a05646b981a8850b01ec01985c909f217fa0fdc0331082172455e807b0bfe0a1429d850d03f6134e2a284570a1a136452c807509a6169c58f83750da634cc26f453b850a1ee4019807b0b9220e42e3815510821f441d28473107617fc22b853b09062b5438f8719137623dc5648aa710562c3464c8af70882203229dc07b006617242ff8b1909670d4c40644738a8a10ae02086e4874b1d243f38bb1025e177a142c2e90f7107ee3dc87e7176201d43a481870a7620ac76b8aed0b8500ce03d8563006617242a2807503f61f441428331101a271475986f70c3e194c6848154866317ec30e8108850b17ec2b180330a8a005c25c85951072113409541fb8bf601d40fd8839089a0a142578017177e127c2ca842a850b07ec41c844d0b922bbc2fd856300661f4425986d70b9a1cbc3798eb3101a042407a8473003507ee2e4882b0bf6158c01987d103f60cec3f3880d0212273c364407b80f6011c41c407b8fa2032401e807b04061d2409782850bbe2102142c7d10ac607ec019407b819215143f3807b108217ec341880d074a01ec42085fb0fce032434185451612266c00b803d0ac600cc3e88331050a0552198c0c900f621042fd86830a8a3bfc561407b8fce1f44064803d0a8a01d4198883d0d061a2c584804710723b5c2bf807b0c0e20ea345c5450fce03241988683101a0e96415834316161ee2198c54500ea282a174c349103903266dd80c9008e1a2a064c7b9019220f4110c3310fa10326023868b0f720ba472d80c9107207d441e801704421f9c3e8897708760e943484221808e0ba41d0822102a91a2e064883b1072100400b883d0a8a01d42b387d1113e2034759863f0de21f9c4dd8b090eee20aa174c04705d1117e3d389d4880b251434743318b92164c542884104d21a4c58e42e98192151441c82e90b261f4439b840510810ba61748dbb0fce032441d8839080201d441e80170fa210ec0b6856710190ba641c80c9107601d43e8822102aa0b3c41e87bf0afe2102167c2150662045c52b42218a8a1cdc2a282211b262c2440683530f7108863e8883d1072032441d84010dae20ac167833b03ea203411d82e908bd03262a280750b360f6402080c914de20ac756833b08b6203209ec59b07421a8c11040c987b2010441c8545115621042cd80750fce1ad409e892709da135406486b710790f662cd8075089a1a2c1ec46b782aa075436387d08d6b20ac35a833b10191ad603a85668d173c04651468384760422110c8ff00ea17a41108e5a87cf22343e8403f808600fc1f346819af639bc41744d38896134a33fc53f1b950ff63f288350f9e20bc61383fc8cd714942cf8caa8ccf1bc437689bb11ee3262110ccbb0441197e12188908c97294c057463f8ad6005c0b642cf80ea0b3a319c6a5074d08865f382208c5722bc6cb46279326269c3e543198486330422d889106320c4a074c3eb01d118762fd80f50dd2006a308c0750da217d42fd853711fa28d2306c2fb1249) (ReplayFast.packedGroup 6 0x20e44258581071a25d439086f303e2203c759833b002e2dac41641f1803220e4425838d0b0225d4392861f03c6211c22d86e90cfe273c0d481f0858f212c003881f067e0d4c416880f16620f62153c88700ee1452117c54d12dd08ae13d839106c104f62be85d10b9a383c512822b071a01ec09e805684572f04117822b00f508be2be85d10b9a383c512805705fa16942a3822f00ea06d4646422f8afa17342e88e0f03ea16a44b4822f09861eec1a9886d062d08be2be85cd0f7a0d4c4b788b2845700f462d87250c3e1c8c367857d0b9a12bc0f18e53064608ac0b580cb02460ffc11682d102ea115c693422b815a1324422416b98b61c6434d857d0ba2081c0b581e301e2109c32782f706c604ec1b7818b0171068e36a872b1931067e17e83c0829f151c0a7411f823e081c34c417784d23b920b4c2030bbd04a625486a6820f01640d1409b88b61d0a01dcb8f0f59001e0bb803b045e001c0cf8128800f05a4083803b045e006403d822b013602742b5889f000e098e1a287e0800f16041cc8975030e1604175871f0c1e19c431d88df080616041cc879300da135c31283450f96001c4d9409b807608bc00c807b0606026c2f2422b82d205dc083803b045e0e6456881b7043b006403d85810ad6096400b849d1b9e0b1a0cfc5db14e505de01d822f003201ec2c08399066a12743f241698076041c3f48187025308bc00c807b0b02046e1cc8d3c820f041c1818d61020e233c0b44107820e233c2a2822f00ea0c0c08d80190c6d046e117810708aa05dc2b5803b045600642d4859f02aa0cd41fe4107845e041c094853f00ea0cb2083c44d19ea08bc27784f10072046c083819f045e0e644a68986823708bc27884ef0072007410e830307aa02440548aad023508760cf845f045d067e2a2844d045e30642f18bfe80770a9c13181b5045e00ec27788e11b1900ee13181b5054e265c117819f054e098c0da8cc704c608bc2fc856b054e0e641a2821d03ea006403d8581007622fc3e5419f854e067c131c2a7045e01d41768263063f352c0224263845e0a9c176801900f60bd4649826285eb13bc69c88e10d1d0bb61818d60854f0a9c1a28349066a36dc3db42a795160a9a167c4851cbd0a9e153822f06060d2456183ab0f761eb412c857f0f790a9e117801900f608f4131c7ab02a908f62fc82cf074108be1cc803d047a01ec1e289d905d616a41818263045d0a4e0f189f6847b0c0c495422f98b6078c38f871913ee1ac447b869b02d60a9c1b08363056e108c218869f0c9e04ec117830882530d142b840a3814600f42d48345025108be1178293068a08f209dc05b019e02e2051c13b05da117401e830300ae01ec1e285a904c60e642a282f5061e289402080a2861f0e6431042ed8606042209dc03d0b52233c19a813a84b3006422d85450b360c7a115c0750455067e0da8d8c82ef136c500890a82d30c0c56141638f6e0d4c40540f1854e05ac21840dd8566108c290405184460a8a019c051106a00cc19d881680a300cc06e80f102d23b5c03a84570a8a01440b18c9b0da501460b487c317ca0374078816908ae151402884d302c505a606e80f10066007403a881700a2218454587f1030e05a403d8abd18a619bc535872d00fe19c430984dd068a209c0ca88f3129d05a622b863d00ea304449f40f18fb601d406e84570a8a00cc40b805110c2212c22080f11ae606d43f88187064e15dc4298841093216f460884cc81bb00cc40b80dd06ed03c63e180331db5037617d88590066205c2a2805110c201d42ff856f008e10d4425898d0fb62bfc75988050cce27d442940338066273c3e18be501ba00cc17d867f124900ce06e845b0fe20f640c387db00a2218406e85c7100a30a40198577119e212a06ec0dd00a22d4c28680f081bb014406e883508b6151403a85731a2a197c39440dd9096014443085450fe224ec3ed8525025e061c0b4884100ae1bfc709405180320d5c028825901ba15141e582ed0bf219ac65581a9033e0c3c0bb41a980320c640d48c2b176d09661e5835704b20f6617d8af684b30d5c6c985f900a203742a283cb003219ac18f819f803201ec41382eb01ba014442586d7033d03762a283cb06ae273c3e1825901ba35cc68a80f517c903761ab89cf00a20f2c06e8357139e307212cc357139e1f0c6928be480a30d5c1e580750456014412c422b89ca10b2028c357045617e4028422b86ae08ac4678b5285db0bb41e5c45b06af0d5c2a285f900ea15bc22b835786ae3b721d2c4f116d201142148a1886af205c1bb8817074a0d5c42583cb10a6100400b881710b210e454587db02da1fc21e5c159102e0e9619d883486af0d5c40b8377868a209a1abc44d00ea2c7c03a82fb065a3b7212cc0750ace233c2a2801900ea300c18085d90a81014603a8051048625c407a801b014a0d5c18941e584d21bbc31341b98a8a01d466f413d8b4a0bf42a38a58817f04f412c83a5017e06e457785f90aa2060c03d85810b52309c1bb84af09ca07940f189750e421c94379861f0796141a1bbc5a90372309c12c8aef0b3602fc2fc8551074a01ec2c08075077e17cc0fa88be84b302fc0dc8aef0bf215440dc807b071a096424283a5030602fc0dc8aef0bf2005c30c87210de614141fc8376879301b40398608837306e41fa81548783)) (q (ReplayFast.packedGroup 6 0x7d410b8219042a2984305822704522c0c3f3817b02420ac40c3898908620d1c45880590c81059e0db807b107e21bc388861f0e1e22b421b883b0e92083c2578e2701e62264297818b030e059c20f87e70a1234dc415420f8282083a0dbc83b072207440a081b6872301ec41f81410ff607d410a839087cb13542fb899d03fe37ba1f0c4d503fe22121bbc18b09510ade1e5807b107e0f8419e82b712060dda1f0c709122a25d41e5830b870e0c2a0b9c173079701ec5e443c18abe34ba1d1c2b7068e05fc40e427f80f620fc1a3827f10390e463f3818707cd0d0e4ed87e6861701ec41f8351067a357440640bb8176207215bc07b0aca20fa127c25d085d05ce03d883f00ee2d7a05dc0bb056e01ec41f835106aa034440687b905f605cc3bf84ed054502ee05d81f5056e093c41c807b107e210c1858841157a23ec41e834307221c1c47b83a315a50e4603d883f0aca0dde1a8843515ee2032185c30b06ae152c48d8d9d06210d5e03d883f06870bec068430b8b8e1fea05dc30b01750cb6134861686170c2c15b824f107201ec41f8885158a389c26a81d1196e20f421b8ca7123a1f9a185c54d056e093c2e387fb110a2b146a280e1018e31143808be7048a2fa42888eff03e50ade2d187fb0b36171a127c24f09ca166c15b8481049e13942cd82c505450ade029824f849e09fe03d883f06a2034443c880c849f0f942ae824f1c9e0faa127c07b107e045c4728b5e847f153404f403f847e155c18f803f049e06cc08b87031a3a3032131c5f71411093e11f88e10bce3b3211fc0bb00f620fc2cf8a3d192613bc01c8d3701a105fe0bf87d0841f1fec442883a83d333941e9417782ee06ca0dbcac50ff506c63198282834722143fd417f80f620fc224843f101a01dc41c41778b3207240e781ed193d057674a81c9199206ca0a0c1bd0175036619c881c817702ec03d883f01b215941a38351086a20741ec880c81b32c443fd40bb80f620fc19e882a814b08542ad84e1128a06ca03bc44f15ee090c2278bb70a7a0bf460184af00ee02ec28a831318560ab41dd84e5014902ee03b853d0486113c60184af176e129430d86b30626029629f8483070e009c0718b0d0b8e073440389ef100901de29e844f180622045db80bb014a036403b8e1b188a238451540d9889e2edc29e8243180602ec440801b049e09da05dc2430c36143c03b8628814b090c2278bb7014a0a9c255801b18a10296033844f0a9a090c17d82fd0a7a2edc05d801b014a218c03b8c451d120c2c06887ef10ae20fc4288685030e21cc0ca40c98abe06c201bc037041d00562cd8dfa801f050400787af01921f8400a83430fc9005600a8141001e0cbc064c075036e25c200ac44d001e005403a8c94805307a43f240158ac6151c01480070fc5003e06480150ada050403a897108ae2dd43f687e9001e17d43f984b90bc21bb447b8c61152201ea007c7ed0fc20b5c3e3873f0fe217fc00781e300321f9c1c689750e421c94379861f07c205fc6128df1033a123c09183bc802b00540a040c980ea21540a080750a8e15bc06487f117021f9c22685fb0fda099459e80170bc21bb447b833b18c21f942c9891b16da101c67b40c984ca050403a87c70a8e15bc0ae87e908ae1fb42bf87eb01920cec0bb87e503f60552064c4570fda003c3e387f301b203241c68975117e1c840fa86f3046e0f820aec14100ea151c46e41418fc6001c3f88075028217d42b3826282831f8c00387f10bf60d1406a87e0802b01d42a3856f047e1fc400a80190bfe0d5c1c381e3001e16c438c88f7122a00643f985470dfe0bf43e3861b16321f845c881550b4a053c5d687eb0fd2289422081a3017d00563e3823f0fe2003c15b87ed03061f9c0f1854700ea15bc2ff838d0b621c7c390860f0ce21bcc13f80f510ee00540ae87e90876050213fc7c70fda060c2a387e10bc2111c4c88017090609fa11fc547047e0c8e2a3832c847f01d427f87f3056e1fb43e3823f0906127c4438c2b054e1fac03b8243159e1f843ab87e4847f01d427f87f30f160adc3f6856f06460ddc4e28b1f047d0dde3f3807509fe1fcc2c3878b056e1fb42b785631d2216dc095817d0bc21bb447b8bad14490d5e17e86ff1a410cb617e8075149d08fe3f285fb0fda01d427f87f30f8e302c19d81550fc20cb411f807a865b1f943f487ed0f8e10ec3f984b906761f843d8848306472edc084416b8b0e25d4439816a856f17ec3f880070fc61f9c2a3800f0e7e242c3f9878b071a25d438f87190ce223dc34d816b83c6284c5c881990a620d8c1b089f7019e0adc0b543218b1618ec25a43178a96246c53b423992362ff20ffc219042e00e42708bd48157156477082390155069e41282eb020104c609881ff034103de388861f0e0e222410080f7045104ce43787110c3e1c3c456870912aa10dc6538c3302ce04cc210419d89f6003407cc22701f208b20c7c70711ee080c49b89410e1e22b421f8105034e223429684270a5e063c324819d064202220d3c43f025e159444581a685ef080c17b83ef12810bde399861f05db0fec11442c789da01120f8c1f10477207c003884b13960d1440741f183e21eec16385f504760d4c40741f183e21f4c2a28847139617d477f8b3d113e2ef43fe80170fd2074c5188a4c83e31f4c2a288470032) (q (ReplayFast.packedGroup 6 0xac3808111010602ec1518041044502662a385a300ea02642a08da1022e1c04375847b1b163a6c14f8d6f1a1617ec64484f6822f3684450848303a2151c2d180750a820bec0fa8117008309c40204117806602fc557803c8217151c2fa82cc81b3151c66540bb9c4e31d204cc5470b4602ea041c0990b4a067c04140bb80ea243204cc09901b2167c11e8215010601d448d80bb02162b3449a85b3195102ee4648ac48133036410a80bb187e036410a8075021606cc06c80bb0b3e08f410a80830e7206d44b48117159e026208bc513022e324a085c0d90b3e085404185470d1e230c65281e88177085404185f510fa048c05d83a509de101206cc10b006616642fd8003007a161c0418075123622d458682fb02560c64090849301b233f2090c0330bf6005c2fd803d1ca61cb44dd87330c3e1cbc3798075113e27040908a4d027a35c40da8eb3030604b40d688110e86141c0fa83df09c504f652686271ae2120c759818310fe1ecc0e8898a825701dc226854e8243227c6b486811499037e06f80e3159d042e08585a90106151c215810b007a000c1e2838d0b0e188409e410b810601d403b844d09b2181c0858b1f00ea020c03b844d09b2151c5eb812109be1b4a085c5a9007a000c2ff801716d20a741c6810a824311441098211049e00e2085c12b0216111c1f48121102104de0f981c6821704ac0858485105e078c2ba412b8faa1f3c090c3cf1565042e2c38c8481b3042c27b40838a8a020c01980d9007a001c3a28c2900062684764812881b3020c01980071852268411e882302561c9430f80d9000e078c5458e0481b330a409085a301b104ae63b80028243020c01980070f9a04ac09b8121047a208a090cc29000e167c41080030b02121434287210de6188c090881e826f001c41087cd1852000c2c085db1046005c24286850e421bcc75986231012346c40f412b810630a4095803d0066001c4d08ec9007a001c0998d1b0cf20a4a099c137158504ae61480830066001c01e81570e8a000c4d0812998b61c6447b869b02d5048e2fa83a0824330a462f410b84220572083c9291045020e04185991852036603a86368107166461480830256116c4cd408381b21dec04140d9866222a467140bb8a8617d41528082814b00240cc40838b3217ec03a85f50f7d01ee0aa880280bb00f442f403f850209ec304400381062104001800514da127c2a4805d0e12255403d857b0a5611fc23d82c9195a104c0c881d111b6144430040378a960b32017c1e1032500162e481410ff6020c42080030af6001423083e10b2220f40418841093e15243e8808310820174388861f0e12255403d883f02821fec001857b0a561d2463e8183007e0744680822d0522048c1d34005810621042a4805d0e122554001852b1076001441c802f014a1f4401b883d154a227201bc07b107e017438788ad087e35443848955000614ac63e85c90e22187c37981410ff61d246cb84b103061f9c61a84e30ab608541698037036603e464f89d6814b020c420807b107e05043fd80030af607b401fc5c512362d32017c0831082017438788ad0de61c2431a807b107e05043a48483110e1294065883d086e27b425880a5005e15e40c082d5074e19943528161021611ba002c83b02821fec0418841000a00fc41e87e70fa20174388861f0e1e1bcc384895500f620fc001852b0e9231f42228183130a02ec23284b7142a350c0eb40bb80f620fc02e870f0de63acc4068077169902a613580a8814b10dc25d8a208107000c56c807b107e0d1c05d400387960c2c03d883f000621041e581e302fe2462031c0930aba0ccc69a81b28007017438388f7000601ec41f834706a20d54068881d101a1ee41ab8063107209fc5cb83bf17621742031c07b107e0d1c40e83570a960d54068800300ba1c1c47b84cf02821fec2cc87d1031e0d0a02ec07b074620fa02cc05d020d000e0018173107100162ab8a3b0636098a001c2b7108201ec41f8141150a210c3a480590006020c41e843710de12c424484870e1e1c1c37988ad111227b40528c2d05ce08cc4ac87e7098e365c002806300be2624458820103c208940eb8506800b11f400283a70cb2078409940a582821fec0c387e7042a156c0bb4083828203643fd400380f620fc0a087fb0e92000c0c5818701061f9c41e82150ab617dc64780ab014a2652001c07b107e05043fd874901b220f421b886f185a12c401780830e121c3c16a82d30006017c31a86f311620f8c0c081e10361036603d883f0bee02ac415823901b1020e21b886f005e1c2438782d505a618d445683e313da08c4094828280b30adc420807b107e050454287fb10861d2441d805907c220f421b886f0e121c3c383871112aa1bcc444861f05ba04840fa8217043208543058b030fce0ac40c38989126231f404181670d820b9c179882b0ab22f1a0b3c403083611f428082d5074d020e4378707086e018c041863903ae106c47a412182821fec41d8ac5108601ec41f81410ff62a1415b884110760f8441e843700b221bc38786f305ba074409084af1c4e269c28080f305a6109c32b8132824305040d1405990760adc4208141150a1fec421848300b220f426a85f707ca07fc2f58d0103da14d445c8ade80b301ec41f81410ff610dc43787070e22222430f81b702ce) (ReplayFast.packedGroup 6 0x1c7c33e8a7f0266003a015c02b00c205643e740618056020c3e5819b00c217d4502891b05f6151c18a80a1065d01866dd8019000a00cc1c68033002e00040aa87d5113e1f5c16b8060810700ac3e74061890a0882028c00100ea164c028402b8336151c00081550056166c020815910621b1c61c81d10bea0eca020c59b18d100ae0cd800100ea00ac019859300820146368889b0c2101062fd889f002e04bc0cd800102aa01044fd8eb9109d01062fd8017000205540cd804113d620443548eb2808317ec44f812f000205540c686bf1af500ae0158041000205540ea86c71b760eaa020c09d03360cba015c00102aa066c134867b1c010006028856300020174015802f9b7607c2015c061005e158c000805d0032001401580510082020c00b80850066025c4178831090a347c36a8336812f158c000805d003200140178085006600ac028833f07560cec04b80a3022a02ea05cc45b0cbd028e04185630002017400c8005005e0214019838d00a201042bf821d1021025e2cf802b00a21f2c22d81a8810b151c771402f8ac6000402e80510476018401780070066020c01580190082014414e8017000a1b5c00780851396037a042c02b066a1f3a017c06100a2158c000805d047600ac0208083001e01d44108823005e1b440fa81870c561f32017c0190082208400286d70106003c019802f0f9901862b180011b760172000c02b0b92018401985fb010a00ac02880410dae0184041800f040600cc2fd8d6d0e5a26ec14e8017066e020c0078061006600ac02880410dae080c2fd8d6d0e5e1bcc12f829d0b922bbc00181bd0ac60bc40008387012e010400b802b00a20c6444f8a4c812f158c0de8083001e010436b80610066097c00180510056080c2fd8d6d0e561724577829d05e200041c381870e5e1bcc00b809702020c641a640978906010412f800305e200ac02886d70106003c10185fb1ada1ccc30f85c915de16640de856300020e1c43f81d105d90186041800f18420144041802b00821b5c05f8a24805701840158097185201440208083017217ec2ed8033007a028c7648821103e1f344048e710882302205ccc290006014402086d70106003c00b889f1a06061c05c8823109e1f5c17589048173061c44f80d905d60d245b940998d7a00fc1b0402f8d0a280c6cb402b80c200ac03a8545017200cc2fd8599005e15ac25582a919ee27142a04061812e01440208083001e158c06a8033000e1d14410881f0f9a061c2b4857f00ba176c411402b812e30a404c802b00c200be04b80bd01aa01442fd889f0ad6010400b8c2900061b5c041800f037a158c06f881f149a0e240f886f1007a19f41e2802e81ab17ec4e580d481bf10ec06f82eb01b1037e06f8eb3030e1e8c40840df825e10ec0c186f10c1e26ec09f842504ce38a205ec5fb0ad6010400b859900ea30a4001854500a21b5c041800f0ac61f543e98ec50802061c31c86c10dda1cac337805d0bea13fc4e58b43086a120c5964099812e30a42a2805100821b5c041800f017a17ec2cc888701320b9c20984351a1a074406f87d50fa610040c389ac81bf15ac020801700a2020c007818301be07c4775803c81bf04bc45e81391c3e197206cc81f1af21f340b68808817b025c614806180c200ca05cc0070106025c028881f1ce21f344048051000e207c22080411af220846148083001e18fc2ed803d1d92302204cc0751a1d025e04b807505f615142a085a50006343c0288083037200f4020800f005a091406c809900ce104c22b8187078a065448886c2812f01d417d85450a8216940288083037219fc05c80af0c96025c74980e90446071a05cc0df05f6151403a85410b4a327c0638113129d014603a80510a8e02e424180bd00ee11346448245163e0bec07081c70772356c18a40e180ea231c46040bd8172120c028854700ea01dc2268c89048a03ac6808b1f159a2b3a05cc0410dae03842cf803d0b3200cc4b580b9002e02f400140e1889a014403b8075097a2eb205cc0b90bf6014403b801d089a151c041807501c20bec4e883751da20c941f98e731e020fac08681131a7604da070c051019b113403b83d4817b0f1468f8b268177010400b8e77017612144e140bb9cee347c37780bb0716189a05dc7ad067e1f3a028c0bb00a2020c007803d1852000c17581bd0ac60e241e2800080a330a400180410106003c02880330bf602ec01e866f0e5e1bcc41180170f9a042475a40bb80a200cc3bd85f513a902e622884db0bf239641608d2880a3078c041800f030e16a40208c290dae2684509404180a200cc0208c2900c3000c2c089a101061274007402f8006000449982eb1ce23b1a000c587030e25045358af90e5a1cac00086710d7a0d8c1b0806101fa08d42548651027600bc05c40518a86010461485a30106033445084a3158a368407180bd054a17d405d8050819b010461485a30006033467b85f5007a0f140208c29000603342d18cf70bea00f42c386eb04f2150c03a85411d3611ec18082e70bf62e6c39586bd020e0d9c0588d451b1634ac0b884f70656096c4e240418106010408884af03f6053c17382fd06ae2b146a280e10162045c08584a3007a2c343758587049a09e45ee872a822f010461f41118082221204cc2ad0555010604c85470b4601d42a082fd1a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x31a0cfc35b0601063e1ad828a831b0d6c14740038706000a0c0c37b000505fe1bf800282f70ebc00140c18182000a061c0c3000505de1d4800282e70eb4001417187b6000a0b7c289000505b61eb800282d70a1c001416785fe000a0adc2fd0005052e2cb80028223169400140ad8b42000a011c439090a13e42d484b1000e0b5c28086ef0c6a0b3c06a80fd02b61bb447b85cd079a02b40888b850046052c1748b8682cb16a40038ac082c716a4003897481e3161c0784043808605ba0aec0b31c3105662a58e9082af229c0294155800e37fa072c59b01c9053e175822a828300241e4400b801614ca09fc31d1ab904f62a48efe826f162c262413385f608ba095c549113902ae2cf80aa8247152453b404b8096011a090c59f1291047628e807a823339ac04141179bc601ea08ac557063d044e57380a082230d4404b410f870a000a000c001179504360008baa821700040d3410980020832083c00105b50406000850281fb0004161406b800201aa07ac0011cf903a600089ae81cb000450640a78002029a071c001038903860008da281bf00046c740d9800236ba066c0011b0102fe000868c817b00046b140bb80022ea205cc0010df502de00086f8815f000448440a3800206ea050c0010fb1025e0008750810b000430040838002214203ac0010fdd0186000885680af00042fe405380022172028c0010c0501260008814808f0004419403d8002209201dc0010f8100ce0008848804f000442e88250732010402e800700660f140018027095e353c4b98ce103ea0dc2013c001000e010442e802f006601741e28003077e009c00088030082171a013c2ff0b4211ec57080c1039a009c4414033800220941cc804100ba276403d8b9b00020c3c412402f8002219200cc00110061f645d9821e800b245400c800503c623c2015c55904ae007647081b2802f08542ad81b3042a167c00c8cee801f00046a48850800f001c74480191acd001e0038abd001e012471382191a8a000400380030b022af40078e2710ba043c00b85591b71005e0008007157a003c02480030b0213947138219158a0744425885d09aa29ec21b81b308e1003e00380030b02012455e8ad70af60a8c162847b00a60ed2003c0070032279c060836b06e5001e003857b02ca11ea003c01913ce15ec003828908ee073c0e68d8b1a5600e408c800f159a0dfa007c00100320bfc356857d169100364148339106d001e00c89e70af6001c1be847f004e3682003c01914f2279a000c0af000e003c03a80df005e020c007800102aa003400c829d000a105400b80331872078c1c6826906761a4c01d821d19f1005e20a8016800f02bc0038033007a005a003c0af0032001c00240178a8a003c0068050801f00040aa85c70a8a00ac023841500ae000c00e8001001a29cc007808302aa227c03080330bea164c45580a3002e120c083841501b20bac59681d31c6204043774047803a0214015803d80ea02bc00c8005089a13fc0038032805700040aa800d001e00f400e831d082a00ac2e3403d803a021417d8547001a01d4023844d007a000c04b80330922246c7484097800205542c7800d03a629cc785403d803a020c00c8f070bfd00766c9800d015e007400c8005010617d4374803a803b02bc00c8005000e02ec0194007801a003c000815503ee163c0418007071a208c45f87cc801b003400e8007006600f4198803d003a001c01980bb001900f600e83030266003200ec00d0002055400e8097007a207c0e98a8b1a361ed470287cd101224e434a403d801a01d401e80a1063e0bd450c894f1daa17bc12e809515960c342b68db0814300f400e802e807b0074006803d1516020c00d80f5010900f60418cd1001a020c54583230142005c01e8003078a00f4041800102aa103c05acb3b0ba5028617d85470179025e00e80830002211c4bc800d0106000403a8019063e0bd452f84190065007600081550b8e02841328415001a020c00e80971045028620a80a10106003400081551516006c07a80970b8d028620a8083000201d441188091b821f3421d89650106000412c8254801b0034129409b8b1207f459f400d810601d406680a10a322ef40578019000a17d40f88033071a02fc00081e302aa163c041856b036a01d449187250c3e003438e87cf030608b41b7811d00ce2fba006c38d0002055449187190d361c84379871f0b1e10d4178833b0e2e0d8c04d80b5016e062431d84030952135c006862f19ae0f42050c01b019a02e405040df80ee3af206ac019000900ee019838d001e00040aa8ce90076241c49140bd8b2a2f5a05dc5f51b2501462fa8050815f0004265405191560142050cd6b02c5025e18e80850056003c04189c1003b0074099854701ca025c2fa80a08147000475740a18002055401981d50106227c134869302b200040aa801703ca12141b440978a8e007407280af00020554041889f140a18340d5859b0b2608dc01981d503ca1214134869306d10216041801d108e021404b87d3000205540e98a4503860ca43dd40978106211c44f800102aa1a4c34b86f3149a005c134899b006502160418563010a07c402e40858fa6003c00081550106211c329800102aa16240c686910e2623dc02b866f0005020e0008dbf02a90186003800102aa1f3402b8ab51246) (ReplayFast.packedGroup 6 0x1740dd80530b2601842ab808301aa162c241804900d2029c03d891b10fe340412280bd09de10cc16282bf055d02f6172818d0761029e0c181f703a618b4365869708ce1552034c03d068a00bc016c8d900910096053802d007a1724241806900f600940dd805318b202f406d82210b3208a206dc03d0196113c069c3450091032e2cc8413189e0aa42dd8c3d03450096053844b01060074016806900f600bc31e855d007a009417382eb022224fc0618171016f043c0bf82a112cd0096017855d007a161401283c50222059c0658540804b00bc01e8585016e19b4069872d0e5618ec35e846901b60a6c1cd802481b700f41b0816703d1034e2ae844b0b0a2cd2012c4f9012e0e6463e8024816f161447b863908c61732053c10d006600b401e80830b0a0074034807b014e01e406581f3016d032e08d8c58816f059c05ac11113b501e605085c900ea038c0978078815f044413a85c102e63402053c047020e395203cc4a700e901be4ed8074805b020c00e80b700a601bc01d802d0066043403c853f0137246c0ac407981ba1cb44dd867d0802014c2a685c9090601e404d807b027a021458c8049123631bc680824517da011c04ec1db0141026e029891b00a615342e484830b7e021458c8049067603345a38a3e80f317240718075114a0282016c06f007602dc029854d0b92020c241802d027a02143c38d01123631ba016c91b00ee15342c285c9090601e42df887f010a2a3422580eb005a29c407381070a9e01d4535807f014d01e629f815880df01e409280b700a6020c04b80af013601ec2cc809d19ce032c53081f5016a1ccc069802500de036c05881ce81a716641488250819702dc029809b00f61534241891b02f1027604d807b010602dc029809d0d2223dc05a870d006601dc05c40b58b92020c071816d00663b4c0e3409b810602dc02980af00c204942c2801d17be07f40e9809b0d261a4434c80470d0e23dc01982fb037e1e1c22584670c7a17541468100815f04942e484f9010a04f403d81fd03a61a64019835300ee012203cc0b700a615342e48483070e01e4042817d017a225403d80af016a2f7a03cc01d016e0a6c0928053012e120c27c810900f2009444b8ce680f30e1c04e854d0106161406580d3071e056c0a5887f01c201e468040e180f62f7c0fe86930d0e038205bc01d0106025c24181bb091a122c05b83870b560e7c1e88643028e027410e41478606020c2c281470066100406e872d0ce218ec5898196828f2c642e485a900ae1e1c2258494816f020c00e81e3016d03763868aa7040602ea05bc585142500760cd854d0132017400e803b024a14c4297852b0106025c24185c7031601ec10680b7070e051c019817901ba0efc1e28b0d0222085c0bf417983a2078c6378052828f061c03a80990b8e01ec0cd801d02da083a08fc15b17ad03762618aa70d32047c396872b0e66081433886350c3e339c0cc806f07a20e9c25486650846051c13e8474816f020c2958531003a00ec092809900ba066c2e3807b041a061c03a801b014202dc16880dd00a604f404288e3017104260ef81e100490376092848503c605e40b187270e32081c47b835301b902de2e3807b0076049410a805303c6058c393872303ea1b3c1ff80b9016e04cc0848968842b153402e816d021a258c0838b0d19c505b603b816c841b120c148829905360a5424580530b32340443f8177078a0ffc3668360833700740744099843e062404c4129814632ca04cc01700f500762418099007a087c094801d0336014c0dd81fb963203320cdc20d018f156c06a854d042a246c63781b3129a07b404780c6803b156c4f28b0101260b2c00e4129843e066c04c803d0a9a027404b805d017607ec06682fb0ac206242a0807b02221664029838d025107ee04c803d09062c640dd808500a604f406c416d8a9a04f42cc8085089604b626c8bd68133026410f8303005e024c2ac8189136e01ea04cc303005e0d1402488d900ba043404c853918b20e640f1818713ee04b403a4099860600bc04c8561043d04b61df81fa813301742418303005e0d1402488d9021a08940198083012e026421a8459014206ec03080530306062403d85990a82061c0b38075078a3b4c0498c090e5e1ccc0d9812d0de6187c0fa84e30a0d026602e85310a56025c2098241005a171c0658187031601ec03a8093036607d4699870d0b6a05b439583bf07120262112c05d068a0124181802f0106089446c8226844b0894017422982ce2742113c0330e1a1ccc30f8b44844b07d44b080e28447122424383a6804b0094373849684430cd4023421f830e01d210ec0e90172301c05b4219821a27da10bc15b0a9a2f3a107c053037600ec2418349007a2c6405c420d831201ea0ffc5310a560f1465c85cc83f72e3401741f3878a0bac3cb41f1812637ca0f4c30301d20d14229804883cb05c40b6803883af06046f38002839b2df45438e3302fd071e0ad814b0a96276c041804715922f5c01941c58b161af40e2828106c1071635e8529184507060e087d70892204a0e1c8e109de3b520ddc083090a01820dcc4e50aae33f45e341b78b3e37ea0dace9b1ade2b120a9cba30089021e043815283630bac6268c7e835702cc6f5414f8b16053a0d4c5591cad069e1ad83ba83470d6c1db40c786b6)) (q (ReplayFast.packedGroup 6 0x384022854114223a6c0da8e271ade07b40488d4507da01f419581270151009601a83470049021600188d9005d01e66da846c80e7188c050406f8372002a032c3210d260fdc4c0405588160b1c195404d806601d40c3810a806317dc055402d903e22343e64025903e1f344118d79183e1e7a005c003005a002c0268025007a0e2402e8587078a01542c383c50b9600c403d405585d61cac35e899f06c100c624d80310b990096026802d0016126c001897d0b8e04742a484590196260c2ca879b0a92126c0f68d01048e2b8437585110049013602685c700060472026c02d0016126c02a800b005a0304026405582d61baa026cd011b4100d61a387e2801700b427c800300de025c02e803d017a020c2c28069068a00cc086804d078a0e241758ed300aa1e5c396872b0e6207fc35886bd0c6a1b3c0328361029e04dc14083770016135c328830905b200d409d404d800600bc026806f0106000c034803300ba04342c28075030e01e2037c00300de25f40178d8711b20d1c3e68679103e10fc080406f800600bc02680031b0e01bc038c347104101be1a38003005e25f446c8679103e1f8c715859c809b15240a58072805b021401685950a92127c46d804d01b202140168a23095e086c21a8595093e15242df88db01de03f408080b103dd013668088b90dd500b604280fd009a018400c808302fa00b4019806f01d6285c058807a805b013407e817d00e21cbc37980af00c20284759802c815f000c017407181fa01340be808300c2000c65e8071008e00f433b80d280e3038c523404d8212033470e85650e0e23dc38788ad01fa04246ed80850006285c057804d016202cc0388a97017e1ffc3fe83bf0ac2059c21b89ed04920ccc04980e8809b161c02640af8a92213c42388011da602ba084c00301e703441a3835111b22022066c003068e208a05fc0fd035602fc65e8108817f15445e0880081631524057c275015e05ec44340a780421f2204dce470fda1f5c6af884680e7059c4ed406f8e5e1bcc5bf80a0806f028c6c64031895e2842001c54b0136000c2c98317006e01bc24f8b3d08f612bc2ee8e270bc603cc039803100e901ce03080a1030601dc12181350066025c0c380bf025e04e432e865b0c1e255444486f1186631f409882730a0d01be03b803300c2152c00c80830142188c37889bb1b2e01d405381531236087201bc0030b2637ec037400381360364001813d141e0212001c09b01b2000c59e8085013601742a58141006600dc03782fb19c601d40c38577014101be04d80490676011a01bc15b006d000e04d805d0032020c2c2806f00f606240fe80730066043450b84011526082c396863b016209e4173835f029605dc0014073813601bc03d805d019a01cc1e281fd03a6046c0ac8787089618f417081fd03a606240c88d170cda05d447b83810a3d05660be8b230ba9046e1e281fd03a606242a584a5123605f42ea872d0ce2064c0338a7080e705dc08d406f81360174024813d010a050404d8033021a01cc17d85990106152c0508441064e01ba039c0830802011c0398ac88137026c068891b027d054e12182a6828f077c4f4409b81a20bec04d80b882870ddc0c84141894a1e1c2cc8d01123621fa094c1f9183500de0bb85990a9600dc042849b18de34040b58003018303040618d4e824b38240ae411b8a96056c18a854b0296056c0eb81cd0621042666987f88203161c1e28a3880ab07f42c285d700aa1cac0a18635170903ae769805c81cf05bc0c040c181822b82070c59f18290376260828481b7139c0b78478819f123c1de40c9887610dc05040c7909e0cb43ff409d8fe2005c402408f800e014c4258859086e28e2000c561181e0002039c72d1376027202ac2eb0b0a07f42eb872b0d7a053c0e24031836606b404780a2804b36a4449401d80aa054200cc0830906009402e80310066100400c81bb00c2014c62c84b1003a01cc02480a700ea02fe1218061006604d475b80a0814f156c1218593018e0bec33a4073803a00c4132833b008e01cc4388265017101ce01880330032020c03080730de226ec21c84b1080201d44e380a080e7020c019806109623acc050405b80b6024c0a9405b8ab2024c2da8ba309e6238405f401d804a017400e80d50106162c0188033080200640308489090e00f41c482eb012e18e432a863b0d5e1a7437080a70612016c1e383c3019201cc11140c985d612c4200858b0c9a108c064836505020502064c58b06ba32d409d405b81aa0e24175858b012e0d84611805b019e00fa053c08300660bac200858b0c7219b418381948033020c01880330802009402e80d50b16007405e831700a60e3400c804705e20d6200cc02500ba02f4041801d0062029c06a831700a60e3406480190b3e277a064c0d5062e020c2c5801700a60e3403d81d5142502f6012805d01aa02f402985f7024604ac07781a3005e02ac54640bd803a009402e80d5007a0e24041858b1a79029e019840101aa162c2a68c59007a078c0d84031804a01740538c590376112c01840a7804a01742c6802500ba120c0dd8053014e02f42c9855701aa150453a819f0b2629d42ab8483018f246c43f80c9018e04a2064cb79062502f62068593189e155c36c80c9085a231405185e3111d029e053807700d1029e0508075004a) (ReplayFast.packedGroup 6 0x13a401240c181de059405fc1090862296c1de40bd830e09a410480e6810f257c02a8604810304bc38487070102036c44484bb010e069205bc0090cc61cfa03fc56100e3153417d89f4808303bc15e80fb077900e600c8017006b211c40087d7087e0ae200dc0a902d602aa00cc0190036026406a8e2100a5009e48a8c7f0175006e00c858d00360342010c01700b5006e01080e90042006406a801b017211640998243027e03b413b82df02dd008600c85590082035401c8027016202cc054807d030e100421f812f00420194387870705d622b444480af00fe39b2013c0390032010406a802700e200d40c381e3016e10040b987cd071a10fc0a54027803203540928e63004e029e2b28709122a341201cc0190082035400b8039016602a403c807d03a610040c4843f0042019445882eb00ce02bc09988708073006400b80d5000a1c2401c8565086a029c05b80bd0225029e21a8027017a029a05bc347103d029e0ec838d068e38ac0a5407f834a092403f88d2812b01dc2a6812c811b025410981ae810b084c6a24039814e1ff2013c43f087a1f2a00cc02700ba00e41e28053071a006422581e302c603d438f84af0ce218545a780748073009c0298019010a00f41cc81630e3e19c430a8075005e171c01c807a810b009c02e809700a600642a6815b00b201ec0888bd700df01d4071801c804f006401380f280af0d1c0574027803201dc5ab801900ee009c021c3510125009e00c80770f0e009c02b844b01a2157431e804305c206142578dd90906146a013c019010a009a01cc167089600e41e0817100dd0216068815b003201dc2a685c7003e045a037c55f0222030c05b4027805e25f4074816708a5007e08889d0803302342e3801f00a60174019803d00f60e640f1802702c6020c00c810d0e4210043cc8dd913ee1b8c0fa8111077e041c042816704f207240698180803f02346c384f9011a0d1c00f40398182059c0888e9500de00e200fc0af0e8a207c3e681e3004210fc38487070e22052c48a88f70c3e0e7c1ce83ef07f603ac5538ce7003d00e60888e95004a00e40698213039502ee05782690fed02360468053012e017401980a10b8e01ec0f180bf00ea02d402380bb093207ea05ac0530a9a0bec2b080b513ea0f141c68218817f04bc0b440bb8106006405d8ac880b3014c13481fd0e56033c02c408d811a213404e87dd1b36078c010843f02960e34068809d0e12255405a86150fe5023606885c7020a02342b28113086a02f612180e4811b0bec38388f7017a049438388f7017e02d408c8351011902fe38388f7078a02fc1a888b2817b15342d18c47095e02fc05e83c503ea030461d89f4820b153403c81e30e821ff43e4843f0042052c384870f0e0e05b41cf838d122a01a445688f70fbe056c08781050ac209b409087fe816b0bec2a680b4822715941a88113087e203a092c45907b1043e0f1810f024a23c425780ad188d0486056854081cb0bec2a686f512b502ee32280ea811f156449381211ade0b1c072405982c2014c04b818904d2285c0fe8bc10cf61a4c15d8a630b5a02ec02c84f48007000c0474007800e07aa0b9c007036105be00181a6804f000c013400f800e003a0b6c00705ed05ae00388fa82c3001c2674105800e04120aec0031c910566001898c82af000c4d54155800e284a0a2c0070289054e00182e2829f001c5ad40f5800603d20a5c007123105260018920828f000c0ab414180060552072c00301c904f6003836e8277000c6854139800e1e4a09bc0031b5504d60018b528257000c1bc41278006390a091c007156d037e00180de823b001c51c411b800e0522087c0031b8d042e0018da48213001c43440fb800e079a078c007190903be0038b6081d7001c43d40e7800e19ca070c0070c71036e00386c081a7000c56640cf800e25b2066c0070565032e0018752817f001c2e640bd800e173a059c00310a5015e00180568163000c3f840538006014a028c00300a102be00188268157000c42c40a98006212a04ec00310c1024e00188168123000c41a4085800e11aa03ec0030fb501e6001880480df07940b7810e80d3001c38d4065800e000c42987090e0e1b0453481870139016e001897e808b04440224055800e123c1ca82ee809b001c1e787090e0e245447b81eb16c216bc0ee80cf01e1011606d8c80806303ec003c003000d00b609980488057059c5c6402582ce0794073817f018600e2005c8230696204a001c00b004a04ac09180ef01aa000c01781a300622a32012c00b00060094022803d01d200bc1a28093009200ac022800301d200bc012803d068a0124005859300590116012800b00060114074802f12fa024c015c02b00a9011600580250b26000c074802f12fa00b653a805a804b002c001802500c201d4016807b03a6011403780330d8e0282022c07503ee074c06a803d0712061c1758097010601a4019804d08020192016c003007a0d14024800b005e156407485490b2603540de8085008a00cc03a8187007a0bac04b80190106162c0268401096219ec31c863100f204c433686e316560f8c0a3827b0be20e9c100866502c20682012c00b000601f45398035023a07dc012806f068e00b2012c02f0ab225f446b802480fb15240058593000603a4017897d0ab202140128045893e))) (q (q (ReplayFast.packedGroup 6 0x20643f988070886148a004c2fb000601dc00c80090022070400a401d8b92001c00c874f1c8e00743f640158b92001c00c85650046250c3a78e4702a1004617d854d003e000a004c0030aba001c008800908861f8405e87f48013001c53985c91732078c2b288b1128600240a840118006157400c87ed017a2002003c033002a004400380170019001e00a8033000e078c00c802701a5004600c80070066005402781e300461114008804b0e7a013201ac13b031d00ce00381e30006006400a8033006a00e422281c100261f7201cc0030aca052c3848393004e20a42cf8a74806b00cc00380030032008c33b81c08067005400381e3000600644118393029610d45b8800a8047078c2b2814b0e121c1c3888397122a255447b861f01de02940188145010d00560018077003207040538007800e0054016844500460ce43e74023802a001c0118e2300590056011800701aa000c00c85650e1224540758483006600546cf80450186021200ac0330aca1c2448a802d19b203bc0f1814b01d60a6c2418955014a1c4430f870711ee1c3c37989430006054401881f5002a01040a680dd0672033461a87ce802b005441040338aca1c2413480bb06721fe2016c019067a20c2011c003003201dc0ad802c800f035400181670066008c01a8445007204444ed87cd000e300201cceab0fb900d6019816701aa000c00c885b104600d408889db000e0a5a01ac0191c29008e01981670006157c0f180190aca1c2448a826901d6120c01a8cd9004604444ed80070146023402281228047059c00180ff00461ffa01ac1e30032052c093803382ce000c00c8077005b070400180cf0a9a03540f180190aca1c244a1895504d201a40528801100e12140a88ddd004702b45eb401b89ca284200ac04501863512003c16700c607c410881e48007001c00a807500a6104400a800301aa341402940158036008c09a8003000e008c0548019015610dc06a801b015e0bac437804301620db40e9801500f1008e00d8007000603540f18023103e1fa41c9818702a9008e00181e30036001c06a8023086e21bc0a587090726255430a87e28047006c01d831d0006078c00380d500321d3c41187ed04c20e4c1a781870e3e052c09c81730cfa01b4201841709ae068467986470402022200dc0070006035400c801b019602a405580b110de061c011809105e2020403e40238032006c0558003015221bc00380b1030e0354384814f0c6a10dc065802d03a6077c0f08079004602cc02182f9007e11f41118140805b001c00d80b10152061c00c80ab10de1c1c44481310e1e22b421b80cb116203dc0338133012600b40a4804300be092a016c01b0152000c00c80ab10de1c244aa802300b5006e019801b172a001c00d83dd0fd1006e019800303c6001c06a843710de01540a587090e1e1c441cb891512aa22b430f80ef01d602dc1e8801b005a0644297818706ee350420f402d805a06dc00140338032211c6ab8019000e0f743f6402d800e00d4016874b0fd21ff428b80c4805b00d4001886f000b001438440238ab201c200ac01900a2023a003c0150066006403080c9000e000c06a80150046011c17880330032020c04c801701be100401640078006005c00a805300f611845c4801500a6006403080330046000c06a8047031209a436a869303c6025c07780eb02c6001c247801b074e040c332852902362c94344402d81c21c62011c019002a014c00180d5004600f413087210de600cc0308051035206ec039808280470054019801900c2014c0f1800301aa01440d4838d0106026409e802300ce00b200ac039002a04d40018019007202ac054843710de035400a80af05d6010c02881a880871c3c45680a9000600640ab8149028e1074032403b8032000c06a804f03c610dc437805502961c24387871107260e5c48a8955115a187c40d874501de010c07540398006005406a80390076207c1378260807700e400181e3002a03544378709002e009a00ac00301aa006400b8015007602a40558079012221bc0e9818905e21c2470f80da807700540018017007200ec00181e301aa10dc437805502961c243878711072e24544aa826900d222b430f80ef014a1fe4021c01b07a2040c0a140158006005c00c8015015202ac03c843703a6062445880670266010a00ac003002e00e400a803b8ffa09a438480c4802b00e40018017003221bc384891519b2005406340398072000a01ac019006900ae0298019122a09a4075807b00fe06ea00dcdf1033a035c1de4003803203f40018053012e078c03080330972006c03a80e302be16e459482e700ce0c141c3850b0079006e00c80fd0006018401984b900a6078c00d803d005e0d241cc803b01ea0efc1e2802a803700cc02981e300b201ec05a801900c212e402981e3008e041c19d89f701ca0122001c01901fa000c045801902a6006a045c01901fa000c04d80c50e121c1c48a895511ee03bc05b812b02ca0f340a280be80070344001808b01d102e60a280c08117000c05c813f1a6204ca001c0d1003203f4001805700322f1404585650e1224540738101023a0efc01540e78032039a001c01916020efc43880ed02b2000a076c13f070e0f6421a81e30295039e63c8ba081cb0e1c1c6815b1279034e3848010819f04442a6811e804b) (ReplayFast.packedGroup 4 0xc2ae8005000e02c400c80ab00ee024c22185650e0e23dc2a685c9040631ac05989f50215001e00c80050156000c03b80930886159438388f70e1e1bcc3848955000e024400480210139002600c80ab000604dc0678caf1922327425781f5110a02ca003c003000e027408a81c3160200da003c00300ee024c00c80ab0b9204dc03f80b300fa05747594005803200140058007009e0024222800d01a6035448a82610f99002600c80050016013c0f180030aca052c384891501d63364241801b003203f4003c00b000a001c016800900221a4c395802904062b4c27e8c728023002c0028007122a058c0f1816d0051002e00c80130382004c00a800b0006001400381e30aca052c384891501d633642418011003703541c9802700362082008c483070e000c00c88290022367c1c985a3004900560058007002a004e46c8002801700140018019003a216c009800a800b000c00c80770382001405380d4800b001400f800300ee001c0f1881915421fca002c005000601dc00c88310682204a00fc00300ee001c00e80158012110c3f08743030e15a2004c01d000e078c2b287090e0e1c4448a895511ee187c05b80310171001600182fb000a08fc004801901f9001600180770032070400c8007000601dc0048011000a1592008c85b0eaa)) (q (ReplayFast.packedGroup 3 0x1c5c480de800f000c002805303c6006403082690d2604a4377800100ba105423089a9090602840c180f1142a03e415a84d08003001400080190012001c0358003086a02540174009800a172404b806f00a5001e2e48001000a002406c802f0b46000c2af854d019e02542a08ef708120f4c01a847e80031724002809700a601bc00c800500c2014c0508183000e1a4c63981f50002000a004c00500a600640be800e800f001402989150056058c1cc803c800b001402b8005000601dc049800706820242003c0090a9a001400182fb000e027c04e4009800a0064055800300ee024c22185650e12255402d400785f6) (q (ReplayFast.packedGroup 1 0xc002800100ba014c00c8483135206ea003c0050002017406a801900a6005c03d8007086a01ac0048095000500263d5803c800f0014029807b0032) (ReplayFast.packedGroup 0 0x14003807500a6000420880ea8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314365 : (runProg 6 (evenMask 217) (s2314365,get4 s2314365 0) p2314365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h28 h32 h44 h48 h58 h59 h64 h81 h82 h114
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314365 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z1540 32),(R u57 Z2499 57),(R (R Z3315 u96 96) u112 112)⟩,⟨Z484,Z1869,(R (R Z2752 u85 85) u113 113),Z3578⟩,⟨(R u7 Z703 7),(R (R Z2112 u73 73) u97 97),(R Z2880 u64 64),Z3840⟩,⟨(R u32 Z1178 32),Z2326,(R u57 Z3111 57),Z3987⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4118,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1584 u96 96),(R Z2616 u59 59),Z3341⟩,⟨Z556,(R u70 Z1940 70),(R u114 Z2785 114),Z3645⟩,⟨(R u48 (R u32 Z749 32) 48),Z2188,Z2909,Z3877⟩,⟨(R (R Z1344 u28 28) u59 59),Z2346,(R u121 Z3148 121),Z4009⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4138,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u114 Z1731 114),Z2657,Z3413⟩,⟨Z616,(R u71 Z1993 71),Z2815,Z3733⟩,⟨(R (R Z977 u18 18) u28 28),(R u44 Z2231 44),(R u121 (R (R Z2945 u89 89) u113 113) 121),Z3911⟩,⟨Z1451,(R u48 Z2383 48),Z3206,Z4029⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4167,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1795 u67 67) u97 97),Z2700,Z3512⟩,⟨(R u70 Z667 70),(R Z2059 u112 112),Z2840,Z3805⟩,⟨(R u7 Z1122 7),Z2297,(R u121 Z3041 121),Z3955⟩,⟨(R u32 (R u26 Z1493 26) 32),Z2425,Z3245,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4102,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1547,(R u114 (R u82 Z2580 82) 114),Z3319⟩,⟨Z496,Z1892,Z2757,Z3593⟩,⟨(R u71 Z717 71),(R Z2142 u58 58),(R Z2885 u64 64),Z3859⟩,⟨(R u57 (R u26 Z1223 26) 57),(R u48 Z2330 48),(R u57 Z3118 57),Z3993⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4122,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2626,Z3373⟩,⟨(R Z575 u108 108),(R u70 Z1949 70),Z2793,Z3670⟩,⟨(R (R Z790 u96 96) u112 112),(R Z2217 u108 108),(R u57 Z2924 57),Z3881⟩,⟨(R Z1348 u59 59),Z2361,Z3158,Z4013⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4155,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1746,Z2667,Z3425⟩,⟨(R (R Z632 u69 69) u73 73),(R u71 Z2000 71),Z2820,Z3742⟩,⟨(R (R Z1027 u5 5) u17 17),(R u48 (R u44 Z2236 44) 48),(R u121 (R u114 Z2977 114) 121),Z3921⟩,⟨(R (R Z1476 u85 85) u89 89),(R u48 Z2388 48),Z3211,(R Z4034 u84 84)⟩⟩,⟨⟨(R u26 Z424 26),Z1822,Z2706,Z3524⟩,⟨(R u70 Z674 70),(R u57 Z2067 57),Z2845,Z3823⟩,⟨(R u7 Z1129 7),Z2304,Z3087,Z3967⟩,⟨(R u26 Z1499 26),(R Z2431 u112 112),Z3258,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4108,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1571,(R u114 (R u82 Z2587 82) 114),Z3323⟩,⟨Z507,Z1905,Z2768,Z3614⟩,⟨(R u71 Z726 71),(R Z2164 u108 108),Z2890,Z3864⟩,⟨(R (R (R u26 (R Z1291 u18 18) 26) u28 28) u58 58),Z2334,Z3129,Z3997⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4128,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u1 Z1653 1),(R (R Z2644 u83 83) u113 113),Z3380⟩,⟨Z580,Z1958,Z2807,Z3710⟩,⟨Z916,(R Z2221 u108 108),(R u57 Z2928 57),Z3885⟩,⟨(R (R Z1372 u83 83) u89 89),Z2372,(R (R Z3181 u58 58) u64 64),Z4018⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4159,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1760,Z2678,Z3445⟩,⟨(R u6 Z641 6),Z2011,Z2832,Z3763⟩,⟨(R u6 Z1073 6),(R u48 (R u44 Z2240 44) 48),(R u121 Z3027 121),Z3933⟩,⟨Z1481,Z2396,(R (R Z3234 u59 59) u64 64),(R Z4039 u84 84)⟩⟩,⟨⟨(R u26 Z437 26),Z1848,Z2724,Z3566⟩,⟨Z682,(R u57 Z2076 57),Z2850,Z3828⟩,⟨(R u71 Z1156 71),Z2311,Z3100,Z3975⟩,⟨(R (R (R Z1529 u86 86) u90 90) u96 96),(R u48 Z2437 48),Z3262,Z4075⟩⟩⟩,⟨⟨⟨⟨Z163,Z4112,Z163,Z163⟩,Z1576,Z2601,Z3333⟩,⟨(R (R Z522 u67 67) u73 73),(R u6 Z1921 6),(R u114 Z2780 114),Z3619⟩,⟨(R u71 Z732 71),Z2168,Z2903,Z3873⟩,⟨(R (R (R u26 (R Z1295 u18 18) 26) u28 28) u58 58),(R u48 Z2341 48),(R u121 Z3138 121),Z4005⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4134,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1693,Z2653,Z3386⟩,⟨(R Z601 u5 5),(R u7 Z1976 7),Z2811,Z3719⟩,⟨(R (R Z973 u18 18) u28 28),(R u44 Z2226 44),(R u121 Z2933 121),Z3900⟩,⟨(R (R (R Z1423 u84 84) u90 90) u96 96),(R Z2378 u112 112),Z3198,Z4023⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4163,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1778,(R u114 Z2685 114),Z3505⟩,⟨(R u6 Z651 6),Z2034,Z2836,Z3789⟩,⟨(R u7 Z1113 7),(R u44 Z2247 44),(R u121 Z3037 121),Z3943⟩,⟨(R u26 Z1488 26),Z2420,Z3239,(R Z4045 u84 84)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1852,(R Z2747 u113 113),Z3572⟩,⟨(R u7 Z694 7),(R u57 Z2083 57),Z2859,Z3833⟩,⟨(R u32 Z1168 32),Z2320,(R Z3104 u108 108),(R Z3981 u84 84)⟩,⟨(R u32 Z1536 32),(R u48 Z2444 48),Z3295,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4087,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1541 32),(R u57 Z2502 57),(R (R Z3316 u96 96) u112 112)⟩,⟨Z486,(R Z1874 u5 5),Z2753,Z3579⟩,⟨(R u7 Z704 7),Z2117,(R Z2881 u64 64),Z3841⟩,⟨(R u32 Z1181 32),Z2327,(R u57 Z3112 57),Z3988⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4119,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1585 u96 96),(R Z2618 u59 59),Z3351⟩,⟨Z565,(R u70 Z1941 70),Z2787,Z3653⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z2196 u59 59),Z2910,Z3878⟩,⟨(R (R Z1345 u28 28) u59 59),Z2348,(R u121 Z3149 121),Z4010⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4139,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u114 Z1733 114),Z2664,Z3415⟩,⟨Z622,(R u71 Z1994 71),Z2817,Z3735⟩,⟨Z1013,(R u44 Z2232 44),(R u121 Z2973 121),Z3915⟩,⟨Z1453,(R u48 Z2384 48),Z3207,Z4030⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1798 u67 67) u97 97),Z2701,Z3515⟩,⟨(R u70 Z668 70),(R Z2061 u112 112),Z2841,Z3806⟩,⟨(R u7 Z1124 7),Z2299,Z3052,Z3957⟩,⟨(R u32 (R u26 Z1494 26) 32),Z2427,Z3246,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4103,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1552,(R u114 (R u82 Z2582 82) 114),Z3320⟩,⟨Z498,(R (R Z1900 u69 69) u97 97),Z2761,Z3596⟩,⟨(R u71 Z720 71),Z2148,Z2886,Z3860⟩,⟨(R u57 (R u26 Z1226 26) 57),(R u48 Z2331 48),(R u57 Z3122 57),Z3994⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4123,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2641 u113 113),Z3375⟩,⟨(R Z577 u108 108),(R u70 Z1950 70),(R u114 Z2796 114),Z3689⟩,⟨Z903,(R Z2218 u108 108),(R u57 Z2925 57),Z3882⟩,⟨Z1354,Z2362,Z3178,Z4014⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4156,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1749,(R u114 Z2674 114),Z3427⟩,⟨Z633,(R u71 Z2002 71),Z2821,Z3756⟩,⟨(R u6 Z1065 6),(R u44 Z2237 44),(R u121 Z2978 121),Z3927⟩,⟨(R Z1477 u89 89),(R u48 Z2390 48),Z3231,(R Z4036 u84 84)⟩⟩,⟨⟨Z428,Z1835,Z2721,Z3531⟩,⟨(R u70 Z676 70),(R u57 Z2070 57),Z2846,Z3825⟩,⟨(R u7 Z1130 7),Z2305,Z3091,Z3969⟩,⟨(R u26 Z1500 26),(R Z2432 u112 112),Z3259,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4109,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1572,(R u114 (R Z2588 u113 113) 114),Z3325⟩,⟨Z510,(R u6 Z1912 6),(R Z2776 u50 50),Z3615⟩,⟨(R u71 Z727 71),(R Z2165 u108 108),Z2896,Z3865⟩,⟨(R (R (R u26 Z1292 26) u28 28) u58 58),Z2335,(R u121 Z3132 121),Z3998⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4129,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u1 Z1655 1),(R (R Z2646 u83 83) u113 113),Z3382⟩,⟨Z590,(R u7 Z1967 7),Z2808,Z3713⟩,⟨(R Z919 u17 17),Z2222,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3886⟩,⟨(R (R Z1374 u83 83) u89 89),Z2374,(R Z3182 u64 64),Z4020⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4160,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1763,Z2679,Z3446⟩,⟨(R u6 Z642 6),(R u48 Z2019 48),Z2833,Z3784⟩,⟨(R u6 Z1077 6),(R u48 (R u44 Z2241 44) 48),(R u121 Z3028 121),Z3935⟩,⟨(R u32 (R u26 Z1482 26) 32),Z2398,(R Z3235 u64 64),(R Z4042 u84 84)⟩⟩,⟨⟨(R u26 Z440 26),(R Z1849 u108 108),Z2725,Z3568⟩,⟨Z686,(R u57 Z2078 57),Z2855,Z3829⟩,⟨(R (R Z1158 u83 83) u85 85),Z2313,(R Z3101 u108 108),Z3977⟩,⟨(R (R (R Z1533 u86 86) u90 90) u96 96),(R u48 Z2439 48),Z3263,Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4113,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,Z1578,Z2607,Z3335⟩,⟨(R (R Z526 u67 67) u73 73),(R u6 Z1925 6),Z2781,Z3620⟩,⟨Z735,(R Z2169 u108 108),Z2906,Z3874⟩,⟨Z1322,(R u48 Z2342 48),(R u121 Z3142 121),Z4006⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4135,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1698,Z2654,Z3388⟩,⟨(R Z602 u5 5),(R u7 Z1978 7),Z2812,Z3721⟩,⟨(R Z974 u18 18),(R u48 (R u44 Z2228 44) 48),(R u121 Z2935 121),Z3903⟩,⟨(R (R (R Z1427 u84 84) u90 90) u96 96),(R Z2379 u112 112),Z3200,Z4026⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4164,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1780,(R u114 Z2687 114),Z3508⟩,⟨Z656,Z2038,Z2837,Z3791⟩,⟨(R u7 Z1116 7),Z2276,(R u121 Z3038 121),(R Z3945 u84 84)⟩,⟨Z1490,Z2421,Z3240,(R Z4046 u84 84)⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z1860,(R (R Z2748 u85 85) u113 113),Z3574⟩,⟨(R u7 Z695 7),(R u121 Z2093 121),Z2863,Z3835⟩,⟨(R u32 Z1172 32),Z2323,Z3105,(R Z3982 u84 84)⟩,⟨(R u32 Z1537 32),(R u48 (R u44 Z2448 44) 48),Z3301,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4088,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u32 Z1543 32),(R u57 Z2505 57),Z3317⟩,⟨Z490,Z1880,Z2755,Z3589⟩,⟨(R u7 Z706 7),Z2124,(R Z2883 u64 64),Z3854⟩,⟨(R (R (R Z1210 u84 84) u86 86) u96 96),Z2328,(R u57 Z3116 57),Z3991⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4120,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1589 32),(R Z2619 u59 59),Z3352⟩,⟨Z567,(R u70 Z1944 70),(R u114 Z2790 114),Z3661⟩,⟨(R u48 (R u32 Z758 32) 48),Z2214,Z2911,Z3879⟩,⟨(R (R Z1346 u28 28) u59 59),Z2354,(R u121 Z3150 121),Z4011⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4153,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u114 Z1736 114),Z2665,Z3422⟩,⟨(R (R Z627 u69 69) u73 73),(R u71 Z1997 71),Z2818,Z3737⟩,⟨Z1019,(R u48 (R u44 Z2234 44) 48),(R u121 (R u114 Z2974 114) 121),Z3917⟩,⟨Z1457,(R u48 Z2385 48),Z3209,Z4031⟩⟩,⟨⟨(R u1 Z385 1),Z1799,Z2702,Z3517⟩,⟨(R u70 Z670 70),(R Z2062 u112 112),Z2843,Z3816⟩,⟨(R u7 Z1126 7),Z2301,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3959⟩,⟨(R u32 Z1496 32),(R Z2429 u112 112),Z3247,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4104,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1553,(R u114 (R u82 Z2583 82) 114),Z3321⟩,⟨Z500,(R (R Z1901 u69 69) u97 97),Z2762,Z3611⟩,⟨(R u71 Z721 71),Z2152,Z2887,Z3861⟩,⟨(R u57 Z1229 57),(R u48 Z2332 48),(R u57 Z3123 57),Z3995⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),Z4126,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2642 u83 83) u113 113),Z3376⟩,⟨(R Z578 u108 108),(R u70 Z1951 70),(R Z2803 u86 86),Z3690⟩,⟨Z905,(R Z2219 u108 108),(R u57 Z2926 57),Z3883⟩,⟨(R (R Z1370 u83 83) u89 89),Z2363,(R (R Z3179 u58 58) u64 64),(R Z4015 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4157,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1752,(R u114 Z2675 114),Z3441⟩,⟨(R u6 Z635 6),(R u71 Z2003 71),Z2823,Z3758⟩,⟨(R u6 Z1067 6),(R u44 Z2238 44),(R u121 (R u114 Z2980 114) 121),Z3929⟩,⟨(R (R Z1479 u85 85) u89 89),(R u48 Z2392 48),(R (R Z3232 u59 59) u64 64),(R Z4037 u84 84)⟩⟩,⟨⟨(R u26 Z431 26),(R Z1846 u108 108),Z2722,Z3563⟩,⟨(R u70 Z677 70),(R u57 Z2072 57),Z2847,Z3826⟩,⟨(R u71 Z1144 71),Z2306,Z3096,Z3971⟩,⟨Z1517,(R Z2433 u112 112),Z3260,Z4073⟩⟩⟩,⟨⟨⟨⟨Z141,Z4110,Z141,Z141⟩,Z1573,Z2594,Z3328⟩,⟨Z519,(R u6 Z1915 6),(R Z2778 u50 50),Z3616⟩,⟨(R u71 Z729 71),(R Z2166 u108 108),Z2899,Z3866⟩,⟨(R (R (R u26 (R Z1293 u18 18) 26) u28 28) u58 58),Z2337,(R u121 Z3136 121),Z4003⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4130,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u1 Z1659 1),Z2647,Z3384⟩,⟨Z596,(R u7 Z1968 7),Z2809,Z3716⟩,⟨Z958,(R u48 (R u44 Z2224 44) 48),(R u121 Z2930 121),Z3895⟩,⟨Z1411,(R Z2376 u112 112),(R (R Z3184 u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4161,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1768,Z2681,Z3458⟩,⟨(R u6 Z647 6),(R u48 Z2025 48),Z2834,Z3786⟩,⟨(R Z1079 u18 18),(R u48 (R u44 Z2242 44) 48),(R u121 Z3029 121),Z3937⟩,⟨(R u32 Z1485 32),Z2399,(R (R Z3236 u59 59) u64 64),(R Z4043 u84 84)⟩⟩,⟨⟨Z443,(R Z1850 u108 108),Z2726,Z3569⟩,⟨(R u7 Z688 7),(R u57 Z2080 57),Z2856,Z3830⟩,⟨Z1163,Z2315,(R Z3102 u108 108),Z3979⟩,⟨Z1534,(R u48 (R u44 Z2440 44) 48),Z3291,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4114,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,Z1579,Z2610,Z3337⟩,⟨Z527,(R u70 Z1935 70),Z2782,Z3627⟩,⟨Z739,Z2170,Z2907,Z3875⟩,⟨Z1336,(R u48 Z2343 48),(R u121 Z3143 121),Z4007⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4136,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1716 u50 50),Z2655,Z3390⟩,⟨Z609,(R u71 Z1988 71),Z2813,Z3722⟩,⟨(R (R Z975 u18 18) u28 28),(R u48 (R u44 Z2229 44) 48),(R u121 Z2937 121),(R Z3905 u84 84)⟩,⟨Z1428,(R Z2381 u112 112),Z3204,Z4027⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4165,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1789,Z2690,Z3509⟩,⟨(R u70 Z661 70),Z2040,Z2838,Z3792⟩,⟨(R u7 Z1118 7),Z2291,(R u121 Z3039 121),Z3949⟩,⟨Z1491,Z2422,Z3242,(R Z4047 u84 84)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1864,(R (R Z2749 u85 85) u113 113),Z3575⟩,⟨(R u7 Z697 7),(R u121 Z2096 121),Z2866,Z3837⟩,⟨(R u32 Z1174 32),Z2324,(R u57 Z3106 57),Z3985⟩,⟨(R u32 Z1538 32),(R u48 Z2450 48),(R (R Z3313 u96 96) u112 112),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4089,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1544 32),(R u114 Z2579 114),Z3318⟩,⟨Z493,Z1886,Z2756,Z3591⟩,⟨(R u71 Z714 71),(R u44 Z2132 44),(R Z2884 u64 64),Z3858⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2329,(R u57 Z3117 57),Z3992⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4121,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2620 u59 59),Z3372⟩,⟨Z574,(R u70 Z1947 70),(R u114 Z2791 114),Z3665⟩,⟨(R (R Z789 u96 96) u112 112),Z2215,(R u57 Z2923 57),Z3880⟩,⟨(R (R Z1347 u28 28) u59 59),Z2360,Z3155,Z4012⟩⟩,⟨⟨⟨Z315,Z4154,Z315,Z315⟩,(R (R Z1741 u66 66) u97 97),Z2666,Z3424⟩,⟨(R (R Z628 u69 69) u73 73),(R u71 Z1999 71),Z2819,Z3739⟩,⟨(R (R Z1025 u5 5) u17 17),(R u48 (R u44 Z2235 44) 48),(R u121 Z2975 121),Z3919⟩,⟨(R (R Z1475 u85 85) u89 89),(R u48 Z2386 48),Z3210,(R Z4033 u84 84)⟩⟩,⟨⟨Z421,(R u44 Z1808 44),Z2704,Z3521⟩,⟨(R u70 Z673 70),Z2064,Z2844,Z3817⟩,⟨(R u7 Z1127 7),Z2302,Z3085,Z3961⟩,⟨(R u32 Z1497 32),(R Z2430 u112 112),Z3257,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4107,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1560,(R u114 (R u82 Z2586 82) 114),Z3322⟩,⟨Z506,(R (R Z1904 u69 69) u97 97),Z2767,Z3613⟩,⟨(R u71 Z723 71),Z2163,Z2888,Z3862⟩,⟨(R u57 Z1232 57),(R u48 Z2333 48),(R u57 Z3124 57),Z3996⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4127,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u1 Z1647 1),(R (R Z2643 u83 83) u113 113),Z3378⟩,⟨(R Z579 u108 108),Z1952,Z2806,Z3707⟩,⟨Z907,(R Z2220 u108 108),(R u57 Z2927 57),Z3884⟩,⟨(R Z1371 u89 89),Z2365,(R (R Z3180 u58 58) u64 64),Z4017⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1754,(R u114 Z2676 114),Z3443⟩,⟨(R u6 Z638 6),(R u71 Z2004 71),Z2824,Z3762⟩,⟨(R u6 Z1071 6),(R u44 Z2239 44),(R u121 Z3026 121),Z3931⟩,⟨(R (R Z1480 u85 85) u89 89),Z2394,(R (R Z3233 u59 59) u64 64),(R Z4038 u84 84)⟩⟩,⟨⟨(R u26 Z433 26),(R Z1847 u108 108),Z2723,Z3564⟩,⟨(R u70 Z679 70),(R u57 Z2074 57),Z2849,Z3827⟩,⟨(R u71 Z1146 71),Z2309,(R Z3099 u108 108),Z3973⟩,⟨(R (R (R Z1528 u86 86) u90 90) u96 96),(R u48 (R u44 Z2436 44) 48),Z3261,Z4074⟩⟩⟩,⟨⟨⟨⟨Z161,Z4111,Z161,Z161⟩,Z1575,Z2598,Z3331⟩,⟨(R (R Z521 u67 67) u73 73),(R u6 Z1918 6),(R Z2779 u50 50),Z3617⟩,⟨(R u71 Z730 71),(R Z2167 u108 108),Z2902,Z3868⟩,⟨(R (R u26 (R Z1294 u18 18) 26) u58 58),Z2339,(R u121 Z3137 121),Z4004⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4131,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1661,Z2652,Z3385⟩,⟨Z599,(R u7 Z1974 7),Z2810,Z3718⟩,⟨(R (R Z972 u18 18) u28 28),(R u44 Z2225 44),(R u121 Z2931 121),Z3899⟩,⟨(R (R (R Z1422 u84 84) u90 90) u96 96),(R Z2377 u112 112),Z3187,Z4022⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4162,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1777,(R u114 Z2684 114),Z3501⟩,⟨(R u6 Z648 6),(R u48 Z2028 48),Z2835,Z3787⟩,⟨Z1110,(R u44 Z2243 44),(R u121 Z3036 121),Z3940⟩,⟨(R u26 Z1487 26),Z2419,(R Z3237 u59 59),(R Z4044 u84 84)⟩⟩,⟨⟨Z460,(R Z1851 u108 108),Z2729,Z3570⟩,⟨(R u7 Z691 7),(R u57 Z2081 57),Z2857,Z3832⟩,⟨Z1167,Z2317,(R Z3103 u108 108),Z3980⟩,⟨(R u32 Z1535 32),(R u48 (R u44 Z2442 44) 48),Z3292,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u6 Z255 6),Z4117,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1581 u96 96),(R Z2615 u59 59),Z3339⟩,⟨(R u44 Z534 44),(R u70 Z1938 70),(R u114 Z2784 114),Z3632⟩,⟨(R u32 Z745 32),(R u44 Z2174 44),Z2908,Z3876⟩,⟨Z1339,(R u48 Z2345 48),(R u121 Z3144 121),Z4008⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4137,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1730,Z2656,Z3412⟩,⟨Z610,(R u71 Z1991 71),Z2814,Z3725⟩,⟨(R Z976 u28 28),(R u48 (R u44 Z2230 44) 48),(R u121 Z2940 121),Z3909⟩,⟨Z1450,Z2382,Z3205,Z4028⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4166,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1794 u67 67) u97 97),(R Z2698 u84 84),Z3510⟩,⟨(R u70 Z664 70),Z2049,Z2839,Z3803⟩,⟨(R u7 Z1120 7),Z2294,(R u121 Z3040 121),Z3951⟩,⟨(R u32 (R u26 Z1492 26) 32),Z2424,Z3244,Z4063⟩⟩,⟨⟨Z474,Z1866,(R (R Z2751 u85 85) u113 113),Z3577⟩,⟨(R u7 Z701 7),(R u121 Z2102 121),Z2869,Z3839⟩,⟨Z1176,Z2325,(R u57 Z3110 57),Z3986⟩,⟨(R u32 Z1539 32),(R (R u48 Z2459 48) u64 64),(R (R Z3314 u96 96) u112 112),Z4085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314365 ok2314365)
