import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2457700 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424547) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 138550679928886) (lf 31338833174565) (lf 31338833174565)) (lf 125907571876035) (lf 61029942616103)) (node (node (lf 1433759) (lf 3473749) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 7315497029) (lf 1941613)) (node (node (lf 32437673631771) (lf 3539327) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119913) (lf 1622166) (lf 1153052362330144944)) (node (node (lf 15100813471) (lf 12214255633) (lf 15100813471) (lf 15100813471)) (lf 34638576148511) (lf 15101321435) (lf 140203706269886))) (node (node (node (lf 73733) (lf 3260715) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 13893181639) (lf 57731273498697)) (node (node (lf 5570224147) (lf 3457381) (lf 5570224147) (lf 5570224147)) (lf 1450159) (lf 7449747535) (lf 16980484325)) (node (node (lf 120409073868947) (lf 15033171973) (lf 120409073868947) (lf 120409073868947)) (lf 12416524441) (lf 52232909905995) (lf 1876149)) (node (node (lf 1351717) (lf 16912449553) (lf 1351717) (lf 1351717)) (lf 17114325151) (lf 9371954918371161129118) (lf 17249050849))) (node (node (node (lf 40134926082057) (lf 3178809) (lf 40134926082057) (lf 40134926082057)) (node (lf 837765199746654370) (lf 126459138850916) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595131529) (lf 136904835915977)) (node (node (lf 99516339658901) (lf 3342701) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782372) (lf 16040845519) (lf 17114718443)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 1810525) (lf 8255266907)) (node (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (lf 17248542881) (lf 1153045214430625952) (lf 3416479))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 120410416455883) (lf 59930565173323)) (node (node (lf 12282224791) (lf 3539321) (lf 12282224791) (lf 12282224791)) (lf 11437260579116744491030) (lf 679955) (lf 16040960177)) (node (node (lf 10805829783) (lf 15435874311) (lf 10805829783) (lf 10805829783)) (lf 12685107381) (lf 139103322218715) (lf 1153060608667254972)) (node (node (lf 96218610196643) (lf 119858847760436) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 59930162274341) (lf 3211535)))) (node (node (node (node (lf 548899) (lf 3227941) (lf 548899) (lf 548899)) (node (lf 89464347826474012186542088) (lf 123157785346106) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412634141899923931268) (lf 13208364209916567142438)) (node (node (lf 139273) (lf 3440987) (lf 139273) (lf 139273)) (lf 12819226795) (lf 14832738507) (lf 68726792478797)) (node (node (lf 50031738707987) (lf 10200743941) (lf 50031738707987) (lf 50031738707987)) (lf 12416639157) (lf 991329) (lf 1153051262549885104)) (node (node (lf 8264866511433774596240) (lf 13422960712) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672815) (lf 15101321423) (lf 70927023808609))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (node (lf 58827831861283) (lf 125358956118106) (lf 58827831861283) (lf 58827831861283)) (lf 15503777987) (lf 57731273269289)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (lf 1450153) (lf 6375989319) (lf 16980484269)) (node (node (lf 2214830107) (lf 15435874309) (lf 2214830107) (lf 2214830107)) (lf 9150418326558640242840) (lf 104576584825608357357895706) (lf 8658034745)) (node (node (lf 29140078370853) (lf 92369177608216) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 123710025212113) (lf 2105593))) (node (node (node (lf 6198790635083801870468) (lf 3391803) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094009387) (lf 139653278580836) (lf 4094009387) (lf 4094009387)) (lf 1044945627757707400) (lf 15638241481)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 11363464596172608667668) (lf 12396644407632502292496) (lf 16040911055)) (node (node (lf 14832345237) (lf 12080701492) (lf 14832345237) (lf 14832345237)) (lf 103366643761306) (lf 8389369947) (lf 70926889607277)) (node (node (lf 8412526040113556504708) (lf 109962437656616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248526513) (lf 6778806307) (lf 3547567))) (node (node (node (lf 647185) (lf 3227975) (lf 647185) (lf 647185)) (lf 15906218149) (lf 129207314784459) (lf 58830516477995)) (node (node (lf 84122774184073) (lf 3391869) (lf 84122774184073) (lf 84122774184073)) (lf 104465954168982) (lf 679957) (lf 17248936145)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 139103322218701) (lf 69826438225983)) (node (node (lf 127005338443943) (lf 128654940913716) (lf 127005338443943) (lf 127005338443943)) (lf 97322144410151951708749891) (lf 13134568224772871192612) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 136351925076026) (lf 101716168335525) (lf 101716168335525)) (lf 1630279) (lf 131407143297191)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 15906513101) (lf 13429720636300764741676)) (node (node (lf 102815008792731) (lf 12080021509) (lf 102815008792731) (lf 102815008792731)) (lf 12416639129) (lf 991257) (lf 811059)) (node (node (lf 6644080675) (lf 15033573472) (lf 6644080675) (lf 6644080675)) (lf 12819325111) (lf 140202833862815) (lf 141304359002337))) (node (node (node (lf 73735) (lf 3473717) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 138553095848026) (lf 129204361732267) (lf 129204361732267)) (lf 7047028807) (lf 66527500509225)) (node (node (lf 3556941843) (lf 3228009) (lf 3556941843) (lf 3556941843)) (lf 3557187603) (lf 14027448519) (lf 61030076833871)) (node (node (lf 4093911069) (lf 16643981317) (lf 4093911069) (lf 4093911069)) (lf 94905178124558541550665770) (lf 122610379350171) (lf 140754200363192)) (node (node (lf 88255274378863047984037892) (lf 109961363914776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371806279240076607646) (lf 123710025113761) (lf 3187075))) (node (node (node (lf 368657) (lf 3522875) (lf 368657) (lf 368657)) (node (lf 7315267629) (lf 139653412798566) (lf 7315267629) (lf 7315267629)) (lf 58829174317131) (lf 16712016073)) (node (node (lf 87421443301523) (lf 3506547) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 15101206735) (lf 131407411994831)) (node (node (lf 6375612447) (lf 12483354682) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 6510321741) (lf 14020102025499227553852)) (node (node (lf 56627600613411) (lf 126455112319016) (lf 56627600613411) (lf 56627600613411)) (lf 1153025970829459632) (lf 7181459523) (lf 3227913))) (node (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (lf 7449485359) (lf 129207314768067) (lf 131407546245323)) (node (node (lf 88520954912905) (lf 3506557) (lf 88520954912905) (lf 88520954912905)) (lf 1515577) (lf 761925) (lf 15906709681)) (node (node (lf 14966841503) (lf 17046683655) (lf 14966841503) (lf 14966841503)) (lf 12685058221) (lf 1135030266232406172) (lf 14093889002892771967038)) (node (node (lf 127005875298467) (lf 102266795671606) (lf 127005875298467) (lf 127005875298467)) (lf 111063963566275) (lf 15638241445) (lf 3277079)))) (node (node (node (node (lf 1335443) (lf 3522857) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 123158724870216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12027628456416746422278) (lf 127558852591782)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (lf 11879702701) (lf 8707854109071898132676) (lf 15906726093)) (node (node (lf 120409073885339) (lf 12483338298) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 8120770585) (lf 2040037)) (node (node (lf 11208532131) (lf 15436226662) (lf 11208532131) (lf 11208532131)) (lf 12819292335) (lf 140202699612367) (lf 17249067257))) (node (node (node (lf 1122439) (lf 3408183) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 128657893703776) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147973) (lf 128108608659625)) (node (node (lf 83417800140907063963435012) (lf 3457387) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840803) (lf 14966972619) (lf 69826438291535)) (node (node (lf 10805813403) (lf 17046683653) (lf 10805813403) (lf 10805813403)) (lf 94905178124557991190806554) (lf 999920078253801626) (lf 8389615675)) (node (node (lf 99517413499043) (lf 126454038577176) (lf 99517413499043) (lf 99517413499043)) (lf 12819308705) (lf 1013431976714698912) (lf 3260675))) (node (node (node (lf 1417361) (lf 3162431) (lf 1417361) (lf 1417361)) (node (lf 11879686315) (lf 138555109113976) (lf 11879686315) (lf 11879686315)) (lf 12175256455500821782594) (lf 9150634525732254580904)) (node (node (lf 10671562903) (lf 3408249) (lf 10671562903) (lf 10671562903)) (lf 11437260579666835947558) (lf 15101206729) (lf 9372022478413690945710)) (node (node (lf 4228112407) (lf 15033171975) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 68725987057693) (lf 17249050845)) (node (node (lf 56628540203047) (lf 139649252048936) (lf 56628540203047) (lf 56628540203047)) (lf 1153024871049330848) (lf 59930162520101) (lf 3260685))) (node (node (node (lf 1695889) (lf 3211601) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 5436448843) (lf 130857723322538)) (node (node (lf 828746454143238280) (lf 3408255) (lf 828746454143238280) (lf 828746454143238280)) (lf 31339772715033) (lf 1531274456344330260) (lf 17248886993)) (node (node (lf 10805829789) (lf 11274616849) (lf 10805829789) (lf 10805829789)) (lf 16980091037) (lf 69825498701855) (lf 140754603065566)) (node (node (lf 8486322021408760414342) (lf 125356540198966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55530505183301) (lf 130307497435301) (lf 3277083))))) (node (node (node (node (node (lf 155655) (lf 3457315) (lf 155655) (lf 155655)) (node (lf 89462576903014139050622984) (lf 139650191573046) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907840311491) (lf 13208364209916567371846)) (node (node (lf 1695903) (lf 3490133) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 7315628109) (lf 68726792478821)) (node (node (lf 32437539397651) (lf 3178881) (lf 32437539397651) (lf 32437539397651)) (lf 66524279119897) (lf 14899789974) (lf 1071986469257216176)) (node (node (lf 10805813401) (lf 12215001142) (lf 10805813401) (lf 10805813401)) (lf 69823216705591) (lf 123710025195727) (lf 2105473))) (node (node (node (lf 172037) (lf 3309867) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 138551887888456) (lf 58827831877675) (lf 58827831877675)) (lf 127007486189767) (lf 57731273498665)) (node (node (lf 3422773267) (lf 3506533) (lf 3422773267) (lf 3422773267)) (lf 11879686313) (lf 5302214727) (lf 15906676941)) (node (node (lf 837756402579759250) (lf 15033475168) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622825) (lf 52232909905947) (lf 138555109966004)) (node (node (lf 29139809902627) (lf 16912621692) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309487) (lf 1843297) (lf 2105597))) (node (node (node (lf 79790579942186610048679940) (lf 3211577) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053937981860438178) (lf 128658162139236) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1044949476249747652) (lf 136904835915945)) (node (node (lf 702645114753925252) (lf 3285391) (lf 702645114753925252) (lf 702645114753925252)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 16040943823)) (node (node (lf 12684894365) (lf 11274616839) (lf 12684894365) (lf 12684894365)) (lf 104466222637226) (lf 6510321755) (lf 8255266875)) (node (node (lf 6641602578041397330052) (lf 98967321215016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685090993) (lf 6913040483) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 3391811) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 129206509478091) (lf 59930565173291)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107859607) (lf 6107586627) (lf 17248936169)) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (lf 12685107373) (lf 123709890977949) (lf 2089087)) (node (node (lf 100616656707747) (lf 123157382692916) (lf 100616656707747) (lf 100616656707747)) (lf 5570617411) (lf 13134568226422340206660) (lf 3244303)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582280) (lf 125356808634426) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1026930679425286276) (lf 13208364209366475784230)) (node (node (lf 270353) (lf 3490139) (lf 270353) (lf 270353)) (lf 16040452267) (lf 15906480331) (lf 68726792478765)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 794649) (lf 1007699)) (node (node (lf 1335331) (lf 14630469649) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 17114603743) (lf 70926889590881))) (node (node (node (lf 1220741) (lf 3375413) (lf 1220741) (lf 1220741)) (node (lf 10994520702001000833058) (lf 126458467762266) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15503843527) (lf 66527500738633)) (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 1946378261) (lf 15436128358) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 104576584816600607743361050) (lf 1693423836756508728)) (node (node (lf 55528357437477) (lf 98966247473176) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 141302345490653) (lf 17249018081))) (node (node (node (lf 7379382255801213173892) (lf 3440955) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315234859) (lf 128658296356966) (lf 7315234859) (lf 7315234859)) (lf 1044949476249747592) (lf 15638241449)) (node (node (lf 30238247673875) (lf 3391859) (lf 30238247673875) (lf 30238247673875)) (lf 12416622757) (lf 14027448525) (lf 16040911023)) (node (node (lf 14832607389) (lf 12214255623) (lf 14832607389) (lf 14832607389)) (lf 104466155389082) (lf 6241869853) (lf 70926889492573)) (node (node (lf 8412526040113757855876) (lf 119858042454056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17248526497) (lf 7181492323) (lf 3383707))) (node (node (node (lf 253959) (lf 3342663) (lf 253959) (lf 253959)) (lf 15906349229) (lf 120410416439491) (lf 109412288176133265261609034)) (node (node (lf 88520954929289) (lf 3416479) (lf 88520954929289) (lf 88520954929289)) (lf 101167352037526) (lf 6241804357) (lf 16040730801)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 139103322218653) (lf 14093889002893577404510)) (node (node (lf 127005875314855) (lf 136351522422836) (lf 127005875314855) (lf 127005875314855)) (lf 13356277955) (lf 13134568226422339960868) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 138550948364346) (lf 128104447402121) (lf 128104447402121)) (lf 56629748359235) (lf 130857454854342)) (node (node (lf 1319057) (lf 3342687) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 14832738501) (lf 13429788191944845393964)) (node (node (lf 120407194837147) (lf 12080685108) (lf 120407194837147) (lf 120407194837147)) (lf 16711622839) (lf 8120967241) (lf 679987)) (node (node (lf 2886000675) (lf 15301640209) (lf 2886000675) (lf 2886000675)) (lf 12819325103) (lf 14967070927) (lf 17249067261))) (node (node (node (lf 188423) (lf 3506485) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 139652607492186) (lf 102815948431523) (lf 102815948431523)) (lf 4899528713) (lf 13282196222757233557544)) (node (node (lf 29139004497941) (lf 3359083) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 14966989007) (lf 61030076833839)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665754) (lf 121510733373595) (lf 8523849851)) (node (node (lf 95119098552483) (lf 119856968712216) (lf 95119098552483) (lf 95119098552483)) (lf 12819341489) (lf 141302345490593) (lf 3195139))) (node (node (node (lf 630801) (lf 3178813) (lf 630801) (lf 630801)) (node (lf 4094009381) (lf 136355146301546) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 16712016041)) (node (node (lf 100615582834835) (lf 3539315) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 123709085556937) (lf 131407411994799)) (node (node (lf 2080595991) (lf 13422362631) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 8389402717) (lf 14020102025499227422780)) (node (node (lf 56628003282983) (lf 128654135607336) (lf 56628003282983) (lf 56628003282983)) (lf 1153025970829459616) (lf 7181459491) (lf 3178765))) (node (node (node (lf 9961593105864873607174) (lf 3244363) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154468903) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 6789122479188201341064) (lf 3539325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813353) (lf 761877) (lf 17248919761)) (node (node (lf 8191210140627843104918) (lf 17046757502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685058205) (lf 1826911) (lf 14093884496544365527102)) (node (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 128108474179749) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 125357748158536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 113812943986883) (lf 130857387475110)) (node (node (lf 1543675923) (lf 3375461) (lf 1543675923) (lf 1543675923)) (lf 11879702701) (lf 1695823) (lf 15906726061)) (node (node (lf 102815008776339) (lf 13422362629) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 1794139) (lf 2039989)) (node (node (lf 11476967587) (lf 15704342545) (lf 11476967587) (lf 11476967587)) (lf 12819292319) (lf 140202699612319) (lf 17249067233))) (node (node (node (lf 1237127) (lf 3424567) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 136354475212896) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614601) (lf 16712016103)) (node (node (lf 86321931657363) (lf 3539307) (lf 86321931657363) (lf 86321931657363)) (lf 3959840787) (lf 16040714443) (lf 69826438291503)) (node (node (lf 10537361557) (lf 17046741118) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 122060556427418) (lf 8523833451)) (node (node (lf 125906229436579) (lf 128653061865496) (lf 125906229436579) (lf 125906229436579)) (lf 17248542905) (lf 1153045214564941984) (lf 3293443))) (node (node (node (lf 1679505) (lf 3277119) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (lf 12175328513094859710530) (lf 1925227)) (node (node (lf 12282175639) (lf 3424633) (lf 12282175639) (lf 12282175639)) (lf 11437260579666835947542) (lf 8265082710607389065360) (lf 16040960233)) (node (node (lf 6375596055) (lf 15033491552) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 8389369933) (lf 16980484317)) (node (node (lf 88858040197222780681601030) (lf 100067638165556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1597507) (lf 55531981545509) (lf 3293453))) (node (node (node (lf 1302663) (lf 3375445) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 828750302635278472) (lf 3441023) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524279136297) (lf 14966907031) (lf 17248886961)) (node (node (lf 123705863954589) (lf 11275477032) (lf 123705863954589) (lf 123705863954589)) (lf 9298010295745849426076) (lf 69825364451407) (lf 140754603065534)) (node (node (lf 8486322024707362447494) (lf 126456051843126) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6778593349) (lf 1062977070777794724) (lf 3178785))))) (node (node (node (node (node (lf 286727) (lf 3522851) (lf 286727) (lf 286727)) (node (lf 89464347826477860678582308) (lf 109963645616186) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907840344261) (lf 13208364209916567371814)) (node (node (lf 1695919) (lf 3359067) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 14027432139) (lf 59930565189709)) (node (node (lf 50031738724379) (lf 3211649) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 14899789974) (lf 1153052362329948336)) (node (node (lf 15100813469) (lf 12482723857) (lf 15100813469) (lf 15100813469)) (lf 69823216705583) (lf 140202833862875) (lf 70927023841401))) (node (node (node (lf 303109) (lf 3178801) (lf 303109) (lf 303109)) (node (lf 58827026554915) (lf 139651399532616) (lf 58827026554915) (lf 58827026554915)) (lf 15503794375) (lf 66527500755017)) (node (node (lf 5570256915) (lf 3539301) (lf 5570256915) (lf 5570256915)) (lf 11879686313) (lf 6375989323) (lf 15906676909)) (node (node (lf 981871590655615122) (lf 15301640197) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622809) (lf 104576584825608357357961290) (lf 2039929)) (node (node (lf 55528088969251) (lf 17046683665) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309471) (lf 8657838175) (lf 17249050849))) (node (node (node (lf 79791760533807327459983364) (lf 3277113) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (lf 936859236700815496) (lf 128108608430249)) (node (node (lf 810733704834072708) (lf 3309935) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363446580124630417428) (lf 1712209) (lf 16040943791)) (node (node (lf 14832378013) (lf 11275395112) (lf 14832378013) (lf 14832378013)) (lf 104466222637210) (lf 68725987057755) (lf 8255135803)) (node (node (lf 8412490009117514285188) (lf 100066832859176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685090977) (lf 7181475939) (lf 3482023))) (node (node (node (lf 253969) (lf 3162439) (lf 253969) (lf 253969)) (lf 15906250925) (lf 120410282221763) (lf 61030076801099)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 6107586579) (lf 16040927441)) (node (node (lf 14966595743) (lf 15704342535) (lf 14966595743) (lf 14966595743)) (lf 12685107357) (lf 139103053766861) (lf 70927023726655)) (node (node (lf 127004935774371) (lf 125356405981236) (lf 127004935774371) (lf 127004935774371)) (lf 5570650179) (lf 13134568226422340206628) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 126456320278586) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1026932878448541828) (lf 131407277777095)) (node (node (lf 401425) (lf 3211615) (lf 401425) (lf 401425)) (lf 12819226791) (lf 14027432133) (lf 68726792429645)) (node (node (lf 10404368998033204142098) (lf 11274616837) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 991305) (lf 1007667)) (node (node (lf 2617548835) (lf 14630920282) (lf 2617548835) (lf 2617548835)) (lf 11732412989545260630046) (lf 15101321375) (lf 1729453183732744288))) (node (node (node (lf 1351813) (lf 3391797) (lf 1351813) (lf 1351813)) (node (lf 10994736874783114616866) (lf 128657491050586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486430125394151096454) (lf 66527500738601)) (node (node (lf 84672462880915) (lf 3457383) (lf 84672462880915) (lf 84672462880915)) (lf 3959857203) (lf 7449862223) (lf 1957999)) (node (node (lf 4093878299) (lf 15704342533) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 104576584825607806998102042) (lf 17249018041)) (node (node (lf 55528894308389) (lf 100065759117336) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 123710025212065) (lf 2105569))) (node (node (node (lf 7379454313395251101828) (lf 3473723) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 136354877866086) (lf 3288703013) (lf 3288703013)) (lf 1044949476249731208) (lf 136904835899561)) (node (node (lf 30238650343447) (lf 3424627) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 123709085573321) (lf 17114718415)) (node (node (lf 1302559) (lf 12214919222) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 68725718605901) (lf 70926889492541)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (lf 12416589985) (lf 6913024067) (lf 3178761))) (node (node (node (lf 385031) (lf 3424585) (lf 385031) (lf 385031)) (lf 8707709976289488486564) (lf 129206509461699) (lf 109412288176133265261609002)) (node (node (lf 101715631349911) (lf 3441021) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552431766) (lf 6241804309) (lf 17248919785)) (node (node (lf 12819095703) (lf 16912449543) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 1008927827197264028) (lf 14093889002893577404478)) (node (node (lf 100617059360931) (lf 138550545711156) (lf 100617059360931) (lf 100617059360931)) (lf 13624713411) (lf 15906709733) (lf 3211543)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 139650460008506) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 130857454854310)) (node (node (lf 1450129) (lf 3375457) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 15906480325) (lf 15906726117)) (node (node (lf 102814874558611) (lf 12214902838) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 6510157849) (lf 1666398938913718322)) (node (node (lf 6644129827) (lf 15302008932) (lf 6644129827) (lf 6644129827)) (lf 12819325087) (lf 17114587355) (lf 17249067257))) (node (node (node (lf 319495) (lf 3522869) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 125359358771296) (lf 129204227498147) (lf 129204227498147)) (lf 99135754491495030974873608) (lf 15638257893)) (node (node (lf 3556974613) (lf 3391851) (lf 3556974613) (lf 3556974613)) (lf 3691405347) (lf 16040730831) (lf 69826438324303)) (node (node (lf 6241361941) (lf 16912449541) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550600218) (lf 122610245001371) (lf 8389615723)) (node (node (lf 99517145063587) (lf 123155503644696) (lf 99517145063587) (lf 99517145063587)) (lf 12819341473) (lf 123709890896033) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3277117) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 138554169589866) (lf 7315234853) (lf 7315234853)) (lf 58829979639883) (lf 15638012073)) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (lf 34638441930791) (lf 14027432137) (lf 140203773485263)) (node (node (lf 4228112411) (lf 13422878792) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 6510321693) (lf 14020088513050138345532)) (node (node (lf 56628540153895) (lf 136350717116456) (lf 56628540153895) (lf 56628540153895)) (lf 1153025970829394080) (lf 1876069) (lf 3195149))) (node (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 720660063086346376) (lf 3359103) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813337) (lf 565269) (lf 17248919729)) (node (node (lf 1318945) (lf 10200743953) (lf 1318945) (lf 1318945)) (lf 16980091061) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 6715398561535624495238) (lf 119858981978166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530236715075) (lf 15906676933) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 126457259802696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13490512067) (lf 1908841)) (node (node (lf 1812111379) (lf 3391845) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 5436465227) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 13422862408) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 52233044189259) (lf 2072805)) (node (node (lf 11476983971) (lf 16643981329) (lf 11476983971) (lf 11476983971)) (lf 17114325175) (lf 17114587343) (lf 2105599))) (node (node (node (lf 1368199) (lf 3473719) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 138553498501216) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147913) (lf 15638257865)) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 14966972615) (lf 13503516619794991923246)) (node (node (lf 12684861595) (lf 139271) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 120960977551514) (lf 8523833435)) (node (node (lf 99517413531813) (lf 136349643374616) (lf 99517413531813) (lf 99517413531813)) (lf 12819243169) (lf 9445746397716005126304) (lf 3326211))) (node (node (node (lf 1417373) (lf 3309887) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 139654889193596) (lf 12684992683) (lf 12684992683)) (lf 12175328519692063703115) (lf 61030211084363)) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (lf 11437233557518980268054) (lf 745555) (lf 17248936173)) (node (node (lf 6375858207) (lf 15301640199) (lf 6375858207) (lf 6375858207)) (lf 11658617006051033448476) (lf 8389369885) (lf 16980484285)) (node (node (lf 88859811084653856798556166) (lf 102266661453876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4765294659) (lf 59930430971973) (lf 3326221))) (node (node (node (lf 1433735) (lf 3391829) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 7315497035) (lf 129758144315562)) (node (node (lf 828750302635262088) (lf 3473791) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279136281) (lf 1818822) (lf 15638077617)) (node (node (lf 10805829785) (lf 12080021521) (lf 10805829785) (lf 10805829785)) (lf 1564735) (lf 69825364451359) (lf 140754602934462)) (node (node (lf 8486322024707295297670) (lf 128655075131446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6778626117) (lf 1892455) (lf 3211553))))) (node (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (node (lf 89464347790445215167578120) (lf 119859250413626) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 918844288368394372) (lf 13208337187768711561254)) (node (node (lf 927837191354318982) (lf 3391835) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 13758980293) (lf 59930565189677)) (node (node (lf 50031738740763) (lf 139269) (lf 50031738740763) (lf 50031738740763)) (lf 11511308765289750265880) (lf 794697) (lf 1153052362061512880)) (node (node (lf 15100813465) (lf 13422362641) (lf 15100813465) (lf 15100813465)) (lf 69823216705567) (lf 123710025195679) (lf 70927023841377))) (node (node (node (lf 565253) (lf 3211569) (lf 565253) (lf 565253)) (node (lf 58827831894059) (lf 123159932829786) (lf 58827831894059) (lf 58827831894059)) (lf 13893165251) (lf 66527500754985)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (lf 1450157) (lf 7449731147) (lf 16980484301)) (node (node (lf 1286173) (lf 15301910628) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 104576584825608357357961242) (lf 8658034793)) (node (node (lf 55528894275619) (lf 17046839422) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 106390194929471084095471648) (lf 17249018081))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020251173) (lf 138553766936676) (lf 3020251173) (lf 3020251173)) (lf 8560226109437932765320) (lf 16712016101)) (node (node (lf 810733705035423876) (lf 3482023) (lf 810733705035423876) (lf 810733705035423876)) (lf 11363464594523139899412) (lf 12396576851988690042896) (lf 17114718439)) (node (node (lf 12684861589) (lf 12080021511) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 53332555816989) (lf 2072701)) (node (node (lf 8412526037914533249156) (lf 102265856147496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12685025441) (lf 6778806339) (lf 3514795))) (node (node (node (lf 385041) (lf 3211591) (lf 385041) (lf 385041)) (lf 12684992677) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 88520954929301) (lf 3375485) (lf 88520954929301) (lf 88520954929301)) (lf 104465954168998) (lf 680005) (lf 16040927409)) (node (node (lf 10671579287) (lf 15704580202) (lf 10671579287) (lf 10671579287)) (lf 16980091067) (lf 139103053766813) (lf 70927023595583)) (node (node (lf 100617059377319) (lf 126455917625396) (lf 100617059377319) (lf 100617059377319)) (lf 6644392003) (lf 13134550210374361710628) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 128655343566906) (lf 97318121824421) (lf 97318121824421)) (lf 1026932878649892996) (lf 128108608413863)) (node (node (lf 663569) (lf 3277151) (lf 663569) (lf 663569)) (lf 16040452263) (lf 14832771277) (lf 68726792429613)) (node (node (lf 87421711769747) (lf 11275378728) (lf 87421711769747) (lf 87421711769747)) (lf 12416639145) (lf 598041) (lf 811091)) (node (node (lf 2885984291) (lf 15033171985) (lf 2885984291) (lf 2885984291)) (lf 11732696719070832476190) (lf 140202833862863) (lf 17249067261))) (node (node (node (lf 1613957) (lf 3424565) (lf 1613957) (lf 1613957)) (node (lf 102816082665643) (lf 136354072559706) (lf 102816082665643) (lf 102816082665643)) (lf 1646665) (lf 57731139051561)) (node (node (lf 1220629) (lf 3539303) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 14027448523) (lf 69826438324327)) (node (node (lf 6241361947) (lf 15704563818) (lf 6241361947) (lf 6241361947)) (lf 34638576115755) (lf 122610379350219) (lf 16712016057)) (node (node (lf 55528894341157) (lf 102264782405656) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 141302345490641) (lf 3162371))) (node (node (node (lf 237585) (lf 3506491) (lf 237585) (lf 237585)) (node (lf 4094042157) (lf 138553901154406) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 128108474212521)) (node (node (lf 10256524826167014998022) (lf 3473779) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12148056213) (lf 14027448521) (lf 17114718383)) (node (node (lf 4228128799) (lf 12482723847) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 68725718605853) (lf 14020102025499227553884)) (node (node (lf 30239321546787) (lf 125355600674856) (lf 30239321546787) (lf 30239321546787)) (lf 855787295642878112) (lf 6913024035) (lf 3211529))) (node (node (node (lf 647175) (lf 3162443) (lf 647175) (lf 647175)) (lf 1433647) (lf 129207314800843) (lf 109412288176132714901618730)) (node (node (lf 101715094462601) (lf 3473789) (lf 101715094462601) (lf 101715094462601)) (lf 104465886920854) (lf 5570600981) (lf 15906709713)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 1135028616763637916) (lf 14093889002893577273406)) (node (node (lf 127005338427555) (lf 139650057355316) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 15638241477) (lf 3227927)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 119860189937736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151012419) (lf 1071984270166769830)) (node (node (lf 1712273) (lf 3490145) (lf 1712273) (lf 1712273)) (lf 1369121227842879504) (lf 15906611405) (lf 16980484331)) (node (node (lf 120407060603027) (lf 12482723845) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 8120967193) (lf 2072825)) (node (node (lf 87650737709102135901454371) (lf 15435874321) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325179) (lf 14967070879) (lf 141304358969569))) (node (node (node (lf 581639) (lf 3359031) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 126458870415456) (lf 129205167038635) (lf 129205167038635)) (lf 114912455614661) (lf 128108608659657)) (node (node (lf 3557007381) (lf 3441003) (lf 3557007381) (lf 3557007381)) (lf 3691405331) (lf 13893198023) (lf 69826438324271)) (node (node (lf 6241624093) (lf 16912523388) (lf 6241624093) (lf 6241624093)) (lf 94905178115550791936065562) (lf 122060556427466) (lf 8389615707)) (node (node (lf 125905424130211) (lf 125354526933016) (lf 125905424130211) (lf 125905424130211)) (lf 12819308721) (lf 1153045214564942032) (lf 3227907))) (node (node (node (lf 1286289) (lf 3309885) (lf 1286289) (lf 1286289)) (node (lf 7315365933) (lf 139653681234026) (lf 7315365933) (lf 7315365933)) (lf 58829979607107) (lf 136904835670185)) (node (node (lf 100615985504407) (lf 3375481) (lf 100615985504407) (lf 100615985504407)) (lf 34638307680295) (lf 15101206733) (lf 140203773485231)) (node (node (lf 6375596059) (lf 14630469639) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 68725987057741) (lf 17249050861)) (node (node (lf 56628540137507) (lf 138549740404776) (lf 56628540137507) (lf 56628540137507)) (lf 1153025970560958624) (lf 59930162520133) (lf 3244301))) (node (node (node (lf 1433745) (lf 3178833) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 1679437) (lf 130857723322570)) (node (node (lf 828750302635278484) (lf 3383707) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279136309) (lf 6241689621) (lf 15906513073)) (node (node (lf 10625473221738958618640) (lf 10201735192) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980091053) (lf 69825498701903) (lf 140203773386943)) (node (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6778560579) (lf 15906676901) (lf 3244315)))) (node (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034107016) (lf 128656283091016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007083520195) (lf 66527500755045)) (node (node (lf 1812127763) (lf 3424613) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 6376005711) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 14630469637) (lf 120409073901723) (lf 120409073901723)) (lf 16711622837) (lf 51133398278171) (lf 2072757)) (node (node (lf 93469629776035) (lf 16644186232) (lf 93469629776035) (lf 93469629776035)) (lf 17114325167) (lf 17114587295) (lf 17249067233))) (node (node (node (lf 1630343) (lf 3522871) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 139653010145376) (lf 129205167022243) (lf 129205167022243)) (lf 128107132035269) (lf 15638257833)) (node (node (lf 99516339626131) (lf 3309933) (lf 99516339626131) (lf 99516339626131)) (lf 33538930286629) (lf 16040714439) (lf 16040943847)) (node (node (lf 14832345243) (lf 10200743943) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 122060489179290) (lf 8523833403)) (node (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (lf 17248542897) (lf 1153045214564843680) (lf 3350935))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 113813212455107) (lf 61030211084331)) (node (node (lf 12282159251) (lf 3473785) (lf 12282159251) (lf 12282159251)) (lf 11437260579666835849238) (lf 680003) (lf 16040960209)) (node (node (lf 10805829787) (lf 15301927012) (lf 10805829787) (lf 10805829787)) (lf 11658900734477227884572) (lf 123709890977997) (lf 16980353213)) (node (node (lf 88859811120685952352403462) (lf 109963242962996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033730115) (lf 59930430971941) (lf 3162383))) (node (node (node (lf 1695879) (lf 3424597) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 6241755205) (lf 130857655943338)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 1818774) (lf 1153052362330144976)) (node (node (lf 123705863954585) (lf 12080783412) (lf 123705863954585) (lf 123705863954585)) (lf 34638576148527) (lf 12913153249393756454942) (lf 1153061708313116862)) (node (node (lf 1384489) (lf 136351656640566) (lf 1384489) (lf 1384489)) (lf 112713432342723) (lf 61029942616163) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p2457700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8e26c844a96c313642db4b5f8e120a1437f4b5d884214025adc1e104352d662c48b578842140a5aac6c90c252d4e0f882ea96a30bc43984b4f8e9e2d3657588e696971b0454e4b0196021daa5a4c8f711352d1e453889a968b187431d864710b724a456f8924894301cc1c687e51186216a24fc49f09412d0e18d8b089683109422547e986362bd23e4c7c911c11efe03987bf0fd12cfe1a98332967b2bc41644b3b8556244259cc6b90ed52cde2088504966b04841a54b338d46018a40cc7c91031205646e881496632bac44d4b2f96521d4a56fc027004a2b7a596c6a30e111a7e353869e96570e7457e4b2994ce20ba593c5c30c052c962e1860696470e441744b2183d6185258fc89d10252c76212861296370a3404344a189421daa429c85306bd20b6475882c9633160427f489d91d62272408ca7910212c5e212850291b71abc30547c38f86236a3f9c8e30fe52c563b784ad0ed91f86039810d0fc21fd647287f496270d9c1a24b118b1e2ac240bc83104121f163e28816961f1c5441588f711912c362c9846f0a7d2c2e363877a96130aa41eb4b078ea62c1646c8b0391d623a2580caeb10552bfe2c684fe8f831f044544afd86120ba257dc4d90b7d2be62c584fe95bb2b7440b4af78b2e141257ac2a907b12bce238853e95e31f2441a488386ee018a3e3c7c7110521f6475887c95df22844184aed91ae2bae47b88f495d30aa410b4ae7914e235a572c5950a092b8e2a2875295c310543014adf8b86179a56ec8c711bd2b6e26885bc901f23544074ad98662211e3e5884695af009401182c495ab10942804ad388221402568c58d0b7d21a646a8868959f172c38a4acd8f3e162c2df4aab955620b2410c8c310412b2e156835305812b263c2872a958f0aac17981d5058a181c562c82b114f23dc4534ac387f6179a560c5c30bc92afe3a084dd0e292a9e25f8aa6957b08fc33f4abb8d7e19fa55cc7850ed92ade2e286830cd52ad64738ab391ee22ca553c291010d2a763ca877894db1714337433b867628e439a873b147a28fc5368aa7067628e43a08a270e7628fc4ad8991153a0ea45368735154628f2536c33b14721cec51f8a6d12b626443a08a270d9e2a72536ca6d067628e439d8a3f0e82289c4c8895b15662ad425d853695670cec51c873b147e1cd45598a3c956b0eac1d4808695671e3c3be4a6d867628e439a8a3d0e82289c2b289911246159c031836d12b62acc1a18345045e047c536808695670cec51c8741144e264439d8a3f12b60eac1d48087153a1cd451e873b147e2ac63c78aaf8d9a1de2556c89d155723ac46c4aa9936a02d44f14aa585b2181454fc83d115b231c4564a8d83ae0764535ca6b00152a1e088834486770cec5528a3e86772a7c51e833b150e08f411f82371322256c491873d151a289c238846f08d2007c04380630242159c5504aa5953e28f4543833b0cea08f44c8895b154a0eac04384b9154f1e3c3bc4aa5950e0cec54f8a3d0cea2a8e3c7877a953f0cec543823d047e08dc4c8895b12461ccc39b8a3f144e11c42378469003e021c0318a9f02420eac0a5834495430d140b8853a953f0cec543823d047e26444ad89230e661cdc51f8a2708e22a7400f8a9b824214ea54bc395068922863e288a0951706b44e6475783aa0b6219dca87047a08dc4c8895b12460cec3ab8a3f0e661cf451e8a27023e0464043869d00c619dc2b284c10a6d1d5e19d8a87047a08dc4c8895b12461d5c51e8737144e047c08c8a9d1516018c29b8a93892e19da3abc33b150e0d0454d433b867626444ad8a930a7e289c39e8737147e28f41a283ab15161de43ab867695270cec543823d046e2a4c513873d0e6e28fc51e8a970d2e19da54bc77706892a4e4c8895b124614f454e8a3f0e6628f4549856700c50cee543823d1322256c19f8a97147e0cec51e8737144e14fc54ec59b0b32021a19dca97147e2a1c19d8a9b8f1e1b043bd4a998f66002a53fc00b035e29fa54bca87067e08dc4c889230e661cf451e8a2706de018c549c5650a792a462b28062950f2a1c1a4895b13222a4451f8a97151619fc33c8a8712462a4c51e8737144e11bc04383a906952a5e5488a3f150e0eac1a54a9386de1a72548ca871322248c3998a3d15220d24546c733147a0dbc5464a918cfa1a741b78348950f26444ad8923152204f4543811f151e2a2c51f8733151a28f434e867c951f19e433f826b0916018a543ca91027a26444918a27151e1cdc5434a919322256c4918a97023e04641a18a910cf219fc34e846f147a021c3998a92952f289c39b8a3d06862a4434b8678952b0a340cf4a93875228fa548c1691322256c4918291010e1b5425d8a3f0cfa1ccc39e8a3d144e046434e4a8f944e1cf451f86c10cf12a364c889230e661cf451e8a2706da11a40314a8b8dae1b540434a898fc21f5602a87b50fa92a1e34e8a3c950b1ebc0054a8388e219f2540c00b14ff01543d788e30fa529f616c8a7b91ae29e647b88368d3f1aa4031469d8d3e1a740314a7786c20d1253ac3830ed929ce21284fc94e30fec50c4a6f883611ac1f84a6d8e761d0451f8a270b3229b425d853f0a6e0d043ac877c94db1de43c08759068214ea535c0730f6623943f04a698fc201ca533c7c311d929961f6867694c710443034a6181b6140252fc1eb0c31) (ReplayFast.packedGroup 6 0x20de1888c268993188c41b42978f4a2e22067c033019d05de04682968117022c0bb44198e7e29d20d8c0250361077601a81dc83b700d40ed41df806a077a022c03708310086010804480870084021408f811e1322263c08f098d02e601180b895731ccc55c4ab78e6a2ada612c25b18ad2e0e04b8c2496fb00bc5c1442d805e2df2205c03f08590136017840a807300e402644db812e136a061c02b0185031601580c4809300e4024404b8072012a0c4c09303112a9e01f8aa681c700ec07141fb807a07ea0fac03d03e9101e0178406818f00ac06341cb805a072a0fcc03d03f107f601e81fc83ef00f40fb440d805e1032204c02f0811103e017840e839300b40e441c5805a07120e3c02d038d070e01681c29883024c6204c5980563162607c487181d2e4e0178b928f5f170c2e685cf001606c43d788e3100d324e2378536992310ac30d4acf830e1702465c8eb11962b3a647c18307b1323626084b30e0d322e38084b50e11322623786d10ced321e023844a990b11bc26148b9918e22e2641c04701f9320626084bf0a0931fe0df821e98fb0c8c32b482f91ba20ba45ac8eb116931ee09c83d298f310942214c7782d60d1263ac4d70b7931ce34c869b00c531c611b83428fbf1f7c0394c6f8b161df2636c27d04f60b62635c38b18d315e43b74135826a0b0a3edc05511221f6a633c7a918cb194c191873089231c04248870698c706141ea4c618e661d4262fc58109f91ece3d9800a98bb08f41a14c5b815e0b0a62cc0a90276031262bc19b0391315602380f298a706741a14c51808e03ea627c7370a8a1d3a626c1d70b9e1812625c6af0ed5312611f8342988f10742804c458ae613f2621c41d09f931060af8139031130fe32987308caf195c3984c3d8d2e1c8a61dc46d07e130e63d684d90e0d30de1a58343027a2a3a599c6a5166521964718864986b07ac1734c3385660e0c1994c3183e20bba617c16d02e213fa616caab058130ae2b4856b00c530a630f872b15ce181a613c39b01ae0ba2612c49109b5308e4658714954b172c5524c2182da13fa58dc03d1635307e36783a90ef530763678706983728142838a0898330ab415589f0957f0fec55f85e31142233a608c1ad182220da60bc96b010d30562e185c51495304e58f82088fbf238c3ef4c1195de0b02607c3ed08e930363018b470bc5302e15682c098132a7c16c4c078e6a1a0c3a74c058d02300e399874e9803025c04985be97ff1afc309487f91ba21fa44fc8dd113d2fee5fd88fc97ab170c3118bd490db23744364bfd8b961abc5e5483f90c220fa5fdc8ad0c052fe6284899097ef1cec3b64bf5861e0f625f9c321079d23a647588e895db2bb43b54bf1882213f25f7cbc30ed52fb60f2861497d72c143954be986fa0b9a474c8e90e9d2f9e576872a97cb19243844be38b8a17923f1c7e300e52f8635687048f271e4c5b848979132225a5d8c01b02422ec25efc31307ad2f7639c83530ea52f6e0ce8242974b170c5d24bd9914e239a5ebcb4d0ea52f263a78bbb969a1daa5dcc0930122036c18c80fa95a703245694b4988222ee24c6c6ad0ef520de0d68ac080b72d2441b405780b6015c4c6858b0b2a15b24c6cbbb131a2f244c84bd5835a179a5e9c6510a0e26225e4c50917912f4634085e2979f025c04884250c82112a5e6c0b505892f2e0ea8604931b2eec4c68bc98e2e267a5e3c2ab0f83075438a86050f82232a5e2c2d911f620ee46e883a978723ec455c8dd11552efe0d682c115de2b0a5dec6bf0ced26365dd89a70b5616044c684dd0e7a2efc4bf8bbd13060bdc155851112ee14344c48bc3178a18f432a8649133225ec4ca85c3035a1f2e38a88c90f9620ac44d82c509ea179a5e2c097012a024403c807708961c2438384250d2e1b625e1c09701221874225842509f626645b7862712f52ef65de809301222f0606d831101f52efe2d58bbb012a024c1ba83d9063a2ef628889769777016c02b85710b0215ba5dcc6ad0c051f4e02a845910de1f4a5dbcaad0bc92ed60f8861a976707c430c4bb188ea14fa5d7c6af0c05299e533889e975b1abc3024bab86120f621fcc3f90bc52ea63418754974f1cd43418750974b07543034ba389be13845404a998b8a1a141fe85e28f6723943d947b58f6a0fdc54c4a89951201ca5d0c66f0cda11f422c4b9f81660b0a5cec7d300a92e6e30e8708973306b45614b978c560fec2f14a8585621ec63d88a8480b3025402c48c5816a0b0a35ec0730d7a1f9c44888c4972b088c11485270a4a0414084845708a62a02437c8e310dd2e4e1f6848708192e462e185c5149a1afc52948f58e661d4c47387cb11ea29d2596c4d716592e3e18781eb0439220e1bc8882971b1b2c0f7861497170c3c1734b89830a15ac2dd4b878ef21df41d08aa696ab10ac5aa4b85892e018c2b586aa9707124c2034b8188522dfc30985050d961b24070808696ff007421486130c321b2c0fa4b7d892610325bdc6cb0e0d016602c805b012e1aac3844b7996ee287431789d096ef188431189c896eb15d45174b738a7e14dc28280ab0ace048a548c16102da0f52459c567152114863aa88e70f9622cc464866b0a421c525b8c39d0ef92dbe1908b6d830e03ea5b5c4230c252da62c485b696cf18f430a4835830e2bd23e4c8350f921caa5b2c2a907a1)) (q (ReplayFast.packedGroup 6 0x14142c98d0a9a4b004c4684d2383e210ac6854cf58e2e33a42848cf49a370224046820c99eb346c1be838319ea27fa68dcd231a4a0ab428d85070a1628844de8d290ede1db42b985790aee13fc27e80db082210944ff8a4d1a36188c2e18351069e2b1c4ce8969126213f469384251072293444e862319bd34a647d88f9105e20ec16284e9110e170c52684250a02032406d82db13fd349e4ce8969016202d44de8cb11a3909c6138827b040934960d685091a4534863dc87b70ff21f8c0868d209a471c745224d2184ee0ce268fc7610a760d3407f83329a370ab44b4899d1a3620ac53c884705b632c404f83329a370ab468782c3016225a44ce8cb11a3620e2658c2db18da32c40674d1d99aa27fa68dc84906661f841984bb993062ee44bb4d1981fe14ea68bc3fb0bd5345619283131359054e0a982da9a27137c2e888029a2308d433c4d0f855a0d4405b82c29a1b05941ea4d0b802e004c01e4d098cda11f43374cdf835a170c26486bb19bd1f260d6862d0f92302a683c1ad0bd51f8613b87e09a0b12e460745558aaa340e4f189ed0e2e33fe28489ea996721dc26345558aaa28f467f8a3b196627345138d030e3a28d2681c30109ba0ab4316872b11b2221c2e185c5146e28e42868a191a03109431e8bfe99ff155438b8a3c8aab155452e8cfd8e2e142452d47fd8a1627022aac5090ff915462aa85510fa933ee1808ccb855a332a47fc2c509df1c3c27785e68ffb32cc3fe8a3114b215d447f876f128a0df42858a01137e0c4c66648ff8aea150c26e893512da0ab447d88f911fe200c44288970a16149429381050212041c24e8c238e32291a3feccb30ffa308c2ba8cf98e2e28ba67bc50b13652e8e0d181a91745308e659876f06fa0cac38b8c2319eb142c679c9bd19e3036c18882e88ffb0ab447d88f911fe221444b871d0e2e29144988969145e13742a185751006142c2938525020a0424083849d87ce17142e487b300161ff443a808b0b4e11e424e845a99df137c27087b099db18bc5614ceb8bce13bc1624ce98a122752673c0db01ed339605a89a899c715cc06484fe99c313943db4cdf8bce29a424087d499bb036c56a4cdb932e25845444cd9897a20dc2d04cd78ca2289266ac0db09fd334e2e88cd189c6221a667c1d303a229aa576caed0e55333606d82e899970d3c0d482c0999321bc5ce4cc787061d5a662c38305b5330e2e586af110e23e43b54cc18d5a1bfa65fc4b109b532f61c38385151132b61598cac997704245404cb9907e0b6265bc2ad110d32d64308ab3172a19b2655ccab021504a6094810a99671cfc3a28a3299631fbc3f14caf928a32b644388f899571fd45344ca999520bec18089da9953270c17b89c4994f1cfc39e8a06994b0acc16c4ca3947615145174ca18b3a167c00b4c9f896612f42254c9d847e30da64dcc9b138a0c144d64c9b85fa0bec4d44c9987da14f264bc9fd0d0627e264ac9cd0a26272262bc165031130a6145828f033d30960f7861a984727fc508894514b530465228ba714a52eb611f8c730cf12e966398676962718f430949738e721cd4507496f807e00ec280496b8e6e1cd451649678b962eb24b1ca390a8a28b24aac95512bf295c3418a4892b705ac091495594ae25245244951982a253634185e2929317142f1494587061dba4a0ca4913b229445d28a0292771b8c3768676926f1ce43998a14925f24bc49b85130a3226d249bca190a2e26c2497ca3b137a1454510492b812200e20cbc1971079247606f82e892331cdc39c8a069227096433c490f80be048a47bc03f007a186a471c19b11c523ae0d68aca91cb19dc12f867e91c7096c0e141ab83562b0246ec6231821007e48a801e91ab24dc46a48d39246234a468c93311a1233e49d88ce919b24bc46648c9923a2322463c913118d230e48588c2916324ac4584899924e2262448c90f1121217e48c885e810f0e44589402d805a309201cc029007101260148048809700a4025402181120082021c089008500860188020808700c40214017802e021a00ac015010d004e0098086803f253400f48d592de007a469c95b003d23464b5801e919f25cc00f48cd92ce007a464c955003d231e4a4801e9187250400f48b192c6007a44cc95f003d22464a2801e90bf254400f407d80fa007a03dc07b003d00fe01f801e807b00f400f407f80fe007a01dc03b003d015642f80548017217c0054073912201ca3ddc8910f751f6646187d88f7b230c3de47b991861ee23dbc8d50f6d222e46a88b09013235440447ef91aa1fba3e8c8d50fa121c64728870903b239440e485991c6216240dc8e31035200e46e88028fcb23743f2488791d6308a1f4c8eb07d122164758886909323ac424480191ee2002430c8f711091f7643087dc90a3218442848639132222a0cbc8c7032d1c564698714900b234438a4803919a1c52400c8c90e291f9e467871487d3218c1f441979006065a3f2c801032d1f76402819680e71f9c03947d98fca01ca02ac7dd00a91f5e3eb80548f7b1f6402a400b8f7a002a3ddc7bb00151ee63dc800a8f6f1edc00545218e6a14825cac74317292afe2e28abe977f18bc5df4c0d8b8630325c0c01717012dfe00b8b7e951b00d45464b87807e2e1a3d7c0250f5d2e262e18c2891b7172c46d4657864e195a53ac32718a1) (q (ReplayFast.packedGroup 6 0xf9c08287bf0fb221d43ff845b011611e42d347fb80de0ab42aa8353065624dc3fd89cd12f224344a189cb0a8a15d46af8bdd070e0e1447688e7105e21845758c0b05861dac26e80b1100614940c88d568ff701bc2aa87fb1a7635046998a269a83289c1958937147615245ee88ed11ce1f0c5758ac90eda143430e86270d5a286458e8a369a77289c48f8d338a922f746a088ec923f289c51d838313ee0ab41a9854917ba23b441787c305862b2405a8d328ff701bc1958555126e0ab41a987fb1abe247c4ab898b0aa62f74473884715d60cc43b6876f162a09dc2bc8d3a9abf15142ba8d5997ba2d343b74b758aa62f744738aeb0a122dd43b747fb9ab20e141c382ad06a6154c5ee88ed11ce23c4417886115d6225c56b8c0b1a1e332c16188eb034602c405a8d5b0aea13743b585251006129c33283e70ff6116c43a8055127a002a3fdc05308f2169c04587fb0fbe357638c895c9ab71c645144d59870a0e1c15683530aa62f7428488ed11ce28bc4988969133a20bc4308aeb0aea137460582c30ed6149440181a30162355e25383e714d535562e186230bcd354e00a88909aa3350c4d44d4f933e335466685970b260e6460b4d4d802a23426a5c2a70e1135263578a4c9a8f0df46664d458ed62ce43568a4d0c7a1c0430a867905020a9c0f882409a8715cc66a4d3d8cc608b269cc63b0e61340e0d18a8080df15540378a3f134e276430782f306020bfc5018a5b19d62702307c55317ba23b4417850911d6296c38c8a4880df155419589370c1e01bc4c889cd1a5a340c69c82ad06a634f43b788fb11f220bc58182c309e62f7269ec2ad06a6055c6a183329a0734b44e689910a3634f469c898f12420ab41a98d451a061db26a2c2ad06a609dc1988d439096350641788eb1a7d34f669689cd1322263c49089590a3634f469cc2f305fe34e44fb4d3f8e3228d269ec2ad06a634ec58a8d0391f623e44178b031092343c6658bdd0666156c68187f3173934ee15683530fb21f7c3fc8d3b17ba1d442ad855d173a332c1258ad995b220aa69dc2ad11da239c41788471a060cca696c9cd055a0d4c51d830116fe236446b8b0310922bac3a883310eda1a0432f82210d5a19e451c4b7f947627344c889231592187431386310a2228dc50c89b515aa2d5466e8b1d01b203545bf86cb002a00ea037c51b055a0d4c2a98bdd11da239c417884715d60ccc198876d0ede09dc2bc857719d2141c285806f12f2250c4e487d90ff2340c17885ea80df09dc476882f113e239c28d82ad06a634ec17882f300de25d449f89091a2a29a40d68731058e18740588d2c9a7709dc41782ad1816332c1618d03034613a43fc8803104234d6333822c9a3b02dc1634ce98aee15e42b98ce90aa62f74476882f0a360d4c284850b12d226744de8a690fea340c1798d1c9a070ab468782c301620432307c32b0aaa24dc1c18d030c1e26444e689f71a6a0bfc69ccceb136934de45687e69a6b0c4c4e682ad06a61cc438c8a350ca218ec50c8a371773170c5df460f8706183c4bd89c50a1633ac4d4460f9a6a0bfc178855317ba0e141c183870a0e01bc4d885eb8ca21cc2037cbb911da20bc44f88e7055a0d4c30781ad0e620b1c30e8b45016e02c427484f51a6e20042f5806900de17242e3868f0d1a2a0269bc8ed113e239c67587311296260430e8d2d14d134d62a98bdd11da20bc1c182ad06a623ac16180b50c1e345638c89b68c1f34545dc87310e32183c4fc4d039a0633a44e64d03870a0e0c1c3851b1a062564490898f13ee28ec1808d3115921444699c50d0c4e26d450c8cdd146d34c618082ad06a6236446b8b03105a21245ee875119f6302c68782c30906068c05884ed173a1f5c3db88010fe6206c2e8810d045a0cda681c38306fa33cc178830105fe27fc66689bc99e7154c5ee88ed105e0e0c1be82ad06a60b0c05a850919e627fa2aac5551a0534be28489e29a5b13bc3da4d2b8c7a2c7267ac87114d11ed649a88010bce0ae43da49358b92171c3d945558aaa24d467a8a3c9a531abc51c48938f7e224c2bf4cf5947e273438b871d146a06b439f898f12b20ab451d83010f9218b41a6872b11b2237c46b882d0f8a29e457582c5016202d44da8cf50ede1db42b984ad1a5227dc658815b05b534a641b83111322248c06d850505d20bac2088399039a349c5c48a3699eb28ec316837d070627dc18883d1052a08140e680db05d924d62aa8cf514ba24d4690c50b137d33f626f84e10f65308e0ce8240926b275c49a830114b20bcc50089a319d524d64eb850914b224d40d68c22926b33f449a8c0a99fb142452c82ad105a0c9439f89a319fa33ac6718a00926b142452c83250e7e268c1568719148e24d467e8ceb0e62280467188870a0e170c5118641149d338e41c88f905b6338c3b74ceb864a183c39849358a36275c2848a590e32291c1a88325134624d44d0896d055a1c3c26f84e10e62187467e860f1402348444d882b19d5348639f8a79108e2bac16c876f0eda31ac0e785771a41183e41b80db09fe140417482eb0b26183c1cc801503ed33f61be8383199a280267ac55519ea1cfc67e4cf599ea33f2692c8011136179267ac71719d233d4178871705e60c0417f89ff133e26f42838ccd01b628841cc839b09fe14042c9841d002a3492693cd2303e2) (ReplayFast.packedGroup 6 0x2d044dc48f3830e03f2131c311030e0f5c07e8263028e0dea128c57b167103be3da835307060df403780ef041a23cc3e4825091e71eb456b420d86a60e141c1873f055a0cac2888cf3126225a44ce89ff148a20ac578820d0f5a2bac47984d917ba1d4460885410ab61574340868f0b6e32f42b98d4481df0e0c1be806f126603bc128c7ad1b1d03be1c1837d00de03bc28687ad177d03be18087b507060df403787ad1b4223b43e18ac90c4e367c0c38c0107a624544fd825101de2b526cfc7ad00ae367a6d0c06f0f5a015c26c8bdd0a8217040c38d9f9216012412849338f6a01bc07285111266267c02482511b37143c5104cff880e17ea470c9bd136e1f2618087c8904f1afc30a42518f5a015c39f84d90c9211342fa84050dfe1c2435682a700c606142e085bf0a8215cc5dd8bdc841b0bfc1a9873f055a20c44158af10f8a211c47988e117ba1d442418d9b126226745108a45008206b45d3862f0d1e08241068251104a209c40d87d5025e33fc19b4d9b86a61f246c48a1a9b1f27fc60089bc9b1318c45644bbf93e630044d84b6989a216da580c4d116d11ed61c182ad00de077c38b8a010f6a0d343d383130e621c6431d8651148e293c4958a230b862efc17f8d888f6b1c5c3d3838314020df46c783130e6219442878a2283bf0e0c1be873f055a01bc0ef8933133e29643d087b5069a220c2b484d70d4e16dc2e08573078e061c38289bd0d5a2c0467947b58f4227fc4cf8933180226f417f80b50e3a1ed452285610eb630ac0d68a2f054e0b1426e83d5105616d44008b910e09249e28789bc83bf0e0c1be832b03be144449389a3140226fc3d68039830e0c441eb826306f6052c0a385c101fa136401c492786020d3428887c907061c743d08057124e26dc1bb8d9b030e30ac6cec4d70b81366e4418029005624544858187062203f26c5c3c70b81077e180838306fa077c3e485111b1e1e8438e8ad793f230044db41df87060df40ef85111b1d077e39f8383070a0d3c0ef837d0f42015c38e892713f21ed461582a707a20c446cc47b58f42015c3b0869f030a362a0efc301055a17540d6862d0e56236446f88d7113a20b43e28ad7058a35dc05884ef0f6a221c40688270b92170c0ef4d998a2226da6cbc2a707a9365626e85269b27135c2db4d9191b21caa6c7ca01137e1eb46004d8d854e1c126c5c3d50dee17026c4cd71137d0a5e2c0829683bf077c0bb820495572aac1614d87831e091c1164d858b0233520c8c1910361360e05887b69b031cfc42588fb0662197c3b64d7f830e339a6bec85111e5339e1888ce6881310e41f584089af716342c48d0a9af322843f34d77806200d44ae81ad041135d62868a1e9ae7346c0d689929803061c18883d280af3004049809700ae17026b8c18717810a5e14b85611ae214ec0c0812301562c626b8c5610b0216ea68ec2ad06a2347267fc193045901be03787a919fd35be2ac8d6d86ae1d4a128c17704a20d543a84d4784160824126817699ff351c67f89e2926b0e6c49a4d6b83aa32926b1c5cf03a218126a7c57513c1351e037808b1a7a1ea452d4d4189ba149269ec509147d34c62e887b68137026c0674d2d832a34f2594cb2917b933ce17f88c499d32ca41614bfb8d7210545fd8b388117022c3d4806e96ff190458e4b7599aa26fa48fc4b708e909de6b185368117247c4ea808b04ee0bcc4ff82ff137a0bc451d873f16ea351c5174b75923e022c4ea827705e627fc17f89bd05e2353a13bca3b06a61cfc1568cf316ea154c5ee88e7108e2bac19983310eda09dc3b7491f81161cfc28489591242263c4e68301123e146c5bf8d2d070e0e14698491f923e350213bc27719d1351e6a38d5e9ad32c145ee4d65882229822a3c5471ac9359e52985c51489359608285269ac705ac29e4d6183da0b9a53dc62703aa1cac53d8ca4826b0ab409a408b811628f43d1806e9ab318dc58e47e1855a0b0c19983310162055c3f04d578a1228ba09ac3510269022e045806e9a7714244ce408b8a12022a699c1a305892e7e1568351173d335e1108678998b142466a89bc81171e8c52c406f80de022a5a2c387070a29a20d5c68f035525fe1598cc4926b0e6424e47fb8c4e075453e8ac88c1f141c4ef4555890a136a045c9e31a5e27ac285808a893b25fc0098017002a231a045c9ab064a141c2f589de80df155403789d9147e183c178830114b6141c66b873080df01bc1958555126e1fec04589cd12f2250c4e585451abe2f741c38383070a239c4308aeb09391ffe66689a8893b15d43b584dd0a16149425385090fbe2104183408b8ff601bc1958555126e0bcc17f808b0ffe289c4fb89b51a861dbc2a4849c8fff0cac49b8d5f13ea26cc6a185531ab112765a68bdc81171fec17f830105e601bc156832b0aaa24dc1c3838501162564490898f144e27dc51d89b51a86152426e8bdd11da239c401886115d61494293876b094e042453489351a7d022e3fd82ff06020bcc178806f0aaa0df419589370116154c5ee88ed11ce23c443088970ffe15d444f838706fa0ab426e88030a4a149c08281090a0e1c643988b451a66170c24e89610c82254a699cd15199a27e23ffc9f5199a26ca045c385070e0ab45178ca312d2267426e857517ba23b447388f11006218457588970a4a149c3b584a70cca)))) (q (q (ReplayFast.packedGroup 6 0x15e02b899100b2265438c8e429cc70acc16e4dd386120e741734bf98706329240bc0db061a0baa020c041102e2f325e9c7871805269e05a82f5058526262bb8b3881270d4c3a840778c6a185203ac2ab1ba622ba02cc075134e024c3ca809317a60164328807713112f4e38b8092979f066c0e24ac58f9a008410544178f6e105c30149a381b62caa4cfc23f0cf1078e0f182e6812f006406240958d821e741cb877a80b301d44d385d5012e025438386c100b1266600e840c93070aac16e497b8c7e08724bbc3670121204635d8ab904f2397203ac0750127267c02b8bf881231e8c3b0407985ba2044104407580ea266403b8bcf131101de02b8507132101d64d18bd300ae264403b807500f2154c3d4809305e20c7c1898323064a12744c1897b12ee0aac0d680910c462f345628e5c81271ccc02b89910f0e025404983d707b20df41a68e6197ae1db25e9c0571322025c04a86ad0f522f4c3834e5f8aa6300a72ec5c30c09396e2088c449cb315146034e57843e087472ac1990391394e1f7840a93471c5c4d140578f5a015a728c55d0ea5393e22786810ced39361878c349c971aec55c4e4988e214da52fc63914bd391e09083489c8b1a0c2f24e438a12267a720c1210a7938fe5e1876c9c7b0bcc46e4e3b855a0bfc46e4091812a02440e681d512f60c8c329821c9c73314c0fa4d33855e34ca107c391041e04ec53b420f8e4201741c8830905a20b9c1a18345033a04e40e2820f079d38de15487009c6b27c450a8bfd141d38ce1758dfb05d138c611f867c9c5f0da41b58062952b19c41348a95186d38b624b814b00c533862718ce09c571b242c484c2995714b42928155025e32aa714c63f03d218521fcc68d07f1389e1a98359071a21645ce4e2587421df2711c39f0ef532d63a08cb49c43260c00a8013002e007a70fc7a31c3b0aa43844d4589b21eb42e048c180aa23043484ad78bb23512461c977002a005c00988c2801b003456b4d7b801a35ea077c00d01dd348e0068d229a1700346854d27801a349a5d6c00d175932760068c9c80fb003403e4ba5801a2e9203dc00d00f500ee006803a80ff003403f403d801a00f24b7c00d12dd00fe006803e91ef003447b4b33801a2cca615c00d185530de0068c3698e700346394b85801a2e1234fc00d0d3d220e0068882916700344594063801a018a547c00d151d1a76006869c9c3704f40914e1982820f5270bc145031130b617b82ab185a1caa70ac50911a529fe1fe83f714fd185e35f861684e3074c13886048057069c15782c480530c3c176401181c20ba2007c39d0f910036008800f001a00a4468851100552ca65948aca8da71b4c6dd4e138dbe16f2708c40b0a09383e26c84449c1b0ab446e4e0b8afa1dba704c35b01660b226f0c1f7051e3782703c3d30df60f3a702c6af17ed0fd61fa85c70bcd380e26886fe811f127c04741518a6e130433b414f829e05443b74e018f021b8c3be4dff862237f606d8b229bf70a340fb4df9862237de0c383ce9beb0ac44434df383ee0bba6f8c7350ea537b63ce8dec9bdf15046014ded873a1dea6f5c2b709c2221a6f4c7351195379e2a487370ea5379611e834a9bc712a43014cb983aa32e26f0c2870cf1377e11e867e9baf12fc27e4d038a8216ea491c1a91a05242e3b78b15112500a6008800d001e242c4648ddd1186142c49186510051242e283850f1246375c4854ddd864a17ae3d485ea9bb71b2c14386149bb30d342a087529b6b1ad43ef4db187160b6c0ad876e819b0274085402b9b6a242c0c387ad005500be1c580cd05b500a601780291b6136e62ba873d0ede149c1be885581fe0d121afc35f0f7a21525b2c7a316c900ae017802b00520044007800d0a1a03d446484d91b7211126ebc325005600a44794dd58f3a1dea1efc3df08b1374e41f82dc9ba30a841ea4dcf8f3a1de26e6c7bd10aa0d726e5c361068531a639f838718d137263c887789b8f069c67e4dc58642315a6e1c1e91b830a741494dbf83ce0e641764dbd871231b43b64dbb847a19e227bc4f7058913a631684e89b7313ec2df44e9860206b42e285e5113622944008af109d20b126dbc18707ad36d628489229b671b2430a4db189b211325dbc62d035a2edc3954daf82e205ac1a34dad8b8e17243d84dab9136178a6d4c3970f321df26d3c3fd07ee2a026d2c80111cd2f8e0d78be29b47017c02e86aa9b4319442264d9f907e1c526c7c34504ba0d2a139c273032608aa6bcc89f105e17946a2c71105810cee19d8745141133061fd84dd182335e42f14c018e722efe19d8a089683264400a801311a52b5e29d853f029612240314a7f834e29fa499c3590d1e1d4248ac5c9055e221a470c0370faa098a3e4c79f18dd1ed60b380e284c712a40ae8a68841b18b439540ef802a005c01d403980de0cac3da874701de1eb41a9838306fa015c131820d0f9200e44ff420d84c601bc19587b50e8e03bc3d6805706a60e0c1be89f90073083401c88e0841b098c3da820d00dd098e037832b0f6a1d1c07787ad00ae0e0c1be893304c627fc01c89bc84c724cc037832b0f6a1d1c07787ad07060df448a892b0a1a27cc13189b0922b0c04037832b0e8e1eb402b873f09b219246d088ed11ce1f0c5758ac90c4e24540c385c10b7e052c2b9837b0ed61a9466049158092) (ReplayFast.packedGroup 6 0x1dbc13e88f1112e2184476889f12fa1c644f289470a16141c4d589df16fe279c2e18b391d2a194475e810b0b4e1314094849d029a165c3ef89e110ee149423c84c68253170c25e8c9f0886011c1f98ea88217015c2b9871b1c4627bc38b89ed0e661dac5bf89e71d7a194459c876f04fa3adc0ed89e912fa251c0a78a690fea04a424e84b90b26327c5d289e1008e049c6ca806f0147028c085412982ea15cc0b7859714ea27840378d95014604a275ec71b0e2e27b4399876f06fa076c4f487a91d5d388e3ca877b0e3637060b8859d073e12726a7c1710e36076c4f486770cf212e465ac2890939183e31d8eb483b71c6c0ed860f0f2a16742cf849d101f1b3c711460f8e36076c3ca8a9d0efa1b343678c210939076e30781db196a1c6c27f84fd084212740b0880f13c62ad63d38afa901f32d430784ff0e36076c27e8421093a059c4f78a7313ce1abc38b89ed0e3227942a987871776203c6a7460f996a1c6c4f7871713da1c644f2868313be183c4f386af1d89183e38d860f13bd203e29f853b089e150455b8ab5180d183e38d863b03b632d45aa849d09fe0b5e06c8eba8437079410d41db8e363af44f1860f03b61c6c69589e70e3627bc0ed871713da1c644f286831d7a278c2a98bd311ce2bac47788b911da22ac3c38081196a1abc7028ab717760df4227857509fa13fc4f0841d0a6e14fc09f80ab0ae23a4401f80611b81076e38d871713da1c644f2868313de3af44f1855317a6239c57588ef117223b4455878704de32d42e2873512fa24444a386ad0d9619b44f38e05177605742bb8a690fc613f44078411175e236c311819303b633f416b8e949d7b32d438d871713da1c644f286831d7a1ab436589e71d86277c762cbf118193b0e3d38cb50e323a6a75ec71b0f4e32d44f7871713da1c644f286830cb613f427f84111d7a279c3578c0d13be13642db865100ae1c1c37f829b170930361fd8c0c9d7b1c6c31d8d2b08522e344ef88c701aa3aee28789aa996b015c38d89ef0cb61c5c38c8ebb196a1abc4f3863b0c2a184c75a8ebd010238a45c6828705023b0c3d387010e0e12446d185b100c609ac1ea4ec3897a1c6c4f7871713da278c2d08787085201bc4638b3513b93af638d8cb50d5e279c75d8ec113c634ac3074cb59d6e15cc38d871713da1c644f28cb51d7a3b0638d8dab8b1a162424e4cb59d763adc2b9871b0e2e27b438c89e50d06171439a808117761e0c3c389e305423a7c4ef858107f6278465a89e70c42178c287889b13562bac19281870ee60df41eb4cb58e321c6c4f283fb0e2e27b434185c51c5218ec4e186151d6a18bc1438cb51b553afe0f986149d773adc2b9871b0e2e27b438c89e50d5a3aec75ec9e30f0e2eea75dc4c10d5a3adc2b9871b0e2e27b438c89e50d06171439a87a70b1a12742c0828505160a444f084dd196a239c3aa834d06860f444ee831313b60acc75cc3831c87221c47c8772996b1c6c26e8eb70ae61c5c4f6871913ca1a0c2e2873512fa24444a38861196a390c6ca4bbb8e6a2eea75bc71b0e2e27b42a98eb697772eec6034eb793c615242c089e09d6b05c430a86131d6712f44c84ea78e361c5c4f685410a923a8e29b89e09b8308e438c871b13ca1e044f78dc1033e3a8c0e681e113ce3a9c4b34dc1833237040e54a9580ae048408c811f08de11a4238849d00c6231c11d8a950cf20a44614826706853ac615989dc952b015c2388469023204840318a9500f93abe02b871b1cfa27744a289db06260b9c143828107a20f5c0a18a8e9d5b1c6c38b89ed0a921c644f28c03180e379c34089e9069a19e413f87011d571cbc1e84ea98bc63a9e31189c29d4b2bac430876f0ed6149413e84a70d793a8e0f7819e9c87390c4ee4ea189821644367849c9d3f1c6c02b86510bd630e419283230542012464f849c929b17144a64e9d864a2db274dc0570ca213642f585b7064a0c8c0248da108960fac2164c0d8c42303274cc9dd0566276a74bc48908e93a566d2874e9d27282c0d689c69d2314fc29b813f02453a3e02e85709d1b02ac0914e8b80ae1df473687789d13015c00980ee9d0f142c4dc4e858aa615245134e778f2a39da741c4930ae13a0606c84fe9cff079c1734e7d80ae08f461b4e779cfa1dec3678e769cfb1c5c1d0839f1ce239ee366859d0ef139e62ce86d50ef139de38b877d1bae167c73846d78dae1dea73ac59d1ce7108427e4e7180ae005400b801311a939be224844b091a10323cbc79718de015c2c584ff0ef213f4736c16d154d39ae02b83af075a005400b801312dd375e2ce8dd70f0139a6023821e9ccf011c10e4e65851e0162729c0e109fd016602b80589c8703fc1a541df857a077a01cc2bd0071357e3c38d5e81170af404549518cb625425f1c68717c5077e3b181de9c4f0d6c713403983fe00e253fc02514fd2e8e0128ba29abf1ce46af408b8ec6022a662c50b1989330e39d8cc2999f00d46674bb786022eda66dc92919b535be39c8d6e8a8f1d142a34cd38e82334a5d7c5cb175d024e39c80928357188c0d54e298d9638a2128c73d04a1098e01b8262928b1cfc4a24c338e7e30ca6dfc30f1b7d34b61258d2c98470a1c6114d0b896e394a3dac0ab0f692dae02b80150026005c4584b1b96d6265602b8013002e005447b499180ae2c6a02cc0151a15)) (q (ReplayFast.packedGroup 6 0x42c4f584c5126a1cac74f89df0c3a130464f8eb5008e279c31389c29d3f18743128b5513cd388e32a844a926b042c4f589351c4626ac74f8ca91d4e277c023842109fa3aa632a8c9e9d4f042c4f58e231356144c4f18e67830e162427e84b11ccd3a7e08589eb126a388c4d58e9f13be144c4f18ea18b12335274fc10b13d624d47118b5d1355399e3d685be96bb036c5ae4e238a2e14644f189df1b9f16247394935821627ac49a8c2f05e212744c88dcf01b60baa6e7c28305e2042c4f58ca91a9e07ba6e0c6af13d1353e32a8e6681df0354077493593560bf449a89da9a830bf44ed4cb58f5a38da558cdc1156132b60c385be96ff206c5ce4ab19b9e0a443668d40819b14ac29281570199131608589eb0f0613144f78ab113da1e2c4f18b7f07420e7c24e858f155d2ac626289ef0f0632b465a877905222ac46a0c3a1093932d626289ef1b8232b608589eb16fe34ba62cc6550e112dfe26289ef0f061df4750877a956b1df453ac5ad07a913163c1810b13d61e143c489ed13c629d402b84c5156a1d8461582a7021627ac1ea850d13be136416b85bf052236aa55ac057021627ac34f875b030a14346a289de952b0a9c1ec44c5821627ac2628a75830e19ce28889aa898b015c44184d70ebe170216bc0570eb6363461541ef8a1a277a0f6c0570e021bfc15384d71856220c3b040dd81ba01ea0edc16d0159042e38d81db13d207b435f8d2b13be18ec5ff842916aa1854085850f09fe26ac06a80d912de07bc24e427b872a0f0c54341ed80ae1c6c0ed89e902162d2c4f789e70e2e27b438c89e503da1e0c3c389e31d3613fc27e82d713be1044685868118e630340c286ad0b7e16ec33f84d10dee052c2628a91196907b638d81db13d2042c5a589ef13ce1c644f285c30e2e27b44be8911128e29d432884ff09fa0324210841d195a19cc0f6849d029a03840b380dd02da276c1a5896f13ba062c13d41ed80ae1c6c328810b09fa108420e8cad0ce6076c4f486c50cf219fc34d869908e607b44ee8a95001a0d220f6c0570e36076c4f48651021613f4210841d195a19cc362867f0cf21a642398c7316962ad44d581ed0a76158c28589e283db015c38d810b03b627a45a586c50cf231cc33f84fd0842107434c8473156a1a6c27f871901561ed44b781ed033e072c18b85ea956b1c6c6a0853b18b204e45bf8ab500dd35062b18145029201bc5bfc327190519ce08584ff0e36076c4f48b4b0e3200b46a08d4f093a08f411d828704fe277446380df0156276c1598b7f0ce61c0439687a71c45353e08584ff01921c6c0ed89e9169627bc38c89e50b861c5c4f6897d1222251c0a680e102ce03744ed896f031608fc4ee827b87060acc13d85410a9214ec4f0427b8e66300c74a88ed11ce138426f883b15d61edc170876d162a09ec3f14b7f8e36076c4f4810b169627bc38c89e50b861c5c4f687331d4e14fc5bf8e949a83042c27f871b03b627a45a589ef0e2e27b435686c50cea127475380e101ba300c4ed896f11ce08fc575841913b932b608584fd083a108427f871b03b627a45a589ef0e3227942e1871713da1ccc3408d410cee19f435686c5093a03840b380dd13b614fc4b789e1047e13744ee8cad083135066a78d410bd5388e10b806e9a9f042c27e842109fe032438d81db13d22d2c4f786ad0d8a19d424e80e102ce05b44ed834b13ba0e0c159841911f620ec16d82f10bd5350602b871b03b627a434086790e32279438b89ed0d1e1a3408584fd083a108427f8651169627bc2e1873312fa24444a382f10e5a1bfc38084d504fe09642398063093a049c08980e101ba05b45ce800d13b625bc1a2818b13ba33bc1c182b3110e338a53aca750d020b5a2aac4af0aa92f2647c841896ff13744f042d78e36277c0ed89e9021613fc27e8d0b0cee1b1436182d7093929d638d89e70e3227944ef862107f6170c0ed89e902162d2c4f7871713da178c45088ef09fa300c6858ea690ef0e0c15982e08feb06042dd460f8e662f22085c71b0216130438b89ed03b627a4362849d02d605940b88ec113c61ab475b85730d821ea44f787330f0e1dac47c8b030ea60d341ea8345055201bc4ee410b8f521fd4760860f0e36042c3408e2310ee277403786531c6d21de02b871b03b627a408586810cee12e43fa849d02d6183c2278d4f0cf21c5c4f68e2313de1ccc75b8573068a08dc1a6875311ce21841b2806308d235044f047f58c1e1c6c38c81db13d2042c3408679005a388c143827f047a27743fa806f0ca61c0439682168feb183c38d810b0d02353c71189ef0ae6076c4f487a71d5e160447c89e116063ab2307c71b0e2e27b408586811a9e076c4f486791c4627bc3c1878713c63b0413f84790e021cbc1eb410b8e361c5c4f68e2313de1ccc0ed89e90e32279408587830f0e278c2c68ec10b023a7c15089e113be11e4262860f0732279c4ed85c30c4233041c98eb0898b1c6c1eb83251d7511e602b85b1030a31cc382410b8e361c5c4f68e2313de1ccc75b857303b627a43a788e715d61dbc1be810b13c63b043d58eae82171c6c38b89ed1c4627bc39985731d6e1d3c4738aeb0ede0df40ed89e90b46042c26e89e10b26165c24e8e7d13ba251403789db0253079c5c5410b8b461c6c71189ef0ae61c5c4f687331d6e1d3c4738aeb0ed6) (q (ReplayFast.packedGroup 6 0xaec4004f3d8c26186c31c81f49e7706f41684f3989fa13fc21580d91d113cde31c86149977041465d4f35851a07d2799c59f0b3a0162798c2e50c353cbe1a980931afa0cca796c0db06220bb2551c6cf154537262c78dc89e570a7410a4f2988e219da793c429007d3c96288850d13613c6678a8f189e47399430c4f0d88560e6c1cc8f0c9e4310a430d4f1f87220d1278ec8830ec13c6e14187049e3305c426082911e2f004c00b88ce9e2b13040b8829100293c4e06f85049e230e6c4c8830907323c3e74482ea9e1b00547824f0b8d921b2c7444f0990121f5a780c6c71e0138ae2388e2a9e0f1e741e9430b861630d2782c4290856004c01f445f88be130c24683f09e070dcc0c44f018f3a1dfa77fc92b01f53bf675e87028227161c0894efb8642061c07b4db58d6e36d277cc31116453bde31f8e1e9deb1e240454b6f983e1dec3668e88899b1cac28482f10a1a28d450d84cd139e0bec4fc85b9902e036c666883716b22642266c2f1008e2dbc0c380d91906030477a829d05463a2403184210b12133422284930b713bd60238b6f01aa061c64180c11dee35c44fc80c9042a073477a83cf06c221dc5054ef7837a06d4031889909a610741ff84449deb011c5b780d91b9e2642779c72b0a120bdc1818a3513f236144db4ef18a9214aa37dc6fb0dda09b2777c37306e2018a776c1cd03aa205c4fc4eeb8a7614dc08c846900c531c61b68c708f231e446374ee98e861d045034aef95de23aa5f7c6af17de259a773c4d9030216fa772c4d1159d08ee11d80148df316e437c85ba9dc70d941b180629dc30dbc1b680629dbf114c5444edd87220b9a35ec76d162a1af276dc6c30d8a004a76cc6770cfa0a2c3618d5295c7146c48c8ae29daf3b5c4e7862714813b5e30f862d13a138b6523862d13ad015e02b8e2c801b015c0064d7b80ae35ea675c05719d5348e02b8d229a4f015c6934bad80ae2eb264ec05719392e9602b8ba4802b015c00a401380ae004a00bc057002d2cce02b8b329857015c6154c3780ae30da639c05718e52e0602b8b80970b015c5c2469f80ae1a7a5c3c057170d220e02b88829167015c459404980ae0122025c05700952a9e02b8aa680c7015c0314a8f80ae2a3a34ec0570d393b567698a470e2e2912769c71d0e322962768c10b13d61c845224ecf89be13845464a7d8c4e075453e872a9d9b015c1a18345046e04640314ecb85820b142f3813309021f5a764c61f035e2b0412b82c09d8f170c30f85e29c8b17147224ec584ce07226a6c3151999305e02b80171a99166e02b85990b36305a650c0571942167c2ce80129943015c2cf859d002a32844684ec38ef639941774ec193ee075451b4e2f80ae38ba75ec26b04d20b4275bc553180d3ac602b869d0cf1384e36e8e129d5f1e1c72f4d5380ae005c6a94e6d80ae0bac30c8e6d0c293ab609f877098ef029c0714c1382e231da429cc131aa9093e17981d50c46170c0d685e7113622944538a7910322bc472e860705b20b74138820505820b142558159049e04cc3ef88529d4f2f0c72e4ea39d46297439b8a329d471ccc39e8a309d1b28bc39e8a5a9c5719f433b828b0481217e02b80150026005c42f4dab83aa18a43034b73896e0fbc2394b13803a11b4121411380ae11a40318563022614ea558c0df05dd06de0db8c288ee3059c746449d8b761bcc2dc40ef893a03bc25c8e9e81df127407788d715d62ac44f7837d098a1dc458984bf0cee27a4702842b13cd2c4e71589e10ee236ac24e808301de235c575810b13d62ac44f7837d098a164c5b9853f068219f44f48e0517ee279c3568b1303dd38ae3b8849d01de235c5758ab113de0df4262873d0eda1dbc35685750cee278c4f48e0513ce10ac2688e2a8ee336ac24e80ef11ae2bac55889ef06fa13143ad8ea70ee21ab475189e10e7a1dbc2b98575098613444f14ea380ae36ac3ad80ef11ae2bac55889ef06fa131429b853d0ae61dbc39f873b13ba27a408c869c8ee303bc46b8aeb156227bc1be84c50eda1dc439e85731d453a9e6d586810e3a279424e80ef11b2227408589eb085610844f389df0b862e5a6d5c49d01de235c5758ab113de0df42628ea713d238144f3842b021627ac55889ef06fa03bc46b8aeb13da2ae475389e9098a38144f38dab0d5a184c2f687229d4f13144f680ef11b22c0c55889ef1b561a04601854111ae2bac1be87330ede15cc24e8ea719262782753c4c513da03bc46c8b03156227bc6d58681126936ae08589eb156227bc07788d715d60df426289ed0e661dbc2b98ab90d5a12746d589e90cee3a7e25b84fc9b572ac44f780ef11ae2bac1be84c513da1ccc3b78573093a38144f38c3d885613f224ec10b13d612740f749358a92300a2fac1390b7912762fa8c2f093917d607788d715d62ac44f7837d098a0a44146828916ce279c70289e90cf217d42628ab113de03bc46b8aeb06fa381434a89e88beb131455889ef01de235c575837d1c0a27a40858c3c81df042c4f58673021627ac26289350e563a7c07789df0a26189431889e313ce270c7148daa81df3a7c08589eb098a24d4395861d01de279c313861f13862794023850913c6136422685f51b560a4414187029b5712746d58c2081df015c58e8a7315aa0a440b880ee9d3f042c4f584c5126a1cac74f89df1ce6) (ReplayFast.packedGroup 6 0x3e4c7d0900119361caa802ca3b2007142c4de500191b2235c44e8aeb1fe225343b74fff870627fa7fecf8500de28447fdca050a2628227ecca13070628024a6cfd9070625327daca4914ae29747da8a67180d3fc65098a4f14aa280435784189fcb28947f28a5a929b25345054fd99fb227e24a6c94d141d3f664fe8c9712913e8650889ff07063e823bac1ad13d9110615087048813004c09143b78a1228e219ec33d0c8e0cf41db849307531944207433d9fe210247ec8775075217cc1db844111660db42d5801707d60fb42c9833c8b570a24141826c88830ea42f984091fe23f643ba83eb07da0edc2498ffb0ac6018c2d5833d8a7e0d0419e826d0dfa11027fdc3b7092610247f883ed1fb21dd42b881190a7e0e4c7e24fd987da19f47d48a65068214fc0b88fd89ff3144c4fb4ff793f20bdc4f24fe58a2628fa1d4cff107da10241db83a911663f947fac2370cf93f961d48409076e22cc1b68493081e19547d88ff107d60fb400e877507263e6400b871f0982071c29f83410881130e28489cc87533fc41f583a909f9110637d826d1e361b9c2618016875310247f883ed07d63ec41d483b70926103c22083f302e23f947d48a650d86005a7f2c1710b263f9400b43a987520eac00b85990d9a130a3bac1710ee93dc600a8f709fe716543ac8aa70ef13fc61db8fe39fc610b27f7c16d1d113fb65088bdd13d53fae4ec89ef19e627023fec7fd147d16ae2c185ab0b523c6c00b4fe98ac6018a7f3c5131479303e0418c0e881317bc2044fe38c922df27ecc4c1002d29ee5098a01149e296453d89d69ad720ec3e1872b142227545268d6b13fd1d662ca84fc88131d641db849308123f8c0b8852f0b263f6474485009e370a4478d4fe3876e124c7f0c40909f9303e04283b08eeb020c0b48c0f0a7d1d661db8b931f6210b400d8fe10eea14fc0b888b30eb2005c2608f99854e3eca3acc29105061d643824775876e124c2078441085a3ec47cc8b9307e61dd47f181711f8a19447f2c28d052215cc1be861d0b02186c2b88f85029205147d0890f05e2195407e839919353f8e1db842d1726006c7f0853e8eeb006c7f0853f02e21dd43bb85991e36005a7f0c13f02d2048a7efca9b1fbb00ec01f85029927324c0094fdb93f20bf44db4fd9852219da7ebcbc31c09385670a88d09f8f2a6c7e38536876f17bc1db4fd594b63e6c3954fd39c0a283415683531b02024a7e8ca551402293c5fe89d69e5f0ab47974e35941a38d44e34f7b9f0a160c78b801700263dec7384fcf8ee214e27e6cd8d00c53f2e50889eb055a0cca7e4c6af0ee53f1e60783ed00fd3f0e74989dc9b8337044f34f9b94060bdc4f74f718b263efa7b5c7851ed53a7e52a86af149d10fe21f848d09b50ede1db8b930a6e3dc47cd8e9f1f863f162c980169f872e4c7e0c53d1f3f04844b74f7b8f0a23427b8c393076d243e7ce8f9f1f6a1dbc47d87c30e563dea1dbc3b717263e6c7e08f71121d3f065c9853c921f005c009890f08193efe00b801312dd3ece3d187049f273e4c39f873b141d3e4e50a874314ad0ede5c983b70a792cfe59f88510e2925ce4b98a130e8629521dbc0811f66110414182911f623e643828399076e0f0428080ab0f6a3e4c07e4fbd8a1626ba7ddca251f73141c51f4fb78a1228f27dac95514b93ece026840f0036243a7d8c43f091a103a7d7c50914693e9624687049f3310e41f5804c9f07145c4e04e9f9d3e00747cc8fa50be63ebc00a811f02e214e460784691f053ebe1468fad8472067a7d2cf991d3e2e4c29b8171072600527cecf651f493e667ce86491f313eae49b873f14253ea61488fa7851219e27ccc01d081a2e4c02f8f989f4b0eec52e4fa38f5a1c127d0cf7514b53e7e44d88a115d6237c3b7872b14b53e7600e840700be121c7cccf991f3705c40b485389f330064091853c9f2f164c27e4f958f5a2d827c9c13b02453e167b68a5b1f0a29727c8caeb1c093e3e4aa8f810f0e28d27c6c9e30f0e27ba7c5ca5d14aa2fbc5274f89855a2cfa0a0c0f901f605040624f878b961812760cec113993e163c58a3e9f0719242034f81982a3dfe2f3895113d206b44e94e9f8b263a7a7becca90e553dee5298a45129a29621ddc7330e7629521dbc3bb076e1c127b6cf7b1eda29627bdc7850f1228f274fce9f0a6d3de652d89d914ae297452489ef1eef1a0c5db4f7594a629145268a591c0a2cc44a84d499a92294a7b9ca430d5e29027b8c5930a6d3dbe7b38a429edb1e1c51d4f6b94a625445224f69948e25b44d08a4f13ae28044f6824f8556093a7b3c73b17dd305660a8a430b9629027b2c7330e6a295a7b1cb310bc53d862a98a349ebf17bc2064f5d891a101a7adc49307e13d660318f5788d22e927aac16d02ce0d2a7a9ca4f0a9228aa7a8c05f00c20dea656c7ad19593d3e30f8e5d15ce1caa1c0c5090b0228fa1bfc37f070229a27a6c1d30d66181278cc7ad030e0c7478c83d90fd20a841538f4d0b7616fc57d84d71256018c0a480fc9e9b16342c48f169e330c740c387ad1dde0dc426b8d9d0b7e015c2c685891e2e0a841eb8f190e093c5e00a8f169b3b1eb46ce4f4b853a3d261cc83d692f70aa44bd4f4791660ddc2b38561010e0e4408f83d107aa0c440c44f458d861b147444f4387fe111c7a0c48507e1086e0da821a9e7f))))) (q (q (q (ReplayFast.packedGroup 6 0x288a62bcd9700c5191e2da83d4838f3b8c11b8c49038e0fb61538ee304d90ea677183468123024402684930c8e0ea219ec88307aa37141e84091867a01341f688b30122348414d85610ace0fac24987a311060f541e88c5701da1402487c50714410fb602684930b0215c40a5814507da0244298833d07e616542cb8f850bde0d144874e1b8a1a28721f6c091009a14bc80f8d2081233f8c026c04d01220fb429b4d218b26165c00b4c1b9a4228f2577c64112552ab62a989f692ab154c51c48c7868609fc1e845f39dc617cc0314091809a0fb446380910ca2191c00d895492b701bc5094955881e017c4ad853c927701bc60d48c781221c5c49d87830122191c02683ed02a209dc5568f9d0b020cf41f9861d118e295c52e8a3f149225543418553114223bc2c98755002e0d341508eaa918f02443298647009a1c6c49d87831f620fb413b8aad02a20cac2c0863b067a0fcc30e8593002e0a8439787051cca0b9c463493b8b02024431d86510c8e01341f6815104ee2ab47dd86531f623e7460a853d02320cac2b9833d07e618743d4871b0b26005c150893b0e5e1c141a186ad1cca0d341738f690ed623ec47c889f16063dfc7b08752955b166429a8016929b286c28789b6887f0bcc15588dc812301341f680910a6d100e154830f079d024602683ed0036100c21f853d04ee386c048443f929a100c02683ed00360cf429e827712b6386c21f81391f4a3e124a6c595067a013420183ed02a217bc29e801b12b604e413b8e1b07e6243e2b9861d1f4a381c487863d0caa2ab4184831d1f05243e70382f10c3a3b6431f8fe5121e284452c8a53148a27544a686830612252457789ea921f3f94178890f06123ff27d2c7ad0b060f5415080169db3187432c82a907aa0f3c3d682f1061e3f94487894c8807100c1b38091080538567bd8a20887f16642c28017087e3f1a201c595080517ce1179028880701341f6815104ee14f470a84030be60d8431a87228be7100c371811907d6007419e83431db2018412182870c35100e08c85f308060d84391440388063b8a2f9c33d1f420d0c11085f3182a3e741f9861d1f4a29645298a4d148a254434186af11362acc3364fa586863b641ff87ad1f1f14247c5c50d14313b6676c80629ef7141c51d4f5f8a1a27ca76cc22f1f8939060d689d48be717cc201859300c6005c11786fa9c2b01341f681510a7a046413b833d1c2a0d841a18e41127709fc49d4e41803a090c00b8b4704b20d0a70ac5ef0e452e4e1178342968f12cc2608704927708bc1458fa500c5054613b8151203e005a463cf69118e2d1c7c748c78f0e28e47608967146d14d63ca8c1e88733e747c5404d809a191c81c404d867a10e40268535118e17bc5c99052918f1e0c6248761118e2a6c46888d50f0a1e0446748c798923b64720827711a2235403e878b1ef616144694535918e0cf421c804d2096414c24390530a6a0d2c11b836500c5231e2f7804d08720cf462490172096013421c8e15067a187446387611ebe121c49d48c7918e1b0476c8676918f15cc46384871d9941260c28d449db314d41a248c79c8209dc33b8ed911a2231c46788d50d5a4122829c53d067e19f2825c04d08723bac11b833d20951e0636087809a0b16047c2404d8bde405c82c843920a6341413b804d1c2a0cf41b39056a0b317bc70a8722a0af0d0c62988e30b263eb2829c439009a0cf4826823320970d8c1a14fc78d9e1e74220404d809a10e470a833d0c3a3f1c2b98d051c8209dc46888c700fa22c4466904b20a6233c357873b15da1e0c7bd905586ce1d82829c4390b2a3f1a828c5111375413e28889c0a09b14dc29d84870232018a825c03b007a0bc417b82ed003d4126399830115d9013631a863d0099411e25e84c10c354116119819e8eeb1dd44eb50418f5a16da81fc23f069538567f185ef009a194421c833d207e39048208e150a6e09dc2c980150472372a821c95114ce2e9a7d6cfad0029410681a903f8bde2e4a81ec1f305cd3f3e7e784fea077299c2f150398ca2013281bc9370ea540d62c085369fe33f445e18ff0a0672f0c20c4a7d941e274c53e89fca06315cc2dd502f8d5e2ebc4b3876b006e09e4254815d112538862848a369aa7016474482ec815702ac01d47fb8d8a3b6c710801516d6217c78b8e711aa6234417d82b307061fea816c3530832276a0a8c46f02a140ae1189029853209b253ec2b305f629f211dc23b033d00a601d803d0051409e23785830a6d40960aa810ca0470cdc19982750459404639c901098f704f463d44398bde10e270cc1471c3140861e883d506423102612c2b313fd26564ca8c2511ed2aae555872aa03f19dc145867ca03b0bdc18189aca037282c20c89f8a03328344a289fa823b047403d50178caa01326b5cd6b11f540560c08d44955b2ab4809cf8500dd2ab65088a0b138e3f0c50989dd141a28541808aaca0230d4c19b40a7814e25ba53ec38314f9403e11d8678955b2ab4564500d8ee2140a556caad1aa93a6660c8e98a00f401c174500b830e3512804cbc30ee540063658b3185423e8a4a6ca11148a294c52c89ff0d0625145988948921f243c3958fd911b222744a64439809a10e480050079d1235844b75001885a10345c9853d00be1dc42804fa18702296a7c1cf851f42296c7c18a3e9f43) (ReplayFast.packedGroup 6 0x274c1808bb7035a2b2434088df0f8a22b4138850914723f8628d8ffb0d5a3f827fdc7ad09b216046c68ff19fd216da7f0cac911ae2bac46f88ad15da180c55c8fd3895205747bbc5091125337e35c8cde95cf305457389d113ce3ddc5204be99152236447c89670e5638140e682f117d12b9e7e98f9d182a2b9a72dc4d9195937c61c8834295cf1abc57388a911f22ebc72d876a95cf1abc169889d160622d457390131be239145d386831f860d34336839120c937c63578925139e279451a8f611de60c0446f88d715da22b457585791e9a37c47024ae78d5e160427e8e27082227945d78ae71de53f4e7ce8f7d11b222747e989d113ce29047eac1ad1c893f4e7be88df115a23646548c150d5e2bb42b98e271f8b273c5e589f887bb098c2f38685103a21c41ee827308b229b2713c8b51606301c8358ab69be31d3c6f88c070d12264c71389e49f23037c789c41d007d3b662c083b699730c244eb8fb7060a16e44df4be79e220f425b6c7ad20be16ec2db81851557135c031492f8a1a2812447c8b911f9077e38e81de8ff71ebc44340d381a600ea3f0c4fd19aa13fc685892f0a6e14fc2b187708f73277c17b89f283bf077c3248fd487db32b44e041df8e42077a08bc1170a75077e1f687e10d2a1924325861d03be288450890130f7228846c289268f73284480985a313d60ab452c835313aa29344b489311f5640a428d89ff03aa0e0c1798ca5107220f441d882d109222b447d8acb05863f2c19881a3013a088454186790d5a1fec3048773029a1054209857f0f72223a0efc3ed0fc21a5481486490c9618740ef8a7b8f0a37124adca011fb21d5a47ac353055a0cc20efcaab1426275c51189ed12b6077c18088f514f52aae5558fab16da404c2c08d85192a2f9c356867708e2342c789850501c2403c01d4c958a2226a25f3cc5f1592235c575876d00722f9c4ef4c5f86020c144d54be7807214644d54b6d940a3fec6c28519135d2aae7d58f7d11ae2bac5b68aab14192db6809858116da1ab42f8867696db1db420c89c50072276a555ce9919523df446b8a7911be22b44e389f103aa0b740648aab0d5a19dc68585009557032457686090ae62cda53eca1113aa294c52689ff05662ff40ea8383115e20fc16c82e105e20be40648b6d13791f8639087e092e711dc03148e9938e0bec4f847e18c3a0fb432586490fc23e144b98a2514b618743f08f8511d216047d88519138125ce5f38cb891eb14646c289be8fc31f845288a5b142a297452b89d913de0ab41a9830115561cac46c8b031bd213b45ee47e192e6146c3f089a1149e296452a89d713da256c18085a314fa1caa3f0c8e912e61f845268a5313aa27ac508803920260d4c702858111f214ec42480ff1f951f864b9851b11ea1f844be89dd13d2279c4e190130b4629f456483051b0a26aa53ec8df11ae22b45758fc48fc323d43f08ac906020c0c64a8d8513511f864b9851b11b2237c46b87c3160620b442488ad15d6317c8098bdd0b4629f43f089791f8a274a3f0c35300720c047028ab90ede2c5409a899b12ca1f8262fc8df115a28344e38a0f06021abc5d78e5b15d923d67be88d911be235c3e18b03115a2bac71a88f513d2279c4ed8bfd138523d647a8a7d93a23fc452548f594fa1abc7e9841900722712474c8f511d23e147ea8be79db21e144ea89eb14220d4c1568be7115217bc2088c5e97cf20b46798d85137923a62a088e914b6285452e89d913de2f741808bea91d323a45278a59142629544eb89ed03be0c045f38e0491d315044748a4d14a63fb44ea89eb1422239c01c8f9091d323d4169854112e6146c83a88d91fc223a283acac903de0c04816c50d13913f8646c88df11ae1f0c58188ad15d640dc7f089d11496279c5068ff180723f4a7f0c9731fc225f44ee89e92026168c7e24fe186a6245c4c289c7141e0c043578fc50b961a247a68e0515da15e471348f58a8223d465c8fd594b635a62868a2499733a646048ca91fc21e144578a4f13ae28047ec8cb898133a645268a5313aa27ac4ff8a1105e62ff40ea8383181123d647a8a1514ba27bc6b48fd491eb3fc48168f7d149a294c4f589ff14221abc1a988f4a05b236446f88d7160622b457590371c6a40b41a98dc08bdb0d8c12f834287db17b41f650738aa62862557c6cf05420a4a2ccc599155d41c63668704a0df3ea40b89060969f2d3c3b6506d883a0fc2835c541089e14da834c2f105cd419e0908a9b1b1e0d1429f8fe9029612242b8506584420d0a537cd8f14dd418e7f485baa08b0d8c629904494df00341a2407f94de01fa830c013182d417e7f48f8ea0bb3fa4775505ba0522a0c82cc40b09f93fa62af8fe8a0af17c429f504b9f5240ba81ccd0b0a0940be3628e7c9c23005c7448e10a05311bc36186769ba30e4c6e84ffd8ed61abc6ba43ed87da19242c08ffca02f1f7c41281769ffb3e3c70a43ed87da192470a83ed0c923e3a747c0611d1d3f964e68a3917fa27da7f1c34506920a241214fe18f0a3f427e2d02f1c09010617982ab03aa01027d8c1870df13e963458a8887db0fb43248f83a06a17c668584fc87db157c2b180630c9213f46858eab0be20fb276ccdc514b13aae29f8121046608bc01f8427012117be5268baf14a5024600b811f0a7d013602684930bde02447f04dc58a1a)) (q (ReplayFast.packedGroup 6 0x32b44ba4be7811a022430e820b03aa26043d683091dde332437386c317cd34ce46b8aeb0c3a1ccc2d185730a3604dc3b68d098d5a332626c87ad17d232e634d8d8c97d3018c0c2906297c73bbc1c8820f068608dc0314bd18d3211a42af849896eb2c0c44e868d1d8e11fc60144f18c3a170c46f88ad179e236444e8adf0f8a15cc44c84f113da2dd41ee44f18c3a13c25e7c037006a181a278c73311ae2bac28d85a3026e1db4356857309e12eee2e188d9113a08040d58adf11be22b458181ad150a179c3ea8b9d0fae0fdc433800919de37d43db41378b86235c57588df115a20443b4815d1cba180c01a8136913325f41808d72847715cc0ef807f0cb229044e7823b15322264505871f00dd226634b8ae7046e0db45418e47113231245dbd02920960d240b4801495cf22cc775423b8c3a15cc16588d715d6291c11d872285971cac28882fb136e33544fc423b8c3a237c4568faf0e660b2c28d8bb704762b9a165c26f0d761db41be83850712282c4fc836114ee083c184811f18e640a46a9423b8ae6126c58a84ad09520df430481cd03aa27e427e8ab116320b9c20e803f01c20b2c11d4bb78e6615cc0ae876d16eb1ab42784ae78b4625744c98892950b0d6c72844f18f5a13647fd84cd8b6e1a6c7f441378952224a03fc1df0cb2187403f813709e21332486c61d07e62f4402644cd93a6292c60a871f0999217612d8bce899b217446b8aeb1f3a133452a485d8e563b6442e44cd8ede0df446c850914721eb426682f1060a26ec0c38d4507a6157c77744cd933625943b586bb0b021332278c1371496077c521807f182a196438f861d121a236446b8aeb1f3a13c2486c57313a6217439544f194aa274c30e857309e2217617d830513fa33544dd44f191be22b4408857312ca266c1db84cd8f5a13645818fe10d0237bc2db400980120744022860684030ff434685e282b7075416f815b1eed04de39d807f03be196430e820113a2290409b885d09e2133242ec61d11b223e4395876f05e20bec182837d13f633344dc44f1913a2c0c27841379482187428d83df11b204dc266c71f149d0f7e2b9872b05f60c144fd8cd5137104de2b9892912c2265c44e8b03116a39144a88c07174e094c2a0847f026e01545ce887504c62adc6da85791f2a28da131c4a507bd080639d807f03be196430e851b0d5e1334100890d12f2098c3b588fb11562ebc13a871f13ad09d639d876b11f222d458188fb113e2eec7228951174e2adc23f8253026e128c66483de84c71c7c2b986af13ae389c4548bf1175d080660a82630e3e0bec35782010ae609d44c08a8513410806357873b0ed62fbc47d8201113e22ac7228cb91fa109d617d86af0e763054217851b10ba22a447c8baf1c0a2b9c44d88a1156609d242ec2fb0ae60c1444e8b0309e22dd450044f192a20e362788c0684eb12a41c6827514da34241f0804508b221c4433438d895200dc0ae80730fc62174434838d07c601143f383e1065e19ba573c573060a259c1008e4516ea3f42542ce2717d1098e39588d715d6237c4568baf11b21abc7a7873b04c62bb21f1c4a907c60112131ce0506fa227456f81d5039a1abc39d826313021a4e18482e684c7057425488b503a207540e9803504c601cc67e885d110e0e3415d832f199e0f8453644cd80fe1c7c0ef89cf00fe187428d8693060a26dc2668eed12cd22f60c38afa899b22bc456883f11be1332349ca4712ba264c357873b182a2b2457688df11ae22b45758baf1e9a3f4c702407f83be305430e8ae70e8e01fc4cd8965125a290c4f489d3176e06b418086810e56236444e882d0bce12041fb87a30d26091467d88b320aa283a349c3010d2622f445f87db016e34cc54282c487bb06b4180872b11b222742f383f711be22b43e28271105a2edc6b183dd0e1a3b247658d8305890f76180872b11be22b46b186030c0a235c57588d915da1db4254815d04c6333c67e8df480ff077c5738c150cb2187439d83dd13a2279c5208bb706021a04395804d11ae2bac3d18be31a861dbc1be8039141a0d9c3b0807f0689350e35687a30ae6142451b856109b23e8c3b083c70b792f8e180872b11ae2bac39d8aed17ee15cc1be8039141a0d9c537876100ff0d0c08f8121116608bc119807f16d52a662b087a116c10f7639d81df182a187428d86af07ba270c0778a99115a237c47e8f7d0e561dac6a18c5e9533270c4a3897d0d5e1cec4b38baf1e9a2ff40e689db05ce0bc43958aed11ae12a45758e0502ba01cc42e838d00de168c44943dd9de61abc39d851b07ba2a6445688df11fa3df42888d510ed52a664bc8943121a1abc39d8967039a2f8c54c8aec97c70bc4654830305d6036c4d44a99975e12a44b3873b0e56236446b889d105a2bac5f18a991c0a057413c88e100e629a468780b710ba00ac1c68cfd0556221a1eec6af0e760c043958aed1e9e236446f88d7113a22d43e288ad15d62ebc1ee8e049de71abc39d899312ba273c4f283011de62bb446f88d7115a2bac5d78f4d17fa41921eecbe304f212a439d8d7300722edc0d683dc95cf077c30e8f9d15ce25b44d08a4f148e29544eb8e9f13da0c043958aed1e9e237c46b81d303aa22b45759065175d2b9e0ef86590c3a2b9a832ce050952057401c84a095cf3e7460a8ae7133625945218a4b13d2) (q (ReplayFast.packedGroup 6 0x2e451d85770af2230c19a8cbd045902e62b98cc880eb01fc52c81df148a187428d844100fe002434d8c7303be19645268a4513aa296403a81270e661a042e1899d12d224c4217861d052e28ec72f855311860cd447688e711e21f544558aeb112e21e40e98b3901710a5e2c0905c80eb049c34085c3133a25a4498861d0ae6417451d85770af2397c461833511da1f5445581d314d1002603f800900ea28443d1871f052e01ba261c57314221e8c38f806f0ac22d8203ac07f149a130c529873b0012275430e807517de07544ff87a306ce1d8445982a71e8d01d603f84c314a600244ea8a4d0c3a15cc3d183670e3e1d844f588b3054e3d1c27f89ff01922ff417981d500e9130e0ef8659001201345df807f0f46220c38f8761205227ac45985610116130a3f5c71f13d51a4e416853389ea0b12261c0991421002603f81df148a187428d8a59001211062208275949a294c3578733133a24c413a876b178617ba220c1df148a29642b9861d149a294c3578e2709fa22a420885ee882f327479488d0829f04848338b0d0696165c11e8012817329a4263814f0b4d002600481df0e4502665b581c6801301fc52c81df009a291452685c313aa196430e844114762744508853309860cd42e188c30aa60af4399899d12d224c4217823b0b2e164c83086c5201e234404c869311f623e443f88ab160635bc02a87bd0fae2e7443587eb00121ae46b184168013170c00487b719de0fdc28580b909f11a4e3b7894506fa27fc184891c898728ec19a85c311861ccc21784c3177629dc35c8b3911f622ac5e58e5d13fe07343494a7794760cd42e188c30e6626744988be711f623e45818d6f00aa2e744358a7697cf28ec4a28cc513fd2eee51d8733133a24c41be876f11f623e44558b031ade01545ce886b14ee1ae45e58f1113fd29de4558a3b12d224c40048cef10063314612453380fe29340ef8a4513aa296432c85c3088228ec19a89d114221874461899d12d224c421785730aee15e4299822d00be11a429f87698ee213fa299c577133a25a4498837d0ed22eec1c188ed13fe22ac1848e5d039a0b9a116c7330b8608b435d8e3f03a508b653487e310d208b219ac1ab0d1e14ca116c81d0cb61f540938d6f06ae15c447688e70a7622ac42380ff001208b419a49d186c22f9c6c18a77068611a44e8811f047a40a400b4be7a0522dae1c9839520c1130e36184cf08423212220c4d909861eb45088b6b0b0e160c83086c508812dae26c84f11dde1eb430e8be919920a9c35686c30d8a41840c08bab13fe40cc5e54a83874a0e8c83044c389b213c46c184c30b0641ba4e8ce3102422342461c68d040214ce5338e5e898738bc2618a9b1c9214dc468846f047e412c1a4811f182d130e7f482371506391c1a488d10a6638c211dc47120d9056e7718ecc826f145c4ba407f80fe077c32c813702b613542788e2082b7230c7104137826e077c03f865902b608ea165c7a11e39056e16584c305961a5c026861d13a22efc0ad88d715d62daa0adc15b0e552efe34b846909aa159424c4b6b8ede0df428488830e3e3b3454cc06f14110b2e34b85610f4213643b084f1110508ee09b81df00fe196411d8a471f5e1ccc4e7861d1532235c2c082ca95331eb426c84f115d62a6211dc1df00fe196411d84c309b213c4461c5110b02230a11dc23b121a2daa5ddcd6f19792dae11d8b6b0e663eda5b5c23b16d6056e17882fb06020c1428489e313ee26d40ad8ccd0b263c425b5c61d026e2bb4356807f16d6017c7ab4b6b8c3a077c32c842f026e08ec3958aed0d7201fc7db88d715d61dbc1be85c311be22b45e788d9113a2b7c5818b7503562eec28489e31b06282465e855d1ad9274628483de8477077c03f865904760c142c089d095331dac35688990ac641224e8c4d909e2230a11dc581047522666398fcc87bb1b14150839308f20f5211dc1df0c3a1cac46f87c500fe196409b823b0c3a170c39588df115a2f3c46c889d15be136427888990e6637bc66489ed0d5a0f7244cc61d09b213c46848aec84771364278861d17ce226209bc1df00fe19642b9823b026e2a6471085731532130c2b98a990c3a2dac4e8872a96d715cc180871f01de01bc4ee8c7115cd27462b98a99121a18742e188df115a2f3c46c889d15be15cc54c86970a121c7c03789e314120f7457386ad046e19e21efc73f177d04de0ef807f0cb2187409b89d1149e0f7c710857311ae2bac46c8b0309b213c439987ad19921ab437386c30d8a2ae45b5837d03020f546ec85bc89e31a640268bd0826f077c32c8137098615cc26c8511195a26a209bc5730c3a13c409b872b05f60c146fa413789e208ec0ef8659026e0bec18285731beb14240adc9f719aa26d209bcfb7121a1ccc30e88df115a074c2e18bcf11ae29e45758573085e146c2848137162a056c44989f7177605344f18d4389fa34ce1848421083a3c4448e9006921b14244c744f18ae6077c03f86590c3a1364278872b060a1eb4461855f0b6d230e26c87ad199232b42df86c30d8a060446144f183be196426c823b0b8615cc03f88d911be22743e288ad121a13c45e88d431a6637be30e87ad1dde332435686e70d861b145e58e71140206045d541d383a61aec72e4d839c5e3b326a8c511137d34ce26c8bd11a65350e26c8be7060a) (ReplayFast.packedGroup 6 0x144427f823b136a03545488be70075010e0048785008611746e2408f863606f410a404383be00243c287890086305419587830c3a195403a88b30ac21c7c4e68a35146e0f7c4c7895913c60a9c7a38fe513ee22a412782ab09ce221a03ac0090f0a3e1426c8cad1aa1010e0ef80430cb201d42b288b30ac21a5c77082a5046e11040d98e4711a501d67c283710ac63fa41548ee318e608dc0d984411c8e2352021c6550086159445985610d2e3b8438f82370882071c7238bb711a5010e3c18f8509b20dc42b18fe9113208dc36186c51ce2047c1ca81811eaa05ca004c08f0012195451084cd0c3a077c0048655008601d404784351442291460a855714223dec51083fb14a61cec526899d12d224c43d0871f13d60ab43e788fb11f2227c455884906da25242f78681082a2d1468f47cf9c0a09d42bfc4d72081155e00486550086023c21a8a211ef6155c0214435886a2882047c009011e15fa3ddca1d02be287a2bfc0090caa386c28680750afe187400486550086287c38f87bb0e561f843dc47bb8d5e281446f88d7115a2bac4b38e05083207341be8b8b13e515fe02180090caa117432a8f8f0aaf1e8405c869f0ec2364c77044f184e62e820afc73b189501d6004865502be288403a84cd8b023dea03ac0090caa057c0218a210a0e01d451d4117822e2b9a0afc00902be023e32a808e82bf010c004865502be3e3a22ec5611f1d10d62b08f7a84eb0df41c1827513fd0db644e88871b8e179a08bc2a50d2e11041b68116882f0c3c0f1891d005105d650482ad13c5057e34b86550ac21e841b88761205205d429d813d00c6097454786e50d8a16f40af840887d308c4758427591060c3c5b241758d2e1104573836d054a08dc0ba40758ac2409c72490588087077c30e851b008601d41f48a4504ea29621f4c0750086002432a81df0db63e746e28e1b1ffa23e47c78d750b021abc71342798b023e0a03ac65b0086077c00486550c3a146c03a893112d226745268a45144229642e1873317f609e44f583e911f21dac3b786ad06fa105c508894513fe3dec18782a90caa0dc43d683d707a206140c0818700c62264025826709a208540f38058882f28847bd8a2106fa143c4de814f0b02105c3778cac87d30fec2e1889d16062b0c1008933150a069c5ce87d710de33bc22e888705621edc20983e884f31954510850f0a0e26f451d83711dde061c5e1407583be1c8c0ef80090caa1fac03a8e1a82f70a940bd40758b8601d47d5804303be002432a861d1f1e09e42c08b6c881f0aa418d87ad1dde0f421b8c4d709e109e6030840f054a1a6c02e827911f622ac7928bbf0b02230c1b881b284f30a943b7837d02f70c6c1b887ad07a101d6004865500ea023e2c08f8e80eb002403a8c168087077c00486550c3a146c5f78a210086293452986af148a2964341899d12d20fec2838c0d1eea2544254815d1136224c453827912cd01fe2ab868d1805010e5f78a590e66077c5228a4d0b86002432a8a2103fe18741fd817b00fe27ac02189330d1e40ea021c93112d226742838a11055a0d4c1fd865b0e66170c28d84cd11da239c44f886d10062bac42383f91586138426f81a70f661eec3db87cf10f2223441187d7011e408c080850f0afe010c20a8434899b2844156835307f6170c81b85410ab613342f3889b114a200457884ed058d13364ce8a8512622e7440d82ad06a6196c2e189690ae6069c677880310963464811407f97de002432a8a210ae6141c51d84cd17de002432a8a2102f6141c51d8573112e2eac0268fe900fd225e0bd85730012195402e88971d1e14ec29b87712071225e0048573037a0a9402e806113a2225a0bdcbef0012195451085730a0e28ec0bd84cd8dda1bbc266417ba0ba002432a823720b501d634d8074822f08dc72381b311a101fe03f806302f6045c46849d19dde2742642c0c305a117c62f8853686ab1a3c1aa8c6097df077c2b980090caa2fbc5b6cb6d1f1d305e32a8f8f20be3e0a5f7cf8f0e460a940308f250f5a3bbc4784be98caa3e3a5f3d02917a32f4400a4bab803a38aa0bdcbab2052403c0bd86f897a31b148074bc38f5a1fa24e8c31b0f5a1fa447882d113a2030a5dfc47107e22d245d24bbb8caa3712091c1230a7506ce0d9823504d92eae37186e50b6d225e0de82a500ba018418d87ad1dde225c478902b05a2324c0614a7791e23c924e8c1810b6a3b6c7d148f18642061c1ec48e588e22392461cfdd01aa13fa44bc7ad03021fa23f5c6550db7143450d44c788d238c2261c4690292018a0edd06703b6004a220c4712052412c048437382920b4219ac6ad157108b608c853e82eb09b472381b30a1a232203fc4d717a101d61b482a5046e06f4136400983be01fc5268a4513aa002434080750d2e294c39d86af02ea1dac47d889f09921faa0bac07500121aa4459869f00fe077c32c8573098602e608c853a80eb01fc0ef8a450c3a146c52c844100fe01d45088a5903be002436d86f10dda1a044ea8a45149a26744988659085e187434d8c730d32049c05c8373147601bc11681750e66170c72f855311860cd447388f10faa2bac44b88790b4e2ce426343739fd2412214bc9eb06a638ea116ca1106e62eac1ec83d513fe0bc41be8d6b128902e609389d50ae6284452c85c3133a25a4498842f0c3a)))) (q (q (ReplayFast.packedGroup 6 0x131e1d6877a893338047f98595184111e60c285bc87db0c841eb415188e2054212fc6c104bd0f7e1cf8aae84bf16543bc423b81aa00ea0efc5110a1226d204cc287033a07f203ac73f196d01360f08f2a80870d9c1c99021068900260048fa10012296c69e800900861e8c52d825f1106135c04c40438012296c69e80430012077c52d804d0f5a08ea021c0090086285452e893703be292452885c314b6187403a89ef06a60ab42ab83ec80eb002452d80751a7902e66778f3f0f6101d60048a5b0f5a157c7f48eef054e02e400481df00e9010e00481df00863e1452d804d00e902e632a8a7680eb296c05c8658808700240ef8a4914a2170c1ef804308f22a6c03a8e491dc6233c34c84c688f3296c0268f788087002452d804306c63fa469e43ed809a2762021c00900850fa628c8a2487bf002452d851113823c6469e404383be296c30e8d3d0a8229240218fb507f6289405cc4d9013314441f6407d846606e437d407595363924467823f18920d240b4811918e62f9a026c6551ad1010e2b18fe918e6010c11b86c30d8a3c5c08f8348808708dc2208d111c8e233a004c075013202e4441875f0eba013400484b909661262004c0430172160451d890f0012010c0ef807501720264441875f06ce0dd43c184090eba01341bb861d0caa13540e58c09093211942cb906105423c6c3828e6518522ac403e433d870e1dca05cc09900ea0d9c1bb83790ed2003204cc07503be010c5228a4d0b8600243c1861d0e3e131404c8573067a1d8420486810d4e1a7c529873b0d5e02e450883df13aa195413a8a210ee60fec7b143df855a293452986af0e76170c4ce89310992226c57588a7156620043b985ef12ce19ac27084df070e128c66740b9823214f425c80b8867b1c7c30e85651166159c2b0852f0a621d6c1538b4701720f7c21a906107d2302432a833d09b63c6a21ac1711a190fa6830839907aa0f441888e1687bf407c8378d0d20c102e65b58344813301d40048043149a077c52285c30f061c7c262899d12d2187404c8a110e7e0ab405c8761081214dc340869f14a6113c09386af0cd622dc44f8803129217942708a7e8173026402180090f0601d412f8a3b0e3e02e44878a3b0c3a19546628c08817301d445980090f061d6c2b3902909fe0a9c5488f4507d23a2204cc07500121e0c04c876101721a7a04cc043149a077c004878300ea291404c8a5304be28ec38f84c50c3a22cc1538f4713fe0dc44ea8655121d0dc6155873b0b8606b41798bfd022f06f445440998e3e1a5c204902915ce045c2b2809884bf15843b086ef04be1a7a14bc2890689097e2b085f50a7501d60048f850b0201d20e3c2ad100101d612f834d008629640048f8503be2914526899d12621e0c30e851b038e288403a8a5306e20a5c508437186c63b8c7f4857e852f1abc34187330b860fec6068f6b082a104c44d88a1156623bc335866d0eaa088c2ae855b0fa501d602181df148a00243c18f8504be071c1b88ee300ea40d429d8d0b027a403203ac04303be291400487831f0a097c0e38a210ac63fa4639825d00ea249a0e3ca59149a187432a89d5038e294c3418297069a0d8c1b0906313d6061c0d684c9137a229405a82ff16790ee615086c508f1097e0048f850b02010c0ef80091f0a1e0c1ef804300123e143c181df086a291412f861d0caa0a5e50889d509b229645298683149a16fc6568181009226f414b8d4314f9097e26c85b714b2294c3418fe90ac619544ea84d9149a18742df8cad0302097c4f584c91136229c5f885ee84bf195402487cf04be17b41348e47077232123e7c04d1b1a11142108aa71726418221ac0091f0a160421a44e990720b6221ac0091f0a010c0ef8783038e0f7e32c8a21055223c449341c786e2332436186c51dce4182021c0090f121e0c0ef861d008610d42b981c7103628d451b83df0e3e170c262840914721abc274834d06ce05d42ab8be91399155e0d68301058220c441588a11002139c2f344e9881228e438f83df0ec21a0437884e9139a195450c8b970fd6226c2278aeb0a7a1dcc1be902089d31a0427487cf02ea0aac78f89f688131a5c81485570ec214f413b9053203e0de4204481b8b0210d23f0c69f08bb06142e041c7838e10d602181df00121e243c1843508ba28d451b83df0e3e170c262853b0a6e113c2ab8a390d5e1f8450c8d0b0fd61a043b0836706f240323f5cb970cd62acc44d47e18a6e155c51c853b0e3e19544e687cf0ec20d9c1bc87688f9f1a0434f84e9023205d22abc69708d23c7222ec435008600243c184cd08ba1d842bf8882899b1aa41bb876088bb1bbc7f8443580121e145dd800903be3e14021878304772d8432c404383be00243c487830c3a010c29785310476159445985670ac21aa438f8a35146e278c02682a711062d1c21a817508ba195419e84db02e23c6c1b6445d8b860f7c4e681ad060206f445485110b2e26d422e8a391fca35945d7445da03e2efc5a04435868a304c1c9836d802e2d0211dc043038f341400441b39dc60e4c1ea4043808611740218a7b001101d665686e50cf1010e02181df00121e243c1861d0caa01d42b288b30ac21aa438f89cd146a28dc1ef89e302ea013415388830b8606b418081bd115214440d984ff136a036c7f241bd913a20b447f88868367) (ReplayFast.packedGroup 6 0xe240ad892d1d6e2f645d7492d925a25944cd8a8882b724944ae89931511003638b85f11d1e038c0ad839507263844121800d1fba109c27e400d82420034723415b81c61c6463380290e362edc19587171dea042c3d485f11d1e150483383a914de3f7408c84fd0ae210442138497091e005c1508bab0e0a187439786ad118e0d340ad8c151f3a180c0a78de1115108b67dd8e910a0e287a0adca4114a2292c50e878717d1053e60a8f9d1f763bb476d88ed1156181c5d781d513a5038e38b802902b6377411684ff1ce639a43da814f14de00641ca80e283b7072c614414f9fba029c0a7839303b5056e38b815b045b164c2cb8ddf045a25bc00a8441872640ba116c5970b26053c1c9801282b7298c0ad801d045a41620adc15b0d3213f4220803e82b7056c2f840c7815a0d940634c1b85ea2f321d4c0830102047c03d8091048612241d44a63829e04841ca8393161a38420adc571023214fc27f8471007500a638d839106262c8c07082e7199a00a42c98ecb1aa500a61c880290e2e1c64085831305ce073459180e1199a29bc620815b1f3a305460d8cb70f060f5c1e982a1069a3b8c02c84610a6e15045318a370f0e2942531c7831bc222a45314de1913a2c0c3aa895f0f0e3c6265bc02907221c5c38c8313199a2c8c0708cb718360b9c0ad8c151f3a29bc62081cd1f761ea41e9834d1dda23b444f88ab14c6290450e8b7914f5298e39884fd0c3a298a65bccb71ce6358400a415b82b601842348eeb092e38c46f04ecb85020a1c1a58c410f520f5a014c313164603841c8891d05ce3b2c73f81e300b200a4235853f0a6e046438b8571091e125c3d482a90ca61c22722c0db0632391214fc29f03ce0872722ce4519992a6654c806f1f793c765a68eec852f0a5c1a44ddf88e234843628dde9e33273451c8a350d06132277aca4714460fec7b44ef38d0627a2778c0e11d11311e4b780e3188d3bb63a98c610aae1a0c7b04ee7853e087276dc9f71db3141c4f94ecd8a1626da756cead136a143c50c4ecb862e39fc7494ea589fa13fc73484211d493ab6283850b1361394627e84ff1a163942752c7b51d2f14fc74b853a9d373dbc5204e938b26165c7b84e7f874639fa748cfd7175d39c60ea8f669cd313f427f83ef1ca31ed429f4e4984ce072a722c99105d538fe1eb83d1028606225e2cbc50ed933a667487529c7b0adc3db4e2f9c5e018c08c8fe29b1f363c1214e3b87561df2715c471012108b6237822d0bd9389e39c873f14b932be39f82b3195d166e3ce8e270b32166c44c8da49c4f1e743be8599113138961d6885e9c031a043804df58f5a0a8434a8def8d8a1c026ecc653064d2d7e3d3865109b22d7a6e3ca0f0dae217a5c1c70717061c0236bc39f0dad36ae1cf8daa875b0eb46d5c7951b4b1b3c3bd4d8389da0b0a6b6c2a3037e33226b5c40500c5321e26c8c8699bf188c66f4b4180322d025bac78516e9349e2d18ef486d71374693420f86d6083a6b2c73d1d49076e09081da80870a740214d438baa3e02429c62310a500e63b1803890df245c4374ab5811a405a463c393118d0b5e3d682d690231e7c55a45b38c3e20421dcc5b30771074e31181d29a6f172c7a645b9861a16e2693c7371de107b63d681ec9a4707cc69344098f46102243cc59110f1023e151808e9a3f1aa47cc4d19855a4042688c7391f1134361878f4a8ebf07cc69144cd8f46133223dc79d0ebd098e23d8262962702145894d098ec63eaa02bc26b00ad341615685530e7236945ee4cc9864239a2662c695205132de27f8f9109f9048e38b8122976f2edc51b4c938e12322c26d4c858586071c4154c4b8fe60432091c7190245305e1148ba098131eac3984bfb8a162822193c3270e612b1e3118ac697df1eac74d4be987f6410a53bc7ab13a30c94398412382461e9c74d8a76912f1b3c42f412393a22a743678b4b0f2a16643be812302d205b429f853b0912225c1f78ae48247004c00b8e91112e017c244812281871ed427f40a9815204ec06149d18f5227425ddc6231c892abe4ec897f13892746085871b0e4a274439882f106460c4c1928a7f09fa10445f48bbb00de282c74989c7135e27c42e18623155d2fa651a89cd136a2b9c4fb4bbb9d322eec7d587871daa275c3ba895b0b86188c5dfc1bd10712eee52489d91382280c573c5c30c462b9a5dbca35147e278c4e68a3913ee0dc631183709757125c2478708972701bc3c38b8b1f1a29244ec8bb9144929fe5068a7f149d2e2e1a98f8c96db18a44e74b4181be38ca59ec2f305fe26b258cc28d03f92b9e0d68aaf816a2b1a551d01b14912a4e1fd8a2494ff294451b878700dd29f60cc803c93a3002432889d109fd29ee1fd8f8094ef2c644e8c4fd1a1622924aaca1f0d5e2892493c26104ce0f52487ca010f1627da47fca130f16282247aca370f16293a468c2f313d5230e69b8daa914b14dc756853e91330e7c1d09060912f12ec23a413d827a018a446c9f70a1626b243cc79f1c4921be4c28dcc90db058c0b680fa90370c6c0da82d08fd711a454947d385460f3a3e7c7391e5d1d7e367839f0efd1d761eb83d3054e0dea37dc4890a7d17d639c88f480fb0da403e45ef85660d4c71e45ed98e640a20e3c743038d12661cf8aa2801300243ce84988aff0c0447544998b2a12622abc95514a9)) (q (ReplayFast.packedGroup 6 0x308414e8cc9036a035420e84fb1fb901ee03d8321008e0304073821b014e034420e8448843700740da872116b600542108e6e81a3029c1ff8eef00c60a8c65b407b8642011c3228d2100f63a24211844b096a2c7203dc6450642011c10d80d102da05f403d8c83083e03042258449091a3bbc3e980629a4307a47734cb798aa08741e782e503f931560428081053a08744c883ce98430c840238c83089611240c1848d17d33bbc79d806295cb05b41d84a9381a205f462a4a63896a13042df4913857a042a466c4dd1465166e06a8f270c35004e27f80d900251666503809313c10fb61be818707d9097e5498a48824304842cd825e8b0b1a6c489870089d3043481143ab9bd213a2090c59b0b32166c5f481210b0a31bc1d580128f031a2434587d689e3207c43984f08eb30e7c1e8459b8f3604822cac17d07d9131e36784c6896f0e5c58541218b2a0484531800c8243166c2ca84fd024210847c741218b2a2fa4009812118421e02090c59502421d621d5c16d02d212dc572401380262332090cbe90b2a0484466811f0756007474b4c7f9796271a628c19d03e9311e0ea820a986b353c664819903f90d3e3d887b7173a1fdc111834f021a0cda614c1eb1e6d2fce51083fb148929c65388a3497d3165423d4a6f8a1228223accf8f0eb213fc20e8a6e837f06fc031414387a20f5c7718eef04d6050c1bd4bd9946e189450c4bd7953a28743158a4090cb21940224bb7946a1e2c5234bb19dae1caa25bc4b70a7d2e4e31e8008971b0c54023829e971725f46b98978970740746a089aa96f306fc10b44b7896e0fbc74b4b77864231425b6c2f313fd2d3e8128336966b0a8c63f4a9d8c3e189450d4a9b94de13fa108c2a3079e08441364a9982fa2fca53fca53148a1a0c52c4a7b8c5618b44e44a6f914a11d474b805f0ee1298e3638a9c934f07ac18b8e6d18690eae08f83ab132b020437d495b971a00524aac73317ae1daa47bc25904850ea61d4800d0c7624ec47b8b8d0b2e005247bc00d0752165c31d893b0c3223dc01f80131bb62cd247bc63b1276006c47b493b897a130430948f79e4e048a37dcd8f06950a1614282810c290ea61d4800d0df618ec3d386c909a21c1c37f82651fe1235653b87ab089631f402446fb8752003431d88d50df600745c68015023e3a5a37dc00d0752235409086fa91ab1afc82e88d3846e1a6c33c46fb9e4e13f2090c1210df62a6a1d4c00d0c762d541d448cf8c221c0a1d4c3a9001a18ec1ca8618911f12ec25b8bb48df71bec5d846198246264455386148be31cec335888f17ed0ea6006863b16aa0ea45c68015023e29ba1d4c7a90e2e419c006863b0be200fc4678e8f0752048c00b841f05421b2c5c1403f807a00fc30c48cf8a6e14ec08f812307de00fa2f8d0670be21afc63988f702322bca466c017002a3f72464c9e5055627e22f8d067018e1b4c00b8015007e3c8c4ca41238c323994309400d801a17c42c081228be31c64006858109fa1eac5f7858109fe23242f88d0b0abe3fa47718eab06860e441c98e511c22061c25885be9193047c0b68a6e9163289428789c09123255450e47bb8f4e3762397c4d10b7d17be2e5866c88cb13442c18707054e0ef47f485bc86832de41a08a1a887f318c599434196da290219fc7330ede2d34630422d9446143c4df41db8e6639820a7c6952095045e3998b4e81c70aac4d340c7818e047c833903f00f5031e04080831c5500a63ca8e8a801b00342ca8da90245007e1cb877c801b1c9400681230b26165c38b810b0e361c6406387a91bba194400f8c6714fe2a640148a1513b229745018a491e2e17bc15086811bde257a014ca7f01c63b544eb86230051038e3c38a09176e27dc4e68a3506da1b142f782a11c01031e38c871b02161c5c00681230b2e164c392801f18ce29fc49d80c716ee28d476a87871491031e60c80c7142a28fc4ec8a5d14060bcc5c940c7983200a43c38a0913ee273450c8a3517160bcc5dc40299a12306476a8a0113ae1dd42e182f3177e256a00fc7a90626391400f80591e1d007e15083991c7d00360148c67001a007c2c985970e361c643d48ddd0ca201240638c47002a08e41c982a106863b8c1b181db0921031e2cb8593003604840098e6f052e13ec063401f801a038c0148ddd1d490036071871718ce00a4195892b001a15cc2c985970f52042c38d87191dea2edc11681f9003e006c69083930542045c1498b830e5e231c1eb8ee306ca0cfc0c48465018a03e429e84fb1eb5045e356828b06860d341a08116803f102c0a7801e845b2edc1958ef5002a0e4c150823906860d341b181cb1f5a30a40e68b830c3a08b41a0c78714a227645018a4912be10fa116cc151f3a3eec7768e9b11da239c44f8aeb1efe0fec3dd414f8f520484009829707260a841b2834b05162e0c397850107ae03540c441179f3a3eec78e876a803f233c4648891119a2354458801f11a61e1c3148e70801b1c5c63380290be23a3c38d87190396003408b839303f6067c1a09056822f003400e80e30e320cac63380290e2e1c6c77a810b0f5217c4537811909fa15c4208840b097e12c423b849709361bfc30e8c15176e3e7408b8787029e29045258a1d1d6e299c53d411793b2280c524894105e606b41558116829f2edc7dd8edb029e08b41ad83590716) (q (ReplayFast.packedGroup 6 0x4544b7410f821e25ba06fc11b12dd031606f896e817b02f44b7401b80360312092c01b0249006600c81249c4f26cc6f389be96971e6c2de4b418a2226ba3ccc23d05251c2e6f08e3b00291b5e3cc86d7169639e475840d581aa28fa089cfe9022513ae713893714250996387870b0e9e13ac2f14145892e0f4c1e8814504ca018a0a0c92b16821c6c0a0421b81b60c9410d4f5d81b6086a307c5450c1d3d6e31181d5102620e445488f9040a36c40e984a915693c9e1928799073a0b9c3be877b106e13047324e45820e2a22692c2ab035a3492597cb2f0581247618c8cd514c2391448e8f269c8b29842158cd502e23912793cf2709f630c2694ca371a5228fa54dc3a91535385e1ec83d102c6385a7abc4290c253d367a681210e2e3e727aac9e90e7627ba7a6c7171dbf25ac76f8a5483f70a340fd4f4b8bfa1ab413b8c150f813d263608f478b161de26afc3831abd3d16153825d08693b7e3a08a30808326cc5158a1713c227d402089ca88ab115476f4f3f855a201279ec3831b3d3cce79989c89e6f3cdc50e4f3b8ad2220a5b7c16f16dd3cde28789b89e67143c4d44f2f89ba28aa795c4dd145115b626e89ca899b018402e856d09993ca61e3817d04ee3eca791c9ad0a1e27ca78ec2a719253c6650b8f178a1e26ca6d9c08301021b62588cb110f22131c6d940ad815a25ba789c3a107a93c3e09f83449dd33ba4507874514593bfe1c18fc89deb0a3c14087009a47061c3d683d89a13205c06d88371a45274e24b826918e62ccc35547938b1611ea24cc4c71de90bb6150839f07ad035e17889c319520c0c4d480d7139a274c3c5878901b6275c4ec82ed0f26126479949d381ae270c18189a919520bc44e989c700de309e1ce8ccc93a7270c18189a919520bc46fe43c98e060f2437f47ff93a61a0c4e740d793860c0c65482f10e521eb44d4818701ae1ffc54aca9518551ffe4d481871e16309c00a84d101ae15044e189d70ffe0f4c1be839d072227644e38d0917ba239c575876f0ae632b23ffc9d71352061c7858c27002a134406b8541069a015c3ff837d073a0ecc4ec8fa31dcb1ab40ed4c27984e26a206bc1871e163b9400a80d7030e351477f4a9586ee2a52785c2a11e913bd62c78b70909f0ce4427852a9dd7021c4ff437586ea1e943b040bf817e25ba21bc4371eb9163e2c785910029213e431884e9dcf05bc00a42778d861b1400a4113822609da02dc2f30556132402d87569b3f0acc6cf8ca49db7289c3c38a3299231b446484ecb82e2005275bc30f164537961d18de49d63167c00a460f8f0e15d43074eab86ce0d0a60dc2ab18353aa611f83489d4b1aec1c2876c88f31eb423c4cd18b9a334274dc3a1073e005274bc4291d2313f42c48501163a13f20efc1df20093a3e7478d9b09fa14040b7863d127518de31b893b9276048a747c4251b373c946cd89bc8ce33c9c215801506c20e5408d83448917122c5b986709ce31d3c52e4e6d872a0052734c0630ada0a8c4784e6193820bf45014ae98c7e2ba2185cf11061519c633886129cb31afc34c8703090a19da728c69909ae1bfa723cee3072a0f5266cc0db0a02336427f43e78d960f9a6bdcd7b0a090f9e3648014849707545c441958e6e212c44488ed06660cc42928755032a0f9c23e824b19750c361868ccc9c7f1b1c6954e318f36162c3bf4e2b856a0adc3db845719552e3e0238b8e9c47137474a4a9f97fa2a7c6a04e1181b22b526f7c6610a4937862cf859d0029377e01980351306252a13ec76b04fa1dba584c3211611207640e87b30212408a18fc31f181136ce1d780149b531dec260877c9b1f0fec4d84d538c5a3f521afc2c5058204cc12b835e9a830bec0ea8bf889532ce435c84a90c1132de38882af05621edc66787e30d76181264bc39105dd232e3a088ca9907069c6708886987314ac23e874e986b1ab45fb44098aca1022614c36716c930863c58e58971f13647114b7b8552195461c46178c7e185a5b1c57312890bb61ce82ec96b719445b14015802a3efa590c05d046e3ac2246c48d092616f206ac55314b900ee06c80d512b600ea58ec4fb02de048a558c4250c82297e27e893b024605bc28041b795aa34ac06c8f0a807f297c21481eb0c7236cc6148ab1007e30c40db8ef0960f12fc2254aad88aa1ac43354a938f5631f253ecb070e55269e4c581211349257e1138330919f2ab450047d3992e2802374c95f14b91a465148a310d0628b22e8ca2307f6291a142c28516f5106e31d8a768803104c20a8a6a843b3a1451885431479086e66a82eb05d216342c48990842336b42e886908393174c44341b599c21f8a068c643134d02ee5908a5f07362a9a02cc04706423484154897b199201640be80bb04d2096c133886d042102ee023803d05520c844bd8cc903ca03440be8b8f1a42018c0e480bb14fa107c2008447036a16541ec816d028e03ca0dac6e91e7902ee19080bb1525034602f806109aa07242028b33119e111a03dc2a91a9d01361908c34807b01ec190804701f22ddc05e817d01a200f40268503083a3f7201ec07b008e0c8407c80bd0caa0c8402382a9099e0874664844b0332106c01e40d1808e3aa403d8b7702fa011c19080f9017a0134789807b0a0101360da804d0029029e047806280f7195406c807b1842029c2108e88814f) (ReplayFast.packedGroup 6 0x244c53f82fb0fa6132c06d8f0d0a01132e6f184390ffe244c53f82fb0fa632dc178868119c6132c3d68b5d1f1d132e40b830d1bf6066467180db16ae0a9c1d982d101822d7403186590996320437f4b5799162d1c5ab8658976f2edc3c58e8b8d0628e2489c9131bc710e465b87ff13ca0c0453f87a905e61f4c6ee892b195533ae50f8683143532ae6b88ceb1e4e336221cccb713ae10e44f682f306021f4c53f8ddd0f5224ac6b88ceb1cee336221cc9d708721f4c17d8caa88731c6c53f84390f5a3eda21cccb70872338a6ebc39907360052671cf11061910e66eb8ce3196e1c6c53f8e2d0d02378c2dc881716ae3e140e6857309822ce421c4de381b632da6ebc9a3196d338e511892b196e1c6c53f8d711fcd32de65b8c7f0ffe0bfc182810b14fd279677989e4996f275c4df82ff060a27b4655c71b14fd31fe4dd8683136d31163d68eef07a60f440c28b89854e018a5a0c58f0efd2ce631e84cf0dfd12de3ce84b6966323ec47c88ab0f862c0c7e8872b14fe300a537ca6f02ce0062537c0ab02ce049248bc1811e2523fe6568fc70b1d0a961528c58912f2ce435c8de282b32fec5088159125d09e62b0827890bf0bdc1558db08eb71ae457046d58f3a176e360877b0ef219dc25c8e9a89571afc1d7c8270b0a308a138c63f055238dc38187ad0aa905663ad81590c7a28320acc8970eb618745fd8a1102b21cac17885db1d6105665fd8a1102b22774726827113e214442dc89ae84e3225c5fd875b0bfa002450388d904e205644ee871f14261c845058b030a921d3c32a89c7180e283c340861d0b86137446f88ad110a28442ed81d517962e2435684110cee113c622852484e31b5472641598eb6056432a89c682b31d6c30e889717f62844180872b11b222743248a0b0992170c15e81ff1f86179c24085fd0012281c46b8aeb02b20b4c6eb83af142a094446f87c5115a09c436a8885105a245c4c2894f09560d7c38982af05620fdc3db8cb710e615f40af876f08b632aa255cbfb14221d6c30e889706021cac46c889d0c92282c2e182bd03fe3f0c2f383f309921a042fe8009140e235c575815905a6375c1d78a1504a2237c45684d9105a245c4c2894f03563f545078ee9135e01247048e0f098e10840a6885f04ee2cc20acc75b112e2fec50883010c3a1cac46b8a7913e20af474c875703aa260c0ac88df115a1f1446c882d113a07fc4a7864914163f0c2e18ec91e9e2e24138820509562ad244bcbfb142223fc506889714dd23fe31e875a912f1b5444b871f0e3a1e0c3ad861d17f628442fe8009140e137432a84d9138e14444d78ee9117a2b3c4f88e990b1a3d2c16b48978f062fec5088a1311fe1e1450a88791e8e1b3444b43af8f360eba3adce4d0f5a3bb42ed8a5f141a3a2c50a875b0e3a284c5fd8a110e420b4c74c878518fe2c0c6718ac911ae2bac77f88bd16813bfe2b985890b1a057c42f8df5141d338e5fd8a110f0a189c4e387ad09b20aa438486811666300c0c285411a8931fe2ed86d51d1628545fd8a1111b2338c395851106fa189c4d789c710df061c3d68b088eb72fec508886f14261e9428889af09b22b3c615875b1a9521be7458eed10de2fec3a3872295a30604568486f94be28345fd8a111416187c2e185db142a0af438f8a1315921eb426c88d911be22745818b75115a21bc34086ff0e121ab41548c7e90df2fec50887850c3e2b046018c6104a615744374eb19d622d02776c9f11dd226bc5fd851114213ba61888f5c9d230c547ae4e8b9c9a162c27e84ff0f363a2a726cbfb14de2842715ce9b1bc21df252fc42514bd23a62128e908bb70b4c5fd8a1105ee0bf447489dd007a26ba27bc5db09ed2c6e26c87ad050a0f9c58d4c09862630225fdcbfb0c761ea43988325135e143c5588a04994f0314070895a97f71c645fd89f11c9a26bc2878a05062617aa5fdce4d135e00347158a15194e283450384dd1416170c1698bfb0a1e281438d89dd1d3220044158c1b15263f0a726c00d1c5639345064eb193e23d746eb4e2b9c563ac46ee89ae9d631e5c5fd4e2b940a141c7154e4d940e137450585c3064a28546538ddd140a1884633871b1f862b0c44d8507100228247ae8e989c4b061c18883d68dab2d0c36a8b859d623ba25a1ca1309d6048448c46d58d2e1e9436a8a15194e1584813876111060ddc2348113203e217a36ac7a50cb621e436a4b2b85521e741ce8b2b170a2d0c0b08f02970b0e7418783d0962f0aa426c865516f61c2434b86a10d521a7c5c28a8988f206142608435886a0f5414880148b67163406c8b16898f2dd42d98a88875f375c4f884c70b1e1df43bc83af0d9a217a6ebca6f142228244f88e4d1bae39ac2ce8cd51f79375e6eb8e2505d21cb427f859f1d8538960708e249c9b29bc5088a0913e23ef431cc319123a036c666800d0a02335425e81710b4102ee31c80bb1c993ac60908f929d4b131c6f6830f073a2dc43668ee705d1372615880b10589371e2c7877c8dab371c36a8dc89c571e5c5044d7d82ae05747e5495f812635f42fa4743830216f21bfc2b30f6e1ecc3f1837f12bd043e08780ac869f1c3471542118e860d3a000c00104210eee1dd8eec9c771cec77f4aad8e4a00e213ac71704e92a7e39f8ea4932b189c54f496f8b962ab21c0c0df1329046e0908380822b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52489c11f154123862c4801491932b5406c863709f922062a787d68fff15045b0479385223fba3bbc2f302151cd60c080148e172cf44d582f913b51a4656988da8c232c1c36c45359b9e0052265c58d1ca510e63ca85351cf61c2a0a0c747028229fc21c86e908b71ea43e944398e8e050453f876311921d1c0a08a7f08b6319c21c445b8e8e050453f87350d06145400686910a9237743ff8cea88731d1c0a08a7f0a2a1ea43408c7f0092143c675865109b22d7c5f786ff193e1b620b2c04719aa2f045c68c9f02ca00520a0c1410a12244a1d5c7ad05520eaa0a0c14111010f96345815f1c0a23845d743ab89b231620a0c1870f5a145434087930282187476b83ab161238dc25a82910eee1b620a0c7930ae6061c3d681410d021d1c2c08edf0d22116c26c88ff0dd20f9447388d71bce2b241a682f115ea10e21f2c4dd0a920504308874715d621843b5876f04fa365429286ad02aa129c5bd84cb08720f923c9c7ad117a116a0a0c747028229fc22d8747028229fc3c286e9176e1e4c150858f0f0622f4440c51118fd1e4e3c18747028229fc5db86810a2a1e14374879311021f2443c801491033f1c36784d90cb21c023c9c747028229fc3c286e9176e1e4c3408747028229fc5db87850dd20aa43e48783002a0e842ca8c7f1102136428c8cea91031d1c154814114fe2edc34087850dd21f2400a81810f06163c2df47c989a23c423b2c3970f911d2631182ab035a0b04418882b115a29e45e587650ead05063a585150e8e003434887491bba050467586830ffe141c48947ff949618841fd8ddd064a13743dd892b11e602bc27c888111421c6c6a1474998fe1d2432887fe8fa736ac73d8e2a8e931d2428589128e931d2418f89e48e9314543a3800d0d2213743a68749182a14a43e983130bd61ffa294c2ab161e038a28ac7470a5229fc31d8c1f0d8e1ba428a8787122629dc63f88e90fff143c67545158e8e14a453f863b1b12145463f8a771de514563a385150fa614a453f871b13ca0aac75888fb105e319c21c87ff1bb206b45e64eb19b121d1c28a87d3183e1b1c37486ad0a5229fc20c83a917f536263a385150fa6307c36386e907ce0534356852914fe3d3430886910e3627946c48c7f1d6223b447d876b0eda15ec1c48a8509953ac6417887f0e8e14a453f871b13ca14543e982f50556376405a854909ba2f34708c5e109f136263a3852914fe329e31d8efe983f1d1c2948a7f0f521d1c2948a7f0c76307c4e88c7f12263c0c3a38529156229fa60fc7470a5229fc31d86810dfe13646758c1f0a1e31fa60fc7470a52106c53f4a87983e163c3bc472d987a0052294cf2b0a52244c28b851318fe384467545299e5614a434087ad0e5a0aa438484d919d6146463f899b8b1a3a02396c7470a2a1f4c2948f2b13361b1c3748f650e5a1e143ff8439041a3ac2396c1810f5a1e1435688d715d610643b5872d0ae616fc375c1810f5a1bac26b8e4693373cac0a680810a521d1c28a87d30bfa1a0478989130f5a38dc37f87010ffe10e426c8eb109ae0a9c67586830c56018c4b2899b194e235c5758ec90dd23d943c28d890d7a0df41c1872d1dc62a1a764c5911d913cae1f386810a52378c4898f138a2634ac6754cf5899e0052294c63d08b7143467543e5809e153c53e812d0a52149c1f284a70cba116c4b28cf49b130e2455c86b71ae9329e3a3872b1b122edc37485190b1e3ce463f472d941e1a0c50546118d1a1a24521460d8e5a0ba228ac60d01c23c4c308891d15fe31fc28a89128c231d1c53f8519106e31fa306cf2b0c1a3c4c3a3875f05de329c06d863b0c2231fa795cf0d0c193c9e2c48cb78b1a0052306c60d176a3c4c3a3850101b6031463f8f570c76184628c8a7e8c1b18341f38f2b1226163407085028c1b1d1c36386e91e4e29fc3c283e701c21ab4789860d0c220bac17782f106fa2ae447d87c30e56362428c862b196e273a795c7471e4e29fc2898f129e4f0f9c0708aff119323244894f1399d63a2e31e842517662b540708e8a9e231e748384e1d8e02322c36c48c99c3a19444644e1d9dfe31fc70e8f038a2a33aa77fc7a913a138766ee850b18fd376639a8913156223262838cea8e6b1cd431d8eb08e6b290c39a8747182a050463f800d0d223cac2a4871b13ca02d46ec88c9100221ec27c894d07e6319c26c80491b4137660a083130bd625321d5c61d1c3a3b5a0a0c7250282319c1d54141863237740a043ab8e8e29fc19283aa8283036c0a087bb1bb21e5431c43ab8e8e29fc0068f2b148230543ff843914861f4c0ea8eff0dd21e5438d8731119218746f483ab11520df44c68fc49dff29043a387d314fe00347958c150ffe290c39a8f731bba0d045e588a90e3623244434ef382421c6c776c3a918ce380e0378bfa9bc71eb41f38e031bc53ac63d686811bf63ac421584251bc613fc06c894c9d930e847804eb18d0237ec27e4e8b87ce3d5c0624dfb8f5a16242c68de387ce00541508700994f10a42158ca683930ad40e44cb78e8e32dc6338a7e996f31fc49d842519d610ac27f8513146a1634640ce29002924ee28084fd01b224ea5aec48f09b500ee214842b00752d5e1f3870292273a2c51a44cb8996290c347892c89971a2c341815a887332dc21c87ff1bc6244c53f82fb0fa60c3421c8cb70ffe) (ReplayFast.packedGroup 6 0x1e0c05d8849105a2c0c39c8353055a192c154890706fa0e841ce839f0bea3444487836d020e042417b849b19162b2c3408695031e1d544b18cd306fd241e3a380d11042097c3858a35105a28ec090878316061ce41a982ad057a241c16189150d0208743aa49158552192c71b8c8b0d9e0db42ca8aa8920f1e0c17b8ea5121d23ae3258e368efb03444988969017621242fa8d11044e0414722470b96060d4c39c80d10242208443c85450eaa1e2c49889690f0602ec424870b14a61a243be849b1b520df42fa8d11044e04140838fa48efb22643be877b0d9e3282385c8210f161e0c3854879945e1e2c513482182422c0c39c83530e8e08743a9456d9092334c331856c8b8f147c670818f1a31097e09080d116061ce41a9825f145e289c3c585530ea5097e2ea8b030e720d4c12f87830b8e1e2c2a2875502821c2e360877b01a239ec44c45c796060d4c39c85c70bb315243aa45c78e8e034412f882d147615fc4e682a9124225643c185d50176212439c8353055a1a040a0868f0d1a1b046f68e370e0a243c32a863f0aaa0bdc51b867b1596334411081a70adb32ec19b425f8242175406880bb105a2c0c39c8353055a0cac049875312662b8c0a084831946153c49086c10afe1f5c4e6879d12422564340882d1bda38dc4fb861d05ee30b456b8c8283230954784819081a315b40688b0306a6171c12f8a331bce1e0c63245c78ada1c644248b030e720d4c3a38797043a1d545ee868102821e0c360877b06fa335c2fa456d81a22eda277c2bd0e16271417a89a881a32c0c27780d11a7e0eee2a9878717b903463d480d1001a2c0c31d85d509de0eec3c3856d18ce27322b6c82d16a223aa1ddc3530e8e0cac04983bb0d020ebe35f83af0cf113be068800d105a21e41a982ad05e20c8c19282c3122a02d468a40d18ec62c0c39c83530e8e034410e88210eaa2f743c38959124213742b685d881a313bc4168353055a034420d890705e20c8c48a87190b8d24561a982ad058623ac672490789de21e63d58d3881a320b420d8353055a26cc5258cf313ea03444e544ef89de21e46ad48218e8e0874410487989de2c0c1a98de70f0e17661a982ad0e3228d42e3cb031bce1e0c41685c713f20c4c2f58c67139e24ac6798cab136d171e07189b7064a37743dd892b139e23cc1798c5a89df2c0c39c83530e8e13bc494896114563d4c79787550adb1a0c346868f01762124416873906a60ab403a89150b8e176465d90231a3a2dfa277c73906a60ab42e1888709de319c2b648219db62f72277c82d113a06b431184ef058d1ca673d8e8915f1173e31f8e3689031e2c57140bb96061ce41a982ad01761d545ee8681090226743c2878b134a269c4c784dd110e1ca42e789930c921fde28689868e5320b43948ad68b9f01a4033806500a6013c02888791bc6336c36a88cb12591206240898f0a1625d46ee8507130d12062e7898b09ba1ce4034806700ca014c0278051055a120466d88870b862082240c82d06a60ab431d8a7712ea33cc24045cf960602ec5ee882d0a3600344d38787131e173c31d80b514ee25d205dc82d0aa615244c7898b0176267400685cf015e02d44ba87f710431c644c947f7905a1eec4bc88eb05e20bcc4c088f315de30222e7c00d00d2019c0328053009e01441a982ad05860b1c2e789750e32056c0d689790c8629da2e7c00d05fe1206525897901a2260205dc5491316154c4c7882d06a60ab42888975017613b42e740bb89020ab41a985490a2225d44c58553131e20b405d80b10b9f0b0c17b8d85130102ee39c82ad110e2c0c4d387850126019c032804f109202ec3fb881f021a34b468c40bb8e720ab44438979127a241c028882d06a620240c88c0b05ee260441087b70b9e245405d48218b8e173405dc9930176265a0c8c5d9032112065818549134e1e14049872500ce01940278849105a1ce41a982ad060200e416185f51a2202c4276810d110e1fe44108d2c88ff120423f875499d7153c53e4c7f85421eb40c38d2307ae015c78d4c5980c201742b74c1f85a22fae39081c497832fac3a74bb782421a96633825e8c9b2edc35281210012193412f46a582421c6452d81210d4a34f25dbc1210e32296c69e81210e32296c090858114e635a2352c1211fd21eb415386a50e1213646b4464d8c9a00225c6c25f13b20c0452d4b5b94060bec4ec4b4d8c6a00220a7c11f152d031e662814f002a0e5460980c6963718fc0044b07888a1134212800895eb304c0b942b9857220020f9c0db05de07cc265801495a7375c6fc43e58d120f92133c267028e018a118c6c50cf208c47ac4a678d1a299c10049379d460ea427547fd969a24d218fc4d3080a1132087c0dd021d097e12f831f1bba1ff2458caf5126d0c7e5128fb904bf0c7c12f863b14ee22c212fc71b13de003446687171d46294418f89d90e32292412f88b1035a170c6aa889b04362b4c5014ae78d021d52320c1811c8d0c7e328841f14a20c7c53b8c0915ce27ba20fc64109b2377438c88d500922c6c20f844d085a4052573c9c10092280c4ec8b5b0e3210445738a4887470d0c1d283a300290fae226844b07d62c1a59eca630db12c1e38c840c95eb0ea47514ad385562002550c77b1d6a1de2533ca671805292e1a980e293cb1afc33c491392260a5c29d853d0972)) (q (ReplayFast.packedGroup 6 0xd4c3a9848304aa02ec0da800301161ef442280d101ca20b415683830072064418382c309da221a045c0d1109220b439c83530e8e0ab415e832b024e1564097813514760ccc17887ad030e0df43ae4003836a21244168b030e720d4c15687850ea6000c2ac812f026a0ccc178837d199a2452001cb030f0a024c39c83530ea6120c2798255004a02ec42482ad0f7a1f5c3ed87f91012208c1dd808b03fe064444380030efa0014003818f06620cdc1c3810c800b13cc581809304aa1ce41a98753090602ec01287db10461f5c40487bd0ff2212415681b1174e408c052810d00e2055448340038e720cac001806b000a25640d88481174e13a21ddc4f3004a2c0c3c280930e720d4c3a9848304aa02ec3de87f9173a06d442482ad057a1eb40c388790322220444380d716120df42fa8d11031e029428f810d00d633ba0dac3bb16061ce41a980d10e8e06d47b687530aa614444da43bb960603440da83bb147506d60688929137a17a40688929137a153c0da8747057a0cac4ea89cf13fe0bd446249cf8f5a0c3c53548c5925203444de882d06a60ab4462493d804a1ef43eb81910ff21edc44384e3021924a62a781b5105a2c0c39c83530e8e0cac3c2875310f224a409a888092531eb415e82f1203a29ac06b48818e720ab405d84f3004a2c0c1a987530126120c0c88887105a360a43cc4f316061e1404982550e720d4c3a98483004a02ec41682ad0afe0c041618135118213b4494454f89e6009405d882d16061ce41a982ad0c3a153c3c280930ea6120c12a88790afe2ab41808135159223043e18d8090f31e140688511127e26a43be8b1b13651df62798b030126095439c83530ea6120c01280bb0b8e22022a7c61d09e6009406880bb10922c0c44e873906a60ab44b489bd0ff628bc2f489d50c96195431f8a45144229340d781a719a2170c44383f919c232ec40f87d72046153c5d445e9905a0ab41a98cf2836b13cc0688b030e720d4c24d85e9127a06d43aa877d145e1fee5a68b1b1c8229123bec0d112d213cc01280bb10921ce41a982ad0a9e15343a583331a32091c65e474b8a9a153c068896909e602ec39c82ad0a3e04243a589d50c9618fc5228a4d035e1fea3a5c969004a06b44918a450c6a334452641b58f5a13442f4893d139e03444de89690936020c4168353055a1d2c43c8a2f036a04143be868d148a192c67989d4836b13cc01280bb110a212439c8353055a0ccc68c8767070e0e140c781b50a4d1df627982550d0203444b4802501761df24e7c0d112d2126c04184f3004a02ec581873906a6024c3a986810906095443c8a2f0a9e1df665e877d14a6230413b81ad0e0a0aa44ea493d81a22c0c3c2809310f22c0c3c283530e8e144471348798d022d340048c89028117a626887ad16061ce41a985e90f0a024c3a986810a821bfc3bcc4c10b6d17a626887ad09e60684068882d06a61d1c15682bd065626f405a8cf314960b0c4ea89ff05e20aa410f82170e12012c3bc82e516b113ce12f80d1105a0d4c1568c0b058e02bc27989cf127a097c06882ad06a620b460582c7015e13cc4e787471f0a17a44ea82f31afe27fa2fbc4d1117a2b3c260854115ce1bfa2f4c74704be03442798f85030e17a41568353105a302c16380af0f060bc4154864b16122aa430b801513220a4410b85f70e012106011855b09da21e43eb4617830e185c58445e984be03441568353105a302c16380af09e6273c3a38f850f060bc444e832b108227fc17982f513aa26f4154818707ae303c2f4861782da3bea2f4c9bd030e0aa41eb80af002a264414885e90c2e3bea2f4c9bd1a9e28845228bf3158617a430e8e008c2f29142e285c314a6293430b863f0075210615680d104be0d4c4168c0b058e02bc27989cf148a1d1c7c2884113aa0bfc6bf89bc9553061c4b18d229083097c06882ad06a620b460582c7015e13cc4e78841127929ae1548dd707ae1de40c083ab002a012c14f484181a2097c27982a903fe0b4c1568353105a302c16380af139e25a43a38f850f06008c1788849113a039448781871a460c1c1be8dd7108234444b1809d0c3a19546d68ac31441273e3a38f85057a0c0c3c28f9b1afe27024b1c4d119161c1c64680571c2524f605a89bc92532c0c04980d110921ce415688870072198c2fa44f3905a0ab41a982c716061ce42798752922b0af418080d705ee27dc437901c921f0aa447ac7ad1c49171e581873906a61d4c2a78093090602ec42482ad0b8e23d2483cd870be923d60c8888690f334c4443456d8e72174c345856c8ef30f447a881428b2311ec36687351c2514b63cd85910ef1097e29686cd04be21e43c98af890f314b412f879b0d9e371a410ca170e1714644d9466992d224c4535452d84be0e763cd8f4686db3b246f1425f90921ce41a982ad0e16097c1b68a390d8219e4110833106ff0df46ea436d905a0d4c15680d10e1628ec1b689cd06022b2c0d18ccb104224844ac812110f202ec58187391d0a1d54344856d09ba221a12fc70b06da273441680d114760c0456581a31996097c51a892112b2048441088790e8e02ec442884916061ce41a982ad0d021a54599875512c6049c2a68cd30fae32ec2e383331a3237a4443837d11ea19a478085730a590db6068870b1476097c51a892112b2048441088790e8e) (q (ReplayFast.packedGroup 6 0x2544d24191811603444d0834d104e07340d187c511be204c58186bf025e26741d4898b1bce1e0c3c3898f1ca23b8a097c3010f0a0832052c6bf12fa03444d0808b00d2019c0328053009e0144097815b032206c405281a28363204c05d898506ca2a3a0c8c05100a601940338069009e022c097815b0d7e25f406889a1032207340d18813017626141a48abb0cf231cc08c848a834706b404680890406081c18082ff0c5e26744ba8ddd130d06460458826826b07fc4718135039609a44f2413583fe238c097c69513c904ae56e8d1a81a3022c3d1809c814b0734413409d8d7e1a5c33c86770e021bfc2c2827f095e121400a888300c61d8409f8a970955022e31e863b0fee2672012c00106023642002c1810b6a09dc7d140038d4a296c08d85090a1a144451f8a251cb62702000c82d04be000c0028b8d1a1e20b41a982ad04be000c00280d114b627642bf84f3034633ec15e8747202625c401280bb110a2c0c39c800101161f5c67088870bb215b4460408b8a361eb415e854d0eaa11f44668feb0a4a15cc28688bd144900064168353055a097c001800501a2296c4ec857f14920af43a3901309e60684581873914662d34000808b0ab61d52045c4770c9a1eb434086890bf6295c6fa8cc502a200542038587117a3faa000c25f000620b40688a5b000a27641a982ad171a0b0c2798cfb12e202ec581873901161d5401287db117e2e740d18cef0162221c0008922811713cc012882d04be03440018a5b000a276467d80bb0f7a1fe43ed8823173a15fc5248a33169a0af43a3901306a60ab45c682c3034625c4424873919de02c444389231082173452b902314a21a54086814d1bc5001604e80a503fe097c068800314b613cc01280bb10922c0c39c83530e8e0ab41958a3f1f0a1204049875304aa120c3de81910ff2221c0458005000e063c5a7409d84be000c15480a501a2296c27980bb10921ce415682bd0f5a027417883031f3627044878dd706fa2aa42fa8d111636063c1238a33021204aa04ec25f000620b41a982ad058604bc12f8003013a2924325835309e6068441682ad058602bc3d682a90369027612f800306a61ce427981a101a220b415682c3026a027405787ad0552029405d81af034e04ac0d889c1036b061c190886f1552085c4c8816d01ed06c615680d104be13cc001882d06a60b0c0d08a5b07d20aa432a8cc9025d04d64168353055a0b0c12f800310921ce4199837d10de04be05a89c0825707fc4b88025113a187458d864b0caa18fc5198a49144a29443d78cd107f22a02089c5810939029612f800301a22124416873906a61d1c15680a50f063e14154811305862e7c09589c107da0cca089c25f0006034405282a90e8e3e143c18a5b10920af417883031f362704487837d1bae34445548105163628ca052c25f0006034452d8849105a2c0c39c8353055a0af43a98d6f025e04d451f833306063e6c1be890f1381022e581873906a61d4c27988490bea34440c7851f0009000e27980250342097c06880bb10922c0c43e873906a61d1c15e832b036a000c04587831f0a061c19b89d505520c845848d2306fa3d442fa8d11031e091c1dd8113148a06c432588071016332410987db08fe0b94052855b09f10b960c38b0905520c843258217155226440b8814d0fe6348c3a38617021a051c28d856f0b75084e4b4812702062ccc3d885fb07b6101a089c84901a2061c4ea8b0906fa344419082a91a4613cc0d08b030e720d4c3a382bd065617540898213024e04bc082837b0eaa28bc1358a7f0ff62aa410b87011bae1e4c35f8efb012e2c62089c84906fa17d41108d1101a213cc0d082a90e720ab40528109110e28bc2e28b910ff6294c2328679042e26441358112842713cc42480d1030e2754584837d0bea091c0c78d1104be25a405d8b030e720d4c156832b09d2084c0a6817105ca340c3aa42e58d1a24f2109c18713aa2c241468321055226441d88aa905ca084c07d43bb89e62124068818713aa2c241be85f5048e063c688825f03420cac057812b013a0eec52284e9051a3bec1728ae489d303444ea832109e60684154896901762c0c44e873906a60ab46a7821715d2288430e87fb149a28bc3d781070e960fe449e8754877702bc0c38b0906420aa432586171552264410b433783fe0d4c58180bb01a213cc0da800301161e0c3a3825f1f0a06b441682ad066e0bc416180af10920c444ff8c3302560e0c2fa83bb1256088404e8a45030e1ce407a84e914a61a5406c82770cf113a60d181a912d22c0c27488410ea913a64b486890cc62e8c44343bb948a061c39c84d9117a19242fb8d450a821d543408709054232da19bc0d104be13cc0da80030e8e022c7c281ad148a061c3c1882d16061ce41a982ad066e27fc17982c3015e03dc1dd84d9117a19242fb8d4518fe3b9a1ddc1ff125603f219bc0d104be13cc0da80030e8e022c7c281ff035a29140c3878316061ce41a98f0b1ae224ac45e86490bee32da045c0d1000625a40da84f3004a02ec4248b030e720d4c049875304aa120c04583370bea063c1dd81ad1182198c27980251606024c39c83530ea6120c12a80bb173a0ab4677888687772c0c049873906a61d4c24184f304aa009405d87d701a225a415681910b8e0014443433789e6009458180930e72) (ReplayFast.packedGroup 6 0x1c7c4be898301922d541a184ff002a3d141214091811201dc4bc81cd011a0144029806500ce01a4027825502b61cac46f88ad022a24b40bc8967132e07940f4873b11b2235c53c813b15d622d45818c07036a1ab436483e70ed62adc1c08573089e1474048898a836b0144029806500ce01a4027825502b6301c2a0807712f218fc04481e503d206d44c58f571d263f7a106c7ad07aa1c1c0c08212836b0144029806500ce01a4027825502b601dc4bc8c21131e2dec10681b5130d05e6046872b11b2235c53c811502762694028805300ca019c034804f04aa056c04481cd011a1e7425b839719b626347a7413b80a2014c032806700d2013c12a815b125a171404481cd032226040468985170a0acc5fc888709ba269a08ac08d00a2014c032806700d2013c12a815b0e56235c53c8089039a06444c0811519b63d3c356813b130a2fe4652837f134904ee028805300ca019c034804f04aa056c0468089039a045466d8f4f0d5a064404c872b11ae29e44c0807712f205e41be8b1905b22eb4155836512fa0d2409d881a82f30144029806500ce01a4027825502b6023404481cd022a336c7a786ad0322327473e81fc822b023439588d714f202240e681911302023408a898517f232944d2837d0f3a2c2a08ac07712f218fc1548e5917fe1afc04481e503d2234c77180631eae3c1408a839502f2037457a425d884a232212ac90d00ee25e4325808903221434288898712ea321c21282a916f60a3c026408981121fda123cb8709f9084e2688014841b0df403b886f12f1022603b897900f60222103c78300ee25e43c48785131e26840f5c3ab162e1a9c441407b864201ea0e5c11500c5070e0f5897a836b14644ba41918322263c0da807712f2243c04441b58322263c6eb84d10b1232b404441a3861e30a20c8c07712f204dc0b0c0db1a9a140466a812b897a375a046c08d121902ee2a0849717c2076a052c64b165902363fb807712f202344c082f705fa25f401e8974811b01dc4bc851112ea011c6b840778322267403b830512ea0bec4c08301025625f2044c51112e901de03b8975032214444ce407780ca019c0288069009e014c03b8cdb011a02240c8899d0c4e029405d89a11592237c3e2820b03aa26040e687850622205c6fe897d004a261205dc0bb0e3e25f205dc191133a0af4052806500ce0144034804f00a601dc66d862703fe1c740ad8b8b0b8606b440980bb113a20b43c485e7131e13d428882c512ea0aac7748980814b02944c781911a75029605289a1134a1e3c032806700a201a4027805300ee336c0c8899d0c4e07fc044871f16221c744be89811952056c5c581d5055606b4409869310a502964d28191133a068c3c5898f02c225d40c8899d038625f40d1878b131e2694032806700a201a4027805300ee336c31381b506222604052881304be1d944c241c3832226740d1878b131e26940b08975063a06d20b0c99d0a32261c26c8af90b1639cc566847b02c200520dac191133a26940d187830f16263c0c382ed0b1e22f43fb41a3832226744d2806500ce0144034804f00a601dc66d862703461cac17882fb060a26044ba879d0a122dc44c7858f030e3c2a0d1c9a5032226740d1897d036a0bec1828981134625d20dac1a312fa237c3e289a500ca019c0288069009e014c03b8cdb03222674313808d0112082c0e681d51ba626020d1c8df0f8a2694032806700a201a4027805300ee336c0c8899d0c4e02340448301004a02941058985130207341d382ef0f3a2dbc00f419183220194033805100d2013c029807719b607fc38c810b0e36056c00681ad0c46262c26e85490346261c6ee897505fe2e2c409882d0bd6306c189898083470194033805100d2013c029807719b6170c31181ad03fe10bc1fd850f158624ac4ba88a30a0e0c943e3898f09f202bc47940a580ca019c0288069009e014c03b8cdb011a02241798c468117249c0e14077811625f4052899d03462684028806900a6019c027806500ee24b40e58993036a1fda0e5c301035a18b46a98b1f1a3506d6284898f0a2225d4068c5b301a1068e045897d014a267418081a30c3a0144034805300ce013c0328077125a1c740ad8d73035a1714409863d113a2b0c4c341a386020144034805300ce013c0328077125a1c740ad81ad0c5a171468d8813113a2b0c52f898683231c5c4d040a5814a18ec3d489d115623ab2052c1ff014904d63638aa0814b18ec53b841f12ea143c4c3408b814a022c17d8305130225d4095c509131e14342dc898681a30f9c6ac40c79d92162c23d872c8117022c06887830f0a1e2c4d2898f0d8e3d1a045c08b0c5a031a045c0770116034638f89a081171cac46c889d16060144034805300ce013c032892d0e42056c0a0838d129101de03b808b0e362674486850d11d2261a063c721132502ee095872a814b1c6c4ce4077826a034404586bf014a064405d89930d2a17ec03b8bff1bb619dc532819d090e10dc5b98703018e0a9c12040bb832202944be808b03fe209c6ed819d03ea03444d0808b104e07340d18813017626143e288df096e0e4478f89a5025e26741d483130f522c8c0d8cc7b14dd0646052813512fa022c034806700ca014c0278051036206440ad41b18d7e1a542fd8bff14ca10dc1e4419184ba022c4138c230322)))) (q (q (ReplayFast.packedGroup 6 0x1ac0368943011235dc17f89d1127d01b60358bcf115e20fc00f809d187e0bc418b8dde80d7042c00f40378e32007e4b4809d006a00dc0488971026e24fc07989650b9604540bc894b00d6250c19082a9003e20f4456860b0c0e1ab430e86250c3e38dc383849112a6257435084cf1d36050a00fc94b013a00d40198ddf05ba251c159801f129d01ae0368035006201ac0198627179e22bc40c883f041608241268177104a216416f82dd05660e3a0bcc311184d045608a894305f60c044a589a3128d0456178809d01e625942e5812112ae1d0408a894b05ee251c00f803d0e3e1c844a7895312da25740a08a9d0566330208ac0db022a2dc209bc969013a02444b8813702f205fc73d8e9a82ff1d944a7809d01e625942e58035006600dc71886ad0c1622bc41f84991cc6252a0bcc51712b103ce36080f2826f039417e8303060a252c4a3894309322caa08acdbf1bc103ce73c8e9b0ef5007e1b0801f118e3782048c12b012204dc4a5809d006a00cc01b8179022a1874313861f12862574079817f05be20f441d88ad11f6236c4b286950e3a1bfc19a896c82ff0df443740f392960bdc0794115813a00d4019817f107a237c43b894f022a0bc417b82fb128e250c1b08834822b00cc01a8ac9130604544b6417f813a00d401880370f8a22b446d8b250c1225944ae86ad0d2a1c1437f82950c96250c17d820a82f3136409d4137812204ac09d80db013a2d6409b801502fe056e2c68afa826f04ac09d80db16b2027409b413b8a1a254a09bcdd71e5a0a04712412b8a2224fa04ec7a90139045638f894681e71c844a340d3999a33540958a60813b1eb44b480918a122562046c04f0e6e1e1c2a28c4f0ea61494293825708fa04b4460408992ba170c30e86510ca6254c5cc894280ef0ad471e40758a4e0cb43b7406995f6366a029c9190e8a28c2028c23f046e037c088846700c5002634b87170f461c7c4f5806700a2293400485c300a61d8436a8a5b00d210242448569092633e474686770cfa28ec26e86ad0d8609dc2ba8075047e2dac1a2906d01bd01d650882ad1c8601d47ff40698f461a5c38b871f13d6019c028800900a61d8403486770cfa09dc03b88b3029e3d1445284fe80ef1e8c34b87170e3e27ac03380510012014c034867704ee1ab433e8a4d0daa296c3b085c319f23a3403b82a7099a3d140028afa80ef13746158063147604fc2ba807513fe0aac721837d07060d145084075906e400a034c0510e2e293434b87a30e3e27ac033800900a61b5452d87610a82170c227806919f23a3426e80751856018c51d813f0aea1494444886310063cfc1558eeb142101d63d186970e2e1c7c4f5806700a200240298761054e133400284d91f460f5413b817115f501a63d186970e2e1c7c4f5806700a2002402987611166159c2f682310a5e0a9c00a8a9109fd01463d1869700a21afc33b80690ec2122403a8c891166158426d8d8c80eb1a5c35f86770f4601a43b084890e2e0144138867914422dcc30d850f033a0a1c4de81f5106e418423684af01a6363477c8c2280d3014435f86970cee09c449587170cf228843d1871f06ce220c1bb837908c6121438282a107860f1c2878241002a26f404b80d901e5019e3a38ed480131c5c51087a30d2e019c3b080690012159445985611e3901a638b86970f46288403386d50ec21c7c4f58cf91d1a137403482ab055a27fc5088f1f20960e4409f8c49034629bc6f940699442293431083fb0b86200444d8d9b0a0e179c51d81ad04f215a42b58e6913a9019e38b83fb149a170c38f89eb06ce220c5088409055a33e426e874500d2019c154880113aa226c5ea40698e2e220c26b8f7a80cf013c38b83671422220c2048cf90e8a137434b871f13d60ab423b834d149a18841fd85c30cb624c44b480671f66296c356807510021c54454889b10a21d6c30186050bce104c0c681af197620745a2833280a7220c34b871709aa1c74522805313aa195470f40538e2e019c0298a5a80cf1a5c36a4053835a014c38b8883081233e426e836714220ab41a6873f100220ac1608b6d1106135438b836714220ab41a6869719e60b1c4de80af1e52339a032c6551c6d01463d1805080a71e8c38b85c30b8a293452980518c7a0272027c04f133a01dc6338978809f0144029806500ce01a4027825502b6022431589870c3e265c046898f084a187449d8136811b0144029806500ce01a4027825502b6022430f89970c56261c03b897909b21eb45bd8ad107cd02260468255011201dc4bc82a9012226940908115131e1e2c4d084cd0e3e14344c385110caa25d472a8cc8822b02444d2808d0f06022408a828d07421ca208ac08d0f06024463789a48123023410387f6811b022403b8979039a0234028805300ca019c034804f0e56237c4568115125a05e44b3899703ca07a439d88d911ae29e409d8aeb03222604048837d05b20b7c3b782ab019215cc4be86710a09024603b897901120734046805100a601940338069009e1cac46f88ad022a24b40bc8967132e18fc0f482a911b2235c53c813b15d606444c0809105b22fdc15586ad12fa0d84106890c812301dc4bc8089039a0234028805300ca019c034804f0e56237c4568115125a05e44b389970c7e07940f488d911ae29e409d8191130202444d087a306ce) (ReplayFast.packedGroup 6 0x13f4280857301d201f408a87211cde187426a844507e61254243863d1c0e0df40fd8f15033e19dc1448edf1bc23e147da8b310edd01f61ff8f41088900c603a8061007a2fac0dd819b033200c4167807500be024438f806b006e00f418e80e501ce01f41ef8de081cf05f406c80f68063066c0dd807500be024438f806b006e00f4072872509fa3a045398411003200c2050c393068d00c61a48031013b3e1405040318f3a39ec018407d831600641a485a109721304823867f027501d603a850101ce01d4048807d013a00f418e80d90b42327c25984c101d2110c16880f30e4204da079c31d05a2098477e40e789fa01d6048809d0e3e01ac01b803d063a1044212841d084203cc03a818300c613fc073823b03720b4203ac7251f0a0c740728721014213fc06c8075002903ce18e85a109f605f40b880f7079e03045c4409d863a02746f0839f029e060c031829901e5053e6f0839f063a3c1a09bc9990389027627e8e81029d01f604e818302fa018c03e813709fa053e2108030826f060c031831d1bc20a641cf80f38f3a0f4203ec71f0e4a3e140be809100d600dc01e831d01ca18f432482a700fa0f4407985a1002a13f41c9812b88220282079c42109fa03441348b4680fb0a9c324863d006e187438f87251f0a1cac46b8aeb11be22b446c80911d4605f4035803d063a039437683c10dc601f427e85730b4212e4068825b0cf6305407983431c6903ce1598945119a221a068c0d105a101f637186490c7a104421080a1002a01f411781f90525027618e809d083a108421e811501f603f406c80c1002a018c14c81b9079e0f6437685aa813b1c7c18e8725013a1e0c7c284fd05da378204ec61d01221c7c01b872b11ae2bac27e831d0ae602746f0839f1c0d02767518e0706fa1dbc69e40918e4a2e4c18e809d01e63bbc38f872502423e140488179025604547cb801500ea00dc01e84fd0ae606dc15083cf06fa0a4409b80630182307a09bc12109d61c947c288e50e423b5c39588d911ae2c0c575876f026d04ae38f872502423e1404e80f31dde02440bc806b006e00f418e80e5003a062c3908a5f081a110c095813b099e053a0bcc0d915ed053e00a8be705421bcc1ec413b89d61c947c28ed70e56235c53c8aeb11be22b446c8b031c6a01cc09bc6e901aa39c2095c14f00ea33d2048c12100d600dc01e80e50822109439080a1029e0242050c4eb014103ce04e871f0e4a04847c280f2822b02f411d80f681e7018418e8725172613540798361029e01d40488e930886124c82640f3836e048427584d50e4a2e4c090806b006e00f418e80e501e603dc08a844308221c84050411580be1dc424384930a7903ce26a87251726048407287210142104422580e90a010286027801f1dae1cac46c88df11ae22b45758a79128202841598419128a0e0c0398db1095a001c65840a1941a282c12589c680e7013c00f8849056610644a2838312fe36f46d884ad196201cc050809f1046221c6198339049234d204ec71f0e4a04847c2806b006e00f45c9809d01e61044212811501ce1c8476b872b11be235c4568aeb128213fc5b18158822b05f421080150542107421284110e4a2e4c04e8183024201ac01b803d063a0454777806305a23af40dc81c102b208ec76b80f90e5610ec46f88d70e0622b457586ad0832250208ac42508221c945c9809d030601ac01b803d09aa04542b984ff01d62c1c24384931f9d0456090872102b23b5c39588df11ae22b45758945128103ce5c9809d01e6135422580eb0a0103ce0c1831d1dde15c403180d105a206e428080eb0ee208ec64c844881a3039c280409d82fa024404e8e9309f902761b0803d063a0e4c14b8343045e08f411c8e2f183e3e7c0788f4281230d8420e8421002a0e4c14b834304723e7a044c9190ea501e647d88f90f862c0c39590371c5901d61c9834304fe0f3a01bc03705f601ae035806d8a1227da035c31d006b061c01a8d44806f00f428489cd030e351401e8509139a0c7401ac4d9195a31fc79340338b1230f2018c47b0029007e01b8969025600dc4b4813b003e2584018806b128500c601b8969003e258401886310c5a254c4ae80330a1203444ac4033806e04ac4b44031806e25a400f896100620bec1828301129624fc4a380db19c6205c042842b03e235ec66e8f8e8063007c4b0803712d200c4286872b12a614442848783084a18f449f8959030e136463c88bd0b663a5c6a28637085900c646c88df0f8a00c44a58033128e35dc01a893f1bfe253c000871d12d900d601b851112d100ce018894b11ae2bac46c8885160600dc00f89610066253c38f896d006a255c6848e8e806b01b44b8803712d21e1439f801f12c213742a48de700ea15cc66a8e8e806700c44a58037003e25841c8830d1d1d00c6018803511be1f14105829511ae29e40368971006e25a400f8961006621dc4c182df129e251c1be83610a123a3c4ac831d1bed01b601b8969003e25842868e3f12a501ae3228425127500de01b893f003e2584558850f12a500de00f89610f522ac44a9871912ba00d40188033123a1c6c4a58947055601ac4a182f3006d01ae3218326806f18bc0d68078803f007c04e806b006e2574310862312a631f44a1406b803e01ac2e18d5c80d7007c04e8bcf115222bc44e8819006e)) (q (ReplayFast.packedGroup 6 0xc6638d822d0d4a1e1c7764279924a09e212ac719045a377412a8ecc85772bac4308db884ab08b45588ddd1d0e37741168c6715621a94006805b09ba1d1c49b85eb02160bc444685c30f0e154c15588871d2a142c34789a9035a0952116c22d0ca2300438c810b14be28d40068a370b86016c26e8ddd136a0aec4fb82ab100220ac60d87a918fa2a2a15dc7a9045a19441898730845b3ab419287a9045a34e4006422d845a1ea438c8a71146a3ab450c8c0100b6137466c89d118ce042c4fb863b139a1ddc1558a371d8206b442985c30866230a116c6d714723ab438c8a350f521c6c63389d113c627344958cab0c7627dc3e98a3706e21a92020c717008105e639f82bb065e05e43b9857d025507060a7881e808307045588040838301043288719148e293c2e181c11bba13644df871b021602d46338c0911aa275c3ba8a0108222b1a0e0ca3d0082142c6ee89be81bf037c1a24041808208b418c83971256036c6668a6119aa0bac4368eb280830104653822c8083280438c85d11cee24dc5238a5d149e003402084dd072e275c1c781d50b860bcc79e81c0872f288c2838a3d0f7608b21c7c71b13d90e360e2809c85db127c176437f897a0bac0b8899086f70a1c62841358f2a18ec09a435f98ce01ba1a7c0b1016e09fa19ac0f905990c9e1d085948583109c61d421d8caa1354226413981ea04e4056421b83fa02643628678837b2a1c751405b88b601061a7821d144e0e340208bfb0e4a33e45188353055a0cd44e5871914520874513835f0d4a0b044fa83130bd6285c5dc82ff043626ca020c05b06ca3b8c10e8a270f560d3438d89e1071e0c9c518835f0d4a0cd44e58719145206f402083c306f639445d6863b14560b0415081f71dba27d2160c5c3035a0aac17982c111ba1d24416868f04a90dee3d586e70e61010634c84d706f61eac19a89cb0e3228a44f081ad1f460e5c38482770ca206045ef83d7064a01020decee30d320e541c983b304ee0ed202dc71b13c20874513833513961c6451483a713ea0eec34081bd06fa016c1bf8a2a837b0e9c10e8a270f4e0e3c1dd8c73030a374419a8e3907aa0a5437881bd104e28aa1ddc38f07920eec1c98c5c8793087451387a7071e09dc35f8395030228ac1ea829503790eee10e8a270f4e0ed414a81bd071b0e3451541bd8e36278419a89cb074e27d417982ab043a289c1bd8719145206b41af85c303aa08140de8812876b3e8c26884d70c8200521d3c21d144e1e9c0d843978c761afc38041b186262c8c1c881b11e3d0e3e0858a2d0e3228a41938a31066a272c10e8a2706f63f5444d88a70d4a0e345158bfd12ce27d40e683131db90e3619a837f883e18ec50b8a771e2d0dee19a89cb0e3228a43178623142e107c515435f8e2e3a8a03fc78700fd08763928cf90b460d7c3528a310f0e28c4458821d0d4a27d419a89cb0e3228a408582ab035a0bcc597835906f628ac2e18623037a09521bdc7a9156218ec4e88f1886bf168c31c8cf6866b0cd44d987a90cae285c1af8507144d0d7e19a87bb13650d3e38d89e0866f3a9c3b643358a1e142c50b8a93144d0cb61ca8276864f1c9467c431785f21d5a12dcd2b14e62b5431e86c91639088e113822304b500760418081081600740fe430d82e23aca182c0c51c650bb607c8cb285cb2d541f38ebf002906a60d4835918590b7e52989e905ee27f216eced717810b3e0a0874e859b1a2c344809c8533151c12d428d9952275446889fe8503312c04e4235846a018a13fc13b013901de8048e5c803f007c03b404f809e19a213cc04f1181098602783e484bf007c027890a84b7013c00f845484ab007c7ad424f803e013c250424d809e007c263424b809e007c1a74239803e013c2004195803e013c0ca4231803e013c6d34211809e0d7a106c04f003e0842105c04f0f0102e600f80b88413013c6e64207803e2ad20fcc04f003e224a0f8c04f003e1af20f4c01f009e32ea0f2c01f1b59071600f804f1b690706027801f049d06ee0278ece8373007c0278d64836b007c67e41af803e33ba0d1c04f0aa1066e027801f19bd064600f804f1745062e027801f197905fe00f804f1961002e00f800a82f3007c3d9414f803e1eda09dc01f0f6104ae00f804f14d1045600f804f0fc503e6027801f0fbd03ce00f804f0f7d03c600f804f0fb103ae02787bc81d3013c3ed4055809e0152068c04f0fa902760278b9c8123013c6674089803e013c5ca407d809e2a3203cc515178201d653d86da80d7309450840538caa110a018c31d006a00c201bc053168500c601883611dde0d3438f8091043a01ac01b803d063a1c9439082cd02b2039c15981b700ea3b5c07e80f900f20f2c1da80c9002a01f46d28f8480fb1cac46c88d7160629e404482dd13ae07545274075869a039426a81b71dae01e400a8075054203ac1e5850109fe10f460e85a080f305643928e751ce63e1475180790ae629f44a28a5c80eb1c9400a811501e613f47c2812a8063024438f806b006e00f418e80e50e4a01d401882d100fa104421284210e42034407880e909fe0454609859f0139045600a85a101e71e7417640d180be034427f80fb02fa168400a879d05421d62068c41101ca1c9406c84fb14de005423d8297013901f618e803105a201d438f8091043a00dc01e872501a2) (q (ReplayFast.packedGroup 6 0x72c109869f0dee318a109c4d70f5a07b416586fd0c8d072e3d682d70ec211e434f4051847a08dc028801508c62c4c0e54161858a05841be82c513c2168c02d8a2f073a28cc1a78a311d461e1410984d11bae0a0c4fa8a071832000441c88f910be36f412f42138f5a016c517839d14660d3c51887851d46084c1be82c513c2168c7d187070d02187456488d911ae2c0c5758a790b322ae41c889f5055636c4636825e869f084c3d2834f1f460b5c3f0434f80b628bc26c850d142d0a0e1c98e6c84270a0c1a7835d0742084a1aec34f14660a0c16289e100b628bc15484d109b21bf437b89cb002a285c0f683950c6228c4503878500490d3e1a782831e4d0d3e1de83bf0b7d0d063c2832f9c6228ca192c05b145e095439588d9113a28a40a08b96864728a430f8a2a86330aa418d83d086271a340684303830a31ca162c05b145e14241628a2684ab09541628160859324ac6b842c580b628bc2868511142e09e44d942bf9882100a144c5c3112e09320b0c05b145e278418082f70606272c4d9816113e90a1e2f282bf0ea109f61548d2284f316e40184255944e016c6ab416382c6246211dc5b307cd08b61cc83d483f71afc38141bd847a00520cfc54d033d06e626e88ca833f1cdc44488ed1871058e3a38ea312d61e6c36081bc814f134426b87ad081e3bbc3f48163030a2644053419b8fde033a0b7c4250c7a2ecc74b80c50a0105563cd82a10dc22d020a4c39f074200541d980571e2104d61538e4682270c84647410b8612135c2688dd71889033628688908163136416b8d4480670aa44784029879e1bd41e940238f5a192c154843f1c6d00360668029004600342c0803309fa10a454d40238216016c2a484dd005206e4066871902821e5c01187830e8e24dc05881130c7629dc6048135129a3c8c1558801113621ec4158f33045a0c6209ac1b90e3203344a685c51376143c50f41138646190c39840b198ce305402d871b0f061e5c49b80b11e6e044c1558f23055a04d45fd411389ba200444d894d09923cca066c7190e36033401480230f0606e43a38113029202c6006892b064a23cc53b818701f602c40b7819f11c105260dc825500521e5c0dc80cd0e8e008c0898f370f0624dc4a6800d00b613742e181551362272417f81ad02922c3c5e64149801a05220aac5c3001a016c26e83fb0a1e26a40d68d55113620040a4c2ad05562fec0aa8f228227044c01187831a71044e18980cd00461e0c01486bf0c76209c728861306f6044c5b98aba82271afc31d8313104e0dec33c8c73030a1a6c7f48112819b0c8c0118783187d008e38d8022816303f437c85bf18b20524555402380521e9c0dc80b11256008c38c899b019a066c19288f3033e07967338014833f061c06d82a11a460f5c724814703f60a240cf81b1803608ea0cdc029004606e4058892b1d390336014841b004502c601487bb0047319c085871903721d1c0148797126e1a9413c827d00b613742a48023111223b4542893317ba24d416786810d1a1e9c0d884ef1e460aac1438909135202740d687f3005602c406681e5089e2ef40cd402b80560b12143c0b500562f340d68286805720ac41988010f8e175c27c4023913e21fc41780231e6606b418c80b505fe13e401582c91b9238241ac8230863306b401189b11b1e18bc68384f915860fd4197427d84f2042c0dc83a917f60ab41a9827d11da227c4178319121226c44d48d8f0c5e06b46838ac307ea0b1c197c68f0d1a17241a7431984fa23b4417810b07522fec1a982ad037233cc143c50f139109f61d48bfb001a042c38c802901261a040a087a70c760eba13cc719037225320d8c05b0a922f746f38bfb069a06c212bc3fb0c5e25220cdca85129a3c8c155880310021f9c38a88fb113622b441f8db11e660d0479b8adf03362f2a12acebb13bd06e638c80290ca213646ee8a9317de01242c481b8845b06b460d41b98b1a36841f58015092a2d7a0aac313072206c417482e706ca29bc81f8de503ed04d6189839103620ba4173836306ca29bc1a5828717b5008e013802309f100a638c810b026a00a40aa822d037210e460c422d8dae30520dcc1550242016c39b84dd045a154c40188ed08722fec1a987550f2a1a042ed8140826b04d40aa402982aa06e412a802909f909560aa83ad1bc106e627f859d0b3e39ac3068ec282ab06e411686a50f0e1d1c49b855304aa2fec1d4805b0aea2fec1d4805b09ba0b4c3d481b1069a379c4aa88e715d621843b7827d0a4a149c0aa84a7049d095611686a50f0e1c6c1af424b9a4200520dcc71904aa08b418c805b03723b6411686a50aea13743c38747126e154c12588fb11f22c0c4428bd3059e1d4c292852708fa196c096825704f2141c48d8a1d01d2170c42b8803195e0aac1ae424b8d4a08b43c385750e8e24dc3b586ad09ba154c125832f111223b42928e4f17a50cbe1168747126e0cbc2838a1a865f13742838a1d0b86200c155810a8497141c44841b9845a1a9418c805b0aea137412a87870e8e24dc2a985fd0e360cbc47688e715d62184292844f071e050476c8c6b128a183c3b7827d0372129c332811510062cec125438f8f5218ec63386bf17fe209c33b8699197e0a140fa8abd1c050cbe3d4863b0f0e2f4c167868118ce1afc41386ff1dea15540fa819d0cf5) (ReplayFast.packedGroup 6 0x3c3a0b2c65502c908c63d28a9480b3191402c4027804e08c220fcfb7058904a61cc812888371b2459c414580ae05120f5c7a503d510363a0896e8813193c6b6440786362fa2200c78f16210fee34f89d287f32f641a043f58f720a521f6cff7047d0fae497821287d33e6c0bf43e59aea0ca206bc0d7069d0f7e29c8022879314fc011431581b60c5417543bf8e7e1dba1dec2a10e050b9e1738309061e01ba006c00d1a910b7e00682de851b0034146406b801a01aa027c00d009d0eee0068d66875f00346be43ad801a366a1d4c00d1d1d0e9e0068bf28743003453f439d801a2a0a1cbc00d11310e3e0068f8486f700347e54377801a404a1afc00d1fd90d760068f6c8073003401c434f801a27521a0c00d14750cbe0068930865300345294325801a0ca2191c00d13fd0c0e0068722858b003452c4295801a288213fc00d13d509ee00689bc84ab0034526423f801a29120efc00d0cb105b60708b528147149429581570145054600680bf0e4504863118d2482371e6c7a440a5801a077a04ac00d1c2900de26984468007000c76f81211f39005e1cb86788007000c01b80951d45000e09084eb0006005c7cf823f014a19fc61b846f0505029609084eb04aa000a00bc12109d6000c08f801704ee239200bc471024213ac001811f0232018c00b853704ee1faa00bc12109d6000c08c853118e60542001c12100062bcc08d8016800704842758003052e0d141a48ea9046e244c0528b0d002902960b8816d0a7e130c0564003814a1ccc001411b8e66046c0bf40038242000a052c0a5024213ac1b18ee308d22af413d8fc0814b0484275827f08de19d41a58793014a13fa13fc53f024213ac052834b047a3a4a00bc12109d611c4579853d04f6005c472427b801a29647f48fb6802f130411b8ff504d60d1c6d78291002d095608f8276849f1b3c00a42478242008a111c66d044619aa020c37b1e6a0d1a006c00d0081084e5fd8a1082ff1a9452d405b88ae114c13f402380b628bc0118509144d01ce58a82b300e6001c0bf41c3861e070a0b1c3891c9505860e2841880d31e74034880f1bc101a63ce8246805f1c042d787028047008c3d6802f0dbe057c51880690a8205820afc6df0dc21eb4353869f110615ac54440a5852205c4260801480d3008c01786e10f5a016c51780690f0a28cc36786cd0b1e00542c88057122d01a60b18255004600bc36f86e10d021eb402d8a2f178201a42e08a630b7e015c21a4069805e008c02d8a2f030a060459983e7064500be3d6802300b628bc0528a170756272c017862714560f9c0c0815f117a01a20afc05b145e029450b83ab139600bc3138a2b0c3a37ea017c15f005e28c40b1805b145e0b144f080a5142e0eac4e5830109b2008c3568e5b11fe15cc519878515d90586567815f9366016c2888a2e805f016c51780a5142e13643d6802f159e14444d9402f80b628bc0528a170f5a008c6158377054e14444d981871cb600bc1ea41559b3a0b2a097c7ad18ea0b2a052c05b0a1a28ba028c2a9014900be1488f26804b25fc01780cb00f9008e16289e100b628bc0b0821314620d040978023139605545168695004a28ac313835f11b200040288a0682ab05841a0812f0046272c1098a3100b628bc0aa80251456189c0af835e840b136432486fe82bf05540128a2b02c20d0409780231396084c51881630f5a0b144f0805b145e236446f88d7000222b45758a0702ba28cc3bf8b411f8e16c46e8415d8c4e34dc2e58785112e2ff4702815f02ba093a012c161068204bc01189cb042628c43d682c513c2016c51786351bc61bfc38081810a5a136426b82a707a628cc50b80630f0a18c4012827b140d05560b08341025e008c4e5805b145e05543188627142e3564515415580b628bc1098a3102c21eb41a0812f166606141ea815514661e1437b868102c609541a78bc0825f084c51887ad00b628bc514835d025e285c1028a2d0b8a0c943c28f471465081616289e1042628c40b08a2906ba0d7c46c8001140e0d0410280518686312433b80510689081616289e102c2084c518835d025e285c1af88d9068222743d6868118e606141ea82a9139606b468b412f86ba0d041098a3102c609543d6816100b628bc16289e109b22dec4e581ad025e236446f889d160620b400087c51faa281c516832f14661e14181838f07aa0a54102839d0d021794683874f0e2213da1cecc490dfe0d0c31e8a2b03aa27d478f839780a219da1c7c4d90f5a06140c08c73002a3634031846317490c0e3d682a11ba20c0c7d1432f8f5a1dfc1ee8b40825f084c5188161058a278402d8a2f025e0cba1aec05b145e18ac3168a1716f6272a1a0c2131462058416289e10682135c7718a07000223641ae835f84aa016c5178ac9065d0d761a084d9142e058402d8a2f0c62272c437870a86830d343d6835d0d02015c1a08a2908ba2cca1a0c16100b628bc1a089cb10de2dec4104341842628c40b1825502c2016c51782c513c218b40d68d7911da0d043a8435d869a084c518816304aa1eb40b0805b145e1bfc382861d078e0a845a08a330f0a29f41a7c5410b81084e0b0834f0f5a0d741af82130b621bdc1ea435f86ba1eb416b87e10ec10d763d688830ad2135c3538d8b0e090d3e3d6834f110615a426b86a70b7a0f1c382434f8f5a))))) (q (q (q (ReplayFast.packedGroup 6 0x40e03b83230556001c76840779bfe0292021c61d0c6a01da003c3410baa0e84003821300861e8c38f836704fe0aac19180ed0622120a076c39106863b7446383d118a623da03bcbfd04a9010e2ea83a1000e084c194806902fe17143408027001a03ac021837d005b1e8c38f836712ee3aac1a2846308ba00b408f846100c617cc82282a7002a119c1e883d5084e0624076850480871a0419485c50baa0e84034817f000e084c013800d01d6010c19187a306ce25dc6ff80870722118c22e8c4118ad010e081806902fe009c0068255000e084c194873b0baa0e8434383410d0204342bb877311f623e445588b5032e01dc30e862300860d3a0cbc17f09be1384006825504260ca439d832f03aa075c1a7814f103e09cc53684a3175e1874021c7a30552010c70e410d89be13842e2821301d61cec3438341065e04342bc877311f222d40cb81d7029e13c20cbc73b068215e43b988fb115620ec34882e0821b0b4c34085c501d61cec19781bb021a22bc456883f11fa0b8416c877301920bc438f857306ce25dc146846308ba2d940318505050612c425f8d1e821b137c39d86850b8a236c4b386210bbe0114433886b10e206d40798459044a29b43ee88ba820701a40bf8027001a09542ea83a1000e084c194873b0b8a0d04340880311f6040c14c817f0652084c12a800d020615cc2e285d506fa0ca40bf800d01d61e8c38f836712ee3aac1a2846308ba00b403185f3054e08cc70e902108ce310c0ef41038b8a03ac39d83411c86330c1be87830e3e0d9c4bb827f068a118c22e850b00c609ec15383d120420c441a7810186e20c8a075c73b068215d426e85431c86200c1be888906ce21546ca40558f460d9c0e78ef70ec21b245ae40278682029428381b70529001e2ea832900d205fc39d83a10d0e1a142e28341065e1a0424080070ae615d42bc85770e3e09fc0ee8197020620bc01381010256089c40185c509c2137c0d1805501d621d43fc8ba1021a11f445d41a389be13842e283511a3a0cc40d3884d001622e443a8ba0820320bc0d180d1020234740d381b4804f20bc39d85c50d6e200c68984e1004d040e13f83290e760cbc42588b702060cc414083510719040e13f832b06520cbc1138229025603441a8837b01fe040c23483c9009e11741ed8c3d08e9065e1c181970645077613f834102fe15dc2bc8573065209543d181dd11f60a641c18767064609d403742998b4a3812140c3390cde03fc22783c883bb0ca42e2817f001a095439d882f1156200c68984e1004e09bc0e9834f0552387430e8bf1164d009e197812b009e03440d38d1c800f0ca42ea83a100d21204003802682a7116c21e8014800f054c00341d18b8a390a0a9c34102a6120a0cbc37d19e202920a9c50719ba0a52080c0b710fe20bc27c85e11a39001e2fe817f0e761a1c34285c5065e1a0419183830e3e09fc0038153044e197c721877309c206d40d788fb11f21fb4406809d105e20ec42483511a1e30cc07182f30202077406782e082a7001c13f832307061cec2e2832f032e1dcc35686b50d6e073c1a7828d035a054c1a88ad91a39054e068809d025606bc4018715109620fc0a98338832f23ec47c8d13109237ac09d833106a20272003c27f06460e0c39d85c5065e001c11481a703a213741408197039f1e8c2e7419786460d3c14681cf032e3292140c6ad07ce1dcc0a688fb11f220bc4248d1d05020ce20e8c3830e2a32bc72187dd0f061ab40e785cf069d009e19485d5074201a4240817f04aa0034013871f06461cec2e28e3b11f237ac42488fb115620bc1c18e4312021a1c342832f04fe0dc41a781d1035e02741a88d1d1866038c19885df020209ec1138077164e073411c807b052907462e28229034e075c3ee40278baa0e84197832906821714343806902fe1204006829904aa1cec38f827f060e1c540e387e71c862bc444d88ad06fa074413a834f0c4606b46aa8e5d1a3a07340138f2d1b920bfc13d430785a60cbc1a085c50d0e0a6439d868503a206d40d78843013a0c541a782750ee623ec4178d0f0a160c1a18ac1ad1a3a20c445084e71aa907462e28229034e0c541a7862303a2358c3ee88ae862b08a43d1873b055209d43b988fb11f21f9442488b5039a19bc227831484eb0c3c15487a306fa09d41eb805f1a9a0ba40708188862b0c3c19c833101fe0d3401183151c2d121e28382948907142c13d42998e7613742a188031c8622241c2838705321492240c2ad08ff1c7c13f447d90a20ce223dc06b1d710ade3cd8b4083933cc428240a38b961ac4570405b910a1d040e488cb056e016c0514477970621bc146429d851a1e7c1cf829d05e236dc5c140f786420f640a380f688e70ab464241958e220652051c7130145005e4cf801688e3146c2d0446f8a3615ba00cc51b0031049628d812488db146c23940238a7a008a235c537004511a629d8022823b047401144679f3e008a232c46b0045118e2b3802288c314c401141198232008a08fc11f004511762b2802288b7165c01144578b0e008a22ac5830045114e2c08022889b158c01144498ac2008a223c55f004510fe2378022887b164c011443b88c2008a21cc471004510de2348022886b1d1c00187528177123c05d420d855a0832111c7410445028e38680a288671eb455444258296) (ReplayFast.packedGroup 6 0xb6c064804304f6306c065818d0275010e3d6824702fe0c8c194818700660d3c0cb80431bc6047c22b819283ff09fc3d68323051a0bd432582a904f6322c141886e83d30aac3d6871d058a1a2c34081a701c609ec0c384530b75069e123817f0e760cac1978831105622e45758a790ee60b6416d8573019205ac40085cb04aa18d46f1811f0302064e1ca817282d71c3c27084df08d6113c3378273032607020b0c03700ee001c34083a1089225da09ac26f045500de03b8037058a137419487410646001c34083670f4a1c7438f8761047e0eec13f8541185615a415582a7100221ec4158135030e09ec05a8e11183504d66e883d51c8e00541da8aa7168e13f202dc7a506ce1d8461582a703da1c2464586eb0b6a374400a403789ba01dc1958323000e0ca4197868102821a2c2a4816102fe05ac1a787ad006e0b343f98135034e06140c08de304aa075402d88a912ce236c3148411052a13643848443054e35aa0e2c50f0529069e003803706520cbc345832300ee0cac26e81410a9205840bf816b069e0b343f981350d02069c6f18747038a37ec1d683950f5a32b426b85bb084a11ba0e2c00706520c8c03b832b09ba0504345854902c205fc0b5834f006e0cbc16687f3026a1a0447481a786520c8c19584dd0a9205fc1a781350f5a0cbc12a81c503aa016c77188a91ba2259c3148295167a081209ac32f0c6a010c12a805b115100de0b0817f031e001c3d6816b069e0ca40a0874709ba1d0403b83230d02049c09a82550b96069c03184d7006e071430e86490f820a54155827f0a1e0d8413d8dd11e4e32b20e2c4d70f5a1c2437f82a11b66005426084bf091a110c14a8cad037f143c13d403789ae1eb40c0818700920eb43248405040a1c2401b82a1097e00520d3c1270f5a0184153846f034e061c1d681af89b22f920d3c7ad0366391c70e83b5002a1b945a385bc826b049c00387ad028201dc34086351bc606040d3813500c5069e00381410c6a1a046f181810f5a05ac2a483290d0613743a0832309ae1c84768828d05560d6c05b82c3105616fc43088010ae637ba0c7c0070f5a0504194832f0d021ab400686351bc61c0437f814d054e135c0e28063024e0b320b5c1410c9601dc003816b1c522d5400a81898c961eb41548181165a391a0b5c1410c96058403b80070d021eb415483ab165a38747718dd1031e06140df416180ee1d9400340778646001c194832f0d022e14109806b00ee0e841628161048e062426e82550b962004402882b10c605ac0d382a90e421f2413f8397149621bc13d41a7848e13743d6834f0f8218a414a84d9040a3f1c366801503022b320b5c6b10d6619740b5836a82c30ca403b82c50d121a2c0358213170a0c8c197817f070605842a481af11f6069c3a683570832251458a82cd0d6e15f407c41df9d020eb20eeceef09ae32b20b0c00708a607741e48469088e05820eec4530f5a1da40c2844d0b75075e021834e839f0bd413d416189fa03461f7891e80ef001c3d6806b04262e1419183290d02075c11f83bb00ee11243b0837908a61da4234407781a2137403b40d186fa0e0c3c8817e80ef200c47d871510a21a1c34287470b460cbc340807706720cc40968107069a027406889050f1a073c0b0817e839f1eb43b08c2b054e1f241cb881080ef1d1c2d180770cbe073a0ebc7471da5073e4018e4311f615f42bd865f044e106407c89030f1906be26e8d131006174c331866103d2213a0d3c84b11f60ccc1988107020a197c113809d0ee615ec07c41a388a613fa0c8c37d07aa0f440c38324831f1eb4019864b055223ac0258e1d051e08620c4c63506d905ae08281070669001e003807780d205fa003c007047e01dc086c341014a141c12e829482070e0437d842902ce05ac28240e98c963874380829105160d0a03bc007047e1c743408007047e040c03b810d065209543b180e903121c8413f81ff001a0d04162818f06460e4418782e91cfe078c07080c502a61bec00a84650232109c2358e8307e1063e2e5873b065e064447c8e05131231ac1c480f301f204ac43a82cd150a0d6c05b88ed11de20bc689880311720b1c0da818f17410646344868b0e760cbc5818de9150a0b3410580d1035e222c0c88e05131231ac1c4812a8323075c47d88ab189a236c21886328313084c3408007047e040c03b810d065209542e5800d0ec61cec1a080e90e3a0b142a9872104fe0d7c682835311de138426f895503b622e42bc8577070a05de079804f10ea305a086c32904aa172c00687630e760d0426e85751986390c3c1838f0552192c0758e1d0426142c1c1827b0646036c6df40778ec6001c11f807701d31c741c74077821a084c03b810d04260d3c19482550b96003439d8103000e08fc1a0832303aa065c1be838b071203a43e08f6712ce137427084df0aee22a4457812b022a013c41688b5107e21c43f78ba10442063c6e5827f051a260c60d80ce81d30c8c003823f0206065c1c4838b069e09540ea83290e760d04197862903123b5476885530a1603a405b835b19d103a6344868b0e760b3410580e901f21f444148577131200840bb8cc311f6064440a8202832f0d3c12a832303aa0034194873b178a0626390828c821b001c11f871d0ec6001c11f872106ed040e003823f0206084c156872104fd)) (q (ReplayFast.packedGroup 6 0x170c0c789f7122a061c3d6837d02920fa4097800314021e1405c854101761d4c0ed8ee311ce1aec74c89f115d6211c40083bf0666055c291825e81731eb40c389db017215cc37c40b986461e141be876f029623e41c980b8825f1eb4441837906ce1a7c79d84d7181e3c6c765812e82932e0c0c3829d0b1e3a6c26881491695064628983f480c3028c1fa832317060a340c880611106135c7fc4191851a0aa419189db17060bc40018a01031e27dc48a81870f5a258c1be8e9b05060fa44f8878502ce000447c90310edd063e05183f50313144c191416b8102021430c4167869a0c8c2a0823100ae280438087851dc9052e79385ba812f025c0d840a38146052a0b0c07b0caa0aa4147804d0d9201620a5c9f70a120c8a05cc00113e102ce32a82a9010a133c5ab804c815705f41f340a3864601de5c1828d08ee396c5c7830d00f501863d182a91c3e1a9c34f88830225017615e830101ad00fe1418344806f0bfc1ba827e802340f4008402f857202e2015c06100ba11ba00cc16f19aa0eb2007c63505c9001e01780070f5a003c2dd8007001e00bc3d685b7030e09ec26c81c4801f00fc01780070f5a00dc19486810a82003c2248c2b0ad61d0426e82a700ee028c0c081870b6a09ec0e583e701660f44178830f06120d3c13f80b5075a192411f81ad00560ab410980871d560064092822f03ee02ac64b40b383022a9c27e40a3800e003c61582a7006e00fc01787ad07aa022e3978dd680ef1eb43848c8b0b6a02ca007c03f005e001c3d680370d020e8400780770c6a378c6eb818108060f4c18481810c6a1eb40b780e1170230c45be808b0bf5003e1d0803f000e1eb401b86810146003c0a581610e1238742da822c82c30aa40aa414b8c960552074c447089a018a051c3a1005e001c01b86810c921eb426c870905420eac72d8049040a003c308403f805e001c3d680370d0200fc79d83a1014613643248709078e16fa051c14b02aa3354187864b075601440258b3500c500fe01b802f000e1eb434080e902d6028c0b782e507360604070803f0b7a2bf46188b8109ae022c67f40a382d600bc00387ad006e1a0400781610146335418782a90756012c14f8e1c82c30e641d98e1c814705ac01b80070f5a1a0405186ff0e02134415083c30023004400a40a38d02001c01b80e90baa3b4415e834f001e05fc00683290e7609540b5834d0f5a36cc0b382a1051e23d43848b2d02c209ec26c82cb042602d417f8295058a0ab41618629000220ac05188f9108e0ebc19e4167805e001c0b3801482d703a400380370c9619240aac92b1ae20eb2051c34f055a33cc41888b9115a0ca412a85cb052a055426e84e109be01a40518d3702fe00340bb41678f5a2da20aac0b505fe11ca074c02f000e1eb41d08d93110501de00384d10f5a1a0436482d70dfe18d41d0402f800e00dc1948681005e0e841dd807681971eb43b08c2b0b5a16a416b82a7098202ce6eb83d480ef1eb42298f2709ba0e64150807714ea1d8203bc71f04fe0e6415088f504f602d43d6834d06ce220c10984d702ce41a4239404384620552017c71d000e00dc017864900860e6415088f50759010e7938006805f001c3d6803706521a046fd825500ee375c02186ad0d5e00bc0bf82a1056d010e01b8681000e1eb403b8dd706520b146fd82550b961a2434580030ae60cbc2c68015054223d4384870104f6136408585a90b621b3c14a827f0086343478583d502fe084c1a782f1069a000431488a911f23e1c5d780a30ee6104c1c3818b08a6024405984e508e501de26884c10dfd010e00387ad006e1a041c88077019603a478f8343023205ac03182a7045e0ed400a84c1008505ae1c880cb068603a43d684d701c6005422a85b681970e443d68ee309ae032c1a5811f08a60584235816708760052028c7ad00a101de3408037000e01dc77184d70f5a05840b38f270b6d059e150828f0e0905867718edd078a3672065cee309ae1eb406580e385420a2c38240cb86c6090c793819d0b7a0f1476e4077800e00dc34083910f5a3c7c1a18077054e0a841218c5301da0bbc1e68167002a3c9c56d407787221eb41ea8185030200641c887ad07a20f540c0818500ee032c7d184d700c608bc14982e30b6213fa065c0851cca0a2c1778347024a02aa03bc7ad076a005425a8778806f05843908036808712ec2354037800e01dc01b81610e3a0b143d6824702fe063c19183290d0209fc15581ff0086111c2268ee300c60a9c065861d0c6a192c12a834f03aa064455240cb8f5a322c38482830c8d010e191827f006e091c0bf800700ee058438e82c5031e0ca4345873b06560cbc340804306fa032c0c4827b01c620c445688b9031a064c6f182550b9614a4229846902d61ed459b88da8327192c0eb418d8f5a115c3fa41898f5a061c09d8189002a115c07485bd09ae3b8a0c4c1870f5a0a846ce81b28277134422a85bc819700dc123817f0646010c1c5838906fa09fc003807702c21c7416287ad06520cbc340834d06b60b3407c849b0196061c6e8801501d3047c1a240cb8f5a032c00a818903020c941e940cb848e0a841e883251c5203a2021c681000e01dc0b080370e3a0b140ff832304fe0aac123817f031e0ca4345873b065e069c0f4834d0e9a0d6c5fb8bc5059a23ec41d88ab1a26) (q (ReplayFast.packedGroup 6 0xfb400e8fa309ae134477180710156114c82c4071852a18842e1827f04260004454875b10720df4155832f01ca03ac07f884b100601f403886bb036101f627180e500fa05347d3801480fb01f408a819b10ed03fe13f8213000222a43ad8839065e0dec2fa8107044206c433d86bb08da04541ed87ef00fa033c43b40eb89ca042459f401d90de09f415482770d861e4c2c6839501ce140c6568f5104ce00743728216803721bc3d6818700ca0aa432588eb1bea10cc13b87931e4e039c28180f70036102a059c077068201dc02c8486815710e433b409987121aec0ec833680cb0aa431f809917fe396465f81fa80ab0fa402c8077012604f414682f1000e019404c83410156015416280b301d61ab41f386cb0c1e03641ca8153031d03ae1468065015618fc0758283190202045f6810281d710ac30940b3813218fc154817d07ce173c3818f5707960f0405984b312b611c42338344816718fc0c840ab85e20a3409e809300ca026403b800707d20164030821301d6173c05580b281d70e0c1a0863f055209fc3c187a3058a07141a987cf1abe0cfc35680ff0ae61c0c138861307be123c65f40b380c20fa403b821307060bc4146813d0126019404c83410c7e0b7c39d8059055209fc15585cf0e12324c58483d90d5a0f9c2aa8f51091e05c40b4874707be3b542ba84dd03a1026631f82a910de32d421983e70f262bfa032c3e905be1cec03b800700b2018413f82ab027a095400685cb00ca084c04c8747038a00041a9878306ba1e1c47c81871c7615cc2dd85410eaa148447788e71172211c335866d075e028e252822703f1026603b8093027a0a341628099030e0624097886e813301dc109807706820b1416f82550b960fa4006873b000e0a54030827f05560cbc38e8ed5074e1884608894909c2226c57588a7036a38ea032c2df00ee09542e583e9001a001c02c8295051a0aa4030827f0556024c09e82f100ca0b143d183671daa06241e88c0d050603ac208843d09f901961f4828d0552024c09e874700ca1e0c1ae818710de0a0c1c98a63076901961f48077001a095400382df00b20a5413f809300c2019411f809903fe0d0204cc09911f22c0c72f40998e761db416a855318062c0c4548f870862236a032c5cb0e76188405188a911f205ac7c34059851a0aa403b827f012604f403082f100b219540b0807b00ca069c0268cc90e0602640f08b190f061e743d180b309aa0fa416280971d8a19e400681c50686084a0e2c0011791025e32a840900c6060c04b41a782fa069a0dac57903633134302860303b208e20c7c11f02e5059e368818e8107059c33b405980b2020c05941898f4a23c43b082a3185505ae16a876c82cf10dc03140139e4e004a0abc16100c901de03082f71a5e01dc0ab4093827a0a3417880930552059c0ab816b06820a3409e82f101260aa40b3848682d706c4146813d00c209fc15582f101260fb41548d2300ae1eb40c4886f030e059c14a811300061a046ce849d0b821aac77181710dde046c1d8816b08a6095426e85c30c4230420d8c2f1051a04f404982a902ce0e9a0c8c93b007613fa089c2a90d3e1e8c0894167808e195472b8269043d04f60308b83039e09fa051c89d16060a1a049c695027a0a34030809305ee01a44f78b830146370402c81578a1a0fd20a3c03b127504f634a806101260bdc146806917060bc47aa813d0126018417b806913de0bc45c1837d07062774014cb3303060d940144097808e2ddc0d380fd002a025c0a38c54827b01a44f7868105521a844f687851572045c47c85531606278c3a8834d1a45024e0518061051a0bc413f82ab05ea09ec0c883e905521a8459986a30d2a000c162818302ce0b7c049878306ba00cc02b813d0d420b140c883e905e20a34051827f00c20aac17a8b330d461a5400182a904f6060c0b382df01261e0c58482830426000447c864b0ee61ab40068615161230bc4c8413d8ae61272049c27b065e1a0409e8283042600041a980930f9e257c47c833f11da055c114822717ee2c540958667036a200a09ec18305521a041e783d7069a0d9436e8c61067e084c473857312be2bac09e822117ee00546e1800c834f03645bb41918d42028c1cb828d05e20aa4351879d028504f60be8a9901b209ac09e817283130a8c13588f082270de408940a38d02018414682f10552192c3508b330d461a5403480a3031209fc1a082f5086609ea0c4c28d055201841788b8305ee10cc4f140a387d20b7c146864b0552021403080a317062d5402681908147168c1ae82f104fe0b1417a827b0306028c0b3843d16aa09540068e050b96045c47c85f10a82000422783df0232084a0b3c37d07060f3c77182128147183c5aa800c80c30a3417883231706028c1fa80610552192c0b38a030f3a0c9c0d386a10d46050c1cf8015031210cc4fb41a78f3a0aa471b8c8b049d059e05183f50646144c0b3418f887e19da0b3c323031e28043c2828d00c2192c15489db17060bc44fb8915030e1eb4691805106fa3b8c0b389f1000223e481883be831f1d8c14682a901460fd419189db17060bc40c489f7122a061c0978d228297018c08c8468829310fc22a846a80c3018405183f506462e0c14682f10552348c7fc40b9886e11aa030c32307da276c5c1828d069a0184154863f13f6) (ReplayFast.packedGroup 6 0x3ba45014083935a10044e0406d80d227ba016c0090f4a010c3b1802d0a1a272426c85111352061c80581091e7615ac61582d70d3e0a9c53186d91e360f52016c02d00121e940368a430106282c1b38d99030e02c2097c283002a06041e94083801226545208d9902121b6a036c02d00121e94041818700da0d9c058cdd1030e1e940098f2709a2298c0e5406d801200b4041818705a61cf474c806d141e13741c183e51cb602c408485730d5a3054721406d85a63a64004808300361cf4021816900d904260c387a52016136431e80b11856057c6a5406d8b8a0b4c00d873d0ec6277403684dd0706367c28681cd13be08ec5b3408385a61d8c00487a500860c94828808306ce231c1d684d91b9e3c9c00a81cb14e636ca041c2d31d32006c39e81690ce500b60048043005a061c04189c5062208c4805902c810700240168187010627e4188823120161b6a041c009005a061c3d2808306ce3744084850d0026373c4f94109862203b2041c009005a061c04189fd062208c480583e481070024016873d0086040c02e80828207002404181690a1a3a641568a0501c70c4401a4083830e276c188850d0462402c4ef402d808632548288009005a010c06b873d0a2226ac4db89af055a05a2016c3670f4a14444d6812f1e4a13640818dd101c6061434f40098e3e0022013c0a500623e3a004c71d00d200b4004802d02fe08fc13f8043069e0254191832906e2009c12a406780ce0ca2016c71d005901b64f789e913b6270c4ee899513cd00b60848247012a006c0218d3d014a3e3c03681b71dae020c0168e991c9a01bc39f8383098a1e2451a89cd1d8228dc0d682d90b862efa041c043076e142451a89cd13c60dc451b402d81060cb41b3802d068a046434f4113814a06dc7c741098a1201a404a801b008628d44e689f70676278c1558157146e05a451c869702261afc3698367133e005c0fa8109068905a626e81ad0c5a17143e5415789ba278c04a89f7055628d402189cd035a18b40348a3f0676248400d874706e2170c51c88011a4a044c44d882b0656179c1fe821080cf095400685cb00cd044e69e805d0e7a044c51a89cd02ea06b426e8f8f1a0228dc2e18801113620ac2998d548227349c7264095814a335453080db06220dfc67840438f4605a4089815700863e3c0b487a30226055c021809482af05940ab4169814a010e0b4818702260c840214037806e0ca20b5c18107360f5a0b4c1eb0759055614183d4829b0c740c180c101f904f66eb8010825f0e44755411582a6045208fc4dd0a860aea08ac07d08d2047c00a41118a2226b2084cc910505040e1d684cb0a69035e62f80d681a31e941418c711d5630ac08140898f4a11240448453018616dc24280d0820706f41b383950ec20d14088869c81072c84041846306de0464234829702a5024e0b78092820318f447440ff823e115c23440eb8a2226e2061c45309f902464e48e9113e5020e34e80828113114c224846a804710dc011805980b2047c13b4087818611a2027c40114ad01161978115009e02444348d630c1618a4022406789ba1d0432d8007065e1f9c4018e43117222241c3866d0446152c044405b864611ec109401980ce095402d80190c7e18f40aa401980b6019c12a80870b520062043c05b00ce095461586a90f421c2414d8f270031016e38e805b00ce09542248c2b0e7611fc26e806b0cb60eec400882b100622dc11f83230426001c19782bd0166006c68780870d5a0f9c0a68222810f1aa40f6405b80ce095422484dd18561aa439d865b000e1c7438f823f077609fc043832300b602ce30e863f1a4a0d3a043cc2b0d521e842b48ee104aa021c049c3ad1d420e740f940878c7a136420d870904b20e8a033cc2b0d5209143d0806709b20a941a78093010e1c7411f86230d5e172c39d865b000e0cbc195871f04fe0abc15884c91136229c55981d3175e19ac2f7822b07c20702049c06718561aa43d084d9054a0d3c2e5844909ba1cec32d80071002226c38e871f047e132413f40678892196c00382950126019c3108abe81270a54357865b000e1c7438f823f04fe30341558411075a298419140878902084a01bc255006e0a5404981be806f0954049827b0cb6001c04380370d3e057c0c280b0806f07ac1a787a106ea1d844bb871d006e09fc1a682131c1a08fa043c255012607ac024834f09b21e8439d86af0ec6196c00385cb065e11246158f3b05ae15ac15386a91b661374384871d0c3a08fc04386d904de0a44145826d03422b0444d8aeb114e2acc4008baf1ac619ac2f7840d07c205e47558212810f08fc26e873b0d5e196c00385cb065e126c25f844507e610b44a48c1107b6049444d8aeb114e2acc0e98bfd1ac617bc1918179010e084a049c7a10e761abc2e58093110600cc1a780eb052a402c26c8c2b01660a9c3548b9a81d71e842e5873b0126220c019834f030e1abc31480b30ec2170435086f709a208fc38f8ad3020209fa059c187089208c426e8311063a0c8c5e3827e8127061c2b48d9c80fb10fc2354077888e03a477782a70d3600141ec4071842a085c32a804a80cb1bc437683d080c315247114059823202ac5d6846680ab09c433b401b80d2016414682a900c201dc049813d05e20fa402a800900060b140328255016609f4437834d0036)))) (q (q (ReplayFast.packedGroup 6 0x84c01480430d2a1eb40d8827f000220e41568255075a335419183830eae0d3c3258e3706420072016c021008600a40f78043004200a40278043004200a401687ad08a61e1401f892b008a1cac30e83ad07d60f9466a8187055a00041a985bb107223e42a0844d01d2082c15380af01ea03245578039166630d4380404591b2237c46b8001115a2bac50689c702ba283a01fc021008600fc599844d030a127201fc2a90086192c01087ad1c6e3874148886f075900a63d6845316c200a42268b32805b00843d680430d2a00a401f81ad13ce27744ef87850c4a2b2446c88d716062bac53c8045138635044ed80ef008e15040749037054e0d34016404788a605242358d0b087214140708bd1018901164ee86950f5a192c1548e3700461ab40c080ef08320f5c18789da807f010c01086950052013c02180210d2a00a4229803f0c3a2b2446c800107d500fe0ef802280531eb42298b61035e0a9c07440238d2a040a010c023008604340104023808600847c7825d014900860fb8043005201bc023827f02fe084c1a0832f0362142c28380a501260a546ff8649004223e4581803f000e3aba010c323052a19240d88553069e0954197822b039e00841948007001a065c2e58eaf071207b447684df09c222ac0224021839e08ac0ea80890aa600fc40988390eae260c1c480f901e21f3441287f10042033c04d8d4709c2027c105834d06b2008c04e8575033e072c2ff81d2807f196c2a985d51606221421a834d004613742ba808c8047008c01f82a102a5011e69e81f7005201bc2848a3713c62734313872b11be235c3e288ad15d629e451b89cd0c4e0644288850d016627dc7608163045a06a410b80f9040e2b12014c029008e010a011c695009a0d3477182270046068424985fa809b016401f8ea9087a054c10d82830d8a1e62023c2a90682192c28380a5052a0c8403d8cc9008e02c40cc81fd010a025c202821c805334f412c832b0552010c32581f70a12058447d87c30e5614441fc80a5005202cc1c9804c82c30964284825f1a5206440218ab906fa00a619582a90c9614447c780a501660c840268161005202141de84d5012d097e28480430c961a5419582a90a223e3c05280b3009a05846dd40b7872237fc05b403f80b20f2421f803e84b307dc2848a3713c60644504800111b21cac1fc80df016227da129c0df13e5093e04286c3076907162be83be81bf000441c81c50c022fe204cceb702523bc202dcc7304e1010678f80410c3632447908f050506037a001c003013100be001802e8057000c02d4005800a00aa0bbc00302ed0076002801c849b00142374151800a0542039c00300e5091600182ec8477000c3e0415d8006057211cc00305b908ce00182ce8463000c5e04079800601e2117c0031b7908b6001885e8457000c4c440d5800a0352113c003165d089600183ae8447000c66842198006367a10bc003095108560018a7c842300144674143800a050a105c00319d1081600185ee840700142ab41ff800a3a7a0fdc005083d07de002838e83eb00147e841f3800a3f620f8c00303e107b60018e9483d7000c6f541e9800636c20f3c003198107860018d9483b7000c60841d9800a368a0ebc0031629074e001880283a3000c44341cf800631aa0e5c0030ed50706001876c837f001452a41bd80061dca0dbc0030edd06d60028a008363001416241ad800a27b20d3c005137d066e0028a4e8323001451e418f800a29720c5c005144506260028a468307000c3a7417d800619b20bcc0030cd505d6001875082df000c3aa4169800a275a0b2c0051425057e347831282af01641a282970506054c21f83c882ab000c347875104a617920a3c0030c3e2b2446b8aeb11be22b446c8785028e0d5c675414780062c0c3c283550c3e170c44b8b75049a062c705412189b22dec5a4805282071eb413b86ff0e021344081411b828e068a08cc63f0d02050435f8cb482131eb41ee8f2680130614004410385420052068c4d90c7a1bfa065c003051102de15f8f1e816726d46ff8a08816305940524093855a0aac1098dff064501c61548b7b0f5a0c3c0b5807103ce39947938e7280c3000c3d683ab0d02018474a84530ffd022e2ad8a668113000c1ad855d016e33a202cc11918e60162041c4531f2901b672d8b8f00f60c34437405d89b22d842e083b91e4d013e0028dc4808700141814037800a354200cc45314e500261b281548007000c002c71d0e3e006400480370d2e046c3d28043000900de34b897701a230ac3618b20800b00dc79d8c2b054e00141ec83d51f52013c60780130649013e3d280cb011500de34b87a50ec20b2c26b8d9d0b6e06041dc83c7168e0052016c00507a90066016823f07760064044800880330ca4003827f00860d3c00484dd0e82013c0bf8019006e006c17f827b20160b22027c043069e002420080c70646048412a403786521d0426e800700860d3c00487a5006e0064027821306ce25dc0af869f030a374404983231a4a02cc31786130c2a0a5421182831c71013e0d682ad038e226c4158ced179a0a54805827a805b00240448043005a0174027806913b1017601680691491013e016806d009e01740348a5680bb0aac021805d0e8205a2027c04300da01740048083009e27f2041c7410012144404181030eca) (q (ReplayFast.packedGroup 6 0x745208a49141624944fc804311b2235c5758a79004a0062021c0010e5614445eb8031136d00661c182b315d629e400c8944803b0114007801d14a224e450a8a030b86187c02182b30e56050446c81d109ba013200ec00f003a000470d8511006226e200cc22f03ae006200ec04500a6187c56488d9113a216c5ba8147003a0504026c04d00a20eb2029c00f008d014600084530f5a061c18e80770b750136000845302821eb426c803900ba16fc01f83cd00ed011e00083eb0a2200c44d740458002003c013401983d207e2007c019001e00041848f5d006d0066007801900020c247ae8d988033003c0238001001e0c2400c87850089011e00083091eba03aa00cc0010612003c00c80459eba413a021c5c30c3e1cac46c889d0402007201fc681028209dc38240198c3e1cac46c889d10b6003c5ba8159028e006400e402f8002132c69980c2803300040a083090f5a006403b805c803b187c39588d9113a170c581815511ae05d4763835707ee0274132802e803300043d683090d02050403b8046801f003c7d78d3d003a3b5c0fb8bb111b2227442d88d711be22b47268e2103ee2c0c1aa8aeb113a2dd42e1803f0032051c3568d2900861a046398ec704ca049c1fb802f0139010e000830903ee02ac18286770cf210fc0ce8dd705cd007600e80b117ad007669e8faf1c9a07dc39588d9113a216c71081f70e562364581835511ae2bac46f88ad0252051c00c815309fa00747c540258036051c12889f915460acc1c18bf900e6088c012404183ee066c0b2818f031206440da81f30c3e1cac46c88d715d629e40e08c690a2e01ca01fc1f70c3e1cac46b8aeb1e9e07040e6837d05cd00ee15e80008047114c07480b902950086020823d0141006e1c381c48027004c11b80e8802703fc0a480148003004c011827f0002006c1788f5d04f60bfc010834e80470004178801300363d7406b802180860eb426c83ab003a01c42fc80528027004c052401d883a10846eb841680332c0c6b78c690195004e000801b05e2034a007c509032100060348043000200840078039075a020431a8b550025003e3d6863516aa0f9c00a800f024618644ad8d591eae185414282a11c523bd426b892b1666050c70c8325007604e2004c7fd03950006010802304aa05fc13f80010032010c00483ad012600740dc83290d2a412c0f28395007d0076454883900120a540498dff003a0c8c1a787570c522ff41be8329007e1a5482581e4805b03841d282e88047008c0218021003200040048d688047008c0008019004200b41ca83ad007f16340c087ad01b232b42dd817309ae04fc126402d8046013c01180010042010c3c283ad0f5a061c0f282a11ba206cc1a68b2d1b3a18742a082148047008402180010032002601c86490f5a00b40118009009200d40148ee307862eaa004c02d0c9213643d6844b063e1084126801505420022014c7ad1cb6061c6e88f26804700b43d6805105522dec126818514c60022000c029042609fc0118019004200e40c087ad0362000441c82ad04aa05fc2c683ad195a036402285bb09ae0aa407b824c8053008c0108029007235a2014c023004200a401c81ee8053008c0108029007e00e4027403f8f0a00fc01cc1810f5a056a014c1810f5a056c1f540238052084c0218021003209fc01c81b1000220e41a982ad04aa05fc2a483ad008a192c0114045869e24ac6638d71064500e60d88353055a09540bf86490a92008e0118329000e003403385cb0a4100a6014804f005207bc0148d69005200e401087850a82056415683530416085405783ad1c3635fc31282528053008402180390a8200640228a5113de285426e818f06a619243d6802314ae172c23981c7016a239c4e0816f1cb61a040148f26808b00840218019008a06b40b284dd055a066c324802303fe06fc46588a911b223e40268727037e066c2888baf034e10440718b8f03e9013639585110832189c02681a6808b008401c8541003201144f3804309ba277448887850c9215043d6802313d2172c03686271386014415483ab00c2093402b8e99030a2fd2036c785159208c410a88df11ae0d5c4568aeb153e0982022c785008a0d4c59482150342000447c878500da03ac72d80e30ae64062036c7850c4e037c026811100e23252026c0e3006a0c844e24045808628343248023008a2b242888627135e01b44e340458f0a23640228b03180a0eaa01fc3ad1c36000446c8ac90c4a189c06f8090807300e40f780391ad200e402780210f5a00e4021878507d600041d688d911f2061c56485bb0c3a15cc01180cd039500e60108043005b13643d68d450b6e06147938b3300530a840d7401d8f5a014477180328033008400e80430c6a046c00c83ac803b0074010804300520eb422987ad030e32b42dd84d709a203a477182831b2d00760108043003a05fc286802914490076010802d036209fc109800111f222a441c8353055a09542d18043003a0ca4003800d0b9600e40de803f04f602d41618831105622e4423817d02f20894051403f88a61eb40c38cd50b760c8c074875717f2064c153834f039a0c845bc403988a606c41a982ad065e0e141c183870646335413d80b5058611cc418882b105e137c27088b9108e23b40bb817d02f205bc22882290aba083200ec4530086) (ReplayFast.packedGroup 6 0x884102401d801207dc1a08255047e170c0bf8213012a0c8c0358025085e008c1a7862303aa008447d88f91156074c5818bcb0c0e137c00e86b910c900960048486804700f4052401d8012005c11f807f0039008600b8009003608fc2e1808b00060e0c634822b077e03e4079886b003a23b445581d303760f8c592401d8012005c00d823f003a0d5404e401b80120cba00bc1b10013005c0208009004a187c016400980820022009c02300b2004a004c009004e00da004c009002f009c1d4400f809e005c4cf8020801301a4017800f0282002401380a500ae1e1400d8b05126900be00781410012009c05283ad0106150402b8785047200bc64d4057804e413a016c02701d500960138d988037009c5d882f100ae326a007c00f0036110401280390a69009601383ac801301a401380090f0a413a004c043004e009405283ad0a2200244e04025805a019c0078c150282009c0328fdb00c200940c188ed113e22ac2f183f3014a04841d64025801e010c02780270a82154c01287ad00de114c018818d118e06142348015015210ec03c4067982a0504007832b0e5608c446c855d0ab6227458188b510b605d401d8155049229045248a431ee60812032c043009e0e446f880b71cfe078c0398242805b010c007804f088200b43c181f700ca0aa4097818518e6093a016c00f005a010c027802700e2019c2a484dd030608c44738e610576009400483ac80e3009c34080a507560eb2033c011001d00b6021804f005a01c404c839100ce105c78f8e7f05820494249811480030534000407780ee0002040c319000101f6053800080f7372c000403d807a000203cc407000100ee01d820880eb023c000407382f60002038cbe3000101be5e1800080db3bbc0004067841e0002032c7e90001017e184800080b30da4000404f86c20002021c31b000100fe18e80008027016414b8013069100c6229846a804f009c018892b0002003c1b08f8f030e1eb40228dd101b20792018c001001e37fc01840278002003c18e8361007a09f47c7401180020d840ab400f80d20004008800f05e200fc64d8b5b006224ac02180270f0a1eb40c3805e804f00040088026808705a417d81b4807f000401f800f05e218fc02082a90086013c3d681010096029c690821f0e0e1c2479386bf07ce07641fd8742809f010c756825b007d010e0008011001e0bc40298026802300fc00782f100220066000813d0d9210ac2c48bb50032010c062845f1889004601f825b002100fe01f8037007e013c000827903f501864dc82fd13f5016e0008eef081e2f0c60782910e6900fe000801b0f5a003c178803f00b6326c5ad8031030e1e14495805f81f603640f282a107b20f5c1a68eef06fa02ec6ce405b807e006c00782f11dd201340208057875a01560008ee9009200e46998e0f00aa00142498eef049a04dc1b94055800200e46998ee90092383c3d68b6116023c9c6eb8d61188a0ffc182404d9dd200bc1d6403f8002006c00782f10e42013402a80531cc21e1479280098a920aa43d684d916f600e41d5803f0d5a002408b857306fa05145b040538002061c437827d00a605c41d88eef09ae31fc6ce4055809a006c00782f108a6014c1d6800108a6014c3d681a300722d841d58c771d7a03a2029c00103ba09f2026c2a900361eb400782f1008f3ba40b581290a6a0eb2012c9f705fa26d200dc095004e0002008c0011d5a036c6718cd5097a1402007c00f009a013a007c0010e420044026800f018e3e3a00cc00106120bac57e850507361d7a008c04d003600440268019001e00941d440439e1a0722012c07900ea15242a080250236114c7d8402582821cac46c889d1ec241cc10185c5172d0066000804d001e0c6c31f82a91f1e00640e1830b0866012a00cc0010f5a0aa4007863f0636013400c80011dde009c1d687ad030e135c5d585c0803309f45e1831900960604607824a8023003c0348011009a0064340802500ea006c2a48230804b000463986bf0c7e38a45aa8bed1eae005405f810e80371e146b440198022003c034804d003201d40128053008e35a400d83a8804b000400786bf0612014c3d6810b1b1a400433b8679048205b4447900e80331afc02a4011848e003c00881f700a20ea2008c04d001e016c03a82470cb617f439588d715d629e400880190d0208c402b81591ad201d439588d714f22bac021802480af003c123865b0bfa01440ac80d50086084200cc00f00b61afc33b8679015610dc42e80190751010e1598383045e07a40f8401980023bbc18e82d1017a030411a401180021cac46b8aeb048e0c2402b86810d3231cc1188eef0086150406a801900ca2d54008405b8d7e18fc7148bed17fe3d5c0a98f0501ba047405683c902a2016a02bc0010612059c09e40538226003a026c25b001f01a400740458002061c18e80fa808700043d6830900be06142268c450276375a00dc0010f0a2b2446b8aeb0036039418e80351ebe235c53c8aeb11b20e0c0398418801f003c020c721000100964d6851913e500762ae8357086900661be8dd7036e15cc03e400f801e0064000850d0a22062c01881a6803300640078785000214342888a250062270200cc01d001e066c0b2818f031201040da85c30c3e168c159872b11b2235c0e884dd0031007600780450b46))) (q (ReplayFast.packedGroup 5 0xa52006c0090022003414a40118012017c001850700320d02006ce8b0005002e00280030752114c3d6803f030e32b42dd84d701d201b41538d22800b00241a0848704b6000e03480028003005c3d6854909ba061c00080050ae616ec65684d70499001600b801b07061eb401f8187008a032406c887703ca20e441d82a103a20f641a6819480070104004800b04aa08fc001801100260d3c311817f000a0a540068329000e095c1d6889b007e3d744538bfd064500361d6804f021211043d6803f195a134409740058012005c00d84dd04aa08fc1a78623009e0cac2e184d9007200a402480050652001c006801d06462ff411d88a9056a227445a81ab12a205f41f983f7088a007c210881f026a005200ec05f00a9001601c84d9009e1eb4220810900ba00542df80050842061403184931c1d004e02787ad006602041418dcf075900460048011069e002c26e82130006095411f85c302fe004c191806b070607540e8821910720bc417c887704f6032401a892b0089004e02f80551dd20eb2008c0090016000c12a800900861eb40bf801100a6004c2b983ad16f60eac5b0849700b5004e00480170036137411f85c300d6074c4448549042600ac0f086ad0d721aec082810716f604ac14a815f0c42079a008c2a900861eb40234003802e006c004800b047e05fc12a834103ee15142ba801d0656013c26e8507023e21ec47388951d5e01fc6f3868f007604c4099812d014a169c27c81e11bfe17744428323000623e40e782448017002400b801b04aa08fc2e1817f002200840098329000e00340118323004a0d3c3118bfd115222b444e88b503d623f45dd895102f205f40d283f70442002c03d887506fa098c0de40258012004c00680070652013c3d6803301020a0c004801704aa08fc2e18dcf052a0e9c025862112a2226c4538ab312ce05e40e6844f00ea03a401840238026013c3d6805f01d90086004801102fe084c010832300d6008c1a7800904aa075411f8623070600941948007001a2ff455288a905e20be444e827b04ae00d414a4025801208fc31183830b86014413d8317107a22b45e586ad075a1eb426c805d197203a2011c009002e006c0bf8023001a001c1948043004201ac191801104aa08fc2e1805308a6009414a83a700961884606807d03b6254420a841309c2226c4538ab312ce31340bc81cd029e01d443980e908b211e44b9402588a61eb45bd8b61088e016a011c02100221eb4021807700a6114c0434021809a0046004801702fe0d040fb801d0aa6008447c8b03002208ca010c04f0022002400b82550652001c00682331c0a23bc1be88b90686) (q (ReplayFast.packedGroup 2 0x61c1d38007015e13e443f88ed02de0d3469183d304fa0a84495886d03c9001e0c38003020200fc07e80e712560794437839300a5000600183a9002e002400680070006004408c86bf0d02003c03582130f5a0344495806902fe0c8c0058045000203640e68c91201e166a008c009000e000c1a085071a02) (ReplayFast.packedGroup 0 0x208009002e0004006800b0a92137400183a9007e00143d6810100d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457700 : (runProg 6 (evenMask 217) (s2457700,get4 s2457700 0) p2457700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h42 h44 h58 h59 h96 h106 h107 h120 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457700 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3481,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z953,Z4075,Z953,Z953⟩,Z1722,Z2601⟩,⟨⟨(R u71 Z311 71),Z3712,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u6 Z1924 6),Z2753⟩,⟨⟨Z583,Z3886,Z583,Z583⟩,Z1390,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2907 120)⟩,⟨⟨(R u96 Z775 96),Z3985,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1546,(R u107 Z2409 107),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3522,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1004,Z4110,Z1004,Z1004⟩,(R u107 Z1777 107),Z2650⟩,⟨⟨(R u1 Z383 1),Z3780,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u120 (R u96 Z1198 96) 120),(R u7 Z1968 7),(R u120 Z2790 120)⟩,⟨⟨Z625,Z3923,Z625,Z625⟩,(R u96 Z1418 96),Z2287,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z845,Z4011,Z845,Z845⟩,(R u96 Z1570 96),Z2432,(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z161,Z3581,Z161,Z161⟩,⟨(R Z1051 u69 69),Z4147,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1841,Z2681⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,(R Z1291 u58 58),(R u71 Z2004 71),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,Z2329,(R u57 Z3122 57)⟩,⟨⟨Z889,Z4031,Z889,Z889⟩,(R u96 Z1623 96),(R Z2487 u108 108),Z3331⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),Z1880,Z2706⟩,⟨⟨(R u107 Z519 107),Z3864,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1348 u59 59),(R u57 (R u42 Z2074 42) 57),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z717 71),Z3967,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1508 96),Z2358,(R Z3208 u125 125)⟩,⟨⟨Z925,Z4054,Z925,Z925⟩,(R u1 Z1653 1),Z2560,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z975,Z4082,Z975,Z975⟩,Z1742,(R Z2619 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3737,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1150 71),(R u70 Z1940 70),Z2761⟩,⟨⟨Z599,Z3903,Z599,Z599⟩,(R u96 Z1402 96),(R u44 (R u42 Z2235 42) 44),(R u120 Z2911 120)⟩,⟨⟨Z787,Z3992,Z787,Z787⟩,Z1552,(R u107 Z2413 107),Z3270⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1022,Z4133,Z1022,Z1022⟩,(R u107 Z1786 107),Z2657⟩,⟨⟨(R u65 Z399 65),Z3786,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 (R u96 Z1207 96) 120),(R u7 Z1976 7),(R u120 Z2794 120)⟩,⟨⟨(R u6 Z635 6),Z3927,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1425,Z2300,(R u44 Z3071 44)⟩,⟨⟨Z856,Z4015,Z856,Z856⟩,Z1575,Z2463,(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨Z188,Z3591,Z188,Z188⟩,⟨(R u6 Z1065 6),Z4152,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1849 u108 108),(R u120 Z2685 120)⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,(R Z1295 u58 58),(R Z2035 u56 56),(R u120 Z2838 120)⟩,⟨⟨(R u70 Z677 70),Z3948,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2335 42),Z3160⟩,⟨⟨Z896,Z4036,Z896,Z896⟩,(R u96 Z1628 96),(R u57 Z2497 57),Z3339⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3645,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1102 70),Z1886,Z2719⟩,⟨⟨Z555,Z3874,Z555,Z555⟩,(R (R Z1371 u89 89) u123 123),(R u44 (R u42 Z2121 42) 44),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2369,Z3231⟩,⟨⟨Z931,Z4058,Z931,Z931⟩,Z1661,(R Z2566 u58 58),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z4087,Z979,Z979⟩,Z1746,Z2639⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),(R u70 Z1947 70),(R Z2776 u56 56)⟩,⟨⟨Z609,Z3907,Z609,Z609⟩,(R u96 Z1407 96),(R u44 (R u42 Z2239 42) 44),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z802 1),Z4000,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1561 96),Z2418,Z3293⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3568,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,Z4138,Z1034,Z1034⟩,(R u44 Z1807 44),Z2667⟩,⟨⟨(R u42 Z431 42),Z3795,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u57 Z1226 57),(R u71 Z1991 71),Z2818⟩,⟨⟨(R u6 Z647 6),Z3933,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1450,Z2306,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z868,Z4020,Z868,Z868⟩,Z1586,Z2470,Z3318⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3596,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1073 6),Z4157,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1855,(R u120 Z2690 120)⟩,⟨⟨Z501,Z3840,Z501,Z501⟩,(R Z1316 u89 89),(R u120 Z2045 120),Z2844⟩,⟨⟨(R u7 Z695 7),Z3952,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,(R u42 Z2340 42),(R Z3180 u58 58)⟩,⟨⟨Z902,Z4042,Z902,Z902⟩,(R u96 Z1635 96),(R u57 Z2505 57),Z3353⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3663,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),Z1895,Z2729⟩,⟨⟨Z564,Z3878,Z564,Z564⟩,Z1375,(R u44 (R u42 Z2128 42) 44),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z732 71),Z3977,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1518 96),(R Z2381 u106 106),(R Z3236 u59 59)⟩,⟨⟨Z939,Z4063,Z939,Z939⟩,(R (R Z1687 u105 105) u113 113),(R u122 Z2582 122),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z4105,Z1000,Z1000⟩,(R Z1768 u43 43),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z368,Z3763,Z368,Z368⟩,(R u96 Z1191 96),Z1952,(R u120 Z2782 120)⟩,⟨⟨Z616,Z3912,Z616,Z616⟩,Z1411,(R u44 Z2243 44),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u65 Z821 65),Z4004,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1565 96),Z2422,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3574,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,Z4142,Z1041,Z1041⟩,Z1828,Z2677⟩,⟨⟨Z442,Z3806,Z442,Z442⟩,(R u57 Z1234 57),(R u71 Z1999 71),Z2823⟩,⟨⟨(R u70 Z661 70),Z3937,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1454,(R Z2324 u105 105),(R u57 Z3112 57)⟩,⟨⟨Z876,Z4026,Z876,Z876⟩,(R u96 Z1619 96),(R Z2483 u108 108),Z3323⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3606,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1086 70),Z4165,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1874 u5 5),Z2697⟩,⟨⟨(R u107 Z507 107),Z3859,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1344 u59 59),(R u120 Z2054 120),Z2858⟩,⟨⟨(R u7 Z703 7),Z3963,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,Z2345,(R u122 Z3196 122)⟩,⟨⟨Z916,Z4047,Z916,Z916⟩,(R u96 Z1639 96),Z2548,Z3376⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3690,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),(R u6 Z1909 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z577 u108 108),Z3882,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1383,(R (R u42 Z2142 42) u58 58),(R u120 Z2902 120)⟩,⟨⟨(R u96 Z768 96),Z3981,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1523 96),Z2392,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z948,Z4070,Z948,Z948⟩,Z1705,Z2586,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3483,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,Z4076,Z972,Z972⟩,Z1725,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z312 71),Z3713,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R u6 Z1925 6),Z2758⟩,⟨⟨Z586,Z3887,Z586,Z586⟩,Z1391,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2908 120)⟩,⟨⟨(R u96 Z777 96),Z3986,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1547,Z2410,Z3264⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3524,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1013,Z4111,Z1013,Z1013⟩,Z1778,Z2651⟩,⟨⟨(R u1 Z385 1),Z3782,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u96 Z1200 96),(R u7 Z1971 7),(R u120 Z2791 120)⟩,⟨⟨(R Z627 u69 69),Z3924,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1419 96),Z2289,(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z847,Z4012,Z847,Z847⟩,Z1571,Z2435,(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨Z162,Z3582,Z162,Z162⟩,⟨(R Z1053 u69 69),Z4148,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1846 u108 108),Z2682⟩,⟨⟨(R Z469 u106 106),Z3823,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1292 u58 58),Z2005,(R u120 Z2835 120)⟩,⟨⟨(R u70 Z673 70),Z3945,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2330 42),(R u57 Z3123 57)⟩,⟨⟨Z892,Z4032,Z892,Z892⟩,(R u96 Z1624 96),(R u57 Z2490 57),Z3333⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3623,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),Z1881,Z2707⟩,⟨⟨Z521,Z3866,Z521,Z521⟩,Z1356,(R u57 Z2081 57),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z720 71),Z3968,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1509 96),Z2359,Z3211⟩,⟨⟨Z926,Z4055,Z926,Z926⟩,(R u1 Z1655 1),(R Z2562 u58 58),Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3495,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z976,Z4083,Z976,Z976⟩,(R Z1743 u106 106),(R Z2620 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3739,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2762⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1403,(R u44 (R u42 Z2236 42) 44),(R u57 Z2924 57)⟩,⟨⟨Z792,Z3997,Z792,Z792⟩,Z1553,(R u107 Z2414 107),Z3276⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3563,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1025 u5 5),Z4134,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u107 Z1789 107),Z2661⟩,⟨⟨(R u65 Z405 65),Z3787,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1220 57),(R u7 Z1977 7),Z2804⟩,⟨⟨(R u6 Z638 6),Z3928,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2301,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z858,Z4016,Z858,Z858⟩,Z1576,Z2464,(R u96 Z3309 96)⟩⟩,⟨⟨⟨Z189,Z3593,Z189,Z189⟩,⟨(R u6 Z1067 6),Z4153,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1850 u108 108),(R u120 Z2686 120)⟩,⟨⟨Z477,Z3835,Z477,Z477⟩,(R u122 Z1310 122),(R u120 Z2040 120),(R u120 Z2839 120)⟩,⟨⟨(R u70 Z679 70),Z3949,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2336 42),Z3172⟩,⟨⟨Z897,Z4039,Z897,Z897⟩,(R u96 Z1629 96),(R u57 Z2499 57),Z3341⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3651,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1103 70),Z1889,Z2721⟩,⟨⟨Z558,Z3875,Z558,Z558⟩,(R (R Z1372 u89 89) u123 123),(R u42 Z2122 42),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2371,(R Z3232 u59 59)⟩,⟨⟨Z933,Z4060,Z933,Z933⟩,(R u65 Z1670 65),(R Z2567 u58 58),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,Z4088,Z987,Z987⟩,Z1749,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3757,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,(R u70 Z1949 70),(R Z2777 u56 56)⟩,⟨⟨Z610,Z3908,Z610,Z610⟩,(R u96 Z1408 96),(R u44 Z2240 44),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z804 1),Z4001,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1562 96),(R u107 Z2419 107),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3569,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1035,Z4139,Z1035,Z1035⟩,(R u44 Z1808 44),(R Z2673 u56 56)⟩,⟨⟨Z433,Z3801,Z433,Z433⟩,(R u57 Z1229 57),(R u71 Z1993 71),Z2819⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1451,Z2311,(R u57 Z3106 57)⟩,⟨⟨Z872,Z4023,Z872,Z872⟩,(R u96 Z1615 96),Z2471,Z3319⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3598,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1074 6),Z4159,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,(R u120 Z2691 120)⟩,⟨⟨Z503,Z3841,Z503,Z503⟩,Z1322,Z2048,Z2845⟩,⟨⟨(R u7 Z697 7),Z3955,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,(R u42 Z2341 42),(R Z3181 u58 58)⟩,⟨⟨Z905,Z4043,Z905,Z905⟩,(R u96 Z1636 96),(R u57 Z2506 57),Z3372⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3665,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1122 7),(R Z1900 u69 69),Z2736⟩,⟨⟨Z574,Z3879,Z574,Z574⟩,Z1377,(R u44 (R u42 Z2130 42) 44),(R u120 Z2899 120)⟩,⟨⟨Z735,Z3978,Z735,Z735⟩,(R u96 Z1519 96),Z2382,(R Z3237 u59 59)⟩,⟨⟨Z942,Z4065,Z942,Z942⟩,Z1693,Z2583,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4106,Z1001,Z1001⟩,Z1773,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3775,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u120 Z1193 120),Z1958,(R u120 Z2783 120)⟩,⟨⟨Z618,Z3915,Z618,Z618⟩,(R u96 Z1412 96),Z2276,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u65 Z824 65),Z4005,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1566 96),Z2424,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3575,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1043,Z4144,Z1043,Z1043⟩,Z1832,(R u120 Z2678 120)⟩,⟨⟨Z448,Z3809,Z448,Z448⟩,(R u57 Z1235 57),(R u71 Z2000 71),Z2824⟩,⟨⟨(R u70 Z664 70),Z3938,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,(R (R Z2325 u105 105) u125 125),(R u57 Z3116 57)⟩,⟨⟨Z880,Z4027,Z880,Z880⟩,(R u96 Z1620 96),(R Z2484 u108 108),Z3325⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3610,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),Z4166,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1875 u5 5),Z2700⟩,⟨⟨(R u107 Z510 107),Z3860,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1345 u59 59),Z2059,(R u120 Z2886 120)⟩,⟨⟨(R u7 Z704 7),Z3964,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,(R u42 Z2346 42),(R u122 Z3201 122)⟩,⟨⟨Z919,Z4048,Z919,Z919⟩,Z1640,Z2551,Z3378⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3707,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨(R Z578 u108 108),Z3883,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1384,(R u107 Z2214 107),(R u120 Z2903 120)⟩,⟨⟨Z769,Z3982,Z769,Z769⟩,Z1532,Z2396,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z949,Z4071,Z949,Z949⟩,(R u42 Z1707 42),(R Z2590 u113 113),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3486,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z973,Z4078,Z973,Z973⟩,Z1731,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z313 71),Z3733,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R u70 Z1935 70),Z2759⟩,⟨⟨Z590,Z3888,Z590,Z590⟩,Z1395,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2909 120)⟩,⟨⟨(R u96 Z781 96),Z3987,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1549,Z2411,Z3265⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3545,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1017,Z4112,Z1017,Z1017⟩,(R u107 Z1780 107),Z2655⟩,⟨⟨(R u1 Z386 1),Z3783,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u120 Z1202 120),(R u7 Z1973 7),(R u120 Z2792 120)⟩,⟨⟨(R Z628 u69 69),Z3925,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1420 96),Z2297,Z3052⟩,⟨⟨Z849,Z4013,Z849,Z849⟩,Z1572,(R u44 Z2441 44),(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z163,Z3585,Z163,Z163⟩,⟨Z1057,Z4150,Z1057,Z1057⟩,(R Z1847 u108 108),Z2683⟩,⟨⟨(R Z472 u106 106),Z3824,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1293 u58 58),Z2011,(R u120 Z2836 120)⟩,⟨⟨(R u70 Z674 70),Z3946,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1477 u89 89) u125 125),Z2332,(R u57 Z3124 57)⟩,⟨⟨Z894,Z4033,Z894,Z894⟩,(R u96 Z1625 96),(R u57 Z2493 57),Z3335⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3642,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1099 70),Z1883,Z2712⟩,⟨⟨Z527,Z3868,Z527,Z527⟩,Z1365,(R u57 Z2083 57),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z721 71),Z3969,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1510 96),Z2363,Z3220⟩,⟨⟨Z928,Z4056,Z928,Z928⟩,(R u1 Z1658 1),(R Z2563 u58 58),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,Z4084,Z977,Z977⟩,(R Z1744 u106 106),Z2626⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3752,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2770⟩,⟨⟨(R Z602 u5 5),Z3905,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,(R u44 (R u42 Z2237 42) 44),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z795 1),Z3998,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1555 u32 32),(R u107 Z2415 107),(R (R Z3290 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3564,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1027 u5 5),Z4135,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1795,Z2662⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3789,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1223 57),(R u7 Z1978 7),Z2806⟩,⟨⟨(R u6 Z641 6),Z3929,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,Z2302,(R u122 Z3091 122)⟩,⟨⟨Z860,Z4017,Z860,Z860⟩,Z1578,Z2465,(R u120 (R u96 Z3310 96) 120)⟩⟩,⟨⟨⟨Z190,Z3594,Z190,Z190⟩,⟨(R u6 Z1069 6),Z4155,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1851 u108 108),Z2688⟩,⟨⟨Z480,Z3837,Z480,Z480⟩,(R u122 Z1314 122),Z2042,(R u120 Z2840 120)⟩,⟨⟨Z686,Z3950,Z686,Z686⟩,Z1481,Z2337,Z3173⟩,⟨⟨Z898,Z4040,Z898,Z898⟩,(R u96 Z1630 96),(R u57 Z2502 57),Z3351⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3654,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1105,Z1890,Z2722⟩,⟨⟨Z559,Z3876,Z559,Z559⟩,(R Z1373 u123 123),(R u42 Z2124 42),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z729 71),Z3975,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,(R Z2377 u106 106),(R Z3233 u59 59)⟩,⟨⟨Z935,Z4061,Z935,Z935⟩,(R u65 Z1673 65),(R u122 Z2578 122),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,Z4089,Z998,Z998⟩,Z1752,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3758,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,(R u70 Z1950 70),(R u120 Z2780 120)⟩,⟨⟨Z612,Z3910,Z612,Z612⟩,Z1409,(R u44 Z2241 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z811 1),Z4002,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1563 96),(R u107 Z2420 107),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3570,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1037,Z4140,Z1037,Z1037⟩,Z1822,(R u120 Z2674 120)⟩,⟨⟨(R u42 Z437 42),Z3803,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u57 Z1231 57),(R u71 Z1994 71),Z2820⟩,⟨⟨(R u6 Z651 6),Z3935,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1452,Z2317,(R u57 Z3110 57)⟩,⟨⟨Z873,Z4024,Z873,Z873⟩,(R u96 Z1616 96),Z2476,Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3602,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),Z4160,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1866,(R u120 Z2692 120)⟩,⟨⟨(R u107 Z504 107),Z3854,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1327,(R u120 Z2049 120),Z2846⟩,⟨⟨(R u7 Z700 7),Z3956,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R u42 Z2342 42),(R Z3183 u58 58)⟩,⟨⟨Z907,Z4045,Z907,Z907⟩,(R u96 Z1637 96),Z2541,Z3373⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3670,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2742⟩,⟨⟨(R Z575 u108 108),Z3880,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1378,(R u44 (R u42 Z2132 42) 44),(R u120 Z2900 120)⟩,⟨⟨Z739,Z3979,Z739,Z739⟩,(R u96 Z1520 96),Z2385,Z3247⟩,⟨⟨Z945,Z4068,Z945,Z945⟩,Z1696,(R u122 Z2584 122),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1002,Z4107,Z1002,Z1002⟩,(R u107 Z1774 107),Z2647⟩,⟨⟨(R u1 Z373 1),Z3776,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1194 96),(R u7 Z1962 7),Z2787⟩,⟨⟨Z619,Z3916,Z619,Z619⟩,(R u96 Z1413 96),Z2278,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u65 Z830 65),Z4009,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1567 96),(R u107 Z2425 107),(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3577,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1045,Z4145,Z1045,Z1045⟩,Z1835,(R u120 Z2679 120)⟩,⟨⟨Z450,Z3810,Z450,Z450⟩,Z1269,(R u71 Z2002 71),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3939,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,(R (R Z2327 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨⟨Z882,Z4029,Z882,Z882⟩,(R u96 Z1621 96),Z2485,Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3611,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4167,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1876 u5 5),Z2703⟩,⟨⟨(R u107 Z513 107),Z3861,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1346 u59 59),(R u57 (R u42 Z2070 42) 57),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z706 7),Z3965,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1502 u32 32),(R u42 Z2348 42),(R u122 Z3202 122)⟩,⟨⟨Z921,Z4049,Z921,Z921⟩,(R u1 Z1644 1),Z2553,Z3380⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3708,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z579 u108 108),Z3884,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1385,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2904 120)⟩,⟨⟨(R u96 Z771 96),Z3983,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1534,Z2398,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z950,Z4072,Z950,Z950⟩,(R u42 Z1710 42),Z2594,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z974,Z4081,Z974,Z974⟩,(R Z1741 u106 106),(R Z2618 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3735,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z2760⟩,⟨⟨Z596,Z3899,Z596,Z596⟩,(R Z1400 u32 32),(R u44 (R u42 Z2234 42) 44),(R u120 Z2910 120)⟩,⟨⟨(R u96 Z784 96),Z3991,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1550,Z2412,Z3267⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3546,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1019,Z4132,Z1019,Z1019⟩,(R u107 Z1783 107),Z2656⟩,⟨⟨(R u65 Z396 65),Z3784,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 (R u96 Z1204 96) 120),(R u7 Z1974 7),(R u120 Z2793 120)⟩,⟨⟨Z633,Z3926,Z633,Z633⟩,Z1421,Z2299,(R u44 Z3069 44)⟩,⟨⟨Z854,Z4014,Z854,Z854⟩,Z1573,Z2459,(R u120 Z3307 120)⟩⟩,⟨⟨⟨Z187,Z3589,Z187,Z187⟩,⟨(R u6 Z1063 6),Z4151,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1848,(R u120 Z2684 120)⟩,⟨⟨(R Z473 u106 106),Z3830,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1294 u58 58),(R Z2034 u56 56),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z676 70),Z3947,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2333,Z3158⟩,⟨⟨Z895,Z4034,Z895,Z895⟩,(R u96 Z1627 96),(R u57 Z2496 57),Z3337⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3644,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1100 70),Z1884,Z2713⟩,⟨⟨Z554,Z3873,Z554,Z554⟩,(R (R Z1370 u89 89) u123 123),(R u44 (R u42 Z2119 42) 44),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z723 71),Z3970,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1511 96),Z2365,Z3221⟩,⟨⟨Z929,Z4057,Z929,Z929⟩,(R u1 Z1659 1),(R Z2565 u58 58),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,Z4085,Z978,Z978⟩,(R Z1745 u106 106),Z2630⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3754,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1155 71),(R u70 Z1946 70),Z2771⟩,⟨⟨Z607,Z3906,Z607,Z607⟩,(R u96 Z1406 96),(R u44 (R u42 Z2238 42) 44),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z798 1),Z3999,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1558 u32 32),Z2416,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3566,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1032,Z4137,Z1032,Z1032⟩,Z1799,Z2663⟩,⟨⟨Z421,Z3792,Z421,Z421⟩,(R u57 Z1225 57),(R u71 Z1988 71),Z2817⟩,⟨⟨(R u6 Z642 6),Z3930,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1439,Z2304,(R u122 Z3093 122)⟩,⟨⟨Z863,Z4018,Z863,Z863⟩,Z1579,Z2469,Z3317⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3595,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1071 6),Z4156,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,Z2689⟩,⟨⟨(R Z496 u43 43),Z3839,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u122 Z1315 122),(R u120 Z2043 120),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z694 7),Z3951,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,Z2339,(R Z3179 u58 58)⟩,⟨⟨Z900,Z4041,Z900,Z900⟩,(R u96 Z1634 96),(R u57 Z2503 57),Z3352⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3661,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1110,Z1892,Z2726⟩,⟨⟨Z561,Z3877,Z561,Z561⟩,(R (R Z1374 u89 89) u123 123),(R u42 Z2126 42),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R Z2380 u106 106),(R Z3234 u59 59)⟩,⟨⟨Z937,Z4062,Z937,Z937⟩,(R u65 Z1679 65),(R u122 Z2581 122),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z4104,Z999,Z999⟩,Z1758,(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3762,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1187 u32 32) u56 56),(R u70 Z1951 70),(R u120 Z2781 120)⟩,⟨⟨Z613,Z3911,Z613,Z613⟩,Z1410,(R u44 Z2242 44),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z814,Z4003,Z814,Z814⟩,(R u96 Z1564 96),(R u107 Z2421 107),Z3296⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3572,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1039,Z4141,Z1039,Z1039⟩,Z1826,Z2676⟩,⟨⟨(R u42 Z440 42),Z3805,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u57 Z1232 57),(R u71 Z1997 71),Z2821⟩,⟨⟨(R u6 Z653 6),Z3936,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1453,(R (R Z2323 u105 105) u125 125),(R u57 Z3111 57)⟩,⟨⟨Z875,Z4025,Z875,Z875⟩,(R u96 Z1618 96),(R Z2482 u108 108),Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3603,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1077 6),Z4161,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1869,Z2693⟩,⟨⟨Z506,Z3858,Z506,Z506⟩,Z1333,(R u120 Z2051 120),Z2847⟩,⟨⟨(R u7 Z701 7),Z3961,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,Z2343,(R u122 Z3195 122)⟩,⟨⟨Z913,Z4046,Z913,Z913⟩,(R u96 Z1638 96),Z2547,Z3375⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3689,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1126 7),Z1905,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z576 u108 108),Z3881,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1379,(R u42 Z2135 42),(R u120 Z2901 120)⟩,⟨⟨(R Z760 u32 32),Z3980,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1522 96),Z2390,Z3257⟩,⟨⟨Z947,Z4069,Z947,Z947⟩,(R u42 Z1701 42),(R u122 Z2585 122),Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1003,Z4108,Z1003,Z1003⟩,Z1775,Z2649⟩,⟨⟨(R u1 Z379 1),Z3778,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u120 Z1196 120),(R u7 Z1967 7),Z2788⟩,⟨⟨Z622,Z3921,Z622,Z622⟩,(R u96 Z1414 96),Z2283,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4010,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1569 96),(R u107 Z2427 107),(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3579,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1048,Z4146,Z1048,Z1048⟩,Z1837,(R u120 Z2680 120)⟩,⟨⟨Z453,Z3816,Z453,Z453⟩,Z1280,(R u71 Z2003 71),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z668 70),Z3943,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,(R (R Z2328 u105 105) u125 125),(R u57 Z3118 57)⟩,⟨⟨Z884,Z4030,Z884,Z884⟩,(R u96 Z1622 96),(R Z2486 u108 108),Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),Z1879,Z2704⟩,⟨⟨(R u107 Z516 107),Z3862,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1347 u59 59),(R u57 (R u42 Z2072 42) 57),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z714 71),Z3966,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1505 u32 32),Z2357,(R u122 Z3203 122)⟩,⟨⟨Z924,Z4051,Z924,Z924⟩,(R u1 Z1647 1),Z2554,Z3382⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3710,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),(R u6 Z1923 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z580,Z3885,Z580,Z580⟩,Z1389,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2906 120)⟩,⟨⟨Z772,Z3984,Z772,Z772⟩,Z1545,(R Z2404 u43 43),(R Z3261 u125 125)⟩,⟨⟨Z951,Z4074,Z951,Z951⟩,Z1720,Z2595,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457700 ok2457700)
