import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1482805) (lf 15906611405) (lf 16779067570)) (node (lf 101715631349911) (lf 136902151184567) (lf 16980353243) (lf 141304224653501)) (node (lf 15235113123) (lf 9298010295745849426076) (lf 8634112179769926238370) (lf 3219847)) (node (lf 129205167038635) (lf 13758931139) (lf 131407546245347) (lf 117660629778496))) (node (node (lf 148439304618014) (lf 846777897163571348) (lf 114912858317001) (lf 7986667575)) (node (lf 837756402579759250) (lf 9150449853405433594008) (lf 69825364451415) (lf 141304358887615)) (node (lf 125906229502117) (lf 140200686117047) (lf 1062977070778040484) (lf 102265856147496)) (node (lf 12685025453) (lf 127008023060679) (lf 68726792478797) (lf 119861129461846))) (node (node (lf 99516339626131) (lf 855785096552530086) (lf 4353854988144777773126) (lf 2056315)) (node (lf 6375596055) (lf 9224227824150620029082) (lf 122610245099679) (lf 17249067261)) (node (lf 127005338443943) (lf 1581121) (lf 1071984270166999238) (lf 119858847760436)) (node (lf 12819226795) (lf 114912455614601) (lf 1957999) (lf 1867876))) (node (node (lf 100615985488019) (lf 35737953542185) (lf 122610379350219) (lf 17114816731)) (node (lf 12953329823) (lf 103916399665325) (lf 1153043565163184288) (lf 3260685)) (node (lf 101716168335497) (lf 7121298999747529801888) (lf 136904835916005) (lf 1490998)) (node (lf 1466419) (lf 129207314768067) (lf 1144045712696983726) (lf 138555109113976)))) (node (node (node (lf 13020446866) (lf 4279896855820162596884) (lf 14027448523) (lf 8389566565)) (node (lf 720660063086346376) (lf 106115288703145) (lf 14832853149) (lf 1153060609606779068)) (node (lf 29140078370853) (lf 69823350956091) (lf 3984965149814424109092) (lf 105563317338136)) (node (lf 129205167022243) (lf 15369576645) (lf 131407411962059) (lf 128655746220096))) (node (node (lf 13825851550) (lf 1499191) (lf 114912791199944) (lf 4722911483303528562776)) (node (lf 6241361947) (lf 4501284810151336230938) (lf 12913148743045081579550) (lf 140203773386943)) (node (lf 1026919682631049378) (lf 105015911309471) (lf 1892455) (lf 125355600674856)) (node (lf 15906349229) (lf 127008023109831) (lf 130307900350669) (lf 1753174))) (node (node (lf 10537345173) (lf 855784546461073558) (lf 122609976533143) (lf 8389615675)) (node (lf 14966595743) (lf 1548349) (lf 140202699579551) (lf 17249067201)) (node (lf 127005875298467) (lf 106115691421857) (lf 1071983720075411622) (lf 1474612)) (node (lf 16040583343) (lf 936859236700815496) (lf 69826438324271) (lf 128658296356966))) (node (node (lf 819742003801809042) (lf 66524279119913) (lf 1126021967399051466) (lf 16846119099)) (node (lf 12953329817) (lf 139100906021021) (lf 6913040483) (lf 3326223)) (node (lf 128104447385737) (lf 9445602264933327044768) (lf 136904835915945) (lf 105565599039546)) (node (lf 3557187603) (lf 1053962173398212802) (lf 974965) (lf 3557187603)))) (node (node (node (lf 11275534473) (lf 101716973740181) (lf 13893198023) (lf 8121147495)) (node (lf 828750302635262088) (lf 136901614280873) (lf 2072797) (lf 70927023726655)) (node (lf 99517145063587) (lf 69823216705567) (lf 128108474425541) (lf 125354526933016)) (node (lf 1053944579064422562) (lf 56629748359235) (lf 9224444023324234498250) (lf 139650862661696))) (node (node (lf 10403111059) (lf 4353683833214512447510) (lf 14765555860) (lf 4722911483302723125304)) (node (lf 14832345243) (lf 103916399648923) (lf 14967070879) (lf 1153061708313116862)) (node (lf 56628003282983) (lf 140200551833775) (lf 4353927054535982366758) (lf 136350717116456)) (node (lf 4228243495) (lf 1035945575865442498) (lf 139104127590605) (lf 126458467762266))) (node (node (lf 1237015) (lf 31339772813337) (lf 122060220711062) (lf 8255266907)) (node (lf 12819095703) (lf 68723570860085) (lf 14967087265) (lf 17249018049)) (node (lf 1035927981531660455) (lf 141300197744801) (lf 57731273498665) (lf 102266795671606)) (node (lf 97318524526761) (lf 1044949476249731208) (lf 140203773485287) (lf 139653412798566))) (node (node (lf 963870386419851410) (lf 66524816023577) (lf 1126020867820175514) (lf 4722929499901061333084)) (node (lf 11208532131) (lf 139101174472877) (lf 15772459235) (lf 3178801)) (node (lf 8560118005452542083208) (lf 15235326147) (lf 128108474212521) (lf 125356808634426)) (node (lf 12148170915) (lf 13758980293) (lf 974947) (lf 12148170915)))) (node (node (node (lf 1417373) (lf 103916265447573) (lf 16040714439) (lf 8523800663)) (node (lf 120409073885339) (lf 136902151184537) (lf 16980353229) (lf 4686022498755334094910)) (node (lf 125906229436579) (lf 106115691405471) (lf 130307766132901) (lf 138548666662936)) (node (lf 11611234469) (lf 118210990497987) (lf 9224435015574619766954) (lf 1638472))) (node (node (lf 1220629) (lf 105015777091735) (lf 14765555860) (lf 140754200363192)) (node (lf 12684861589) (lf 105015911211163) (lf 17114587343) (lf 70927023841345)) (node (lf 96218610196643) (lf 9371810785588751548574) (lf 128108608413863) (lf 102266661453876)) (node (lf 11879702695) (lf 114912455614661) (lf 1067481769849749676) (lf 138553095848026))) (node (node (lf 118207768879251) (lf 66524816023607) (lf 66526426882073) (lf 16980599019)) (node (lf 1318945) (lf 106115557187765) (lf 17248788641) (lf 3350935)) (node (lf 3837174995301750325284) (lf 141300197728433) (lf 66527500738633) (lf 119858981978166)) (node (lf 97318457409704) (lf 129207314784459) (lf 140203773485231) (lf 139653681234026))) (node (node (lf 3246879176145877778440) (lf 101717107974297) (lf 68725718605853) (lf 4722929496601989447740)) (node (lf 11476983971) (lf 7084401006900703232156) (lf 15504007363) (lf 3285391)) (node (lf 102816082665643) (lf 1613893) (lf 1049465172316979368) (lf 136351925076026)) (node (lf 12282388627) (lf 14832771277) (lf 4501537042519412064306) (lf 12282388627))))) (node (node (node (node (lf 1335443) (lf 2213861519564692815892) (lf 8707854109071898132676) (lf 8389599349)) (node (lf 88520954912905) (lf 101717107875993) (lf 14832853149) (lf 141304224522429)) (node (lf 8338730055520019054755) (lf 9298023808193998979228) (lf 1876069) (lf 92369177608216)) (node (lf 102816082649251) (lf 15369543875) (lf 131407546245323) (lf 119859653066816))) (node (node (lf 1433759) (lf 828761849185206420) (lf 14027448525) (lf 2039929)) (node (lf 981871590655615122) (lf 9150449853405433495704) (lf 69825364451407) (lf 140204578824415)) (node (lf 810742502202319010) (lf 140200686117039) (lf 1044961022799544484) (lf 105564391079976)) (node (lf 15906250925) (lf 118211393151171) (lf 68726792478765) (lf 125358687682646))) (node (node (lf 10537312403) (lf 855785096552530070) (lf 4353854988144777773078) (lf 8523849851)) (node (lf 10805829787) (lf 9224227824150619963546) (lf 140202699612367) (lf 141304359002305)) (node (lf 127005875314855) (lf 4722659250934311747632) (lf 1071984270166999206) (lf 125356405981236)) (node (lf 16040452267) (lf 128107132035269) (lf 69826438324327) (lf 136354743648356))) (node (node (lf 118208171532435) (lf 35737953542169) (lf 138003676373211) (lf 17114816699)) (node (lf 106113677893785) (lf 103916399665309) (lf 140752388227232) (lf 3162383)) (node (lf 128105521160359) (lf 9445602264933595545776) (lf 128108608659657) (lf 136351656640566)) (node (lf 3691421747) (lf 981897982156300482) (lf 1076488969238724782) (lf 139654620758136)))) (node (node (node (lf 40134926082057) (lf 4279914870218672078868) (lf 14027448519) (lf 8389566517)) (node (lf 828750302635278484) (lf 106115288703129) (lf 139103053766861) (lf 1139548160517701820)) (node (lf 55528894308389) (lf 69823350956087) (lf 4280113054993776934948) (lf 109961363914776)) (node (lf 837765199746654370) (lf 15369609413) (lf 131407411962027) (lf 1572928))) (node (node (lf 10134659219) (lf 31339772698647) (lf 6107619411) (lf 4722911483303528562744)) (node (lf 10805813403) (lf 105016045559987) (lf 14967070935) (lf 1153061709118554334)) (node (lf 1026919682631073957) (lf 140200551866551) (lf 4353927054535982596166) (lf 126455112319016)) (node (lf 8707709976289488486564) (lf 963883583378350274) (lf 130307900350637) (lf 136353804124246))) (node (node (lf 12147957909) (lf 1515577) (lf 14899929286) (lf 8523833451)) (node (lf 10671579287) (lf 35738222026805) (lf 9371950412022486253726) (lf 17249050873)) (node (lf 127005875364007) (lf 141300197744829) (lf 1908841) (lf 136351522422836)) (node (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 69826438291535) (lf 1884262))) (node (node (lf 963857191877664914) (lf 66524279119897) (lf 999920078253801626) (lf 9372081034554964132026)) (node (lf 864779649745649816) (lf 106115557138605) (lf 7181475939) (lf 3178789)) (node (lf 6789194545579406164104) (lf 9445602263833815416992) (lf 128108608430249) (lf 109963645616186)) (node (lf 3959873587) (lf 5436448837) (lf 958563) (lf 3959873587)))) (node (node (node (lf 13423018121) (lf 103915996995733) (lf 14966972619) (lf 8121147479)) (node (lf 87421711769747) (lf 136901614280857) (lf 1810589) (lf 4722938507100450308190)) (node (lf 125905424130211) (lf 69823216672799) (lf 128108474425509) (lf 126454038577176)) (node (lf 3288703013) (lf 56630151028807) (lf 9224444023324234498218) (lf 117661166649416))) (node (node (lf 12013723795) (lf 4353710855362368028694) (lf 1802388) (lf 4722911482203211497528)) (node (lf 10805813397) (lf 103916399583387) (lf 14967038159) (lf 1148555359906676926)) (node (lf 56628540153895) (lf 140200551833759) (lf 128108608643271) (lf 138549740404776)) (node (lf 7449468967) (lf 1646665) (lf 139104127590573) (lf 128657491050586))) (node (node (lf 47830836387863) (lf 66524279136309) (lf 122060220711062) (lf 8255266875)) (node (lf 14966579351) (lf 35738221977645) (lf 17248805073) (lf 1157564759124410560)) (node (lf 1035927981531652258) (lf 106115557171361) (lf 66527500755017) (lf 105565330604086)) (node (lf 106114751783085) (lf 120410416455883) (lf 131407411994831) (lf 1917034))) (node (node (lf 1253401) (lf 66524279021593) (lf 1126021967331803290) (lf 4722929499901061333052)) (node (lf 11476967587) (lf 139101174472861) (lf 15369789635) (lf 3342673)) (node (lf 8560118009301034123400) (lf 13624729795) (lf 136904835670185) (lf 126456320278586)) (node (lf 12148170899) (lf 14832738507) (lf 974899) (lf 12148170899)))) (node (node (node (lf 1679517) (lf 101716973625493) (lf 16040845519) (lf 8523800631)) (node (lf 120407194820755) (lf 136901614182553) (lf 16980353181) (lf 141304358985967)) (node (lf 99517413531813) (lf 140200686117051) (lf 128108474179749) (lf 139648178307096)) (node (lf 12684992683) (lf 127007083520195) (lf 9224444022773874507946) (lf 136352864600136))) (node (node (lf 29139004497941) (lf 101717107859607) (lf 1761367) (lf 17181909176)) (node (lf 14832345237) (lf 102816351084699) (lf 17114587295) (lf 70927023808577)) (node (lf 100616656707747) (lf 9371810785588751483038) (lf 131407143526567) (lf 105565196386356)) (node (lf 12819243183) (lf 128106595147973) (lf 1135037413930401964) (lf 139652607492186))) (node (node (lf 100615985504407) (lf 31339772715033) (lf 66526426767385) (lf 16980599003)) (node (lf 106113677910173) (lf 106115557187757) (lf 140752388325584) (lf 3178761)) (node (lf 3837174991453258285064) (lf 141300197728417) (lf 66527500738601) (lf 125356540198966)) (node (lf 105564995961004) (lf 120410416439491) (lf 140203773452495) (lf 2031736))) (node (node (lf 88520954929301) (lf 136901614297269) (lf 1567303803656044572) (lf 141304224768237)) (node (lf 12013854883) (lf 9298023808194401697964) (lf 15504007331) (lf 3342703)) (node (lf 129204361732267) (lf 112713432342723) (lf 1117020816129196200) (lf 138550948364346)) (node (lf 12550824099) (lf 15906513101) (lf 2056419) (lf 12550824099))))) (node (node (node (node (lf 1597587) (lf 4279914871868140961828) (lf 6375989319) (lf 8121131109)) (node (lf 101715631349909) (lf 136901614297257) (lf 14832853197) (lf 1153060609606910172)) (node (lf 1351717) (lf 1564735) (lf 4280131071041755430980) (lf 98966247473176)) (node (lf 129204361715875) (lf 13758963909) (lf 131407546245291) (lf 125357211287616))) (node (node (lf 1695903) (lf 846776247694688404) (lf 14027448521) (lf 70926620893241)) (node (lf 981886983952629915) (lf 9150449853405299277976) (lf 69825364451359) (lf 140204578824383)) (node (lf 1026915284316102818) (lf 140200686117023) (lf 1062975421309026468) (lf 117659019165736)) (node (lf 12684992677) (lf 127007486173379) (lf 68726792429613) (lf 126458199326806))) (node (node (lf 12147925139) (lf 828762948696850582) (lf 4353827965996922093590) (lf 8389615723)) (node (lf 10805829783) (lf 9224218816401005428890) (lf 140202699612319) (lf 17249067257)) (node (lf 100617059360931) (lf 4722659250934311747616) (lf 1044962122311188646) (lf 126455917625396)) (node (lf 12819226791) (lf 128106595131529) (lf 61030076833839) (lf 138553766936676))) (node (node (lf 118209782145171) (lf 66524816023605) (lf 138003676356811) (lf 16846250203)) (node (lf 10805813401) (lf 139100906021045) (lf 140752254009504) (lf 3211535)) (node (lf 128104984289445) (lf 9445602264933595545760) (lf 128108608659625) (lf 138550679928886)) (node (lf 3959857203) (lf 1053955576194228418) (lf 1144045712696787118) (lf 139654889193596)))) (node (node (node (lf 145140366901257) (lf 4279914871868140847124) (lf 14966989007) (lf 7852564533)) (node (lf 828746454143238280) (lf 136902151184565) (lf 139103053766813) (lf 1153060608667254972)) (node (lf 10773348923201055662114) (lf 69823350956063) (lf 4280131071041755185188) (lf 117657945423896)) (node (lf 1053937981860438178) (lf 1026932878649893058) (lf 131407411765419) (lf 136352327729216))) (node (node (lf 10403094675) (lf 4353710855362368127014) (lf 14832672917) (lf 4722911483303528431672)) (node (lf 10537361557) (lf 105016045559979) (lf 14967070927) (lf 1153061709118554302)) (node (lf 1368103) (lf 140200551866543) (lf 4353927054535982596134) (lf 128654135607336)) (node (lf 3288719399) (lf 1035941177416278210) (lf 139104127639757) (lf 138552827412566))) (node (node (lf 12147990677) (lf 35737953558581) (lf 14899929238) (lf 8523833435)) (node (lf 12819095707) (lf 68723839311931) (lf 14967087313) (lf 141304224751809)) (node (lf 819750800968704162) (lf 106115691389089) (lf 66527500755045) (lf 138550545711156)) (node (lf 1450033) (lf 1044945627757707400) (lf 69826438291503) (lf 136354877866086))) (node (node (lf 963870386017198226) (lf 35737953443865) (lf 1126021967399051418) (lf 2072701)) (node (lf 2617548835) (lf 106115557138589) (lf 7181492323) (lf 3162407)) (node (lf 8560118009301034123428) (lf 13356277955) (lf 136904835899593) (lf 117660227125306)) (node (lf 12282405043) (lf 7315628109) (lf 958547) (lf 12282405043)))) (node (node (node (lf 13423149193) (lf 99517816152213) (lf 16040714443) (lf 8121147447)) (node (lf 120407194837147) (lf 106115288604825) (lf 16980353229) (lf 4722938507100450308158)) (node (lf 99517413499043) (lf 106115691405495) (lf 130307497681093) (lf 1245208)) (node (lf 7315365933) (lf 56630687899719) (lf 8781713157805590528170) (lf 125357748158536))) (node (node (lf 12013756563) (lf 101717107957927) (lf 1605780) (lf 141303956185273)) (node (lf 12684894365) (lf 105015911276715) (lf 17114587351) (lf 2105473)) (node (lf 10846928735012546469922) (lf 7084410014100092207262) (lf 131407277777095) (lf 139649252048936)) (node (lf 7449600047) (lf 3837319124235667931144) (lf 1135037413930598604) (lf 1785946))) (node (node (lf 47832447000599) (lf 35737953558569) (lf 66526426882121) (lf 8255135803)) (node (lf 14966841503) (lf 68723839311925) (lf 17248805025) (lf 3195139)) (node (lf 1384489) (lf 141300197728441) (lf 66527500754985) (lf 109963377180726)) (node (lf 106114751783081) (lf 120410282221763) (lf 131407411994799) (lf 136355146301546))) (node (node (lf 18143619768341) (lf 106115288719541) (lf 1810525) (lf 4722929499901061201980)) (node (lf 12013838499) (lf 139100905971885) (lf 15369789603) (lf 3277149)) (node (lf 8560118009301034107016) (lf 15235342531) (lf 1117020816129425608) (lf 128655343566906)) (node (lf 12550856883) (lf 15906480331) (lf 811091) (lf 12550856883)))) (node (node (node (lf 1679533) (lf 103915996881045) (lf 8781650092566125297862) (lf 7986798679)) (node (lf 120409073901723) (lf 7084382990303170461848) (lf 1826911) (lf 141304358985951)) (node (lf 125905692598437) (lf 106115691372719) (lf 130307497435301) (lf 98967321215016)) (node (lf 15906218155) (lf 118211393167559) (lf 1941613) (lf 138551887888456))) (node (node (lf 99516071190675) (lf 105015642841239) (lf 52232775721031) (lf 16712007864)) (node (lf 14832607389) (lf 7010609527555859234970) (lf 122610245099727) (lf 70926889590849)) (node (lf 127004935774371) (lf 9371810785588483047582) (lf 127008828350631) (lf 109963242962996)) (node (lf 16040468655) (lf 110514274869385) (lf 9298226494919463764140) (lf 126459138850916))) (node (node (lf 118208171548823) (lf 66524279136297) (lf 1794139) (lf 16980598971)) (node (lf 106113677910169) (lf 106115557187741) (lf 122060556337312) (lf 3178765)) (node (lf 97318121824421) (lf 141300197695649) (lf 57731139051561) (lf 126456051843126)) (node (lf 105564995961000) (lf 129206509461699) (lf 140203773452463) (lf 2064508))) (node (node (lf 84122774184073) (lf 106115288719529) (lf 1810651) (lf 141304224768189)) (node (lf 15235080355) (lf 9298023808194401697948) (lf 15772442819) (lf 3252619)) (node (lf 102815948431523) (lf 13490495683) (lf 1117020815994978472) (lf 139650460008506)) (node (lf 12550824083) (lf 14832738501) (lf 2056371) (lf 12550824083))))) (node (node (node (node (lf 1597603) (lf 4279914871868140961812) (lf 7449862223) (lf 8121131061)) (node (lf 101715631349897) (lf 136901614297241) (lf 16980353243) (lf 1153060609606910140)) (node (lf 55528894275619) (lf 35738356244535) (lf 4280131071041755430948) (lf 100065759117336)) (node (lf 129205167055019) (lf 125907840344261) (lf 130307900137643) (lf 126456722931776))) (node (node (lf 1695919) (lf 846777897163456660) (lf 14027432137) (lf 66527500640313)) (node (lf 981886983818403986) (lf 1531963) (lf 69825364418591) (lf 140204578693311)) (node (lf 1026919682362613922) (lf 105015911309487) (lf 1062977070777794724) (lf 119858042454056)) (node (lf 15906218149) (lf 127008023044291) (lf 139104127639781) (lf 128657222615126))) (node (node (lf 99516339658901) (lf 855785096552431766) (lf 4353854987594686316566) (lf 8389615707)) (node (lf 12819112095) (lf 9224227823600260169882) (lf 140202699579599) (lf 141304358969537)) (node (lf 127005338427555) (lf 106115691421881) (lf 1071984270166769830) (lf 128654940913716)) (node (lf 16040452263) (lf 128107132035209) (lf 69826438324303) (lf 139653278580836))) (node (node (lf 118209782210711) (lf 31339638497305) (lf 122610245001371) (lf 16846250171)) (node (lf 12953329821) (lf 139100906021037) (lf 1859683) (lf 3244303)) (node (lf 128105521160357) (lf 9445602264933595480224) (lf 136904835915977) (lf 139650191573046)) (node (lf 3557187619) (lf 1053962173398221003) (lf 1144045712428351662) (lf 3557187619)))) (node (node (node (lf 110512261243017) (lf 101716973740197) (lf 16040730831) (lf 8523817079)) (node (lf 828750302635278472) (lf 101716973658265) (lf 1810637) (lf 2089087)) (node (lf 95119098552483) (lf 69823216705591) (lf 130307766132963) (lf 119856968712216)) (node (lf 1053944579064430763) (lf 1630279) (lf 129207851638955) (lf 138551351017536))) (node (node (lf 12013707411) (lf 4353710855362368126998) (lf 1802436) (lf 4464643554372395663416)) (node (lf 12684861595) (lf 105016045559963) (lf 17114587355) (lf 1153061709118423230)) (node (lf 56627600613411) (lf 140200551866527) (lf 4353900032388126785574) (lf 1376296)) (node (lf 7449485359) (lf 1035945575462789314) (lf 139104127639725) (lf 139652339056726))) (node (node (lf 810733705035423890) (lf 31339772813353) (lf 14430027926) (lf 8523833403)) (node (lf 14966579355) (lf 33539064504365) (lf 17248805085) (lf 17249050817)) (node (lf 1035923583082487970) (lf 141300197744825) (lf 57731273498697) (lf 139650057355316)) (node (lf 1369129474381430828) (lf 1044949476249747592) (lf 13503516619794991923246) (lf 138553901154406))) (node (node (lf 963870386419859607) (lf 66524816023593) (lf 9224371956933029609626) (lf 70926889492541)) (node (lf 3422871587) (lf 139101174472885) (lf 15504023779) (lf 3227943)) (node (lf 8560081976655523119240) (lf 13624713411) (lf 136904835899561) (lf 119859250413626)) (node (lf 12550840499) (lf 14027432139) (lf 958515) (lf 12550840499)))) (node (node (node (lf 147339658756124) (lf 103916265447589) (lf 14966972615) (lf 8523800679)) (node (lf 102814874558611) (lf 136902151184553) (lf 16980353181) (lf 4722938507100450177086)) (node (lf 125905692565667) (lf 106115691405487) (lf 130307766132933) (lf 136349643374616)) (node (lf 11879686315) (lf 56630687948871) (lf 9224444023324234301610) (lf 126457259802696))) (node (node (lf 801725406134829203) (lf 101717107957911) (lf 14765555860) (lf 17181909224)) (node (lf 14832378013) (lf 105015911276699) (lf 14967038111) (lf 70927023841401)) (node (lf 10847144907794660253730) (lf 9371810785588751548590) (lf 131407277777063) (lf 100067638165556)) (node (lf 11879702699) (lf 3837319128084159971336) (lf 1135037413930598572) (lf 136354072559706))) (node (node (lf 100615582834835) (lf 35737953558553) (lf 48934106505241) (lf 17114833147)) (node (lf 8191210140627843104918) (lf 68723839311917) (lf 17248788689) (lf 3227907)) (node (lf 26940786663461) (lf 106115557105825) (lf 57731273269289) (lf 117659958689846)) (node (lf 106114751766697) (lf 129206375243971) (lf 140203773485263) (lf 138554169589866))) (node (node (lf 3246879172297385738248) (lf 101717107974313) (lf 68725718605901) (lf 4612235521360850026556)) (node (lf 15235063971) (lf 139100905971869) (lf 15772475619) (lf 3342687)) (node (lf 96218878664867) (lf 1017924579749298371) (lf 1117020816129425576) (lf 1523770)) (node (lf 12282388643) (lf 14027432133) (lf 811059) (lf 12282388643)))) (node (node (node (lf 13691617436) (lf 846777897163571364) (lf 184723389923404) (lf 7986798647)) (node (lf 120409073868947) (lf 9150449853405433594024) (lf 52232909938767) (lf 141304358985919)) (node (lf 125906229469349) (lf 106115691372703) (lf 1062977070778040516) (lf 100066832859176)) (node (lf 11879686309) (lf 127007486189767) (lf 68726792478821) (lf 139651399532616))) (node (node (lf 10268876947) (lf 105015642742935) (lf 48934106488855) (lf 140754200363192)) (node (lf 8117414157133615939732) (lf 9224227824150620029098) (lf 140202699612375) (lf 141304359002361)) (node (lf 100617059377319) (lf 9371806279240076607646) (lf 131407143297191) (lf 117659824472116)) (node (lf 11745452199) (lf 128107132035271) (lf 1135037413527748780) (lf 128658162139236))) (node (node (lf 118209782161559) (lf 66524279136281) (lf 52233044189211) (lf 17114816747)) (node (lf 10805829785) (lf 139101174472891) (lf 140752388325536) (lf 3244301)) (node (lf 128104447402149) (lf 141300197630113) (lf 66527500509225) (lf 128655075131446)) (node (lf 105564995944616) (lf 129207314800843) (lf 1144045712696983758) (lf 2080894))) (node (node (lf 101715094462613) (lf 106115288719513) (lf 14832853197) (lf 141304224653533)) (node (lf 12013887651) (lf 9298023808194401632412) (lf 15772442787) (lf 3187075)) (node (lf 129204227498147) (lf 125907571876035) (lf 1925227) (lf 109964048269376)) (node (lf 6863008549520194945170) (lf 15906480325) (lf 1859763) (lf 6863008549520194945170))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a4f2c2c90ce5278e0cc82be93c313541b049df884e13724eec189057d276e1bc850a93b30e6422549d7897e1aca473c45511cd27562b9863c93a712cc225481b823e1bda2dbc2c7057e02bc40d45b58b6a00742db49d18cca164a4e7c143048120264048695139b0c243a949cb9396186c31087ae93971d5c30c876693931f4430c87a4938f052412449c5803600642dc49c3890e1a244e0c46d08d206a4057883b003d17b62f685e9137526fe068833981aa113219bc33900460cda4dec4a70d2d249e27d89269377015422b84449373125424b801e936f0d541a58240936b006c00e82f89367035419d49b1863e016c12149af89da14b24d6c1eb060e08b24d5c1130a4126a60f5861f1049269e30f852a934b187c2fc49a383420be24d0c1e503c61d424cfc0d108a5267621585f8933713a427587c8900b188440249998216141a371c6ff0dc5265e1b783e4932b079410249938c3a11024c8c1e3104d261e3228986931f190c338498d83ea18024c5c64f10112626363863a930f167c33849858b1e11ca4c1c64312952606022822092ff192c34a497d8b1e0b1a4bdc035014125e60f6860092ef04f42a149758b821a524b9c1ef12e313c44b7c6670c0125b62b0854292d7116c31849698cae1aaa4b3c6cb0c6d2596277811f0aca148a4b1c3090d29258627585068dcf1b9c010495f8856110a4aec5c30d25256e187869692171924485495983de255e3318600911b1924446495585a219da0adc10b02b5254e2f3859092a307bc160494f809602424a6c4cf0c75252e16a860b0ce925263338820928f078c1024945860a17043564943808a089214fc29f00960a8a428c60d021621424a0c10b0c1a081249fc10b0a1524f62c582c69277167428249398742159c1e7493783c617e249ac10b040924ce0858508926313dc2c849098c3a2422497c10b0411208e3108822925b167c283492b8bf624a60a48548924f05242a249258cb6120434449238cae1a12490c5010c01247e2e1852a923b198c356491b80aa07ac117491984f607b410f49178b8614b248ac307045d244e2cf8672900b194c402491183c608ba487c2cb06892436308862e8dbb1b7400b490b85a219d2484c3950881241e19083689117199444542fd8b3e141217dc2fd00320bea019c03300d124160a1817290db0bcc436490387f60fdc28f490184fa090247ec8fd11ff12542d8868491fb221c47dc6850d0e125c43648f990760f8a47ac6ab0d5e0c9442448f191e21f02479c8f30b6216cc47a48f789de148a47ac48d003e0bcc34448f38d0a1a1c178848c91e31e642ae872e903f03140688366891b123440f48ef85de0882476c39f0a8123ae0248493087122de22a88b691d3075c0ba48e78aa618a2472c64f0d2d238e259839d08a12386303862a91bf170434948dd8ab618aa46dc30b0d292366149863a91af092c31d48d58c360c2c34b48d3894223461848696919f13c430048cd84d6225a465c1d506c11bde0f782d9043d1ba637b86d980421b6437448578c16215a464c5ff0b25231e1828696918b0db41d648bb8c2e22ea461c6650c01230613d863c917f0b9434548bd85de1a2245dc5cb0d2522e625a86ae916f184c3144875864221d245ac4e90a551436274852e8a1314242f5850c912b0c5444a48b38286150a44cc1f506562262458c4c7115f176c35548ad87421502455c1c5005122a613d863a914f0a3431d48a5893a1a4a451c4ab089922861c2842e913f07ac116489d8ae6219a203c697080e1a5244dc6030c59226633182c0912f181c316489583ea090a449c4a10d2d22461c5801e911f07b413d8242911b0b3433a488b897a0f7c2394889870210ba443c5b3003d22162b48883852e18e2440c0f3031921fe35a869290fb1b4431b487b8cc60c6c40748798cb611b243bc49d089921d60f68275048521ce25a844c90e311f4236486f893a1a62436c2f1003d21ae366863a90d31b2c31d4867852218f2432c389092210ba377c6050c5d17be302850a87270e4c295420d8dfa1bba101c2030bde0832431c3a1089d21862b0863690bf169c32c868690bb0e842a2449f8c3a10ac24f83970881216e0f6827b04892166303862e90af0794168820490ab1adc315485383c6093c104485189d2141a427c6c50c752136022843290970bac00f483b87e620ea424c4191081211e2ee84190051211609e85690a89210e35b860f0d2921060e48028907f182c16a86b90ce520f61fa819d003d20ee1fa868490730ac4236483789f6180241ac4f50c011b5636a800090670964315483180661802417c32f09921aca416c039041120ae16080d508d920a604f846c904f01541174825826608b2411c0550885208627b8600903f122c00f481d85d2205240dc5930b3606a440cc3f5003d205e27e83e10b3120562d785ad003d204e1ef8811898611a2407c1ef05b20b02406c6070409202e2ff87fe9013186c1878694900f0b5433947018742112a372c61d0a551b5601086d50e021b92402c1eb0bf1200e1b8836f0b2118ce141808e8c6318cc2f486309003017c22747ff828615123fec04508691fee08882228ff3012c21a47f7823e148a3fac2650ea51fce3a987f184de1c7a3f7c75508aa1d5a3f6c7eb0ea6099439b47eb84a6096439d47e98fb61f9e3e0854d0f95) (ReplayFast.packedGroup 6 0x127447d87d311e61ed425086370f52152c2b0844b0f960e3c27685c3134d293e52788d0960b125c3444b0389be139420684289537124454d4a4f949e25d2580c48f071908261048aff80721b6a527c6d10c9e2b345274afd8da223ea57dc6d1156d25d64ba872e95eb12dc53bc4b3005125d64ba8a76910f16c44434aa78166139253bc7db0f3209a4553497594ee25d44684a7795ea2bec53b4ab18cb22ac236dc4910865003601086db001923ce32d88f295f712743ed87dd04d22bec3d4862b0aaa1c043e54afb854e128417987b494ef2bd453b4af7890212ac26f4a778c9e1f6c3ee8697060a0c3c3b08a770e2a03a413f836505e221b44dc842709c929de32782690c5629dc34985550ab611642e087cb0f821ea423dc4ef08f52bd657b8af515f61f6c553879891a3193c468878a95ef2bdc57a897495f709a4130878c92eb1f6c134862b0fb609a43c582cb155a1f04184864f0a9615543e584ef15f61ea44ba88ac95f712843da8af988fa2b1257bc64f0d2e0c243c58af58d9e1f7254bc1f7152d2bce099889e95e310bc577c36f15db0fc41c64a7b94f618aa22fc6f5086d0fb632c83ec8553079422f82a895d70e2421a4ae3889a10cc0158ae295d3158431e4ae786122392572c1f700112b8e219842f0dea013c1b6846d08d6006c3328ae188220f92569cad308d12b7e0fc860095bb00e44974adb80a208ba56cc1f715af13fc3004ad5819e00da569c0cf08e12b460a58548952f051412046f5815a00b402746d7815a10da23dc56311590fb62d3868a821307ac54b40a983ca0b44485867307da042423d80a9055111ee23d86d70de92b3e02f8243089e07dc0fc842f06da0022566c2810c752b2e23a890a959300e42194ac78712149a562c389085d2b0e1c1842e85e7196c24386850d120bcc4e0448d8cb61a2434385b3091921de117869700a221da560c791060e1d9a55fc1f703f2002255ec05f10c52aee55c8453097a00a255cc3a900512ade2b68636859f04b448b4109859e04244ca4ab589fe05fc4e84ab389e216ac2924aad82162652179c2f310da20ec1ff8471155a10da4e0c65b0d1227043424ab1902a1a1a557c413132d270e32d84870d121a140d489c3155602e400f883b08e22ab60168a4c9557121c2194aa994f218aa36ac05f089904be098812f0da92a9e2af862a954b148c28f81a702452a6e54d84329547017c1214a9d8cb2169c54e89b90d092a860998916953f1d9c47e8790953b16cc27886590d0e06940cd85250b2616641c1841511f12a6e21780390a2e081c164868c95330a6431f4a97861e08ba54ac41907552a4e27785610a812a461c18376951f13bc28f4a8d83ca2672545c2870c752a261338994950f159c31b4a8389d617e247dc6591506126c24c881511f52a1614c863a95071964342868915030bcc40a4a7f90760ddc1ff83fd0d0929f6164899494f729ec13782650e3929ee39182690e7529e653c825d04d21cda53cc71d04a61c7a53bc2690c59286e1658a1a94eb193c524c9cd149129ce0bd859694e3131c537c4c9005129b62068417079d29ae18382cd068529a60c485b694cf0134176822094cb299438f82730e0d299612f825d0e05298e314860f0c2a1d9a530c1c3038e040a52fc1470a912976013841314b7166c489818a94b31924322877494af105c209837694ab034c0374a5388ae208a48bc4ed0c2e245a528c309061e1d4a4e6c69712b62732525ca4b0fb2167c3e34a4f92b61d82526c0cf0141292e3ec8a470f8d0bf64cd82fc94931da446a8750948f13ac2824a458fa6167c3e0495b8c36256a521c4ff148307c43004a3f8c92190c3be4a3d89fa180251dc0d300d528e61c283c8946f13e42a04a358442089c0f88124946713f4518c4ff001128be21a80bb085d28b60f9860088c312142304a2b80ca090a514c36f0702289a511c00303e6288a513c591122616fa473c0f311cd2896085885688c311842448913003d288e0228a21844608840d28124943f0f841ec8461071a10ba50ec5670c79286e0f28261126928362b6863c922716440ce859a91fb187c42a48e78332048a42ac1eb060e095441246ff8c22239a37ec6cf11f91be632289128ddb180c42a46e1836e283236bc6f90dad000637e80008dbf1bfc37640178dbe005a36bc6e1002d000636b80009433152c2aa872f023e154c3cc83890a4613cc27a8009008a10dc2ff8225017a149c0d48401003d16de33385b69193199c46449bb8c4226ea489c609122521563078854942f19743444a15853627ba441c56f1105271e0fb89c6936309fc4d8490b8c16242a428c55110a1204e3328812908b13ec42248398bfa20e2509c65f104120fe321883e9087190c42149ed833227b24f8c6cd13e1284614686f690370a2440d482f8cc620ba40bc665102d265e1f88996941f15bc31e4a0d832e076a505c1f5139d282600e8302940f0f7c2344a0587521522501c0e909c928061ca84a10856264a4f8c65d13e127fe1ef84f70ba616424fec00f012127ee096838f0a8927e6250869293ef047429046e383020afa010c6e3004127d60ce818c836b06d40d9822c88831284215844093d3078c310805513d127ce32186729193232415f49f185be1a1a4f7c5730c7d27b6079812893d703ec07c82be93d3094411849e7801e)) (q (ReplayFast.packedGroup 6 0x18645ca49838d72260a52fc4fb14bd256e327895a97cb13fc5f249ff8cca27fa5adc27d16b52c8e0fa8b22952313cc5484bf18822306a28ac51517e12eae0798baa962f00c458b4c4f879a102c1e848ed91da00a25cdc0311735285e1438a0c85bf0b7c50b4c4d83d608c2625c2750642090244fc30f113d251e1268946989304cc5934c4783f61802622c6cd0d09310e09984ed167d31060fa832b048130fe001804e970f19245c34c3d809630ee1478222970f182c5c34c398512087a338c6030ce130de0fa8970986b03ec0a64c3381e60492618c13b048130be147804b13f930b632b86c3117930ae0f1823098530c8448041b18c1e173442181b11845229e54288a7009d309e002804e984b019401b4c2389d214b2610c1ed1639307e32e898c983b03c409248dd84de181446e4c1b86e60eb260cc6030c51305e3058c1585aa078c1034a29870628a2609c6430d2d3046143863c981f0c843574c0d859219da605c27d139d302604f8c078cd211b2602c649059a19ca601c3e108d11ffe2b287fe86eb0dd41d64c0186ea0ec25ffc6c10d112ff6135862a97f709240b1824297f3027c1624bf78bfe09f412142fd8c120bf25fac09f08e12fce1b8838c97e30dc45da4bef8aa618ba5f6c091011e00ac0384beb809610ca440c13d02dd203e18a827500322fa405680b3101e0af41b08667036e220410f4be984ea08825f3c5650b7d2e7632f8b9c95db200c5764b81848a2e04121497f8c2e25fa5f2c667031216625edc223043e02e45ed4be383de2f8610f8bdf85c20b8c00f4bdd83e213d4111821f0a42148c05c83ff17b706a400f4bd983f62f5e0fe800897ab15a44334bd385220a4c0084bd183920cfc01285e49213115c4844bcf880202f400f4bcd88d211ac33480c3015602825e5c659102a0bdc3444bc98d121a342fe84370a3a08922f5c5eb0a152f1e0a08542978b177419186ac9787034c0344bc183e22efe0f98008977b2eec3c786bb0fc92eee35b86bd0f212ee60f984f703e200240f681ef14b60fd41b783730a9205344b285be969b2d342364b2783c6093411645eb8bd62c9a4d4c9a90c4208b4117813300aa1c4a4d4c7a513521db25dbc0bd01620b0a5dac3ff071927e632689f897670fc41f141db8342076a5d8c0af01412ebe1c58436975b1aa42294bab8332062a5d4c2ef069a02dc05986890bfa08825d3c0b101452e9627b85d10a912e8e110822505220492491c6c112452e8636788fa941709f418a8a0a973f019c1214b598cce13dc2ea8b58973b174435648d38caa234a5cdc0cb00d5286e3068a1a9733019c1244b9588562e525cbc0c506d12e5625084429727152c3184b9186562472449c64d11252c4e2b48b12971f0c844e74b8d8286273c5c4816a971711a420d8590971306ec0ed4b8785a219ca5c2c2650c552e0e02f88a2970307140a741ad81c21372077c1b1035903b607780ed040906b60d6834285a711d426d419385a608140c98342922b078c126891496ff061c1634b7d83920cf25bdc187065a0b1a487c24d060e243a5bcc0c500e12dde2b4863c89531a5c20384a893d304cc4f44b758c1619ca5b9c14d0a91171e2e38020862710442a440c18c360c4c11780c10d2d2dc6248868896df07ac4134b6d869a137a5b5c4c508d12da619286c909761aba5b3c31b0d5d2d9616c82be96c706f40ec4b618d8225a25afc5fd06361b245aec4af0d5d2d6e09f831d048d2d660c3859292c7193c4b14961821625825abc42b100921de30d887696ab04cc30f852c96a70a6c31d48f58bfa12d447a4b5185aa081a49ac2d512692d3e36888a68dcb153c27483950dc92d3620984709697095c413c621104d2d262d585a9003d2d1e02582208b7b006c00c85bc900f182c4034b458c3a111259fc61d167d2d0e1ca89ba96830bd417b801e967f0e542ab852e967b0b9c17489b9003e0ffc34249c39386121c59dc6890d0a0b9c1748b3987fe007a59bc09908e12cd616a8204966706741624b318582066c1634b2f81861372596c951058a07044fa4b2b823e1482594c507164f17dc1024a1f8cca1ba423e86f508da287c23848d789221a1434481a911ae007c1fd84db09ca0d4c592c0c901d5235e05a80b911ad2c8e331832b057d2c862d585a9043e088c58fc0b9003d2c7613d824091eb23d42254b1b898e176c3594b198d8e2a1258bc0cb00d12c5627c84fb00112c4e0a1828502e12c462198435017a2242587ca671095296e2fe85ff14b52c3607480909617113c20b88c4949f116c22b87aa8947128c349490b8056013a104c72f015308240548a4e85531b4454240a9961a2c2c054826104ce093c3c587150ec21b4454540a985a2193c48582a901512c36327869716170c3c184876115ff1e2c56ec6d115992b2e0d081d8949f293c1044aad88ea10ca54dc02500d5293e3ed826905a22ab43e081e5040e00e4527879907122b2c21c4a4f84d2157c376420984121cba4bac0e909bd235e36584910872139426f840d07ee18dc1e18428841325d452782090fba1b2c46b8a9b03ca2b741658aff040d2b763c28add0db52a6e0f286cb153618da584c1a905f1082610487dc960f10cc21a848f134f0eec479c36d07191ba623e843289531ba425442098da22b343b0824f11e61f0408581e5041123ce3688acd0ec2) (ReplayFast.packedGroup 6 0x92402f86c9054935266a4860e9a97183c30886a10d3a352a6a9c4c9098e347c0a58d530bfe07dc6b14d53829609246b4844914bd347e0fc802902963262350c4b51a3e1a846c14d1f9aa6347c19883331571347e6a981f90d6614fc64c46a18d421acc6b789c71ae2114a350c33106661a845028ab9001213e468f823f0a91360e4588c850d5d360602f827f048d184630887ca924f184449387ca9aff004c0b54d7d896a112a6bdc13f049135e60028d6b886a28bc027480b8ad60e6c4054d29899e10ba5d6c4b916c1249e697860f1a52050c4938d6b17322eb400184fb140a009c19885dd1a4a271c66985490a86059c224810302ee35b665484331a6e013a5d6c1431ad62e646b48331157235b45d68b150a912eb61988ab9175935ae0fc81f71ae217fc0a18d6a9aef25ac3824d75973235a419886a51572152268fc0290746347a66fc5db19bd249e2b581430742249c40585471ad22eb66b78bac9ae7016c1234d71874e00226b5c5491ad635be0338d229adb354c26380289ad712d42294d69973232646918b151ac7358c0044b9986662e626b3cab913a600a23ffc4ef0ffd359618f831d1571358e1d385489ac309f459c4d5f862a0b026aec4b31ab710a42724d5980ca00226abc86300ca2c526aacc551815210620d80d51081354e03284529aa3075c0c7460f8c1e1f7a6a7c31f063a00a26a6c5d50ba600a2697c60f1a5e1f7a6a5cab9089534be6978d291a93019c4394d478992019c29f84529a8b07b413b89ce9a5f184c3d48d2f10e528160a484fb0052176c5024d4383da09dc59c4d41829634fe55c845293af19844eb4d2f8c2234bc3e54d3183da09dc6324d2f9a5201940f68d231a5e2c542a18549074e0ea41d08449001200a468e8d070662323c13b82750cae34c408c81031a6b05dc69a82251a7b32a469b8d3b803e34e61c5842e9a6f006c0598d329a6b0bfc00d80b5017a34ce21484dc9a5f34a40a58029157234ba698c6230af934be263844a9a5b12e40144d2b833e0762694c6130f51349e65484329a4b052c19882409a47176c2ee80289a4304845ed85249a3f29c42294d1d8656198c3594c9d8962327268dc1b903b1171e2e485c69a3309fc44a4b3982860912425c027004a007c05183df03ba16d40d546df85da212a0c9c433085e02e459c41578092007a086c46d08d202641ec801e81df0b5407783430c1608140c98157026e1b7c0864d178cce0b9c3714bff8922195c5ff4d158ae60a1431e4d1384ee07b45ed4d119a221c2412c87069a2309c412f8752964b139459284da9a1f194c328876e9a1b04ec0044d0b8d0e1a14684c4991681341e198814b191e17f41204d058226148a681c111043d2a562a18a950a893406368863a830b06140144cff8922248a67ec5dd0d5933ee0a4813b0af533e616e82db003d33de2b188ec99eb1a2c679c2e919e30b9c00f4cef85ce26e214fc21f053e0892676c309112533ae051801f019a0b9c674c17d057d339e125862a99cb1824305874299c700fc2194ce199c21ca42aa87bc99c315342ad872a974f0b1415f80cd174d337e1cf854689131224242801e99bb012c05b843299b717f4120808104912c3e0258b0e925b13ac4964cd9834a04a266bc16b10ba004a66ac1f50cc621cc25a806500ce1acc2258419005232b40e182c7015e028a669c2831545334627c8008999f2d043438ccd834e0892495c417083624aa665c6650b2133263568cc798a20922662c9b90b75330e1ff8401086d330608f8b2b0a460ffc5ed4cbf8fbe0c2c3c54a558892295265ec60b041132ee26f84e307f210a265cc4b50cc622e4355832f1092112a587cb4704462c3c65bc1a5017a0bfa51ac1a9034e089a023c047051628d265ac8150b253156122854518aa150a659c6bd0f1532c62268caf805601a2656c663065a0afc0e186b2927f1544274860d127d32ae2ff8545146e071c0a64ca9891e124c00f4ca783f2000c42d827b005628823ddc48508e11ee63dc87e50c8e1eea3dcc6430c9a1ee2652c7dd0c861f7a0c5c5910b2e13fc0e0818a97972f2c3424bbd977a1f82651c389158a147c2918a2f080232860d3801e993f10441b983e2993b0f6400f8483012a11b264dc5690a8521762b5885c993301941244c978226298264ac1fb0011324e011802707563246002806a991f17743594c69819631a2646c0b301d5322e2b18542991312cc643c39d08951bae3a5873f08aa03a439e800f17d91b7e36f86ea906718544194c8586660cc40144c8381d2138a640c063001131fe21484da98fb04fc4804c7b8296150a63cc30f0d3131de0d282be98eb170c45a48c78c86231a639c281048131c6321869298df1ce40f5873698db0fcc1f24c6b849a098438f4c6980620282633c6af18aa1aaa4a3c10b128d319609f824098c702e41814c61825a308a62fc33118b131762638c5b8bae1aaa62cc5d90d59315e0e485e298ab03444244c53801e05d2628c1c70051306e033844c815305540544b298c2e257217ec57f05f92646128899088c7185c2314a2b83f228aa2f0c0ad003d177e2ef80270bc12576325895c94eb18345944a2986e228a252ec2a714e920263278808932318844c8491f88362972231c4ed123d11862318460930f18244c3497f8b8625fa5bdc66716f5224e30c8892972b))) (q (q (ReplayFast.packedGroup 6 0x1df432987d89bd7183c6f587e29bdf183c3e686170fc5167e2cf87489bdb36c43ed4de5869e37926e7c02d1b9d37ae30c87aa94b329643bd86530fad379e31d8de5869a13926f0ca450ce5376e32d866114953696673816a94f7183c53d4933979a1372237c01b003a0bfa0abc1570bde00a423786691b4a37844994da589ea146c6ed493388de055c2f78029065a19a46b182af0d16265c234849d013207ec1938317037607041828379126620dc6d28ddf9bbe36766ce87dc9bbf3774322854b1b6b36d46c9c6971b2537766db87670c3e1f426d2c8371b4a15e41c2801f022a06aa6dac6970fc924ce23781570bde00a419686691ac60abc345899708d212741938317060a2eec3228de50fbd11be0ab85ef005207040e488ab08de13d428d89d1126527a63e5872f0ec21c544f487a89b631adc3ef47bf8f7e36a6301860b0e951efe3f086070e9917be06a80cd08da11ac332899688df11bc27f86651b9511be6ef81c1038a008c0ab800306f2152c4cb8deb08de1efc49985ef0ae610cc6e78d630c82196c6d486b50c76086c0958019114e013c14383369b5336a424e8305095636c26d4c7c70fca182452545ef804607140e0846f1266000c0ab89970f7e0e141e18deb1bbe0de46ee854b0cb617bc35a8bbb0aee043c27280e7003d17be1828da70c1e1904082849d13361a5c2f787c69267000c6ee892b8bf624aa3dfc93308d511be6f58157132e377c011800700060de41c6801b0142358c2fd846f0aea1efc35a857902ce18ea3dfc3050a96379c082865b0a9636a43df899b1b69379e082865b1bcd37ae0e48deb0776297a6f5c157132e0724011800700060e3400d80a108d6297c25583aa9bd329143ee4de78f8e1f6449687e49bcb1a5c6f1c60f0c361d8a6efc6611bbe378627f8dca9bbf198401180031bbb24cc6b14ddb83f607146ecc1830205375e1968dd5865e00a26e9cd110c55237630788dd0f8d36ae275850a8f7f1ef44bf87be9497292c3f246458c8a36aa46ec73511ba1e426e8ca3f0c9e1dea6e5c1c90382164a6e4c0a90e9536ae6d587e49b6f185c30d875c9b4f369c3f1446f88de354606a80cd08d511be01488ab08de0704495c5fd020511be00180a108e1055e2378dcb1b6e0f141dd8389070a055c27f866507be1644420846882af0094013833f0676000c6e48027004a000c2198dcf125612b421985fb0896055c56e857682af07dc001813b04fa09146a8810f02ae01aa495c5fb125224ac20a846a9b9f02b40504db788de372c6db851b095a373c3328a069b9f0094013833f09ea063c19d8add00fb07dc2bd8cfb1b9e09f4122801300fa10ca571cae30895373e0fb857b19f609f46a8c1031aa205aa6e6c60f0c51063e0fb8027004a000c4ff81490c02040c495818f003202842358411082a24a26dbc02508de001c001838d00360fc40508db69b9711bc01280030cc237265a68933814202b4219459f8fa61f043ee872f0b3e24ca6e3c54901f618026e2c4db06a213726e1c65b10da1a2a6e0c6df1b7f09d410f4dbd8776112a6ddc3c309b936e6345834b0d0936de256846a9b6b18242854db38fb21f9417e87c68e5b142c17e874702161cb26c9cce5149527266c989c90f5d36c64e486969b5f18a46d6c6030c0a1f126d5c6430c961f5a5dec28b168d24b6304892c97772eec5de4da98fae25fc3e74da78faa25fc3e64da58522340a63ac7df0f961f4c3e087a91b3e272463a493f8f8a1f3c399893f0e99264e3d487cb1b3e264a6d1c7df1b431f2c48b87d29b3f1f2c1ca879882a3054408149c98c2e27224cdc99b0f7e13b43de4d9d8fbe365635c878a8c8b190c32287d888df07ec334883508dd364e30e89c888df11bc3348007169a36541e9846708120e3426d84dd06a2364a6cac669109712b4234446f83f619a441a84c308de365418d81fb0cd2000c5a682b9055e0264234860107a603dc5f985731095366e6cd86210c3e1e926cdc7570c3a1d72237c66908de0f4c67a446f8cd211bc157868a9b2b07ec6ca84f512ad365626186691b2a22bc2ba8d998786136a6cac4c30cd2152c234831b0d6a130c195802507be102437484dd191a012c3ed87490fba181c5228d951b2f19143e94d958c1e18ac40382530ea5364e1e981fb000619a423682b9055e026434586d30ada15cc30080f71095364604c80b90589363e64684dc9b1b034406582c69b17071419e4d89819600c40384597885213741f28bcc8b2b165c2fd85949b0f006c00e8300980719946014b05823e0a2411346fd8d9e2c1437e4bef8c1e09ac5f74d8589de113c226841706e9171609885c50a59360e1fb83fd09c935be0ea831d06d12436302890c9ac72d346a5c99708e13526243848d0d0a169c44380af01722d342388997086d2eee5dd878d0d721f8a1e5c37b07960fbc1bb4d3f87ee10a2697c3fd0dbd28162e88a049a0f046c1134cf7889611341d4861580ba00a2307c6150c1e1d82502c65f0d65249e2a4854709de15f2350c4ef0aca150a34fc3a908951a7653887008c2713bc67b460f8c26183c3d4461189de158c651460f8c22183c35085fb0bfa1a7434f86a706620ccc69f8a05047e35d2353c6b11ade09246a38d408d3f132426386a70d46354c014469d8c1e34bc49386110d4217f4311869f0d3a35246a5814b1a0e) (ReplayFast.packedGroup 6 0x9c074804f000600ac121814c9d1715f41c283c30aee11f4374804d008a007c74585371d1e396425685e50386002408a892a9d1f10544cb4e8b8bfa0f0c1dd80091d1604542328d9909ba1b4c1ae835b043d3a363498e5a9d17002452f89331d1312c46fc4e8788fa19847278d63086613146e74e858f8e18143f14e838f8618343a547518ed20c2c3a84e81889e39fe01580089cfb13fc0c289d09cf739c42194e79896211b2637c095013631bc00f4e77803e39d602180089ce7113c3008065146139c62348e6908e139be332846d0bc200b4637cab5001126864d08c6e9cdb09040048145005139ae32d8d63155639a60678dce9ccf196c7274e658e1a11543854a7994f2398e3bc895b0ec529e67308a6517d629e2730ce1d0c55397e0a582489cbb12f42608a2b00522a5c00447eb8fd61fd439b4b798bfa2fea511c09114462de40464e5b9c3a292a72cc46b09ba030c7014e5799ce090a72acaef071a0ff42344da78ef21e341848da69ca71dd418487889ca31de43b1830f1b4d393e2348349004a265a726c6951c971f2c2e187d29c930a34110441d895a1072155c32d063607741558600824f07bc093450b820a142c315875b04a61d0a723c1810b3139165ec8600824f07ec0934e43897e112a503c1ef140d3906068802885570ad415581aa8edb1db43d74bbf8c02290c5df418b8cca00141f0818a9c7f1aec3c54e3d9156152271dc5c10a9138e605d80bd0449388e0128e229c6f09dc70b4b058dbe2c121a7c34d069e138a71ac1030011320e3648c829c671f74718ccb30fb538be13c8e169c5b0344066800903f200da715c2d1059a1cea0abc47d02ad388e013833e9c3b36b43e186090fc1062e0c5847297a31b345664bbb8d9a2a12282c5050f81247e271834d0c75062e05880cd0141055e0ab8bbb0cca062c48f85111b960e0c2f78e230cca11b415b8970940f2f7c112491f8bde062c70e891f1aa22eec0ab8bd1140d388e6a88008940f2bbc4208a06923f387424e818b177619940ab830506f2072418b832d03820c9c6e58b59123e281c6ee85ff013e0f6457782c50786338c5ef84330086007c1738b250d6a1b4c2b9893f18261f7a70fc829001138760ab8bbb0cca062c4148c030011281e3328595057211c248fc1c9100600220c5c18b02ae17bc5dd86650a22372c503891f0051281e3328dcb0cca281c0144dc3819a11b20c5c18b177617bc33280291bf62d325e8c37d00112bb625783499bf611b20c5c157177617bc3328379039207040dd8dcb0316200c57684e70bfe13dc1ec8009078a0eec1e18ce30866373c022802b008611b4227801f093a12bc4e48bd10ae6049c0d58349164a1b2c71143498da20d225e8c433005601140e2854b17a21a146e186b5066e0914702c24b1bca1de43f18ae70f1937963158dc58c0e18143a14bd1808a06ec0e2854b17a20cdc6f285771bda05ac08287db0f7e142c315875b04be1c425e8c02b008a06ec0e081c5063a091471181670549062e0e48a7303152eee5dd8bd10cd214446b182b70c0136e633488291bfa11a26a8c02908262fd63348bf481df03b40774bd197a2354432d8db89aa32f446a88bbb1c3e0e241c58dc515ba0cfc01384291bcf1b446f34dc597760e2c1c18e1f14b22f4428d8157060a152c6f68dc51bc600244a187bf1c0a127434b8de30fc638743154e0597a2387c6a88dc51c09250e36f81f31285381619f80271c0937060f68dc09c531f5c3b287cf15421cca554cde3155237226f1c60f1bc61f8a6e4c7790fc637243984c198c1e30626f6cded0fb92db61a78b6c9c4f1b7c1124bd19aa2387c19d8027132e389c32d8bd108e1389e6a88e1f0676055c0dd81c11776146c1c1838b1c4b00242198e23808a010c17d81ab003d1db63b68cbd0e7d3886307862a9c3f2eec28881570cc20e0c6b18601006a00226a8c025132e3542703c7e50c2e1f3a6c5c02706692eee0ab85ef177619a46b1809f1bfa11a46c583171bf1377e45384329b172eec33481571ac6027c6fe8469093a0abc3458099057217bc18283791c0e387c19e8b7d1b1606ec004836d06fa0e041b8801f035615242bc811b1bbd2cfe0998b3e9c3f19a419688110051381e1938df89bfb0dbc0044bbb8bde2eec32d8d6317a3373c5554bbb8bde0c146fe8bbb1b8a0cfc5e88027038a381c2558e0b1c3e1b442198dcf1ac617ec2a4863b052e37941e185789c3f12744e587df14b21f746f686969b8b17bc18e8df91b89385e0f6822299cb339470b4dc58bde380c4cb84091b8938763b382530e9d386e41387ac9c33099c5124e178f8a18343a6489b8c1e226a708c44d1b27112c0148065074600225ddcdfd14b217bc0ab830506f2152c19d8337004e07240e28e07093a12ac7058bbb0866373c6b185fb0a9227246c98db59b3a36d26c9c43310b62fac022806a9777009c7058a5906f2152c5dd8deb0fba38442ba8d9306fa38562198e13808a0022708c5490bf6383e6b18e0d9b9e1ba2705c3bb1c0138263bb8b870e9117be01285ee9c0f009c0118e05932e380e6fd846a9c030db41d54dff806201aa6fec6611ac603346fdcdcf086537e6256802896e715a45b947f58fea1d8c126878c8feb1fac3fa4df783da23ba1a4c34909c937d65d8868a9be702bc6344df19be2193c32587749be3)) (q (ReplayFast.packedGroup 6 0x265c208844a82bf0e246f6851b02be0e2c2cb85650fbe10cc2c48dcf1ac617f448081911c06265c204802709ba039c074835d06be013c009816b0006054a480c6df1871165e1c4815f0a36152c6f687df1202165c3df49019bda24042cbc5890b2d24066f68aa88b2f0e2c4a186df1c0606442cb84091bfa13740f8835d043d162624e8e9082bf0e240af41918322136a0afc38b0fbe378c6f68a5902be3a840c8c4290812380a0c7c4ab1b79057e24e8a4880fb06b43758aed03a2146c288815702be0e240c7857b032209f45158009152e01f20c8c57b0da6064402f86e90956091e64684de83232afc5fd418f8a3614440ab819100ca00240fb818f132e00a453085890892380a0c8cbbf1575057e57681ad0dd607440ab8e05032215940af84331b9e24046b1415f8fbe37ac6f6854b0da6369c70785fd02be1efc67384ad1c0610241234ce7805204fc673419195da37b46f581d102ae144428d81ad1c0a0e2c0c88dc10f7e37242bd8abf1cae39ac73e4e958eee08243a447478eea08243a34e7d8af637ac6f6854b0052052c673cce70481395e2a58e569a6700c4004419195da07440ab85110a3606b4702838b0af606446998e6b831e389673f84329a671b4c74a419183a2055c28d86eb1c0a0e2c2bd89c7177e07740c88e24977f271c0a5800903f20922560cac10ef9245e48b8a638ee60c243c347ef81a6298a0d6c1d10fde00941c4838b085206b23f7c1d115da1bac1c48025132e0e2c21487ee94c7032c23547ef8da612c43f7846a8dd707442888aed1cd61bac2b286651bda152c5df8a628fdf030c27046eb95da39ac37581d10a3614440ab854b1c0a15ec1c58d331c6a37b433286010fde19943008b8b1bc62f043df81ff1cfa00a42e081bd1d36007c0738361049618ac3bc87e313161d8a5c5c665171534ce71a8d329d4b01242194d338cca212c3008bc10fde07fc01480ff01f639f40de81ab1a66007c751c0491a4d3a8636984da97170f7c5c54e9b82f63a660e981aa9d2f06146f245e78bce373a74ac429048f10cc2728c8d010a00fc03d824719f600226f9c1ed04ee087a375caed03a2152c7358df30dd615946f6838b0dbe298e3df8aa88dd737cc7358aed03a214442a58e050af60e2c36f8665109638d41d684510c021bac3f7c02f08651bae3328e9508da12744258de31bda07fc73e85c10dd61de43f087e30c921a4a375c7bf1bc637b421980b9009e298c14a87ef0dd6094c47044518956114274ac0af12f537ce0e8851105f6230e5e088c288a311b46f984509cd719940e885111ccf2afc3004e359096199425885e708d938161c481d0909719941ef884a9bcb27446288e34835b12c40d64d3380260a840b54b6b8f321c543b08d9f13752bb657684c50cc211b45b583f103a2030c01283891a652bb63308aec8ed30b543b448978c1e225a37fc7cf0f5a1bfc3ce4ccb932e3a3c26186b090f31e2c18387608b1300a452f800883a30744243865b0b122b4c57783c309622cbc43c4a5d8c1a081a2c4c1d1090e196c0ab854b0b123a54345868506922e8435a849d095a12ac3748deb1ce202e41ec8aef003e2d041e281a1034a066c66585771c0a39f465a8e7f0bfe2fec6f2877914ba1f8a6f2ca3319c634446f24e0598a238140b54ccb83a2121c32d858906921ba473883d9095a3a6a2c4c1d1090e142e7358e6683a3142c332847d03a212c472a846d07862cba0e8c50b1d2a37b423e86651c3a055c2a58e99095a12ac6f58ccb0aea15dc3ed8029078a0f0c75084ff00120e142198ce31ce2011402185890b1e007c0e881cb027e18a43158e970e7e11643824ea188fa19940148e9d07b21f6c6f58ded1c3a10cc74f81c7037a18ac125816b1d42007c0878009005e1802750c0b3017213941b086d29d3f199474e83d91cfa27440bd8e769d3b16440e185989997142c74c84ad08fa332c2be83851d3700a427b85d51cfa27440bd8e7708653a66285847d0cca0d2274bc25304d61c1a74ac47d0cca12bc72a846d07861374749c0c306913a463b0895b0eed3a1e3f5862a9cb705ec72d80089cdf17645394e5b8272040a637ce7d0011179e01185e718dd3946332846907be10cc1a48e6f1bff008c2f34ccb8cca15ac4ff84f715de0e3472a8ccb0f761754067802891bf237c3ef4d0d80522de609f824104920a0c6ff4a798d663a3c234450b82ae29e423e8e4f1d0e37b452c83790a9617f4686856b086637bc5bc850b093a3a2c72d450b8ad637bc4cd838507860f146f68e1d06f2152c72c8d9909ba265c36980e706ba0d6c1af80e9004e007c74687df009e394400181530a1605aa746c11b043d336e255844a96f30f0c5bc890100561b4c00484e51b3204ec66d84ab147534362fd838d07ee3432705c7c3148e1f52686c57515de37b452c83790a96396424e84b1095a12ac0148e0b1bd605042a485c11d1924062fe8b79120200ac68647f58fea1d22745ce4b0d25057e5bc85fd04ee09040af813b001200ac71b4a7982ae3a1c53c847d1c9f393c6b18e69086529e62be83c3077615dc2a585fb0bfa3a2c23e86e91d2215247478e59093a12ac6f58a7904920904015807f147529e66f68a789d2337b42bb857d0a963a4424e84b1095a12ac0148deb029629e653c87de9d230f0c72c8d9909ba265c36980e706ba) (ReplayFast.packedGroup 6 0x24cc03b866902ae20a4234846d021a0f7c0c0897b030202743348829107206945188de492f7325415f4933926601dc334897b0d6a1a146f6497b947e25ec4998077187219a4228815718ea2abc5698d8f0d1601dc334815708a228fc4bd8c39126631d45578471013215d45698d8f05ce0e1400f4d8f83f619a467286450fba37841648cb3857e060c6fc4c7583f619a4622817d057e0b9c0d087db0aee043c2ba83c51bde152c672860101fa3692499c07702ae24ca622c66908d211b41f88099003d30e603b8b599b722c765578c1c947f01dc3348157147e27fc5ac8b1d03f60624014809d058d30765fa8008963b28fc03b84f70cd22ad600481fd0c0128fe03b86691ac6027c51f8008952f13ec6234a3f89f607ec4f1c6690c0127360fd84fb083a051c014497b80ee19a42888d63013e3254300495382fa040a499c669095e29e248bccbf0ec122963c3830b0eb91fbe0c482c688a301dc334815703de11441fe842d09122f7c4f18a0688a301dc33481ef0dd201142288837001111463f786e9008a01340ab86eb00ee19a448b88a515de1144004854b17ca31d2452c1ef1149245e0f7877a918707bc16c8bbc8fdf055c03b8669118610cc3f78045122e2bbc2be8e5515a612b400481ef09f6044409e841c922f10cc022804d03de19a445248c388661fbc022804d03de19a42ba88a5870a2f7c00f82bf02fa00223f7c1ef0cd21dee2888600883b376401443bb8f2e11543d2407d9c961914349407780fa01dc32d8487032101de03e80771872055c1bc854b08fa1ba41dd85670ad22bbc1c68e7107ee199420e859e8ecf17f4320854b1b3a11943b389cb14911d9e65985e78296090220ec6e91ce2396424e85e70c8210745a789cb1b3a2924232c6650f8e1f943048dda87771ba403b847d1872152c1dd8aef071a39c41fb85e708c91ce614b863a88cb199463a43bb80fa11f461c83c30ae60eec232818f0da22b7427280e90fbe26843a487770e5e1ea43b08715049e17b6187882688cb0eec03e857307861ba423e8c391b3a1f7c23280b309ba12ac4e4874688cb30e403b807d0ae60eec3ef8d9d19ca0f0c374847d02ae0de42a58767075e17b42fe84651266366426e863500f6090c39c4767987201f42b987df1ba236741c283c30dd211f40ab86651ca238d4425849d095600a44e48a491966399c54b85ff0e9b39fc5c043bb80fa2d3c374804508fa2fac1e183bb1872367466d89c90fbe37443a683af1c9624cc4528e588e9b00243328a428e8f1f7405487768bdb152c6ce85ed12f51ce64a98e288bdb36742a58cb30bda19042fe86651bb60904121812d18d211ac24e8e5d13921d1c48b8db48bdb1ce41218c6908e1107600e81ed04f62c745a78c1d08de087a03bcc3900fa14442b0856f00ee196c2438d490d160e2c3008c450d6a10cc1d780b9005e007c00481f7156a377454f85c110121dda0c8c6cb0d0901de23e8076815332f43a44077871601f42b6856f0ac2144461c87ef032201dc21983af15ba02a420e8ce70bcf12ac72c40a98ade158415489e880ef199456e8b8b085210cc2f3846d00ee1ad427284ab01d227a203bcb8b075a336c3328b8b0bce11b424e80391bba10a43688e3509ca03a40148e9f0b8201dc3bd87cf0f3a1ccc3d687e50e9a1d9438c83950bda02a203bcddd147e1db434987350f3e1d3c3b3871b0016093c02a845700ed06463f7838b00fa15bc2b085111872152c6ce88c3032225ee4a98e290fc9254e6ee8a9f0eee32f43a2871d0e7623f439b43af9ce2358c4cb82fb804a373a0c8c07d187214442b0856f0fde399c2fe851b0716230c17d81570866254c0c883ae883b2fc4232844a8323228c0338190875f14442b08e670bbe15b41d7841c92a7012401f82870b12007c0048a9701f225ea20ec4330bfa0e2c2b686f51266339c235841d096232342728635048600ac7364933932e119401284091b1d230e6ce86651cce2e2c21985e708da12743ee8ddd147e27323f7c38b00fa146c3f7828d0dbe2f0410f47ef80fa15b42b0851b0a2230e40ab87ef1186254c2b6838b1266339e2148025081a380a499c433008a29642b08ddd1b3a15bc499849d139b1ddc4e68a9e92a7199474e8b8b12a5230e28888c3132e0094209840908662fac02680eb09b92a7e3be87d1153e1cd254dca4300111fbe44781ed04f6385c300804b008a199454d87ef032201aa54dc66508ca2fc44cb844b153532ce31a8287164930e60ab86eb00f92efe3978b5d944a1d22576c7bd0e561e1c50d874495cb1e2c55dca1b0e912aa63048c0490ab1cbc3c588550ec129ee394878511fa1d6a531c1ed04f6385c30080f7144127a64f4874892f707740d5473988e22b4c4bd46eb8cc21b145ae45979782389a285ce2b0ed21ce203ec47d00f9074665987dc80fb0744285807c88a312ac23441d18fb611440e8856500fa152c32d868b0d0a1ad4367838b16821bac53d445183a22bb403e83890a3614442a5859707161f6c32d868b16821144375c6070e91114632d86850d1621b471a8b8b075a11445a08def0d6a1bac6f78e868dd72e2c31481ad1556012401f8029003e2b9472d4597871215ea2c4c24100fe09220d6ce65149e11643c9415f8d2e394c2e18a6280fb06b43758aed03a201f40af435f882e0eb20c8c4ab1c06)))) (q (q (q (ReplayFast.packedGroup 6 0x36ee51a815692a707ec4a947d18f8e1f442748e851b7537e60fd82c49beb070416042f185e21a326f2ccf9062e0d9a6efc289023605aa6edc27d1bb330c4515800886870b2c1328342986307dc61845a599f216926e8c1ed048124060f7801d05c2046c4808df30ebd36ee49d8bb09b6b037c6e74db385c2046c0f7821e9b4f12245c5846907b217842184c3b852a03a41b5403d807a30ea086c665021936965a0868894d313fc0fd8a688de307f437843978b960e5c295410d891204326ccc489009a10ca4f9cb410d15169633282c1057e02646cc42d78b4a0b5c4f94131826217346114d998302007a6cbc3d9080524ee2a583791276055a619c19918652fe60be83270cd22fe2690c0c3015603aa689c06507320022590c01d1a4111be689846f1be509be13782710e051d36243842e8de7015c004441f83da149411184f309ea1d321f5c51916410ede2348473090631a2118c25b04610ed636c86f3076a0edc1f5841e9aff11f45f54d5f8a2e055a03bcbb10a2e01da678ccf919e1354665287f29a7f2f3428b8bb090870c144214cf183ea357a3afc75f0fc52e2e244846c90232e2c4084c778f3a0e543d64c4586520c9c0144bf983f60b1c0e5809d005120a60fe8bf88de3027c37888288e67136c1ad84dc824731dc09146298c5218c4301873304e61c625ebc121140d1bc65988488839f008437881ce979b055c5d8c47d085d2e2e1ed8008963b0f6c0144a7992a20b140e0818c94b300a404e847294a3031465d49af94a22b023d3c7250f4a1e9c3ab8133135d20e650381ef033220e251dc4ed0a5d229e0cd85988feb1cbc3e587610266368a3b3c7dd0c121f02232c72f0fba1f043bb87491c321c52228c1c3037e15220abc47d00ef01dc002836f06e211440ab836f000e36e40028bcd06fa0e0467384dc88a3196c345847115a618041588bb082af1fd40ab86eb08a201dc1b7837111be1fd40ab8e89004e0df41c084290706008c52c849d000a0de42a584ab0866393c45386b50c6a1b442328a790af2152c23285fd095612743b380491476090c74848a7914e139253cc5690f79279620d85e492f707bc300445180ee0dbc334847101321fd40ab86eb08a225ec6ce445180ee0dbc3348ad3095a00a41b888df02ae1fd437584710132127422847bd93923a2a228c37106da0de42a5838306fa0e0400f87bd02f215e430082b1024e06ac0de84508f7b15a43de47c999f21f2400f497b8da200146ef48df8cca0542453c005086618ec05988a7010a03aa3fac0770fea00141b78bcd1b760dbc23580071b7200145e68dfb004a34fc26e47f580ee0dbc00287f511be196c2388ad31be9237e4bd807713ca0df433084ab1bd612c425680290706190424e837106da15d42be814111be1522526c5fd18f92796257807706de11c43fa8005149a02ac00d8ad302ae0e0c4f286d314f20f0c2724a798da612b46ad49e5800a29340558bb113ca0df42be49e58a96127425684ab005237ac0ea8361049609f44f287de947f183c73049e59cc2398a0afc15f0d2527863ed89339c7e1f7a3fac7f500ee19a41b78471013224b6345838119e11fd64bd84af00ee0dbc1b8866902a211c456987f490732f7c15f47f586f20e0c70e8de90a961fd43078e0a8feb0e0c3ee8e1d1bd219144f280990702007c1c1837d0afa0de470e8de902ae152c41c8e0b0cd212b40148179057e07d431581ef0fe920e60eb84ad00521f240b389e106c51fce48b86968f9305e474c475f8ec60c2c3c64505821624b2233c7f304b209743914451837215220c8c78911aa1d7a0a8cad317163a74014407782ae01dc334893303221ad43428451105211a462286af08ce36646dc899715de07ec41b817d004e146c0a8446780ee19a40ab8d9d00120b6c4ee44519266055c37580770cd2064435a8685147e2abc5698bf508a2055c1bc854b001207ec41b8d9d095a00a40c182bf19f20e2c6728de9133614120c8c93300ee19a4228815706f2119c5eb82c9032211a42368db9188a20e44cb82b3106e0b9c0d2802702a239546728573127e29e43228de082a314442b78150832324cc03b8669032201dc5eb866908ce2abc23882b101322b4c4998451163a20dc3e484c300521dec4f180f701fa35fc1bc8d510ae6365c49f4d7f99ca0b241bc8d510ae6378449f4d51871a15e400e83031632075414b8d7e8f9301dc334893317ae119c557847105622c7441b82b3093a0de42a58d510f7b19146d98e4b0d26381c30b87c905fa1ef26a8c54b0a22146c2b0810319d304b46d14151931a0542659c04f08652f5e23380770cd2055c5eb8db9188a07ec6744bd78cd22abc5698b1d03f632ca233c0770cd2119c51f882908d211b40868839013a06941ef800909fe3a5a51fc15700ee28fc60e815700ee28fc334897d1569119e03b866902ae27742338e1e94630aec2cc446782ae01dc33489dd08ce30724bdc4af1bd924ce499807702ae25ec51f8bd7146225f460e4bd782ae01dc499897b147e3074499815700ee25ec51f84678cd2119c5eb82c0947f19a45f284670fdd25f62ff866908ce25f24eec1fb13b928c651f83f10cd228fc23387ef17ae0b1c0c08187003e02e40048a311aa1363e5ec82c098eb007c61cc0b9086528fe3348471056616623f7c1fb0fdd28c6069803692f7) (ReplayFast.packedGroup 6 0xaae33182aa9d5b1a3c3f947bd8d1e1ef2675cceb014d3aae0f88836883f13bc20f492d8cba24b2314c60f0c5129e60f78a789ba7183c6e94b7980462de2470c60f11c1223635c888c9aa717746a94dc789f6371a69bc0bb1a6d301635c8c04999f007466740478032011a0d8c54d036117ae30685ea965b07bc59643978c320e5a16bc60905ad04c62a8813094b319a452c4839803a20e21d7c42d075d370e06a8dc29b5f183c6d7441d83f610722e2c4ed0b892fbe22d8bee993b199464e4cab800e32aa66ac32b19a9270e32d89c29bf719946fd4e058c1e3812480c5d91201377e0eb8dde91bf13f446f4e478cce391a408c6611021062e0c58c029cdf197c73741938352064a6c8c6691b2124a627d8928991713bc6454d6f84fa35ba486c54d1219331625a86d4996b10046624c9789ea325a62ec65f18b92ea632c8cb48213186c084480f83da203a1a8c35117512cf632e8b3c91eb1b2447a49af82962ae2466c60f1199216630788588c5f183c317462d8c1e18b2153c2a7135d3a7e1a08e9e9d2f12ac74b4e5189ea394270bc65b1c2d293618e8a4c93bb199c4ee47ef8cce1fba6fbc2751bed06b631181ac9a93196c6a448bf8cba22fa5d9c36f17652f3e0d48bce98a70a546294ea987ea16e2689c44d1a26112a2abc7990aae1cba753c11f1be52f7608c8bdc9d430c3c4c84e9f84a2095c3824e9d9d3a2eac2cc4e9b8526283274ccd8b0d653a5e226844b0cc21b146334e93827218da54cc6d115313a1e36286369d0b138c26d80b71cfb03140754b4b860e2d2a128c24d04a21c225a5c1eb1695386e12b830703d6386a736c263040d39662a782fc9c9f0a6c31e4bf99c9e1dda09cc1391cb2196c5fc86cb0902249434281a91cda0be405a84de9cdb2494240865b10da20ec2344bf99cb204e432d86cb090224943428b4107ea2fe272ec72f1cba1f4a732c6cb1151396669f847d17623994577815707fe339e6738e588f4f366c3d34e6b93221c0a733c24f04ce1c1a732c47d1762055c1e185b509ba199474988709bff2e1c3a7485784c2215a53dc0251bfd290620085be8ee313d4520451394f61dc220fc5130a1e107a731c5b517990fbe1f784289cc339fc5104e5d95421d82576c05116891dce57687729447012c1498a229cb709ec52181ed14c618045c084fd1cfd395e00280689383121c4e04e178b62385a3e6ce290f99394e23e8468846301541184e518b66045c2924e4f90aa1f2a71fc11f1c6d362e0128d8a87b7009400283db014211ca70fc2710e09369e2a58e2097fb046c6f94139811e198409c8d5f1b4e387c7148bfc9c6b10542f14e2b883210541bb80089c53009401185e29c4f1b246074e1f8272357c04786610d6611f44f64da78272357c047866115f2369c2bd4e078b1a040a6d3cda7023a2aca6fdc3df1225366633a8777059a1e2a1a4c2890222089a09cc575011e1984438847d0692030c09c434988fa19841a44d2f864a00a2671c1d706c12ff623e882897f310042344b83826628ea57bc3230d611bc6330832f0de20022578c0c3005127b62368437019a373a086c3df02192616578846892bb0cc43564933852a0da2480c32d14d20022414c46d0fd7373c21b415189fa0f840a847d5813e261441447d18cc212fc35547cd864a131435842cf80b20022047cd3f0fa20b3c04787db0ebf1ad449982f389020b7c17942cf859e34fc3e043d59ce210da167c2cf0c0a34fc2ba808f090e18343a587cd0cb615dc3748bb1009a055c1ff8d2f0b721f54727890112fd0b3e69f82cf0f810ec600c8d98859f1f6c04783d5059e12041d8865b0dd22ec437a8d62876337bc04783d5059e1d7c2a583b08ebf1c142a58ba117f21cea1d8cbfd0e290b3e0478d3f0aea15dc1d882ce8c57027c00443b1852a003c24086cf01d2137c57b84ad09622fb46b78028859f18ac70387d50f1a1f347258d3f0aea15dc00783d5011e196c6f7854b0902258c4ae897f0ef21274182875f17060a0c0fa82cf057e33cc2138dfb0d02055c20183b107910b3e37089ed059e05aa315cbcd1a7e15d404784810a9637bc2bb83d51c0e003c6718bb10c560e141be824b0fd616e400481a70346386609d816a9c2f122c3424e0f87c200226c4c4811b11382e0d281a102d5381e0478bcd1b2e20526ddc3d919e5365e02486e89b13196c345493b902a1a2a1eac08f1a7e15d43748bb1009a34bc4cd893a87630f4c1ea83b09a5f120432d881502ae1a2c32d848117962d0434084271b2d2fe6138862a821b244c08646d3946a1222047c08f0fbd10f65f5804b0ff236ec244418f8ff22fac6978bbc811f34fc3e087cb011e1f7209cc4dd07862ec2047c6d31bda34fc3ed8e1d0aea15dc6f7854b0c8604e46d7862b0d26092c23e85c11c96023c42584ab09621ea422c87151afe03a40078bed00520c7409f81d5039627b40b5413989d2152c24e8daf0c56023c0c787a9087a14aa047c24b08fa170472586651096300c438846907b2063c3d484590e2a03a40078091011e02b42f080cb005239fc6348d8903ae04e45fc418f831e2ec2702c25312212e1627f81028da71b4c6f68d3f0fb638742ba8def1c0a152c5c24e0588fa35fc374842f009a0f0c5924b858f162e143a44e0384ca1c126fec0b3016a08824ecc9d9178137ee23f842709b5)) (q (ReplayFast.packedGroup 6 0x1fb41dd85531c410eee1dd889a87df00d425783a50f7e01dc37f43db8efe099439e420f89ea045c290418b910e007c34581a50a410436159883d0d1503d64e28b0880ef01dc07a810d097e062c23e8a0509ee1984409846d13da03346af8ee4831703d403b84bf140a04340c586611caa11f4451887101a21faa086c5d109ee12fc3308ef3021a20bc01440f580ee12fc33088a310e2336c06583a9074e211c07a8dd713ad01de330807708fa12bc43888131806281406683ab11562e9203bc661095e01dc107847d074a11a42778edd132e147c75a8818841f12bc107866108fa21c42348aef13da323c35985db15e20fbc26e43b79a2218b203bc47d00ee11f4257866113090e9636089c086270f6c2a3420f8cc212bc1078c4708fa36e4217420f841e00d42be84af0cc23bcc23e887108d2302404e8b15163a002452f813d0bb60c4a0e9c2db03a60d8211ac4ef0706311c55a420f895e1984779847d10e211a4604809d00523b7427d881083ff05043504035806a1bac0e2c5671d0d00d674b803481eb0edc1f28c6d003631a201ac6eb16da198411a803509ee174407a81c5098613140ff80291c0211445498f030b2507162e884f70cc2281456f818b07562e942a08dc7038a2dca0ffc03501ea1bac50985d109ee198426184c508c2297c21b8e71005e383a07ac6eb1426198445287ef03fa3c3c0048f131c3500d611a86eb16da198442783a509de1584300848d01ea0e0c0ff8adf18da380477e80350a8a008c4228c3483ff130c2628efc81eb3b242918489041e03d421b802f03fd123633086eb09de18042b08a97091a25ec0fe800907063b2428f8aa509123b0421b8eb5009d0e961d28bb1109e08d43758661138629647888e55000a001c27c860119560a440ff4a5997620e9457786eb0cc2130c2628e011dfe39ea1d2cbb115de213c375866113862fd47798e5509f20e9452c4bf5909e2ec44e186610dd62a5c57784c3098a380477f8bf519a1270e31a8157138616d2668ccd11dbd3bfe242848717e616d40ab8ede9d3305042a34c1d83de281c170819905892b7e2ed8e9887b713e41d542358cc21bac78d884f050e09ec11a84ef15be3bfc0044235909e1bac3308bb115de307411a84c31c020f6c2428e7a87b72fcc78985dd15a108d657786611e22395427c83db190a180435782350c6a151260ecaef0cc21bac78d898d09f22fcc2428c1c9e3707dc41b4f199736092278bc3310d653c561308702906b07dc41a4f1389861314014467585aa19d2788c36d1ca93c3e33084c30bae0f7c086847309fa18aa786c4f119453c2e3048d989d7700a46288eba8dd71b143754f09807e10d2369cbeb00960a4c36982930ff2055c31e4e938ec22d2c3d449ef8f1e27bc3b24e538bae00a2375ce531d261bac3308f09095e1aaa784c5d71bad3a4e2578e929e072bbc28a859a9ca7198478184c30d5610547294f07852236ca59fc7870f021dfc3918b3f0ea53c1628a81569e07198423e8bb1095e265c2344f0193861d3277fc3831ad52db623e84af0dd62db442745f5967e0e542fa89ba978f17545e34efd87563b7a77dc59d0a3e37a277cc5d50b350f6e239846901620f6a52fc00700520eac2ee8a5e9def0a4c50e4ef5865a33f2779c32d191d0e962ed83a50a813bc620b841b0a81240648082c69ddf06f40dc85429ddb06fc0e185429dd7133c31b4a0980362822774c415082224a2773c17d05893b9676f88ab1092150a771c1c90bc93b862a28541038e179276fc54518a21502422c3ab108a002276ec4150822150276dc5430832151233ccde90cf13b66149884e9daf102c27148db91b61e2a03dc07b09b9304e48b8c129dab109426e45b7830e16da769cb9b058d3b460038aa49d9f074c6f24ecd96a63b2e2bc863690333b2440c851e9d93148c0d3851e91b7392c46d4ec18536283a52ac4010b751f560958a608983017c1438eb91545027e33481ef0c022294004809f0faa130452a8029006e08646fa4c4789ea311a6facdf505892b5e0338028914b07ec56b41918322229434b4b29889611345f88ec083232ca40c84d519bba35426a4c56f0522352242dc85b1156223a763c5570f9531b62398c6d08d931960fa832718c93b1612682550e39244612689109d870cf415f4ec1962e11ca75fc44b17e211a275ec5730c6d3aee0de81729d7322ac1224eb787be11c23eac09f0cd21f5423983d917bd3ad600d80190b753ace2b6863e9c2f14940ab852092032cc40c6448d8d7e123470b8cf28de3375c37880290fdf24040fe809f16f51bc604e87ef0046131470d86f09d5f15cc7274e1b87c22962480c6690bb2061c48084fd1aeb0f842cd4d538d2e1a4c18285c114d108c609982309a93047c5ee817502e206e40a94c7383c231cc4d049ef9c361c623ecc29713dd1f1e3e385a70fb131661918c5898a7075c08e8c52922b186c48a4ceb800633aa64cc5fb1ae9235e36588d6883f144420f4c5f8662354a023c2ed008d0b5e35c82d68263185c0984bef8c0e2fba46fc3e111bd064e5e781929797197c62f4b9d8cb22f2a54ec1f91931203e171880e91ff352454e47d18ba21f4427b865f173a22c435584c91d5d1bf636786fd11fe21b2758c5d10cbe1b1435584af09ee12e435680d51d5f22ac2a480290382166c6e583f5193d) (ReplayFast.packedGroup 6 0x2e9e32e849798de221c24b82e90d11135e2b68a0d07122adc5e983d109ae2b1250ac7990e2a28543974ab18cb21a2424b8ab08a2717e42748512892b196449185930b2a125427e83e2965b362c356841b0d5d22ee1ff842e83cf1b2c0f3485f804e0cf22fbc27b0441173644987b48a63013440a4405885e10cc1ff85e083cf0b9432e868903ce121c20241e785ca197434386890802079c0f780030a622ac400f8b2d005a333a298c01901762e8a202c2e50cba1a1c34481ef174e06744dc41e983de028c6fa833d12a1079e0f782e50cba1a1c344885f110e16cc0588e39023229e2097c8bb0b96101429840018bee079c0f48001025e1b9c2e6852c903b1b044918d090d0d110e2b2844281b30364637444389de151206cc81d195901e600580790886036424e8cba9387287c4e14eb58b822d5260ac60b049a3052594cbff092206a44914a39884e28e21cec417073a2ca274cc93108692136069884d00d53a5e1fb83fd09c10b0e16185fd0579277e24789de9cf707b46604e6d8892034c76f4d0d83da07c40198d711a19325e3ff83a7028615942778edb0d422a7400481f7138e325c56b4e5589b6138c721c0b701d538d61428a0e9c371b443ec48a7979e02f427e83fd06de229c00f4e0f870610dc5e785249c1b0a246d94b678cc62d9a560c42f0d0a1a241ff886c92630ff421947518cbe24c2153cac1054e1d426e3c75906161e0a6c7c4b708992b5630d869480c7018c56a844c9aff2c2c4628025195d35ee14386d5159e017c40081f7082e26fc75c4b75827e30a23b4cb870ed22dd2631cb3118c60b0259dc65d09222cea6a3cbdf070a1fe2686c0d3089533463658cd09a173ab4682c61b0ec1332e227844b01a6332a027c01b003a013c001812899df33346574ce18cba33cc6c7480990121d4434a4911922e1e2c3a489110ec1337e0fd8ee699bb3a3400f4cd19d7a18dc31d8b530ade15a41488285198e3344585cb0b089933466658ccd804a034c462844a999732bc0348433000a12641c64cc7886a35ac015800506bf11341af844e995b1a242d789b89957048400f4c9581e22a52637c65d18dd323e32e86cb18df1a1c67786848c7315a431c4c6d870a10e2459c4ef11661ffc18f884898d317fc1bb40e381c627f2047c035011d30d60a081d502e52fd6013802303aa05cc455836097e31b7c683801e974b044409d817080e3001403843cb8bf60e6c1e54b738bfa17ec4e7814318a92db635a86d116bf201c3c84b2f89de158c28f4b2b8d0a0fec2724b1d881e106c2714b09809a2bc600c8d2695bf02f42194ad3995210da55ac04d052633740484a9b8d96342a30ac61508992a0e0f7822117c6013465040fb81f617f42ff8edb0a8617542c18ad300511d7e5ff89230172221a325c4ef0c0104363ee864b0cb6121c236846905e60434577874c821b121c32d803517622aac4cb83f106fa0ebc056802d004a009c6798c95021a3b0a325c7db006a192c3af8dec8c971f7432582f38d9e0bca325c49d006a1f7c3e9878b0ec2192c46a4a5f84ae1c5a52cc1210a41168e2ec8f168b43159459540178b42168c00b49ed86561aba4f3c72304e61c224ebc0e90e2927062ee86aa9267037449946618cc21ea24c2cd47173123ee3b082530e9121c627d8a20833306640c6443183da10c2350c1430d4110c602d8430908b1f6c42287c0907b1f6c3e085590f311fc612c87f08ca7194c541481389ee15a45e3481194361cba330c6210ec117be2b58e9881eb1a2407a868488c311843e545a586ce02141b145538286337a257c18d16450e966708e2080ef0cc40a281f7049100d601a8661102211f42578871074a11a41ec80770d6a38cc26f80e11c1a0c6c5af85a480ef1984257887100ee00b437440a18fd2388203bc8110cc212bc23e8c031536204433084af10e201dc57c83a508fa204c60180a1176200a400485ef140a12bc1d2881108fa01dc33088710186137c364803515f21f6c3f48e1d15b2154a050c66100461764050800909fe20f2422c55b0e5d1fbe5e78ccc8143008c3f780a0907b006c00c8a270b7e0f8463748298ae2341240cc3311af5204603b866108fa12bc4388af9074a11a42da8bb1132e055c01284250822136c26e83cf0d9202ac07580830dd11fb671480cd0d651fae14a89e68faf152c31447cd89de255a3e2c7dd0e920b443bb47bf859639b237fc4fb0a851bc63eb84eb0f891bae1cd83768aa71fb471044c586461764358407780ee11f44098661095e11a41ec842910e22cbc257866110e2383403b847d10261bc2261c121156512fe36188fa886309e412143ef8172062a1ddc47d1d7d01de257847d07761ad41f7866108d201dc3e68431097d0fbe25783bb0d6a270401a8e32877712bc03b866108fa11a45f88e43095e0eec21883ee897f20a474786aa891b3734230c5530f3110c6364866108fa11a418d8ccb085d0eee01a87db07760fbe330847d0dd20ebc21743bb80ee12bc1d283bb1afe1f740f7866108fa11a421882e107de34746568e34886312bc1d283bb1afe1f743308871173607bc04c809d08fa11a400f83d307de34741958cc687df180c0d683b687771e6401a84af08fa19844388469013a10c41f783a50f7e01dc1dd443183ea347419584151d1e31441208d0d04920a9403f84308777))) (q (q (ReplayFast.packedGroup 6 0x12f472d8cb0873b199c0f78a1105b20a346198221057e0c641628315062e00a401680ad162e028c227888b07392b7e13e88949567199c1938b7e9507012456f4a8187523bc42254a6f973a342455849d593aa004a530c2c5057e033419e4a5b938a1a1a458c8b11bae22c43578cfd14dd295e058801e949f23bc2198ac31ce929062268dbd086a00ac6b54a3588fa301a4f2cc03181200224e8c4551b5d267e03e866703ea28f44cf87b90d2e354c182800900ae090a4cfca3d18222ec469f86e902ae0ffc1c68ad91cfe3abc5c0494383da38bc1108a21022a0bfa474c1ed04f62e0401180d1029e308245ec667031237e2448c9d1193e1652414c3891051207e38a84590f511ff60148147030a17540e5479b89f6051c53085428b7b13e41d385ad889612cc28c4597871a1ff400442bd803a05f45ef82bc8a33113c736844a80c706b43d5871708ae1e6a022c5190e2e13bc308879b1612293c47785ad003a04842fe80630b2e10d429185251762011447445978a321c5c308879b149e018c2d685fd161223bc090801d09de0e0c2cb864b0fc606740d181a917b601142de800910e6040c0a4813d054601a4364881e8b2f0e0c28c87170c221e6c52780630b5a17f458488ef0242007427785651abe165a031c5ad0bfa2c244778121003a13bc332866716922acc2d080630a41146627788910ac615940d685ad161217f4477801d0242146433286671566018e1c188bd008a250c03182230546029461248bd801205fc45e48ef995234ea28cc5191122158c0d685ad0bfa1594277801d024214940ab83830b2f23bc36d8597140e088c112866b0546066c439823b12563262477c01d0bfa01142168009117a03e40bb88ef075210a44adc02912a312dc2268927818a1372477c44b124e12d44f245199122158c0d685ad0bfa13bc28b85190fc610bc5d88045196a1004474c19d117a00246b883770896104c1f348bd8206052429c844f1786112a448c4ef0c2206b42d685fd1612192c5a487e3008a16f425a8873089635c41d481191a7a23dc00e842d0852137426d80c50d9203aa3f1c4330fde32d2325c5210a3e048444845bd8b5a17f430884ef0b7a002408c8bdd11ee0e2c2f285410a860ea40a4813d028e00a421482a3096e165c070842d09b9179653089e50bca106422545bd89de001c1c185bc8b5b13bc3258a2d0b591f866f68e208f6f26e426d8b9d0d0a0fec2dc4779834e0492361cef11dbd12fe2b284be8b5b34342d6431986320afa2dfc319005116f66b885411c563b82298cd710a9214c445545ad83e235c4227453f8ec2097e12f87148a6303544cf44bf89de33021d7c6651ce10d466a78d44817f02fc179c0db042b0ffc200842e82cb01545ca40db8512299c36f8cdc817f0a240f881f3017e002406d82f306a20e0c1ff85bd17e2012c10a816486a30bcc05f80db12ca16d2179c0bf01b607cc0f885ff00120a241798965138a0ebc2dc8bf1034e012c1a843af880212fa1a8c5b903ae05d40b6801302820e6c37585411dba179401a83e685e70a241c183ff138a16e45f881a70096059205fc1ed03de17f4144854b0ad615a42b282f307fe269c29f80bf138a2fc41d7804b085a30b445e8ccb0d6a0d4419f86050f8102fe29880be8a7f15ac2b283ff071a16d45f38a29017e14dc02580131bbd0bce2b581f303e20bcc00e83f5080210dc0258215002612fc29f8c69001114fe2b285b5051214e429a816b03aa2ee225fc5fd06931b3c45e42f38aca15ac0f981ed03de07c414486df069216d44e285b900122fc40eb804b0026377c29c853718d212fc29f82f307cd14fe71186cf06c512fe2ff80350d860f9c52b896886931b7c2b285690ad6152c0f981f10bfa0a242ce80bf009a012c40a801f002638740eb8ddf028214e40048c6907ba00a41a4842e86a31f8c3db87630ef21eac250895a869311d40708b6906c237b406a844b067e1f844c787e2867f06b46e640db817e08540f8804d102a012c02284f7051200240b280db003e075c0ba801307361bac2c1854082cb0ffc1be801f002623a206dc4f7178e00741fa8bb906ee1bac29f801302e102fe27b8165178e02fc6618289146a2c142df40bf82ca0a2451a84f70cb2169c40a8a810b5a26e4477822706922a0c0f98009175610dc1be836d1e0615142e9815d18a2036c05f80cd06c105961448a3512a20d4478784bf102a2a042d689b91bee089c05f8a8302ca0d84066833e92a315941448a350baa05045208a3509ee16b44dc8549134e10da1a8c0e1051200a42e98f0f0cb22054540835111de02ac1a4895103e600241ee8a5a9e1f15941448a35148329042df89ff87fe10da04ac665012a11c2489cc6308651fae07487ea9117222c1ef8665097a11a405885d309ee27fc489881514811e8632786550f5e00d43d04b4b96961c4a5e2c6c91789132626384c9074217bc0144197832e0762551c27915453bfe2178433070a013400f4ef38c0638822acc5591c413b9e1828e049af30eb44628d78954f2a9c5924ec38bfa37f40754e439c86136a75fc05110e53af60258c3d0236349a75cc04b0db52c3e2fe8beb0ff20ff45874e3980a211322a9c3310666154c0144ccf8d42325c0a187ff1092034412283a7157d0f5624483d4995b2da43628c5918b700a45e9c4b918b5) (ReplayFast.packedGroup 6 0x21da298c94b182a11d456441f9850e1b5440083a90a6203540fc85ff098114c6515854283f320041d486d501aa130442481f703f214c2095cee51db63bc411f8d4080cb1f7c30d87610c321ea430b87cb0c1e1f6c29e856100ca04ac36a844b0a7217a46108d6b134e006c1fe8cb28bd31f7c30c87a90c2e1f2c095844b0752186c3b0844d00ce00a429e80651ae23c6c29c86d5038224ac2f4842f1ad6045465445e98a7a1f7c30b87cb0c1e1f6c30c87a90256112c29c861b0ec201946b88f1b075211340338029038224ac08285610f82152c2f885e913b504ae3ef86190f5212cc3ef853d00ca183c3ed86170f9615842b486190f52186c3b081c50256150c22780670fbe186c3b086190f52185c3e5853d00ca183c3ed81c50ad21584095854310021f04397854b0be217a4014814b18421d2408589db1ad5150e6b88449138d04ae58a80d5115600a40e481c10a9214c41d384491e3607dc42d892b098204ac6b540658c1e1f6c30b87cb0ac21f042b4872f0c321ea430d876100ca113422784170a72329c54e87491aca03544c0878a8a7b1f7c30c87a90c1e1f6c30d87610c2e1f2c460863d0e920a14140872f0f16150c032844d089e105c3be84ef0a7a1f0454e80d5130300a419385468efb1f7c30c87a90c2e1f2c30d87610a860194227844d082e1da425b8d1e8ed3035477245438fbe18643d4861b0ec2185c3e58b15150214646b881490a861da42268841138d1da63ef86170f962c5430d87610c321ea430787db150214646b881490a8607dc1d3863d050e23046b58285038a019c2248d4d0bca04ac08b8d6c82570e3400e812a838b183c3ed81c50fbe185c30c861b0f961ea43b085670742113c0328b151625071630787db038a1f2c30e87a90c3e1d8436284b51d0e2a2c4548a408a8f286c3bb41c58c1e07143ed446b8af20e7e4e085b5179a27042da839f1bd2191431e829b05220a5c3a486e9176211f437a8d630fba19a43b4439f806a1ad46ce8bb1052e055c31f43138bfe260458a41298ad20a14094425184a21c1c39b82630ea5058639d830b0e9d026e04d85690c6e1ad45bb8285052e2f5442b80350c8a1ba45d8847d0dea3a3c235849d1a161f7a04dcb770ad20c4c64d816100522f0c2a18541027a0e6c004809b08fa12c43be4161873e151c0b08425079d2f0e2fd8bd510ae2f0a64dcbd510ae009c0a08c9b0bf62f0e3748bb108fa1bd46a543138ad2332c5e1802702820c4c64d4ccb97aa215c255847d15c52f0e5ea88570dd22ec423e86f515de3a242354b13978622b2094cb13120a067c0944cc1970e1dda442c6d1110932d60f5887699330a145bb47fb85221fea63fc3a7146d31c605c81a5043a0be2328c8d50ec1191632880350c8a27063658f008c730a6c31c48af8d5e22bc4e08dd4928b3abc7664825865a1f1a018c1f5065627b4356841b1c52178c66481c316460b1c1748031014514b630f878b0e921cbc3e98ec503c604cc55084ed0fbe209429686570d7e25122f5c10b0bd530b601280e1096e32ea612cc03181f2c742078e429813300c603c0c71975099e13387091e2a1c12133cc0704ce098c3914c078e7609b438e4c03997602dc07546518f6a19443e94bf18bae17640144be79aba137a128ce9f04a21cea4eac56f1c9e352414889d4932b04f442e48b18cba1afc45849418cce391246bc8d70c751dae38289090e7d194e21586528e431c840f2871c8abb1834085899514ea1c842ae876a806f00dc00447b38c1a17e23bac6ad01aa25a2192c32506cd03fe0588bb7058203fc0c6406180c200223b9cd0f0eea19543d945139342144c3b9472993421dcc4a088250e3a297439449418e6e1d6c4a0871e9787159c1d08701083614625dccd83134d02de65d801b016e31fa5d5c491199610ba5cec4a118e12e566078b691a59234e3ef87770f6a234c3d449b393660cec26e8025085124ee32c893a96ff07b46df4b0585de2aae367868c94b70bdc52d4a998d962362467c659119d29664dc89228083010400445b38b6629623e3c4b90f8d2a261498ae894e701445ca4a1186ca0dac0dd81d890af15a472747c7897600a23bec42f132e11aa39ac2831ae51c6e00384fb15290fbe3be85030afe18dc35a87c714e613c4100851f07161c6c3f286591422121c55583ef07d91c6e2788521020a29cc39a877d15121c6c54c88570f212a263be82d10c1613c4290810514e62a2439a4a7389e229cc552c51f0a420e2c1c1811d0226007c004804315e129ce31b86b50efa140c2bf87c78b3a1f1c5c387e4942313c428f85211d3a239c5d984150b2507f633384f1114a25c455281fd0706002211ac2351549151676d8545152a3804768488b8d962a2a42fc0c7018a09223bcc8930f5112f6012885e873b20fc3c1433983de0b120f4c593082a166204fc66703de027c4108338813f0e7433381ef030e37d415f832703922c5c0f482250442009c33381ef114a180422781250ef213f404f801d07c629ca0f4c1ef0cce37d40c382bf064e2c5c1968023005a02b445181e88673199c0f78339043e088461982bf058a033425e802886730e7433381ef04f628446198189044a180427e80091cfe00b4160888b067200a2445c02511160cf2508c667057e0b1453080cd162e00a4445c4c7089912f601680ad0146)) (q (ReplayFast.packedGroup 6 0x7e43e5803d0e9204c40ac860b001a155c78487610e5e1d243fa8a3316921494082885282b300f43a480730ec207e43e5872f0266003430f85790c6e0aa43c58b270d8a32fa098cb53085e11d403986b502b21f74668874d0f5204c43da41598cda05640cac7dd0c8e32940b4c0350f69056601e87490c160aa433a878a82631ad436686bf04c100f60258435001a04bc01e804b05261e640fc87cb06f204c42fe81f10c762fac433800907fa05641138683114e1f743e98e59141e1f020acc11b02d22ad400f413180960a4c61e8b470ff6046c00483811506007a01ec003000a07cc784803d17d6047c1fe8596825f005426c88d880e704bc545813100e61ea2098c2a90efa1f7c0fc87cb0c3a10ec0978a8b17621ed4250888b0f161f7c35a828703f2267c469412f850e213c143863d025e146c0ad874911161f740fc800d02b21ea42b787cb0c3a2a2c35a87df197a04c43bb415b809638ba098ca8b111607e4143863d025e357c3da800d02b21ea43ef84a10f96187435a899e825f2a2c3658287109e1f040fc800d02b21ea43cc87cb0fbe04bc72586e4825f00340fc8a8b0d6a0aa43c587df0ece1f7457781590f5204c4416812e82b3017c585413194662fcc01f8930825f1ddc184888d112611d43da83af086501ce69486d480af2bbc5148bb50b21003602b800d15ba1d82006c05702b21ed40fc86d30e92078c01a8d97025e0a6450687c10fbe07141d987cb00e6003435a8a150266093c2a8822c825f1f7c3278ca50c8a1ddc40a89f0801b015c14c81f902b21ed450687c1006a1f7c0e283b30f9601cc0068e1b0e5d0036099824f0aa2056c098812f018200320acc05705320d040e283b303f21f2c03983c50ec214b40f1854713121f7c32681cf142a3acc31f824f0f82152c30684e9021626640ac81950409073e368805682b315440998159018204c409781ce82b704cc127855102b5151e0fc87cb00ae0a6435a8eb30f8214b431f854b078a1d8403983b3142a093c09981e3038a26243ef822d845a1a44611452d80ae10f65a78748878b2b7402bceaf00ad09863ef89171125015e296866d0f161cbc1e280570ec2151c21e86510f821d9c33c863908ea2fac13087488cf307e43e5855109d20c1435a8eb5123918e6328852d0cda1d9c3c58547006a1ed432383c50cea18e43a446518a8e15b4743443d8e5e07e43e580570ec204cc3c581c5087918e614981ef1d3619b45a3804b17d60b245ef8a2108020fcc5f286788a8f1cbc0fc87cb00ae1d84099878b038a245c21ec43d164e3a6c3a4443d80ae14b4336872f0ec21e2c1e287c10ece09843a4829303de351c5a3426184aa078c49a4057878a1cbc29681f9050e285c0fa8057087a09843a445438cc6310419586c50d5e247425d84b918a109863e0810b0f16098416a81f90f96154453a8a450cce150a21ec1f90a5a19b41e285470f520a1c460843d0f6a236435a81c51db21f7c250899e8a8f07d402f8aa311c631121e2c3c50fbe1df40e281f917f10f160e281f917f214b43368a170ece07143bb8d95197a1d2446082930f16223423a804b128610e41e28ab48a5b1f742968a990e9114b63ee86cb0fba3abc10081c503f21f2c54586370ec2152c5fc852d01b21f7202bc00300ae2e022a1c1f51466180206cc65d01b107e62a386390a8e215c458801503f213643a441f990ae151c2f8866d126e150c3ef86430f161ad403281f90f5208044358e950f821f442b087b51822128432848b190ae151c2f8866d126e150c3c586b50fbe01940fc87a90ace3bdc60887491d2a245c45849378da2151a458c7d10b9921ae3c588570e5e098408585470d6a17c403287df0c1a080474a81f90f52190c16a87d10f6a128432885031822152c53a8869948a13dc416c66713191f463748669007200fc60a8b15131a1d8231cc6cb0fb9151e5458761150a1e2c43087c10c76092c14d82930e5e1d240f1860d02162cd43ee8a8711e2151c32e860d191e03642ce89610fa517c658c81f90d8a17c43ee8639150e0054430882d0f821e2c39786570fa2167434382c910d21d844a38ed90e9121a62f8888b0fb91f462f887dd111607e43628639150e0054430882d11e21f043978eb10fa613ac4cc87d0905b1f043068a8b0fa3288c3a445f18d8a07e43d480350f6a10ac33686470efa218475887c10ece23643e9874909d617c23bec6c515151986403878a8be319842f4c9370ec1150e3ee860b0ece2a243a441f98a7a07e436285e90fba150c2b4872f0ac21f042a5853d03f223643e887490a0a1f4a2f4c5430ad21cbc2b087c10a7a07e435f88b111b21ddc58c8ae48a8718dc29e86c503f114f62b388631626016602c8b1483f307e446c8bd5002a13661498beb09b2253a0fcc1f90ec21d240f1853d053221ac5748ce50f82215c3978015049e042c4168b0c8a7b07e43b0874903c61f7c3c58cbf049a14f44348ca51b3a21da29ec1f90ec21d243c5824d03c60a6c397853d09de2c543e08059021618342278b350a6617a229ec29b03f214f40fc829b0e5e1d243b081e30f16093443087c10216183459a87dd0a8e197472283a714fe33cc5b8453d8e921f7c03286b50c6a14f43da85430eee32f42f4c9670fb9150e3348a811c8a0e9c28c453d8d6a1d843a4878b049a32fc0f187df0c9a) (ReplayFast.packedGroup 6 0x2a1a47ecef7025d23b610d81210a3a2b4a1e2c5210c96048408c83c491b72ec4654866b022a05fc49548d383da3c6c30084f91c252346068806a916326bc124488d95923052445ca431c2521ae5a7842f16122c942e2c3f70da507763688a8680a7171402941b982fe06ac49581b903b90f561ea835690a739ec71f8bdd109f13cc709449f896a21cc633844a876b1b1432b88d680a7115c1ca842b0c3a111424f80530769212e3628ecc848f10a4012840d048d20c6074827f06d11dce05a81ce8edb1db43b94495956200d452c819b175a1252405c64f0eed1fee5e082248feb3a1c43984b50d8a112c6de83bf086a138c0628cae8fe7227400884d3950e24e41d084d308951fb6190827d06c51f4608e89b88efb0c344de4779893a112471d86928edf15944598c0a8edb00d46f8476b8d820f545e5875f8f8e1aba3abc4f909f639fa1bac53306e91d465a4864a8ddf17ec02488870a3e0e2c1c186ef003d1d362fd83a10b591cb636d849100922b0c44388ef0ddf083c01f409380c2024c01b46e588662b0c01f46d38852102c4e944d1891e32a426784d11d9d17ce35f86570d5900062f980008d9b1dac3a246c78c162d42348c64311b51a0e3068998806300d401846798c121cb22aec1550ab901f6347807c832336dc0c84675957e39ca328c0651221033e06787ec8c732f04730446b88d6023a1d8c555154107c60f883b0857b07ec15e46338c3227e230fc4910ebd175e01a8cd48b5707d455940a783da2a8a051c5d10ea1025e4058abe8013025c00440938126002201fc03f001100be0178008805b00b40044005800a028a001c003014d156e00180a280d3000c034406b800601aa0e8c1d11c41155e3608c0f16c1151e71085550e5d1236249843301662f9a1cec65f0d920e721f7c6b51bda2f2c32f8b94873b2f2c5ca4261801e18ca116cbd912e106160c2856f04c22d241f7822d1c9e331c71a8b0b092633bc219422d830a0fbc2b78261008616ac5a485a90b4e16742ab8493078a10cc2028e351d0e02e445e87b91b3a1f74116839d0e7e20fc3c0439d891a12841ce8740891b366c3f943ef8ade3c320c2c48d0b4e1f7427885a91692010c1f78547105a18e42d385d70ab609842d58651078a061430f465193921db432884a10e8232f43b7461f8006124c2198d7b089635b4059840b09b906162a381f709e216a45a483ef105a124c31c85a70bae156c24e86510c3e10bc25b84b30a3a2c2c0c2823b020519464e4863f91a21dda31ccadd0a8d187e51785170c79175e35a8d9d156e155a2cbc00d0e29156e2a383ef04c21d3c2d387e500861ee42ce855b159a36745af455b8b3a169c02187e50e9e1ee45b64547891a151c5a485a90aaf1b44249855181ce2c0a2a3c3ef04c2151c15383051692124c2d5819313ba293a2a3c78b1bba1f2c3a4872f18921d82296c1610e6d136632f86c718b21aac35785d71a5d125e3638acc891b15b4786406d906201b21f7c65f04c22d242d486c5195a0d5c1ea884f09262adc14e80e5039d0f5632f8bcb0666316a1e2c493149d0cb632f86c506ae0cbc1968c5a8763046408143578d8a197c35786ad0bb21f1a155c7810e121d4c5a1877e853728b451e8008853312843ab830b0f0109865848b4883f30a44507415d978e05720a3ce090fb902566ff87e48087169c5a4826100862be404a8d9700c6051a07dc66509e228b407d414795f200d46f687dd0fb61f2c301848c81f71dc400440958b56122433285a9095611b42f084328087010c2d584890cca2d24278884b01f6025414c802881f716ac244884b008632742c38029028e10bc2788d5f0a3a03ec08140438b5607e45a4829b0012010c374429b8cca0f841c183d484c316ac2448a4f16920a6c1d88260853716ac2d485e10dd10a660c28ef884c316ac244866508da127441a86e9169202cc2d58489109607e401a85a9158a34fc21484e50d6a3a44116c3ef0e9d07e60fc84b1095a2d2404c85ab091200a411683e117b2061c6c886e8845b199423841f99692026433285ab171507ce07484dc82bb00a42e988ec805707cc36f82eb048221d41ab81b91a361f1c5ca8d45186205743588e970bf6197c7148c511c5600ac11141f384820d8c0dc821f02ba34aa0e2c60f0ab61bba0acc2ef017e1a1a039c0bf0b4100f60f7896e801b01cc3b0803d0e920aa43c5800d0f6a04c63748039182a27043ee400d807a01cc3b082a90f1607e43e5861f001a3a1c3ef864d02621ea425087f30d6a18da098c6370d6a0562006c1c50fbe003414d884e801b07143ef8131001a07e42bc85170a361444362813107162d4c397845d055201cc3b0800d0f3207e43e581f3195208b43e98261118a310c6be87a884c31cbc3c587610f9612e4130866311fa1dda130cb2d05561aba116c65f17a62ecc73787c70052037c65d41f38c7600340e780850865073e26f84e5097210a20e2c2a9007a01cc3b0800d03f21a3c0e286b51b3a2d4c2a587cb0e5e15e455088ff0fa507163c5876106161de40acc64d0ec20c2c3a4824d03c621da098c1590fba2eec0ac87dd026200f43a48073001a07e43c587610e5e1f2c099861f17f22c9c32e8cbf0d7e125c765415982b200e421a4159886a00f43a4860b00e61d84098872f049e078c024815916322d443c5415980e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1404385dd0bb626b43e38029004a301a043c6c5010e1abc362863b1d0e01bc072884b0af20a5c6048025181d021e362863b1d0e01bc25d884b0af20a5c0438433085e32346c181ce810f01bc07287c710961b1431d8e870af2059c2ec8645038606f423a83b51bd216d467287dd195230340d5406f8f82021c4c180e70eee1bc407386c50c76092c4c1808701ca01bc3e385dd04b60aaa073c0e7010e039403787c703861a8c35487490d8a3a1c76c81ef057e0b841718ca9099a2c92073c7c10c1a0804362863b04963a1c2a5898301ca01bc3e385d90bba266c32286a304b600d4073810b0e561c94393861d085617a42fc84b90e41039e30685070b3a37a4637868714fa1dda043cb19076a096c072806f0f8e177424b86c516321f645a785d9038606f40e386a30d5212ec01a85b5010e31cc0e44087810e2f64093822f0036039c6f2422f984e1f241bd8434810f0afc16382dd000a156c490406f84b60394362806f169e2d9c26c863b150e125c4d080870d5e195c0e4c8b90f51021e1a7842518ad01be07283bf03920c14037825b0d8a3a1c31d8a871306092c04385af045e0f241ea8ab1066a366c14e82c9018e138c1e3808900721ca21e4c6c518ae38a46c58a8b0aad08be50780879d0e152c4c186c5150e18ec1df80e50f8208bc1968dd7065e266c2128b1d0832395404388d907920de433c893e845f1b1431d824b13062a1c07283bf04b61f0428983d5045d144e3bb8c570de222a46c543bf84b61f0436286af0cc618ec54389830eee092c37882ab915208ba037c25b01ca1f0436283bf09ce1abc3318a8713061ddc15586f11db222a403744e7839239021dfc0e50d8a00942128b1d1caa020431d425b90e6096c74385670d8a039431d84b50556112c1df84e30102395424b87f4855738a4068835684b71b1407284b504b617742ed887314a200a212dc6c501ca12d4439844b0832319c4c4865f1c51039636285f101ca2d3c76c88a904b60aac25a8494860f395c1d642ab81ca1b14454876104b60394362863b0522092c4548ed9169e17c43bb87c1006a0aac2738eb1060e1e0c3c08789085613ac4028609076a1e3a183c6c50be218ec12587770f52165c1838b6e89cf1ddc3d28b4b0f0d0aae3bb81eb0a5213a459f830709ce0c1c29482aa84b71b142f880e5169e22a4743863b0522159c76c825b049608ba266c4cd078610ba273c703104e1c92155c1eb1351096e36284b50d62112c22683bf01a23952117c77710f2366c11787230f0e2bcc3a9422f9b361d84397899f0f950396412825b0d8a17c4072822f0556139c3d284b510e61ac40688d8b1311139e12d822f055603943cb88250eba00d43d886c50be210ac2738945092a1c4c24e8a5289cf00d412d822f0f6210ac412875d0c421b142f8874505561f0430689f10a250aae12d80e51d0e1b14155863a845f0394362863b1d0e096c11782ab852e15e2117c22f01ca1cf44128737006a1d0412d86c50be23b343828495093a12d439f842b14a508be3e080e50d8a20942a1825b0be200d41178945092a127425a82ab0f5210ac3da42ab9b3618342748777006a0aac3ac89f10bf10aae15586c50c76092c18384e70f26209c38544e78c1a13a427387a11349139e01a87b30caa294c38744958d62362c604422f81ca3a1c12d857881cb1b142f8891d0cae17cc5d6877500520c8c3db86c50c76260c412891d0be6195c3ba8bad00520c8c14e825b12d212d46cd81c1060a092c743854b0a8617c43bb87c1006a2ac424a859d102a2f3c07280b909ca0f1c044805100e223e42cd84e7045e1c7c34187448e3f214439b899f0e7508be117871e923b260c362863b104a247432f8cad1333003414e491d99ca260c743854b04b61f044cd8de90e5e26643a448b98c8a00d43da843b1b36266c672899c904b1b142f887770f8218ec56682850de31d24408878a8a871b142f88543134117c6331891d104a1aaa2a1c4b90eee07943a4425b8d8a096c56687c10a861e2c4578abb0eed096e3b0825b0a873a1c2b4872e84b7055411485431d8a096c1278b190e75150e3a4815504521b142a1865712d218ec3e38bc50be20a722a1c8af0eee3ac43e08e870a9637a43418a250de112e636286630656150c4f6891d11720a1c25d87c70972070c4e94a0f8922195c3628b71076a18ec59d89f999e610e40428b2a93e3191432a832d0eed1ede24880f48b5f079c3628b4f1152195c5968a9b1db21f1c4b48c090f6e23fc2d785e29207240c214400b9d8e1f2c3da87150f321f4c397861d0015276e5b587a893a7198c0fa8ed31991096e733870504b61cda4dec537048126b6362875e933f04cc4d6475f99fa1d7a4c4c6c50c763a1c2bc8ecd016e32ec14b80ea915f1b1433188af1dea1f1a4c1c5731d0d14be67280538d1e019474a400b8016014a295c4b718350ff61fe8bf2836714bc0d9852a930309e45a3496f807e02324b0cca912e9251e22a862e8823105c208846888831864220494388ea260a49cc9291ab208fc27c85488d8706ec014405d88b618ba02cc44f0896017402c86c2926f1f1c358493589661a7a12ec25d0389032e49a80cb0ab524d669980cb0009241e3648906864b038419245cb98aa09021c9c5cb07251296252830d0d2d24c624e87009223158443e48ff8d96) (ReplayFast.packedGroup 6 0x113c20b822f07120e0c1c58b0b002636142b08769046610cc73a802f003e363c0148e5f01c108ce2b08eea845f11342178eeb0ac215b4663422788ea1e2c3a486451295088e0dd8121162210d41108383178106ee11181bb044d077e30186050c0e1e3c3c2817b0e75073633681c9801636720dec1ed0bed06ee2ff8e0f178105ee0bd816793720bd40b3417b82f6221c02682f7086e14741c187fa82f705ec21741b989ea213a0bdc43300961c24026838b07120e0c4f98b41003e1dfc5e085fb0d1a04842d9821f0d6a152c125863512d61e320b3c49b1372221c0908167044a17fc5e0816b870614920b3c9b90242126c443842d0a4a394442741058cc60b1a072c669058d03862b084ef15d22ae4777829d0282027e08e816e812b245c726404f801a027c070804f099e123c249844d0896242c4798434809f027c07086cb0da21ad40068013001610bc21986f501ca0db41c6801b003a013c5048c3f1cfe228c2268b0b1b1e1ee424e8ab9020a15a464c8813028237a40b78b890dc20b0c3bb8d0b0129041621780e506da10cc006809f071a006c61f8e7f1616363c55c80e1001600bc5da8aef11e21f7c3a486d11b1e10bc1b686cb0d6a059c14e863d0a6614bc21783790209059e36586b5135e0924193884903821f743bb8595148a2e1a072c00d013e10cc217837901c21b2c36886b50016112c2278153096612dc00d80b9005232bc5f980e50c7a146414282371d8e18043ef87dd19ca1f0417e87d30cce014a072c03919ca1ad431a80e518ca1d2438a877703ca1efc3c540e58dea15e456884510baa3b8c16187dd1bd23822070c00d01c2112c22784b701ca02dc6578e9881cb038422584b7096600a466d844f0c6e152c31d809f001a002c56e8285047615e4072848f0926124467287b91b3a054c21a837917e62b442ea8a4b00ca1de20a9cc27187e3a02072c00d085e10cc64684e51b061b4a070c63b0c6e027c0068b0701c22b74142852b0af232341d483a70a7232ec0148abf0892092419380e5177210ba072c49108c9038631d824b0c6e152c04f800d01c20de41b6842d134e35fc5da801b1b060fdc2b48533164a0d4c34680e5020b25042cf40e58e5e1f043a487c50bd5038631d824b0c6e027c006800b198e2ec42178a2f0ad20ea429a8533074e123c6548491187e0a741f18e7f005e30b4226860100521344335817b0b2a167439787c10e921f142ae409f801a002c04f86370c7621ac4548291091e32a42488579016e269c29983a70a7210d45e08e13043618044a988da816f112c22784b7195e395c1c68434813f2c240068013013e112c22784b3096e133c6948029086632bc13d81ed118202dc2bc814b0bce1d5c2738548816f04fc69881bb02d6046c088801f0702356204fc6cb0d6a2d3c006800b01c2230431e88670496039405b8105091e054c0b38bdf013d059e00588c10d961d846ee86b5169e1f7434887de82a71d843bb82a7196a2a7a082c42f1afe10ca072c0e10c7a16f41d48bc101ca10bc219838d0436384c1fb80e78f36256a072c5bd1782219c31e824b11821b2c35a8b09169e0034005847508fa133c2478ca90f7211341c68051019610d410c821b1c2632c441b89bf057a1ddc15388db0cd604b40dc859d0fbe03943c28f0b0f1d0396072875b15521d92072c61b046503863658b09001a004c005863501c234a421a8bb1085e113465480cb01ce14ac08285790d3e14cc1d3853911a600a40728e13064e236a082c1ed1d1a382c09f813b1c21039e5d88b09089a032c0288ca90d96002c31a86b5169e004c6588025004626fc1ba80e50af21c541d68f070236001c3bb815302d607343b080e70fca1e4412b8a6a81cf1e2c12b810881cb32a4365800b074e14e45e08e130c020af446d40e18a961b2c5a7800d00160de44d3836d003a123c1fb83ff178210cc5e68e1301c212cc25b844906ea0eb442d86010ad214e40ef80e5007a10746f481050a121f02072c3370ffa19aa070cb09169e113473e84dc816f002c32087b909560eea03cc643100d01be6ce8d5080170034362806f1d0e15bc2b6886100162d3c24b807913d2021e25a844b1dae32ea03cc00b00f201bc24b8e870ade15b42a586c50c7621841a680e1010e1ac42e080b70896113420c8306816f1e9c2cb872f0f321f2c2fa8760810f1b14037800b092e218425a8b4f1d0e15bc4f440798cbe32b2005c06f1d0e15b4362886100160cb41ab83d50cbe06142788d8b1b961f1c604400b80de3a1c2b686c510c2002c25a8079010e12547148c24810f12d40378e870ada1b14295844b1806102c72a40798d8a32e2005c7a9006a1b1403788611d0e15b42b7800a80df1b1401a87c101ca096c0378087169e3b64454863b0522039c75888af0bba176c32287770f8e302435786571bd2059c05b8127003a01e421482d282cf1b1407280e70bba1f1c0438ed900de2d3c2ed8c090d5e195c45787771152096c4f7407980f21d82093c01f1952136c1fb842e80f318241258677059a1e0c3c087090e4610ac02a86210efe115c03c40e7810e1b1431d82911d0e01bc2bc408781ce1b14043863b1d0e0394351865f00de212c2bc8e29052e303c4c440e78d8a021c31d8e8701ca1a8c2fe806f0bba176c29b8569197600a442f80df01c20a72043c06f01ca)) (q (ReplayFast.packedGroup 6 0x44471b470583da2602147c28f1a0d1c0e1958f1911311bfe01380231df91be63ee860b0e9119fe33f8ea5102904a60948d1500251bde00b8ad48dd713e4375415985de02fc0ac868d0bfa126406d46f1861621da0ddc04b051e047c0dd46dd889a34dc485409f8346027a363c13d0e35088e025827904451b1613b88528d8732ac6e046ad8276382a355c11f0ae22b1a20ecc710a4910260b3841c8067034c019435d88fa1aac1f28409004a136c26e835d19191aae23e8ce682db009c13e8d4f1195043e08781d702d91aa608884a48d471c4422c87a28cf301fc21a422d8cd20e0c1168d628ca312b4234840909b9190630b8c61048906260c48b8485d30ba417388ee847719a411d46218e7e10ac3a0461d8e4a39ac38e460d8f5a305439f45f98f5212843da45f7848a234412045f599523bfa1b5c3fb164905962cb87b508ae05920aec56b09ee05720dbc0cb089d065e0db8196838b1cbc0e287c0831f13145de408b898a063a038c0e9178217f414580710646022c58e821306d501c62fe88f516d201c22f9c0d5099513165e0804b09890dae2fe86c916d20dac361836489bf1b2425a84de8bd7048423285248bd31b04594849117fe3ae42178a83167a0be22ecc27d199d175625a87008a9312d42268549059e17740a086fe8b9315ac1d080588b8f389c19085fd137a1ac20d0c6c9034116ce25986d48b5f328c1c481b90869167e3e88ac6811b012c6178ebd001e0a3c06f8bc103da01c4046456787121fe22aec1ed0286351413b8d4318aa1d5c1104557804600941018a608aa7327c513435986b205cc0ba813d19b115265388cf68a871d2444e87988a6b0e2451745338bb62eb2296c6c9010d148e0b3843707160e0c5a087fa8a3f06e421b45198372148a289c00f052a03a43f58bed01a603444b081d712650f160ce840483e703a413e85710fd6003c4fe8c5300b60f1400f80b901762fd4014842514da07ca284c4171a9d141e13b857110a51416364832116ea24da275c1ed1d79139e32c876a89c7138455f41bd83da0bbc6df40f183da312a056c1ef123206f4610888f01e2053c4748e7f004e06fc10182c30cd202b400244e186fa10ba26cc3a704b513460288862899b03a44a744c586fa10d225dca651c4112e60f68be8876b13f41f083b511bd129614486f68947007c65488a08227044c08e8a4e89370f845ec449789e2385a24ac6c918b2125223cc4b50d92131423c44958cbe1b241918b691ca511e632f86c918ba2da40144477817a103c27043238d5a1aac19187c688cb10b411144518e02218c06980688883147c76485ba883b1a345e48413809a221a1fec66908fa027473c43d5834a2c7a1e4c65b0c5611c46dd823a85330a6434943c78e2a3a4c3c542998d2a0a646e343c5884e0e1c1e843bf8ace2c4a1ddc433085e012440a892c876b391c244437b8096088a1bac4f712810d5e01f84328453124434686db085e02e41e18b25010a1392108cb9d0f51080e62282be839b009c01184ca826f1a3c114873b0e7e1d0429686b9112504c6368888282132ab44c340ed8aa63512073ce13044103862ff84fb09f2384c438407988660ff421a403b915a00be43187010eae00862678432802f0bf400b82030fb9005e010801710fa1e2a00bc00d1c9600842e080170e9218f401787a918fe1fcc5e08b09009e2a4c27783c511de0ea447687e31d92240c21680e71c2500be3478341002e1d2401088c1122e1d8435c859700aa173472580210c7a005c3a486e9042200bc19a89e2805f008400b874911821d8431e824b02121dda00bc59704c60b5430586b906821f4c2e4868f00ca392c29480210c7a00bc0aa82850ec2245c60a8b27007603b409b8079041a005a017c3410042392c31e80e102621ed42cb82d504021ae400685c1053a073454984ef12da0e3c0a4802f0c221ea43cc834f88ae11021a6c9e30dd20cd627c84fb1c25080e4b38021866a00844e082fd0f6a392c2b387990ac21f042cb86cb009e1ea4250845710461d8410188a90e910cde365863b0922197459d8b7113f2235a19ac2fd004227043da842b1c96159c2b08307809e1ea2044c03f01110b5e275868280430c1c2b08e630fa61f7401083070ac215a42a587c10e5e141421e40218fba1e2c183856100161f043e98d9d1bd219143da87df0b92002c03287df0c12263c16b847908ee008436e432d8c321df2183ce4b05fb002c3ef42d3979a18f2166c8d314c50a4633281f5147a0a42155c7e71b5a188c3f042918cca20b456c89e50c5616ac2388b4d0052370c4be425b8896113c25b8e5684af1584547423b847637d42368471082600a211dc09d105508de2af8dcc8467353c0148ce3027e382a117c56b1209076602f852b0daa2d6c53b41a1864209fc074883106ca068468d81d916c609042fe895c8043129401085c7094507363e08203039a1f72101cadd0f16003436588d70c76197414288110eed07363e987c115ba073437c41318f160b54100800d0cd22ec423e86e9040604c437a872f0ec2358c68a8e35143d080e334859704c608040068bb108fa1ba409880390dea1d841018d63131a042c27887c0844f1bd463140e180161ddc0f2860b04021e2c2cb824b039a01943ef82090d8e0a143b0865100ea243a017c02f044e2b0c712402f889a) (ReplayFast.packedGroup 6 0x5ae279816a8ceb0b640f7822504420a24092464381860d9a30bc2751ba11386057855a872713841c9411d8ae204722dfc4e11c290eee1dd803e8adf07d4101853189360b1a077c72b03c603ba28cc3170b7d0c8e3648bc516d2146419142098d9217f41048bc516d214662ed802889bf1c044318433096e32ba260c04b1a4e0bac14742619112385210ec21d0865037606e8260891b1ad449b44878ae23c32231c49b057d00c632e86c10ed617c401886af0bba1f1a11fc23f18a910562cc859314f6105462843c989ea20a21d7c01b09190e560698926872710bc21983851ced054633383fd02a22f6431580e5169a061c014423b81b2121c11d8bd9079106ce274850d036604d210dc63d198e10d410d85188477121c11d868111bd062e5618433085e00fc02486ef071613d40c5439189ee00f21a7c24b1a2239ec137c26f13cd0a165cd82c284cf03a426f4001800208a2104c5fd0645081e4758886823b047456341858f1600063e582670016061400082850412081c3b04209830a002c3ef861704ce1ae430582090eee0e4c00580010fbe185c13386b90c1608243bb8185050a199c0fa8a3d114a0e443d483af146a1e642bc87b5072a30441a7871487230e443ef43af83ea199c100866d0b56250c219803f1cea318c194802901d63b521c9c667114a07d451e800b0fbe185c35c82010cda12741c889430866231c6314391805a250c219428580161f7c30b86b90c1608243bb86670402013c64488a5050a07d42958d13147a00a426086750b561bd42198b071dd50a1635c86430ec231ac0f186f084cf002c3ef86b90c86099c68a85310ec1099e00587df0c2e061400086b90f32013c3d4839504ce1d84142863d07221ed42fc842b0c7e07d44498305001a1c545fd845715d90e4623e8bb10dd20a44186caef075d099e027800b040f081c23e888c840f1f7c35c86430bf223520c2c00100161f7c522883e812b0e7c00587df1c9a01f418585f90ec234540274001800202542b7818509e22a9204ac00b000238d46ee87df0d72190c04a40018d961f2c00587df0d72182c30b82090eee080461b874305aa00343e9826700020c344bf400189da1cbc30b8433158a00e43cc8ec7040e118c1c9839100011d0e00589430fbd08b623e8bb10cd208b45618c470c551b2e00587df128622343b04699962e320455c8ee51dda0b0a2b9cc5f14e10d066138bb484531f743658229001a15cc1a08491085e10cc123caa707ee091a2b9c7dd066e1f74114878b0ae6013c56e89670ac21a62383c00b0fbe21bc2254699801a124438d45738fba27043da857308561ea22b9c7dd04521ddc3c58573169e002c00687df15fe1a643a187110f463a843ad46998016272c4e087b51742005c3ef864f001a24443d484a118f21c1c3aa89090eb915ce281800b13821ed45d087df0eee013c56e89cb002e1ea4250864f0ea61a622b6c8930e7d08a600687dd12ce15cc39787dd0e8a2f4473289670ada1b2c31d88ff0f821f2c3a488510b3a08a23a9c30f0ec11d1647f800b12ce15cc3a28ba10f96152c72e87de8e8b002c47f86cb0c76259c2b9829d03ce1ddc3e58ddd10a919065398640831304ec0c445158a2a180206ac0d511551d0600b86328d7734fc43e440b961209ec477840b07062c82328c117041e0674495462387c6165230fc4e916a917ce56583648b4b13cc4ac4235952e13bc2b08234893702bc065422b872a1114115850c88231e2c12c876084771964243893b01322cdc24d823a839b371474140e38092038a0d6c27d012e050c6aa40c9892202e40d488bb003d023e0d686230b4a0324047883d1c4103265ff84911b121a2c346865d0d9e1ddc3ef87a901431e2c67687b4811f1244217808f102a012440f408f86fa0ffc050867b035a16945ff860f0c46271440f85b91d7200fc0d181a7033a032404787771c42152c3a487e90fbe0824086c00f1101023e01f84910cda188c66f8bd919d6043410184ad0822194423480831dd2023c1e740c997fe0f0c21283b90c4638843f484fb1dc102860d685a517fe1244311892515621a242fd842f01920f0c21283b91dc20282064c81f09ca136c06481cd0052020c6d38a6c8b4b124435a8ab10d1a27143118bff09221ad4346842f07fe249400f89e10346207c50189750b4a10342f941ad89221d0435a861f0d1a221c02488650359187e30f8491085e0e241c5886d0e8a11543d786bb0f011d163bf86bb0f3d1d06311886500c6369c3964737821636aa071c29501c50f4614186f30489098602d8260833f003c14183d1003e313c1be817302761bcc4b7417382e2067c0b943d1870a10841e84609850627f2102c10b0c12078c12782048e3710bc38d8432825315a41428b731e3604a2395c61b164d048e47381228dcf31a45ec420d83de2d9209ac6e7041a04d2394c4ef192a1482174c2e907d91c9e53b8cb08e4b21b4555472185de102238fc5fb0ada328a38ec87d053901be347806f093a3a1238dccef16150506540813d02822bd40148c8108991c4e01483270dea1c4c73a80b903060b0a389c5fd02a6242c45883ac8bef09ec0908be083ef07dc2fb440b957e35645c043cd87120f341e8840b1802328a2cfcccd161514d624e863e898f15c45628535110e167a24bc4c7190d010e02184968e1f))) (q (q (ReplayFast.packedGroup 6 0x20542198039184e035c15486b50fba199c45280b70002002c3ef89cb0166279424e8c1281af199c51e81ef184e015c31d863716a602142bc85d31ab501e603682bb007a199c03c406d80ae00f4072806d0b0a0b0c0d48bcf085e0e0463a406d8cce00f402b80e5147a01b406b8435070206dc00f40d78cce00f402b80e500da28f40f780bb8072309c3338a3d016e0ed4059c1ef00021d8405980bb049a1d2205dc0b300161f7c154822903de00043b08c17026d02ce154822903de078400087610e76182c0c28857046a1c8c3c2824f125d01b6333803d00ae039427e88a5016e1704000801b15e202e405d804901660b0c0a8868b00da061c3da87dd0c8e28bc1be800b0fbe272c066802901ae1274214887f09c9033620d840f09b902de02b803d0cce000445280cd016e002407240b7945e006400d837d07060db475180b681cb199c11d40cd81ca199c4528057007a033400f8e990302064c11dcbd9127a25020c9c0cd003e0e04654842e8303199c0168a3d09fa0f5c51840cd81ca199c452803d0302064c2178433019a06de2ff8bd906de391a0c9c03d01ca064c3338001036e2cc42ff8bd91c8e229c1b9844f0896096c33c894c836f00f4072819305b60b9c1708667056228f41ba82908327060433382bf058617fc5ec8e47102e0dcc0db40e58cce015c01e85810b0a160c0c9860112820b0c03c8b4901ca1b9c1cc804e81cb0df4027407980322edc202405780f203945ec85ff0302199c02b859110060f5c517801e80af03945ec805706da08ec217405780f2161c0728bd90bfe199c5488c6906fa0cdc02b41618c1a1e02072c03d14d201e40c08667147a18044b880e5058208ec70a842f07262fcc19b8a0902c21b446c1423b80f20604654416186a60d6c31d40e580f206046548667007a29a451e807f805a10ca03cc03d14d2199c03c807f0bfe35d45ec407f8cce28f431580e480f300f4534866700f201fc066ca3d005a0b1a03fc07f0cce17fc5ec859b06de10ba03fc0790f6a00f433380010ec211d45db807f003e03340d4881516920afc16187dd0bfe07bc06586f50016154c154844f0fbe367419e8161068d033653486671192164c5ef8cf319f217fc27e802d18c501e6219807900ff10041f9859480f300f43338433176e01e457e8cf9057e01fc5ec40798cce01e44a08ba900ff28a421a4079807a199c00f88390bfe13dc68b8290807b199c000803d056e0ae40668a3d044e18ac016800900f20a1c219807f0672205424c84bd0c4501fe000807900fe01e40008667007a0ae415b8a3d044e18ac0168009019a0a1c30084f7055e08ec2ca8cc3003e069c112829084770f8c5d983f3086d01e6333803d056e089c3008a3d12e234cc01682af060a00043b085191c9201e43a4823b0f5101e64718078847726442cb42278cce229203fc00b097900f633388a5007a199c000823b055a28f427e82b5044e26fc143859b06de0dcc2178a2f086a112c2278153099e01fc31d4227866e199c1568a3d056a13f411d82270f6a00043ee86470696166c2e08287065e07243ef89cb05310d2e3ee82ad047600f4113830506de0f746eb87df085e11d40e483478f6a15b419ec64712961e2a156c33705590ce635f80d8855b08ec4a084f7007a0a4610887dc84770a4411d834b068e18ea148c5190cce28f427e83dd056a166c420840f0da2247a11dc0010ec2146401e866717b20b140c08d27060a39fc01f823b081a32a46f3423b889a1d2438a89910f5100f633381ef147a00f416c888b1c9100f633381ef147a0004452803d12e6222c01b80d104760a1c1488181055a2e8a148c667067216546618bde850f2fc45be423b8cce163c19c8bdf07e60fc421b42278cce000401a83fd04760cf411381c106722f7c1ec87ba8477199c28c8eb707be1214244847319f2060442082c50bfe37ea113c667114a08ec3ee847d08e20f844a084f7042306143a440018002084423e8290842300044e081f50cd20844140828704f6115c11386e888af084413d8001050e19a41fe83270052115c37a86e888af11f45a64211800227041088a0d1cc618f2108c00103ea19a43008bb11e0a18f20fec019015e12ba05ec0bd060500060058000820b198c07c89eb09360412094c8570251000600082288257354c74540ad83ea199c51e88a51ab10256157803680031ed400080950f822b7433681c919321f7c2b088c103fa005c0568065042102b62b088c11932184411a8c1109de07d429589350b7a16b40958713135e349c12486511ab1025656e8185012a1d2413d80ad1952293c08c8d3917c502b60fa801d0bed02563e0800195ba19b43da87df0c9a140c000866708ae02b468a804f03921e2c4e48094815b00043da8add0cce115c0c285030cda1f7c0e487490e8223043d485790a5617d464482e100520c9c05644578a0617ec56e866d0fbe072403e87410f5101f61df804e8003140c3da87df0c9a2bfc35c868108ae0004166874910d2201a000caff15ba00043a48681139219b457f84570fbe1ae42fc807d0a06396a22bc7df0f6a345464c87990bf21ea42cb842b08ae264a340caff0a0614ac56e800d009e345464480110052134c19380010e92308442d81bf0add148e4dc839287770eec219451d886e148c1c5851d13e5147e0b3838b0a3d) (ReplayFast.packedGroup 6 0x3400587df15ba36dc00587df001a1b4401d83b300021ddc31d8a8515ba092c663876113422c2c1878ada807b1ed401d800d007a002c3ef80430e7e188415484a10d99010e00587df00021ddc0f2800d150a2b7431d876104960a5c18789a90c3900ee3cc800d15f6003401d828100020a343b082970eee08a43a4872f05a208143e0403d8da2003201dcd01001900ce5e089d9073200cc22740178cb22082006c2290cda072400087770452192400587df001a005c01e803b1c6a3b043b082a71342094443b80428077003400b803d00021ddc114864900161f7c037812916ee215c2b48761054e092c31b861b0086013c1d0803b0b821c1a021c2290002142c336800b0fbe1ddc3c0873f0e1a058448a8075068900f644e81f9060d005e0068001002e22740fc803d0dd211f45d8830d073d00f60008777001602843ef4017801a002c3ef8001002e01bc09482a70b9a215c374847d073e1bd450f86651cf2057200bc00d00161f7c0008e35054e173471a876100021ddc114864900161f7c23e811300861bda006c2290cda002c3ef8001007a0034000877700161f7c3c5830900fe01f403680170ec101b62cb800b0fbe1864000891b0eed005e4608d3f0b99003603f806d00ca005c3da800d0f51019600082290cda002c3ef803d80ca1d1a00bc45d00fe01b400b803d0f51005e000877700161f7c3c5830900da08a432487610c361ea400b86f6801b34fc31e8bb1071611f456186e9000200342558ae301f60d7201ec00d045219b40058001161207b4460827b11de107c00e86010da600f4335407f80da013c114866d00161f7c000800d0f161d9c3d4807f00a609ec4608579059a026c3da82d30cca16d204dc0010eee002c67687de80db01b43c5807d8b2e09b4397406d80fa01b400087770452192400587df0136287431e878b0612019434a8e4d0d2e170424e81390bf2112c22689d91b7a0e6431c842f09fe32a4247811502fe2f6c448409b80021ddc03e827b0ec207ac00582a7052608a432487df10ee01fe00083c70eed01f603682290cda002c3ef80010a5d01be108822880db08a426b86110421005e114866d00161f7c027800d09e2005c58488ef003a1b4c01e875109861584585871b00de18d4232403d961223bc09084f10a5609ec0f688c112f22ba41f58ec3081617ac0bf810309ba051457a401780021ddc00587df015208a2004c30f10ed000601e8009045206143688739001200f403680010402005c4f4406d807a08a400482a9030900f601e843d0f15015e0798198807b00f400582290d721f7a01ec2fd00021d8418580090002005c6cd803d0c8a393200bc01700ae0cdc0e44057802e002401e80010ec2002c11487df1bba1a4200bc057007a005c036800900021d8443e854b0f961cbc30f87c080db015c0048cd10fba013c1d98e1b030a150a02bc00d00ae0e0c21a8a2f001200f43228001184e079c2d287df00da32c424e8b4f03920642036c057070600242798a2f086a309c4bd871f04362b0c6c7802512f61c7c0f780c501a632a465d86351641015e004800100ae311c38f806d13aa04bc1af8069004a034c1d6844a80db015c623871f001200040068cc71616167c034405780ae39fc219849300ae39fc74c801f17ae015c73f8435059e2f64000806d00fa152c3bd8663001200043ef803d0ec21f2c39781331b4101f638e863c80db002466881310521015e004844d089e105c1d68ab7005f0e246944009800200bc02b806d0b3a01fc04d84ef0c22158412b852107160e0c47380b301760b0c004820f0bc2295c219400980fe00bc02b806d0b3a026c27785610a42239c000861104ae0e0c05980bb058618dc03e8009016d02ee54089bf1dc902de065802d00421132059c4ef0e52151437f814c813701b401e809a80ff00f4036807f01372914114407f80da167402b84ef0ac2095c290838b07aa069467c8cf3017a10ca03ec057005e19a411a406d80ae00bc01e800100fa13bc036804f143a077429e829c80fb000402b802f00fa24444cc8ae880fb00f402b802f00fa01b6036854b00f31cbc3e9874905ae1f02036c06d00021d8400587df0c3600f400b86450c6e21f4059406d866e002c01e866908fa2ec41168a971b722d642da84ad09f20db40ab8ee080af07bc02b834d0f69015e000876100161f7c30d8b4f03ce072401e86451d5a117424e80010ec2002c3ef861b03ce2d3c0e4803d002e00bc47e80110c8a0a6434a84d309b2113434f844b060a2c240278b1711de13bc2b082e1057a1a62017c8850ad20cdc02b863700da00bc1df406d8ad2215c01e80010026013c26c84ef02822a9410a809f0b75015e2b48637000200f432286b500161f7c4e58017053200f4116809a807b015c01e8667114a01b403c8bd9128200b427b858b057e01fc19b8ca905b620e4148407f8cce2294036807900fd02ce35a829880f301b401e8667147a13f415d80790b320dbc0598bb70dad02ce0368667147a0aec27e80790b320dbc0f780bb086901e60368667147a0ac415d81ef007a167403c8bb7080220545a4801f19ca068c05980b70dd21b443218004816f1f7423a81c90016035a059c03d00da199c51e82bb00f22edc0f780b70072309c2168bb10165035e4c787de80f310bc3338a3d03de0e041be838300f2)) (q (ReplayFast.packedGroup 6 0x37a2136c9790e9103363a481ed142501960af8064805f35bc066802e84ab29c40338d92819b17f452689b1005203a43648b1d0a0902ee3f880bb04aa033212dc4fb0292172a035c60f00d507e60fc85de805709d401540c9819233fa038c6c900e106fe11c81be80630cac018425788ba132a128c45d0cd5000e22e8002849f11742ad400588ba0012126c45d07cd091e22e83e2847f11741f440a588ba029211ec4710f6908ee23487b4846b11b43da42338c561ed204cc0990f69027604e87b4845f122c3da422d89621ed2115c4ad0f6908a625587b48437120c3da421989021ed210bc47f0f69084623e87b4841f0f7c3da420587a61ed2101c65b0f6907f633487b483f719943da406b8a9e01aa0fcc4fb0bc900ae0f6802a83e310b412340c981922ffa0f3c35506b1078607c8d9880671314019407183da01c20efc6c90b8d077613e823283a7006c2a841cd9a0a20220e4c5730d4d071e6828a4882cf059c28e41bf847a08fa0dbcabf07a1024e55f8092835b0c642ab4199803a30720c9c31d18f906260fd818880e713bc03940ed8ad603b20c8c56b0359061e30d889e830b197c24a418383ea080a0c0c6c90649038627780e082e709dc5d241658aca22ca0b0c31703a5057e27b8bc682af1a8c04d4151882202da0a7c4991141053627a81f0828313ec4ca41298252044a09cc4ef0b4104de32f85a2812f003c04b40d599a6035409b40978ad6050c04b822f02e62e244e7413780be0a0c122400180020732098c001108904be00089e0825300041f74123800220f2031c00100c5011600080448227000471941058002378a080c0011bd903fe0008dee81fb00046f540fb80020a7a07cc0011c6103de0008dc881e7000467d40e580020a8a06bc001054903360008730819700043c640bd80020a8205dc0010ec502de00087da816700043d540b180021d2a057c0010e2d02a6000857a814300042ba409b80021f0a040c0010af901fe000857680fb00043f440779c263854580843480df1af4779406b8856251c22a822a806b0004688876314be1e32017c7c71c4d0086010832b03ea198c01a802f004601ac1248077037e052c15f82c7124202bc002406b805e009c1958663006a15bc0e18d1d096a00043ed802f006a198c013832b0ade070c68e806b099e06fc620806f04f22132037c02f006a198c013832b0ade070c68e806b0d92133c0fa806f16f2244a037c0010cc600bc0108035004e0cac2b7806b037e310412586b51c3a2114710406b8046009c19581f50cc600d45c88cc9038615ba017c1f5006a0cac017866300d601bc080860080eb000451f406b92020204231402f80420cac0fa8663006a0924017814302762404067892103fa0012017c1f506560924331860101fa053c29d809a80430cac0fa866300d6092401089eb164606fc01787cd029d00be000806b03ea0cac1248663004227ac59181bf13ea015c44c824304961f740a18bfb05062b7c06785271c6601b43ed802908361064229838900c6226a010c1f5065601ac1248663004203e40df82b3120100860fa832b00d6090c1248663004206a42dd83ff005e271c0a1807500fa23da017c0010cc607d419582c7019e00bc010859d05921f740ca860100fe38cc339407f8cc607d4010832b015201ac121824917ee0d5468c807f0142274a054c50f0c0100be0008021035216ec1ff8a5503ea0cac03582430fba36a410c8436804301ac010802f00eb07d419582490cc614dc0a5806c805f000403581f5065600845fd8663058e092401a80cf0af601d40a78027038e33240178d1c804300040fa832b0cc60b1c057806b0486092c12487dd004220640a1827705062b7c067830300da38cc014841b0832114c08e80630002226c3ed402183ea0cac33182c7015e01ac1248035014202a40678075000a3144664802d00423472054c1f5065601ac3318243138e13bc03e852081430cac0fa8663006a00940138075029e176c2778ef11a3901fe0fa832b0cc60b1c1248035014201d403f80271636053a050c1f50cc6033c4c2882e80ff07d4195824918a212d468e407d842e048a035c32b03ea198c01a806b0a620afa035c1f5006a198c195806b0102070c5c881bf00fe0b044db8c411a3a05e426784b500fa34c46318b1080fb01f4000802319223854152407f80d600d403f40819202063400c80ca80d70cac0fa8663006a01bc0c1806a80df363403a406b8cc61dc433187c71c4e34740be81f5006a0cac0828c4100d6016c040806f005101ae33187c71c4e1b8468e80f302fa028471485d700d5028600081f5006a0cac0828c41054a001c69185db130a110c2b28703075605bc05e83c10729026e3e38d1c80ff34cc06580b1158501f656186f280eb0afc27082c680df033405e80ff0ab62262036c7c70d6501963e38a0480871b6437d403d800212746f7815f11b900ee0008435044208941b880f702360b3c6ac82a2801b00040ef878c8017002c70f873a801709944668708800300345a7800d0016000435a8a85007a00ec1d9887d1762270c31d400b801a010c01d800b15ba1f7c3d481650ec10006000800d110a0192027c5f306d1010e01e803b0766013a01ec00112220032000c03d000200ec1d9800d0d760aa450f403d800200ec1d9800d0d7611ac43e4001807a) (ReplayFast.packedGroup 6 0x2abc11a4007809a0034003814f003e02dc2488865085e16fc1be81150fbe2f0410f81f9014e193407d813f0a562ff46448029028a05dc081892b00761a2c0d181cb047200f4226413f816e003424887df0c1e137c1538e4c81f719740be8cdf035a093a053c491085e053c00f82030452009c1118cdf04762c5c4718996812708fc1e5824c80af05343d44007892202dc00380270c1e058c3ef40278406029c049842e800f124402680b7027e197445f80fb004e001c02b81310c61088e0be8cdf035a060c690824f084a0a1a003c13f016e197424888bf01f600342df804d000e128a013c1570c0a023a003c007178204540be81ad14c2009c4e6807d02f7207c318400d89222ffc111817b0cba003438280b70db60134295842f01d61714169c4dd093a1f7c168c60f0c7d088e006870500c602dc09f86310a96048c362827882c7058c3c5417b801a07b43458515085d058e3d484a104450036006816317d6018c2fe85fb016e04fc168840901ca19ec0bd42d1801a2fac0b3c063016e04fc091863082c7003405b813f0d1603ec0918eb900c618c20a6c64d0942342a07dc41302cd003600680b7027e2fac07d81230ec220cc31886050e22116c3ca40fb885e1b6c02681b9158623bc443864b07162f0409080fb043e1b4c0b18951029a1c9a0bdc04d1726192a006c0b7027e00340bd87850ab21dfa10cc04b18d907de584893a83b72d0417285b10716147c20e843680af19745ff81ed04ee0b4c6f9811104420ac453c8057000a08620dfca4304c105d651e888b044900ee43183350075029638582710efd00de00d81ed0e1e10dc1c08d591bb200dc71680a482e307b44e78b39066a15ac0df413f9d720b74248821d03ee006c00e824b05a202dc13784a300260b740f68b8d11de004c050817502e204fc0ed42dd816e0b4438282d78f1609c438a41f7816e0b440f6824b16821c14110821f009a007c08d826e82eb004c0508174827704ec0fb42d385ea2ff2140c261003d0866026821904060b946d982810d120ac400f83f5070234a411d42d19d7200d205dc0bb08ce032a0cec19d10d90b3621986f5047a08d41f88d28858b195c40e42c18b720aea15ec7010d3a177426442bb803e26e421980b90d150ae67718e3c856f1b5456785091001067624c819c856b0df437542b3841a0b64161824f03f9027e02681390aca25941c58383003e384c09e809e85632f046818e1281cf17fc27f84fd01cd0abe27d8976805b121c01640d181c617242b5800f01d203443f541e78d9e30ec34681d7137103465f680d301a2277c00f851303ce338a156caf50c290aa607486b5055204020a3c0e90b6a1b3c15185b907f6051a154c2a313721b3c0a381d307f6007a152c5dd03fd0a8e0eb81a918750a8647d80b680b315941d48058841f083c115823a85333a8c477426985b60b74477419d885e03a43678d82828f1b3c4dc84e4823b09a4397402d90ca2b142b88ca315d60f242fd85ff09e600b4654811d033a06a42ce82c50542184414c8146854315c41c486ab0fee17fc0dc84370fde295214fc26b0e2902ce059826b0e190a762b88611001e0f3214cc195053215c41e486b50202044c3e587d302d22b142768ca315d611d465485fb0bfe13cc0dc81d7023a00b437c87490b3a06740d487ed058a1ddc4aa87ad16ae1d9214cc4c70ae2328c57583c909e639fc226849d053221cc3ef4299832a1a3c72580ff02021a4a14bc6a11dc6325a0a6ce13161205340bb88ee8527179c56b824285230d5c031421b842e086c00f428d800a34ca116c005005902760fe809d045a08d2143c22b09b90a0610c88be84fb0dcc570426d892234e439240e58442089408f80e4846f13d44d5422f89de15944fb422395ce1dda0e4c203014d015e0118057035904de10186870d0a08bc43640cd8bfa1a12053c23b1cd208f2049caaf132e0bec11a406f89f613e401f406789f63912020c0410cae197c6f440418b3a1d24020881d1bd212d409b404180821d2453880670fba1b540338de9073a01f405b87150f1609c403740678b3a2072020c74903da033413685fb0cae198c020828103921a6c6f4847b050215cc0f6893500ce185c6b48b99029a046469a802880cf0a0405380451a8a15cc0a5802900ce21d4229853904fa02da020c26d0cae03343a48237016e01046f48025004e176c3098223091a024c30182868447088c03142879a8a09e46e640939a8a09e43d6879d08aa088c3144041819a09b432b8de904da17ec2ce87490126177401482870ac62cbc1bf83870a42046402042878e9208dc04985dd005210c4022826d0d3617ec6a28657016e09e41438617022618a2143c431008a17746a2859d0a6e1484695827d04ea2e5c43a427d84f20d3c089863084f31cbc2af879881271d2413685fb046e35140668657016e024c5688541005212342a58431008a18a2049c1ed012600a463d814b0bce158c12482791925024e2ce8d45016e008c218848d008a024c70087d71df5024e2b18b2f19160e6c1c3852102920106090801f0082024a11bc0b704da0ccc35283310642195c06687491bd2184c32b859d0fba09f43c587990f521af43018455046d09f609c872e84db09b413e853319090a0664285db0ae60ea449c845284fb09b413dc6c10ebd09b6066826d09de)))) (q (q (q (ReplayFast.packedGroup 6 0x93c1164097835e0d0a041c54d0b862434125864080a7014c3ef407f81763882033c54b00fa0e8427b85ac80bf01f4098804987421c040a0856b096e2bd42de844f0bde2f646998d5903862df416340438132007a01fc0430b9d001e09684428007001c00186b500920364558803f09222ca461c82f88093012401f865700061ad40038491019210e41c48b3b0f6d012600186b500922e9c003803f09222ffc59489b50ee60be2024c0b7009200fc32b80030d6a127c003874900ae01f42f4805e809300fc32b80030d6a1244003827b009203d202fc06310b101266eb85db0be100fe09780028063151c3e5402789d21954546401b889611341d38067059d002e0d6881501722ac2001c0070922000c0058bff00622ca449186c109ce26d400f85b9017202d457589b5039d002e001849100161b6c295842f003620042d9805f06da00a455f803f028a16240e0802710ca0a646c281170205009e001800b0036017c248842f10020db455f852b0b6600a436d803f028a09141258589064e1b5406a80070002009c55e80ff012e03da013c8c5010201bc772401b80161b6c248842f000614ac00386f5191a006c4328ac3071617140f88abf09ba233c24e8af50966009c03f83ad1d0220d433d80b70092020c16881ca8107152c11b827880ff13bc0a5829701ae091412084490571009e1938ce08037002c36d80030a5632340038491085e00e400d807f1912138c1be80290106000402480971216356400c80270742050427d87d51251025e431802680ff001c001800b0db614ac646801b007201fc041c0cb0162026c057877704c607941658a5c80ff048c00380011c4201263c582711c05006e36d86f5092210bc29581f500fe307c2e2837117e6137400d8af5187e242c0a983270b5622c428040178506025a005c0070006002c03f8491085e0df436d84e301fa1f7c0418049007e128c0598659002e24ec40a84ff02fe31c420a81028167002c24880fd0006001c03f819b0fbd020e0b18082810b1d2438a881f1199020e36d80070dea12441018535046901fe248842f06fa0e1436d886509c61974679868b016606fc024803f021a07dc160810501f6069c0d18425045608ec26e827d010a020c1e78e1900fd02ce217837d070a076c37a81f68017002c05b40a78a2e081a005c17d00061244053800b15861b6c0c5842f157e00fc024851b0a220e2c07988ef020605dc2c4833b01be26ca005c00700c6002c0a640a782fa124410f800302fa197409f8491000e029c17480630e921f7c72586330166053209fc4ef1319029e5d3865d0922029c1f6868b027e0264443417d800e048c00087a91c4222dc1ed410d80de2632082c65d0d160f140c1407b886e2bbc11e405784ca1e2a001c003007712440648432804f01f4710400380ae00ec03d8003092210cc217837d007e01240a7801f0cb206fc40a84ff02fe16642c981e9048e08a4380823514f6373a001c03b092201ec2198057085e0df401f8049029e0414013800303f1041600f865d17b233cc0be80fb057e08a425e83e5047501ee05b87df00ae00ec00382a10922219403d8105037e124400386db114210bc024801f06fa24ec0d2803f134623842a5807d021a04c20dfc0d90cb2228433f8cf4820b001c3a4407b820a124403d819b82c6009a03dc0070002015c15084910db62284679808f0c59015e05b803b0922001c02b8433085e012403d86591276205411189b505f2066c0df8ac309e216640f48247085208a426e8db5046906fe5778bf30b3101ee3ef803b092206fc153800700ae10bc219810503fe0e2c3b681c71c9a127449a842900f611320dfc4910076001c150821f037d015e3ef84910076015c109821f1016001c24883ed136a169c2788ac30cb21b6c15d803f02fe164c2e081cc8447124411383ba80af00ec24882130fbe087c02b8026843f1974217818b0716145c67a4213800e07fe15081bf800202f60918e20807702dc05e8007092206fc36d8ac500761bd40fc81db054e00046e987490ec201f42688e0483f32b14217837d029e04143ef864d03ee0a9c68589311c9907de32e8cf317b20b04599868a837f02f44328007037d076e37a81db01720b9c61f852283b724ec45e80190a4506fe0008167903e0eda05ec0b7092206fc0b3842f000e1b6c00980bd0b8a25446468caf09ba113c57a84b31af2076c2a582791d7607fa0edc2a11ba6181c6bb873c839723843a74167800e0a840b341bf800e00040918dd2835b27141a0416780c6053644b8748801b003421b413f846a003469440a78406124467982cd10762cf422f823c8077080c24886db04521bd411a40078076001c24886b514de029c32b8eb9058a369452d836a814f04bc003403b800e124435a81db0811001e0038b4109322fac00380a7007500f609880ed00f900ee00382f705ea128c01e803a81d71f7c1848776807b001c5a08499007a0bdc17280b7085e14ac1fb80eb05a504563bb87150ec22dbc3d4403d807a001c053cb4109320bdc360836b058900f6003803d1682196424c81be804f009c219403d800e00f417b82f5094500f600382e50eda0a9c05b860f007a39343ef403d800e2d0424c86db04260cd421786010cfa07c201dc007168212640ed8166800f12440fb8bff1d72001c36d400d847a) (ReplayFast.packedGroup 6 0x423740cb8076342a064c0010ecd031e0008100818300046f440bd800236ba05dc0010df102d60008d86814f00ec06040a380761a4a04ec0010ec9025e000878e810f000438c408580021f3a037c0010f59019e000830080cb000417f405f807619da017c7c10002005c3b387cb0a9a00bc0e8405b86562de45bd402f802e016c3a487cb0a9a183c364805f005e12d443988f5089601441c7850d116a04b42e08c290d623b9c3b0402f80be016c36480170f9624343d4881f08aa03a4017879880bf020c02d86c900be12d45b38bbf0eed017e0008083002e016c3a487cb09d215343b3890d0a8e1cbc40f810b03421d840f186830cde2032017c02f0a25016e0008017055500fe0fa8193007d005e3e0800100be1d2400b86b50ece020c03380f900b6048c3cc885908b6251c38a80650f51016e19186630eee17ec0b4860f0ad6175402d81910f521c5440f87610856015422289fb1899019e00b808300be03e4397832316ba198c3bb406581d2021a02fc0010202005e00080b50106005c3a487671c42152c091805f0076330433183230cc1017e0b4859d148a028c27b85d102be057476e80650a821f1c063839b13be091a01fcaf50895005e3ef80010ece02f400b821100be1e2c05a87490a5201bc3d480670afe00fc04e815c807f00ec307877701d6258c203832d012e00fa033c00100761f743a4805f0f160b543b38de080bf02d400b80010ece017c03780bc80bf00043b38e21010a152c02d8122802f1f043ef800101761d9c3168e21010602d43c58123002e019c0538de900be30143bb40178c1e1ea440f84a1002e304a05dc083016a00043b38e210a96048c02d808500ce16f40a088630fa639fc084405b852a038c3f5800f01a230d402d819f005102d6000876700f101d60008074816701f477940b188ee178a047c24b05422e3c08e408380021f72040c2a1023a09ac0c8814309f613e40db871480f304c4710406f84521c0201dc1950003000405b40098c9e0022000c03b0001013e2308dcc801709e47104003866a1802000c7df0002000c367849110ca10bc0e9838b016100060018ba1000201bc00186cf092202d403c800b01d209fc15b897509ca10346a782570046013a005c1310106000c36784910c1e207c36d800b085e033472583850e4a27140a9838f0f8222d43e5407980de0004041849100061b3c03c8081011e1b6c29580d9019a32245268028811f01bc03c881e81031244001800b0176018a03cc49100061b3c0594001810200040648079092210bc36d800100fa000c367808f019a053c436872501ae27142dc8153034e068c1de89a719d205ba047c0d90bfa124400182f3160901e60018ba100de000c3678079103e1ea428984550f310006037808f0c0a000424880cb17d6055a047c081011e01e4248842f06f2032c09887c10fa61cbc39b8748819712445f580ca80f31244098806f00061b3c40f87a901d211542728799084e022c392859d00f1035e001814703cd023e037876101ae0a8400186cf09220b7c3bb80d90bf610bc36d808f030e04b442e87990b8a116c4eb84e4811f000c367881f011e03a46c1886c81b3124400186cf1581035e00186cf02b103263b087d30f960ec4397406780ce048a053c54b0e9a048a040cba1000501be00186cf09220204432806f075e23bc44382f080df000c04086fd0bfa219403780b501921dbc05340c98006020436780c910ca09e43d487490f32181c08e8946810301bc0018ba10d9e124404086db0a56002c04180cd09c6053c644886d0e4a16e46a780290346064c1b1824b0389033621783af0b8a136c27284b301d223140a940838db612440018b05037a013410a8ca0801714ac36d849100062e8449a8d4f0052052c30b8d810016053c4318725138a242a005c003126a353c29580290296360430b8491085e1b6c36783af0016242c06682488103000c5d0808100de02d424887df0f821f4c3d487cb014e138c04140bb89c606446b08757086502ce0ce81470d190206040800100de02d400184910c1e1f7c3d487490942257c02880b309c6358408e81c48167000c367849100de048c42c8dcd023a09ac6b0871505520332040c06f016a000c3678491160a06f40d385f50102029e3ef87a90f3228043e5408183da000c13a81bd02b2020412d812480df124400186cf014e10bc037886507160ebc058c8870e4901be05380bb00020a840598491085e1b6c00186cf016203a403784e51b061b4c1dc83c30b5902c600082a10db6035425b8caf10c602c206ac9350e021b7205dc491085e0de40018ba106922c142fe859d042a036c05d40cb8922000c5828215085e137c1c683a7175502ee09887c10fa6181452340a780061b3c24882df014e02ec03e80cb0542000431740cb80061b3c24882df06920bbc2fe8bbd01731d8412f80b88177000c367849105be02ec053c0c90542268405387df0ec21ddc3d485ed0e29029e001826d014e1cb2064c721000502ee05a80030d9e124416f8ba1017600044d0860f0f821f4c3bb86530f5102ee00186cf09220b7c1a482ef02b217f45de8a6501731f7c3b08777061e045205ac0030d9e124416f8ba1040604dc37e8b7103523aa443681c913fd02ce03e862e8163048c31740af962e39fc0cc8a78813707b413b84be8133)) (q (ReplayFast.packedGroup 6 0x8141c28421042e100a044c0c70c0600643088079000e00642b5808917822c24251839b056a28dc01b82eb03ae16340d54089800e15ac14484f701b6299c2478385084e098401b8403027a381c1574081818e3bca03bc1311de501c60038ca90432007a034c475020101762ae800680330064041402b800e03a414586c9064200ac48340318116001a00cc603003203e4086805d005a006407c86030061017600c80f9016500e65f58006805f001c13b813a8033001c301802f00721f2c50c801900b21e6402e8714803300e4017860f005a019c03480070d920064361801d094501a63e587770ec21c5439781eb026608c46268ebf0f5100e6003802f0d92180c307807d00d21f2c3b08039011618bc40f84b508f200cc584844b024e1f4c1c7801d170601ae06d872e80b3001c025828b01d201c40488ebd002900e600386c902d21f043e587610f3201ac3d48873093e14b461680590072395c03b4069800e01f4364860303da09d41908a67005620c41b182eb0e2a128c02e879880cf159c003406380c618ba02cc007051603ca017c083005e1f7a02bc38b003a13c42d484a300ab001c3258525023e02a2017c02f0dda014e2a584610b5e001a00cc00704ea07b400c82ed1bfa3a9c508404f92f2001a021c00705160dea01dc5bf000d00de003811b022232a41404029800e09dc29581ed0326036c57a8029091e00dc225842307461ccc158402f818e01f403a401b842e2282004c201000f02dc3a4808300361a3c004804f05aa001c02b802f0a06010c29480d10176245c07787608013001c02b802f0086184402984ef01a202ec01d854b04f21b1c35087ff083238043168ec90012018a029c0530037001c02b802f00861844068801b0fbd014e0038057005e010c308803b04f21a8464b85c11085013e003878a8077001c02b803a808702dc3a48043000e015c06881168087001c02b802f01a202ec016810c8077034405d8e20802f0c84605400f85b61b8a004cca90dc9001e05b800f00121d24104808f001205a402187a90856003c19186630eee005c10486c90c1e02ec308879908aa18bc13c82a50ede1f1c3b0803b0e2a01544dd8c4d071e001a021c009001e12d4380802280772584151822e80471b2425a8935089630b4014884715ed006e05d87990c5a388422a845b0a9609e43d487150b7a1522004c74900360a8400480c7001e020408e829f01d2008c09187a901d61e6200dc01b018e02ec005800f0c22005a00dc009018e006a011c56509de282c0a186a102ca1ffc39a8a951db60db46a6802901fa02d40b6401b801e005c05d81370c590026004824b0542006c08e87488037003c2ec81d9028624d42958d4f052600a46ec8c310bfe07541d38cd7089633640b684d506c500260078017018e02ec00487150c2203ec3cc4009818e00ec3b087df0036003c00b80bb0012014c0748611126a0a6413480150a320ab400c817900460b0c12780051a660222004c7610e92003c00b829500b203a414c8009055a05843bb401b8e92003c21d860f014e1ddc02181fd0452006a021c22904220354219403b801e005c2ec80c7017618440054039818a01a2004c1e30011003e041800f018e1d243e5803900761cbc2aa871504d600bc05d8bef0c5e1e6440f8ac515d621cc249890a80771d2438a826b005e2fbc0954039801e031c3e58749007600e408e872f03421d8409987490aaa1ea4063860f017630ac317843f147606143e94039801e00ec07480bb052a00e4150802f026e00b40214039818e1ad407a8321004e241c6b7836503ae12343e380388077003c3e58749018e183c66284b505421d8401d872f026638e4615403b801e031c66282a1005e099c25a8c8307f200ea021c4610c5d00ee01686d2807302c40334027873a0082007c0bb0f961d24092800f0e9202ec01382a104d61c5401c81f3009d00e60078112804f0534007c7490f9602ec0928749022a0a8413587150252003c1ce80c100423302007c11505421d2413587150252042c3d484550f32038c074860901ba1fac00787cb0f82183c05d87df0072009c3bb842b0942014422380d700760e3c3338e7f1472001467840398fbe1d2408a826b0e2a03a4150812902161ea422a87990c1200e407180dd001e189c129824b01be0c540fe80a3093a277c67c8ce30085028e08a82a1062a1d24135871502161ea422a87990422138c06e860f0422035c01d80a3020a040c2e085b70051037e3ef87990f961f0427487490c1e02ec3bb80df03ca0e5c0d8812d026a041c1054135842205543e581b3026a0e3c6d18a39020a077400f412d894e0c444724115805e04b40748137022a00b429687de826f04b43d48455053a1e6208ac115005d04b638a845b025700b43cc412983e61e640ec84550f51049608e8546822f02ec0184115805a1184376411380fa02f2021c04319e104362308e2082170a8408e81d900ad04261948b9e81f7116c31640a783ca0c3c4c580a7036a03ea081c4fd06ad00fe01f831502060e8c6ed410583f6083a081c1f515be064c56b400180020942010c001004100ee01d812a820300ec33840ff800231da07ec001088103ee01d84a881ef000465b40f5800204a2079c001161d03ae00089d081bf00043e240d98076078206bc03b0f7903460008112819b) (ReplayFast.packedGroup 6 0x7f40088003016602bc03b8863003613e403280068067032c0004017800200ec4a48008801b07f402780b3016a13e4119800c801f09bc7104003807607f40578003016613e4119807a8013003c0688009002e00043318169007600c404b831b016230cc023804b032e060404c400f802e00240088001001e00845328ef2802b198c01d80d4801f002400b8011019200540008663007600c404b831b13ba003c05f85e1091e031200bc009018e3bcc0088032802b09bc1d24009802e034401f80170192004400080090042374a004c03f002e002406480110002059c331803b00320054027832b00b613f4121806d00c22fc201fc0170012004409787150f52116460c402789460cfa00bc0010076009a004c0090002005c01f806701a2004400080210192374a033c0010076198c30084fd01a20304048403f8076198c30081690062009405c8059012e034c28080cf0009005e000803b002e04bc013c0250146016401b40178192004400b82d71c41005e0088001007e14fc03a4009802e00246d8802701a1002635b8a4500121f7a013c1690f5210ac0088001007600940448059004e128c4ed40098002199c008803b0012180427e80c11a4e21cc58b8084802f29140648011002e207c05e40178022000400b853f1c41005e333803b003200544c680ad09fa034c12180c1012900460418011000200ec052813100ce09e2008c0170c06004406880010076029403f407b83fa021410d807a815f00ec0fe8600800f02bc00340038006001a04dc09b000d035e1598006807b00f400340d582ea001a069c0e7000d027e04f800680830394003400980120102066c29b000d032e1c88006818b098400340c19116001a05fc675000d02ee25f800681731aa400340b5866a001a059ceab000d02c61068006815312e400340a78a0e001a052cebd000d028e252800681432dfc003409d8372001a04bc87b000d024e7098006811f0c4c003408d8272001a022c045000d022e06d80068113383400340879c7e001a042c199000d02066d9800680f320e400340739c6e001a038ca07000d01be6a1800680d73514003406597be001a031c80f000d017e5f1800680b3299c00340559036001a028c965000d013613a8006809701340034047844a001a021c221000d00ee0f7800680730b8c003403185b2001a016c121000d00ae08c80068053047c00340258512001a00cc277000d005e003804b02b61c140d28d26802b001c08881888023001c4618001800e00041258011002e09bc01a80470022034400c8015008500660008011002e0054052845b0e29005600380010022005c01a826f049600940648015003204ec2df847501b1009600b80110002025c13880868033001c0f68497190a30c469882550485005e0038001002200e400381bb000e005c00080110071005e003804b1d7a005c6938433086a17f45e088a7051d005e00380310002004400c8a450192012c6938433051e11d40124011802200040198007002a022c02c40118076001c00a8001049607b400b8a6701b6004428380228023001c0f680db003a00041258a67002a00ac43a8051002e05a40148011010e0214037845908562d1425180fe8023001c014801503da005c01580db003a00041258a6710ea01440b480110f9618943d484a30856367c5a24011800e07b400b807d01b600742518010805300540148168805700ac00ac00700020054016826f0073119c0ad870501ee00e2023c11f1c7e141c75380cd02d601340098e130d5a0192016c001002a0b5c00080150062054200ac02d00020054019c71504e61cba00ac02d0002092c0198015099a001a019c00700ce063c02382eb00e100b601d8007005a351418f835103da358404d80c70002092c49a803314ce036c09d8c91003a123c25182910087048c60c8082805b00b401dc0010a7e00ce2608006805b001c0198ea70dbe0bb401680228067001c000803103da092c53380db003a123c25180a1002605cc130403189d6001a011c0071c7e06e41c5821500a9006604b825901390046301833e8017001c14484be8003020c01180f90022000430180190016001c0dd8032804b0b2402f4023800e00440008603003201cc13c8043008a18ba008c0010046048c00840238002048c0128603004601640314023800200940118018804b00040918080800300643088000802303e47794001800203e43018079000e00c40088024806300c42ea80188063001c000801100d600c407c8603007501ae3ef8001002203e400c8701093a032a01dc08d00f100c607c860302cd009600080f90c0602340b34011800203e4301801900f2001c13b856b02e238dc2ae80f70439000600c8611000e00640008011011608242ea87c1103e1d842fa801d04ba01aa008c00701da00c400880f1029207b413a8d2510ea05a4070869d142618e44bc82b51922009406981df012500ce022889a8003001c00080c70c06006430880bf00f100060448031018e00643088a450076000404780b9000e00cc001809180d210ca047c00703da09d4533860106260bac2514077800e07b46ab86008077001c04480190c22291401880c700ee023c1088b090076128c048813102f5024600382890ad604f4087408f800e114403485be80ef006430880c700ee001c0f6835101b6))) (q (q (ReplayFast.packedGroup 4 0x2604180c71de6092c0018011000200ec004800f0176299413780330015003e779824b00060044000800f04de00d401480a7010e017c0258022801f3bcc00180110002015400b8a648013000c004824b00060044000826f0052017c1c58217085d0026000824b002200ec01880550086299404e8008801700ec0058031009a0c5403180a90142003c44a85e7005634ac73f818d06c20b0c0618004802f0004026806311de003e00e802d00bd00260fe898c8007000c041400781a2374a001c001000e198c00480030d6a03e418d875e801b00c401d8025011e255a003c0c70007032400880070006003c25d8011000200c402680a1062a225461982848007001c00180c900220004007800d0975003e00380c90022003a006c03b0062018c02680a1062a22540848c330586035c1464007801203240088007001a059c00380c90022000401d802501120164013400d8022000401d801900de01ac01783291922024c0398043007200da003c0090192004400080071ba600ec01880250172022c047804301260e041d3837707e60312003c009000200ec00c8c650212359a001c0170192004400184bb0002291400480690019000e0048017000603240088001000e059c01d80b90116085c062400783fa0064006898d011e085c03240038002) (ReplayFast.packedGroup 3 0x11402a809b076d00260008029000e023402883ff00e200443088013013d00160018123018e180c00880050012059c00380030a9600041d085ad0bf60122004c0030246001c2a580010032017404080390945001600180050245001e00380530005001e03e8002800b000401d8089004a016425140038012000c000803b0f9a020c00080090016008430180050022001a005c0050012000c0088001007613c4007800b0082012c02b801f005a0052005c66300760cac005400f80ca00e402b40058006000402a80090cc60c6c0588197012e00c40b486c903020d9c055824f000a024c03c8ca9175e007a005c9dd0199)) (q (ReplayFast.packedGroup 1 0x20c0038005000600043088278800b00040988002800300240018123000a00f400380010c06004400682bd01a2059a002c603000e004400080c7000a) (ReplayFast.packedGroup 0 0x16e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  intro h56 h105 h106 h108 h112 h120 h122 h123 h181
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1269,(R u70 Z1951 70),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨Z559,Z1408,(R u112 Z2358 112),Z3199⟩,⟨(R u65 Z837 65),Z1532,Z2537,Z3868⟩,⟨Z1039,(R u106 Z1724 106),Z2727,Z4092⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1318 u122 122),Z2038,(R u57 Z3015 57)⟩,⟨(R Z627 u69 69),Z1424,Z2394,Z3246⟩,⟨Z889,Z1567,(R Z2589 u122 122),Z4034⟩,⟨(R u70 Z1097 70),Z1780,Z2761,Z4123⟩⟩,⟨⟨Z453,(R Z1370 u123 123),(R Z2191 u171 171),Z3105⟩,⟨(R u7 Z704 7),Z1477,Z2421,(R u112 Z3293 112)⟩,⟨Z931,Z1587,(R Z2641 u123 123),Z4054⟩,⟨(R u71 Z1150 71),Z1832,Z2806,(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨Z512,Z1386,Z2304,(R u121 Z3143 121)⟩,⟨(R u112 Z775 112),Z1512,(R u112 Z2485 112),Z3376⟩,⟨Z985,Z1634,Z2675,(R (R Z4073 u56 56) u120 120)⟩,⟨Z1216,Z1895,(R Z2854 u120 120),Z4165⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1293 u154 154),(R u71 Z1988 71),(R u57 Z2951 57)⟩,⟨(R Z575 u108 108),Z1412,(R u106 Z2362 106),(R Z3207 u122 122)⟩,⟨Z856,Z1538,(R Z2564 u178 178),Z4019⟩,⟨Z1048,(R u106 Z1733 106),Z2738,Z4097⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1322,(R (R Z2060 u72 72) u120 120),(R Z3073 u188 188)⟩,⟨(R u6 Z642 6),(R Z1451 u157 157),(R Z2404 u48 48),Z3257⟩,⟨(R Z896 u66 66),Z1572,Z2594,Z4041⟩,⟨(R u70 Z1103 70),Z1789,Z2785,(R (R Z4128 u56 56) u120 120)⟩⟩,⟨⟨(R u106 Z460 106),(R Z1374 u123 123),Z2214,(R u57 Z3112 57)⟩,⟨(R u71 Z721 71),Z1481,Z2427,(R u112 Z3300 112)⟩,⟨Z939,Z1616,(R Z2646 u123 123),(R (R Z4059 u56 56) u120 120)⟩,⟨(R u71 Z1156 71),(R Z1847 u108 108),Z2821,Z4153⟩⟩,⟨⟨(R Z521 u67 67),Z1390,(R Z2323 u105 105),(R u121 Z3150 121)⟩,⟨(R u112 Z784 112),Z1517,(R u57 Z2490 57),Z3390⟩,⟨Z993,Z1638,Z2682,Z4077⟩,⟨(R u57 Z1226 57),(R Z1904 u69 69),(R u57 Z2914 57),(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1298,(R u71 Z1997 71),(R u57 Z3001 57)⟩,⟨(R Z579 u108 108),Z1416,(R u112 (R u106 Z2367 106) 112),Z3220⟩,⟨Z873,Z1550,Z2570,Z4025⟩,⟨(R Z1056 u69 69),Z1749,Z2747,Z4101⟩⟩,⟨⟨(R u65 Z405 65),(R Z1346 u155 155),(R (R u106 (R Z2165 u105 105) 106) u108 108),(R Z3077 u188 188)⟩,⟨(R u70 Z668 70),Z1460,(R u112 Z2412 112),(R Z3262 u123 123)⟩,⟨Z905,Z1578,(R Z2619 u179 179),Z4045⟩,⟨(R u7 Z1127 7),(R Z1798 u67 67),Z2796,Z4134⟩⟩,⟨⟨Z474,Z1378,(R (R Z2221 u108 108) u123 123),(R u57 Z3122 57)⟩,⟨(R u71 Z729 71),Z1488,(R u112 Z2465 112),(R u112 Z3309 112)⟩,⟨(R Z949 u67 67),Z1623,Z2651,Z4063⟩,⟨Z1190,(R Z1851 u108 108),Z2843,Z4157⟩⟩,⟨⟨(R Z526 u67 67),Z1394,(R Z2327 u105 105),(R Z3179 u190 190)⟩,⟨(R u65 Z821 65),Z1522,(R u121 Z2519 121),Z3545⟩,⟨Z1001,(R u65 Z1676 65),Z2689,Z4083⟩,⟨(R u121 Z1251 121),(R u70 Z1938 70),(R u57 Z2920 57),(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1307,(R u71 Z2003 71),(R u57 Z3011 57)⟩,⟨Z616,Z1420,(R u106 Z2372 106),(R Z3237 u191 191)⟩,⟨Z880,Z1563,Z2580,Z4030⟩,⟨(R u70 Z1089 70),Z1774,Z2751,(R (R Z4109 u56 56) u120 120)⟩⟩,⟨⟨Z421,Z1354,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z676 70),Z1468,(R u112 Z2416 112),Z3268⟩,⟨Z925,Z1583,Z2630,Z4049⟩,⟨(R u71 Z1142 71),Z1826,(R Z2802 u120 120),Z4138⟩⟩,⟨⟨Z504,Z1382,Z2233,(R u121 Z3136 121)⟩,⟨Z739,Z1508,(R u112 Z2477 112),Z3328⟩,⟨(R Z973 u148 148),Z1628,Z2661,Z4068⟩,⟨(R (R Z1212 u72 72) u120 120),Z1886,Z2847,Z4161⟩⟩,⟨⟨(R Z552 u140 140),Z1404,Z2339,(R Z3184 u190 190)⟩,⟨(R u65 Z830 65),Z1528,(R u121 Z2528 121),Z3823⟩,⟨Z1032,Z1693,(R Z2696 u120 120),Z4087⟩,⟨(R u121 Z1258 121),(R u70 Z1946 70),(R (R u57 Z2929 57) u185 185),(R u121 Z1258 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1290 u154 154),Z1952,(R u57 Z2947 57)⟩,⟨Z564,Z1409,(R u112 Z2359 112),Z3200⟩,⟨Z840,Z1533,Z2541,Z4015⟩,⟨Z1041,(R u106 Z1727 106),Z2729,Z4093⟩⟩,⟨⟨(R u71 Z311 71),(R Z1319 u122 122),(R u112 Z2039 112),Z3052⟩,⟨(R Z628 u69 69),Z1426,Z2396,Z3251⟩,⟨(R Z892 u66 66),Z1569,(R Z2591 u122 122),Z4035⟩,⟨(R u70 Z1099 70),Z1783,Z2762,Z4125⟩⟩,⟨⟨(R u106 Z454 106),(R Z1371 u123 123),(R Z2193 u171 171),(R u57 Z3106 57)⟩,⟨(R u71 Z714 71),Z1478,Z2422,Z3294⟩,⟨Z933,(R Z1609 u160 160),(R Z2642 u123 123),Z4056⟩,⟨(R u71 Z1152 71),Z1837,Z2817,Z4150⟩⟩,⟨⟨Z513,Z1387,Z2305,(R u121 Z3144 121)⟩,⟨Z777,Z1513,(R u112 (R Z2486 u108 108) 112),Z3382⟩,⟨Z986,Z1635,Z2676,Z4074⟩,⟨(R u57 Z1220 57),(R Z1900 u69 69),(R Z2855 u120 120),Z4166⟩⟩⟩,⟨⟨⟨Z161,(R Z1294 u154 154),(R u71 Z1991 71),(R u57 Z2953 57)⟩,⟨(R Z576 u108 108),Z1413,Z2363,(R Z3209 u122 122)⟩,⟨Z860,Z1541,(R Z2565 u178 178),Z4020⟩,⟨(R Z1051 u69 69),(R u106 Z1736 106),Z2739,(R (R Z4098 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z396 65),Z1330,(R u57 Z2076 57),(R Z3074 u188 188)⟩,⟨(R u70 Z661 70),Z1455,(R u112 Z2409 112),(R Z3258 u123 123)⟩,⟨(R Z897 u66 66),Z1573,(R Z2615 u179 179),Z4042⟩,⟨Z1105,(R Z1794 u67 67),Z2786,Z4129⟩⟩,⟨⟨(R u106 Z463 106),Z1375,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z3116 57)⟩,⟨(R u71 Z723 71),Z1482,Z2434,(R u112 Z3302 112)⟩,⟨Z942,Z1617,Z2647,Z4060⟩,⟨Z1158,Z1848,Z2823,(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R Z522 u67 67),Z1391,(R Z2324 u105 105),Z3155⟩,⟨(R Z786 u72 72),Z1518,(R u57 Z2493 57),Z3488⟩,⟨Z998,Z1639,Z2683,Z4078⟩,⟨(R u57 Z1229 57),(R u6 Z1918 6),(R u57 Z2916 57),(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1301,(R u71 Z1999 71),(R u57 Z3002 57)⟩,⟨Z607,Z1417,(R u112 (R u106 Z2368 106) 112),(R Z3232 u191 191)⟩,⟨Z875,Z1553,Z2571,Z4026⟩,⟨(R u6 Z1069 6),Z1752,Z2748,Z4103⟩⟩,⟨⟨(R u65 Z408 65),(R Z1347 u155 155),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R Z3078 u188 188)⟩,⟨(R u70 Z670 70),Z1462,(R u112 Z2413 112),(R Z3263 u123 123)⟩,⟨Z907,Z1579,Z2623,Z4046⟩,⟨(R u7 Z1129 7),Z1799,Z2797,Z4135⟩⟩,⟨⟨Z481,Z1379,(R (R Z2222 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨(R u71 Z730 71),Z1492,(R u112 Z2469 112),(R Z3312 u120 120)⟩,⟨(R Z950 u67 67),Z1625,Z2655,Z4064⟩,⟨Z1191,Z1880,Z2844,(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨Z527,Z1395,(R Z2328 u105 105),(R Z3180 u190 190)⟩,⟨(R u65 Z824 65),Z1523,(R u121 Z2522 121),Z3696⟩,⟨Z1002,(R u65 Z1679 65),Z2693,Z4084⟩,⟨(R u121 Z1252 121),(R u70 Z1940 70),(R u57 Z2922 57),(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1309,(R u71 Z2004 71),(R u57 Z3012 57)⟩,⟨Z619,Z1421,(R u106 Z2374 106),Z3239⟩,⟨Z882,Z1564,Z2583,Z4031⟩,⟨(R u70 Z1091 70),Z1775,Z2752,Z4110⟩⟩,⟨⟨Z433,Z1356,Z2170,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z677 70),Z1471,(R u112 Z2418 112),Z3271⟩,⟨Z926,Z1584,Z2633,Z4050⟩,⟨(R u71 Z1144 71),Z1828,(R Z2803 u120 120),Z4139⟩⟩,⟨⟨Z506,Z1383,Z2243,(R u121 Z3137 121)⟩,⟨Z768,Z1509,(R u112 (R Z2482 u108 108) 112),Z3351⟩,⟨(R Z975 u148 148),Z1629,Z2662,Z4070⟩,⟨(R (R Z1213 u72 72) u120 120),Z1889,Z2849,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z554,Z1405,(R (R Z2351 u42 42) u48 48),Z3186⟩,⟨(R u65 Z832 65),Z1529,(R u121 Z2529 121),Z3825⟩,⟨Z1034,Z1720,(R Z2698 u120 120),Z4088⟩,⟨(R u121 Z1260 121),(R u70 Z1947 70),(R u121 Z2939 121),(R u121 Z1260 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1291 u154 154),(R u7 Z1976 7),(R u57 Z2948 57)⟩,⟨Z565,Z1410,(R u106 Z2360 106),(R Z3205 u122 122)⟩,⟨Z845,Z1534,(R Z2562 u178 178),Z4016⟩,⟨Z1043,(R u106 Z1730 106),Z2730,Z4095⟩⟩,⟨⟨(R u71 Z312 71),(R Z1320 u122 122),(R u112 Z2042 112),Z3071⟩,⟨(R Z630 u69 69),Z1427,Z2398,Z3252⟩,⟨(R Z894 u66 66),Z1570,(R Z2592 u122 122),Z4038⟩,⟨(R u70 Z1100 70),Z1784,Z2771,Z4126⟩⟩,⟨⟨(R u106 Z457 106),(R Z1372 u123 123),(R Z2194 u171 171),(R u57 Z3110 57)⟩,⟨(R u71 Z717 71),Z1479,Z2424,(R u112 Z3296 112)⟩,⟨Z935,(R Z1610 u160 160),(R Z2644 u123 123),Z4057⟩,⟨(R u71 Z1153 71),Z1841,Z2819,Z4151⟩⟩,⟨⟨Z516,Z1388,Z2316,(R u121 Z3148 121)⟩,⟨(R u112 Z778 112),Z1514,(R u112 (R Z2487 u108 108) 112),Z3384⟩,⟨Z990,Z1636,Z2677,Z4075⟩,⟨(R u57 Z1223 57),(R Z1901 u69 69),(R Z2856 u120 120),Z4167⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z1295 u154 154),(R u71 Z1993 71),(R u57 Z2955 57)⟩,⟨(R Z577 u108 108),Z1414,Z2365,(R Z3210 u122 122)⟩,⟨(R Z868 u2 2),Z1544,(R Z2567 u178 178),Z4022⟩,⟨(R Z1053 u69 69),(R Z1742 u66 66),Z2742,Z4099⟩⟩,⟨⟨(R u65 Z399 65),(R Z1344 u155 155),(R u106 Z2161 106),(R Z3075 u188 188)⟩,⟨(R u70 Z664 70),Z1456,(R u112 Z2410 112),(R Z3259 u123 123)⟩,⟨Z898,Z1575,(R Z2616 u179 179),Z4043⟩,⟨(R u7 Z1116 7),(R Z1795 u67 67),Z2787,Z4130⟩⟩,⟨⟨(R u106 Z466 106),Z1376,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u57 Z3117 57)⟩,⟨(R u71 Z726 71),Z1485,(R u112 Z2463 112),Z3303⟩,⟨(R Z945 u67 67),Z1619,Z2649,Z4061⟩,⟨Z1163,(R Z1849 u108 108),Z2824,Z4155⟩⟩,⟨⟨(R Z524 u67 67),Z1392,(R Z2325 u105 105),Z3158⟩,⟨(R u1 Z795 1),Z1519,(R u57 Z2499 57),Z3498⟩,⟨Z999,(R u65 Z1670 65),Z2687,Z4080⟩,⟨(R u121 Z1246 121),(R u6 Z1925 6),(R u57 Z2917 57),(R u121 Z1246 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1303,(R u71 Z2000 71),(R u57 Z3003 57)⟩,⟨Z610,Z1418,(R u112 Z2369 112),(R Z3233 u191 191)⟩,⟨Z876,Z1561,Z2573,(R (R Z4028 u56 56) u120 120)⟩,⟨(R u6 Z1077 6),Z1754,Z2749,Z4106⟩⟩,⟨⟨(R u65 Z411 65),Z1350,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3096⟩,⟨(R u70 Z673 70),Z1465,(R u112 Z2414 112),Z3264⟩,⟨(R Z919 u3 3),Z1581,Z2626,Z4047⟩,⟨(R u7 Z1130 7),(R Z1823 u164 164),(R Z2800 u120 120),(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨Z484,Z1380,Z2231,(R u57 Z3124 57)⟩,⟨(R u71 Z732 71),Z1494,(R u112 Z2471 112),Z3319⟩,⟨Z951,Z1626,Z2656,Z4065⟩,⟨Z1194,Z1883,Z2845,Z4159⟩⟩,⟨⟨Z528,Z1402,Z2329,(R Z3181 u190 190)⟩,⟨(R u65 Z826 65),Z1525,(R u121 Z2523 121),Z3746⟩,⟨Z1003,(R u65 Z1682 65),(R Z2694 u120 120),Z4085⟩,⟨(R u121 Z1255 121),(R u70 Z1941 70),(R u57 Z2926 57),(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1312,Z2005,(R u57 Z3013 57)⟩,⟨Z622,Z1422,Z2382,Z3240⟩,⟨Z884,Z1565,Z2586,Z4032⟩,⟨(R u70 Z1093 70),Z1777,Z2753,Z4111⟩⟩,⟨⟨Z450,Z1360,Z2175,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z679 70),Z1475,Z2419,Z3277⟩,⟨Z928,Z1585,Z2636,Z4051⟩,⟨(R u71 Z1146 71),Z1829,Z2804,Z4147⟩⟩,⟨⟨Z507,Z1384,Z2276,(R u121 Z3138 121)⟩,⟨Z771,Z1510,(R u112 (R Z2483 u108 108) 112),Z3372⟩,⟨Z978,Z1632,Z2663,Z4071⟩,⟨(R (R Z1214 u72 72) u120 120),Z1890,Z2850,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z555,Z1406,(R u112 (R u106 Z2356 106) 112),Z3188⟩,⟨(R u65 Z834 65),Z1530,(R u121 Z2531 121),Z3854⟩,⟨Z1035,(R u106 Z1721 106),(R Z2699 u120 120),Z4089⟩,⟨(R u121 Z1261 121),(R u70 Z1949 70),(R u121 Z2941 121),(R u121 Z1261 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1292 u154 154),(R u7 Z1978 7),(R u57 Z2950 57)⟩,⟨Z570,Z1411,(R u106 Z2361 106),(R Z3206 u122 122)⟩,⟨Z854,Z1535,(R Z2563 u178 178),Z4017⟩,⟨Z1045,Z1731,Z2736,Z4096⟩⟩,⟨⟨(R u71 Z313 71),(R Z1321 u122 122),(R u112 Z2048 112),Z3072⟩,⟨(R Z631 u69 69),Z1428,Z2401,Z3253⟩,⟨(R Z895 u66 66),Z1571,(R Z2593 u122 122),Z4039⟩,⟨(R u70 Z1102 70),Z1786,Z2784,Z4127⟩⟩,⟨⟨Z459,(R Z1373 u123 123),(R Z2196 u171 171),(R u57 Z3111 57)⟩,⟨(R u71 Z720 71),Z1480,Z2425,Z3297⟩,⟨Z937,Z1614,(R Z2645 u123 123),Z4058⟩,⟨(R u71 Z1155 71),Z1844,Z2820,Z4152⟩⟩,⟨⟨Z519,Z1389,Z2317,(R u121 Z3149 121)⟩,⟨(R u112 Z781 112),Z1516,Z2488,Z3385⟩,⟨Z992,Z1637,Z2681,Z4076⟩,⟨(R u57 Z1225 57),(R Z1902 u69 69),(R Z2857 u120 120),(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨Z187,Z1297,(R u71 Z1994 71),(R u57 Z3000 57)⟩,⟨(R Z578 u108 108),Z1415,(R u112 (R u106 Z2366 106) 112),Z3211⟩,⟨Z872,Z1547,Z2568,Z4023⟩,⟨(R Z1054 u69 69),Z1746,Z2745,Z4100⟩⟩,⟨⟨(R u65 Z402 65),(R Z1345 u155 155),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R Z3076 u188 188)⟩,⟨(R u70 Z667 70),Z1457,(R u112 Z2411 112),(R Z3260 u123 123)⟩,⟨Z902,Z1576,(R Z2618 u179 179),(R (R Z4044 u56 56) u120 120)⟩,⟨(R u7 Z1120 7),(R Z1796 u67 67),Z2788,Z4131⟩⟩,⟨⟨(R Z468 u66 66),Z1377,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z3118 57)⟩,⟨(R u71 Z727 71),Z1486,(R u112 Z2464 112),(R u112 Z3306 112)⟩,⟨(R Z947 u67 67),Z1620,Z2650,Z4062⟩,⟨(R (R Z1187 u8 8) u56 56),(R Z1850 u108 108),(R Z2829 u56 56),Z4156⟩⟩,⟨⟨(R Z525 u67 67),Z1393,Z2326,Z3173⟩,⟨(R u1 Z806 1),Z1520,(R u121 Z2516 121),Z3501⟩,⟨Z1000,(R u65 Z1673 65),Z2688,Z4081⟩,⟨(R u121 Z1249 121),(R u70 Z1935 70),(R u57 Z2918 57),(R u121 Z1249 121)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1306,(R u71 Z2002 71),(R u57 Z3010 57)⟩,⟨Z612,Z1419,(R u112 Z2371 112),(R Z3234 u191 191)⟩,⟨Z878,Z1562,Z2579,Z4029⟩,⟨(R u70 Z1086 70),Z1763,Z2750,Z4107⟩⟩,⟨⟨(R Z417 u105 105),Z1351,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z674 70),Z1466,(R u112 Z2415 112),Z3265⟩,⟨(R Z921 u3 3),Z1582,Z2627,Z4048⟩,⟨(R u71 Z1139 71),(R Z1824 u164 164),(R Z2801 u120 120),Z4137⟩⟩,⟨⟨Z503,Z1381,Z2232,(R u121 Z3132 121)⟩,⟨Z735,Z1496,(R u112 Z2475 112),Z3321⟩,⟨Z952,Z1627,Z2657,Z4067⟩,⟨Z1200,Z1884,Z2846,Z4160⟩⟩,⟨⟨(R Z551 u140 140),Z1403,Z2337,(R Z3183 u190 190)⟩,⟨(R u65 Z828 65),Z1526,(R u121 Z2525 121),Z3757⟩,⟨Z1031,(R Z1687 u105 105),(R Z2695 u120 120),(R (R Z4086 u56 56) u120 120)⟩,⟨(R u121 Z1257 121),(R u70 Z1944 70),(R u57 Z2927 57),(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1317 u122 122),(R (R (R Z2035 u8 8) u48 48) u56 56),(R u57 Z3014 57)⟩,⟨Z625,Z1423,Z2393,Z3241⟩,⟨Z886,Z1566,(R Z2588 u122 122),Z4033⟩,⟨(R u70 Z1095 70),Z1778,Z2758,Z4112⟩⟩,⟨⟨(R u106 Z451 106),Z1365,Z2179,(R (R Z3104 u108 108) u122 122)⟩,⟨Z682,Z1476,Z2420,Z3291⟩,⟨Z929,Z1586,Z2639,Z4053⟩,⟨(R u71 Z1148 71),Z1831,(R Z2805 u120 120),Z4148⟩⟩,⟨⟨Z510,Z1385,Z2280,(R u121 Z3142 121)⟩,⟨(R u112 Z772 112),Z1511,(R u112 (R Z2484 u108 108) 112),Z3375⟩,⟨Z981,Z1633,Z2667,Z4072⟩,⟨(R (R Z1215 u72 72) u120 120),Z1892,(R Z2853 u120 120),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z556,Z1407,(R u112 Z2357 112),Z3198⟩,⟨(R u65 Z835 65),Z1531,(R u121 Z2532 121),Z3866⟩,⟨Z1037,Z1722,Z2700,Z4090⟩,⟨Z1263,(R u70 Z1950 70),(R u121 Z2943 121),Z1263⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
