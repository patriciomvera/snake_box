import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1672699 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 12684992683) (lf 139652339056726) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 13134568224772871192612)) (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 53331750412361) (lf 68726792478821)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (lf 106115557187757) (lf 1761493) (lf 140203773485263)) (node (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 14161584323) (lf 105784551419033653416149022) (lf 16980476124))) (node (node (node (lf 147339658756124) (lf 3522857) (lf 147339658756124) (lf 147339658756124)) (node (lf 7449468971) (lf 131956697071716) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 108203214782563847118798886)) (node (node (lf 1261025489527685128) (lf 3359067) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148056213) (lf 1008921229322191048) (lf 132507057873101)) (node (node (lf 35736342749209) (lf 3408255) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401632412) (lf 104576584825607806998102042) (lf 13577312605488242360368)) (node (node (lf 127004935774371) (lf 109963645616186) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 9371954918371161194702) (lf 17114710206))) (node (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 14832738507) (lf 62129454227529)) (node (node (lf 102815008776339) (lf 3391845) (lf 102815008776339) (lf 102815008776339)) (lf 94905178115550791936065562) (lf 14295916739) (lf 8855504637150434525356)) (node (node (lf 1008911880453062808) (lf 126454038577176) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 140200686117023) (lf 123709890977997) (lf 1007699)) (node (node (lf 11879653541) (lf 125357211287616) (lf 11879653541) (lf 11879653541)) (lf 1630279) (lf 123710025113761) (lf 3514795))) (node (node (node (lf 46731190509587) (lf 3178821) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607917) (lf 7449731147) (lf 131407546245323)) (node (node (lf 12684861595) (lf 3309933) (lf 12684861595) (lf 12684861595)) (lf 35738222026781) (lf 14832804037) (lf 69826438324303)) (node (node (lf 8338730055520019054755) (lf 128654135607336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953575601) (lf 1826911) (lf 8389615675)) (node (node (lf 129205167055019) (lf 117661971955796) (lf 129205167055019) (lf 129205167055019)) (lf 127008023044291) (lf 15504023779) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 128657491050586) (lf 15906250925) (lf 15906250925)) (lf 14027399305) (lf 125909316706469)) (node (node (lf 1252047977422446610) (lf 3375445) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 33538661834773) (lf 62127843418185) (lf 68726792478765)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 1843413) (lf 9372026984762366017742)) (node (node (lf 810742502202319010) (lf 1638472) (lf 810742502202319010) (lf 810742502202319010)) (lf 15235342531) (lf 140202833862875) (lf 139104060407996))) (node (node (node (lf 13691617436) (lf 3260715) (lf 13691617436) (lf 13691617436)) (node (lf 11879702699) (lf 131956831289446) (lf 11879702699) (lf 11879702699)) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 1269787) (lf 3211615) (lf 1269787) (lf 1269787)) (lf 1482905) (lf 1080987069898653896) (lf 130307900350637)) (node (node (lf 53328528777241) (lf 3539327) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244527) (lf 121510733439131) (lf 132507057660081)) (node (node (lf 126455112851618) (lf 123157785346106) (lf 126455112851618) (lf 126455112851618)) (lf 11953940565911115702338) (lf 9371950412022486253726) (lf 3162371))) (node (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 15906513101) (lf 13282160193960349040712)) (node (node (lf 837756402579759250) (lf 3539301) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 14430134419) (lf 1957999)) (node (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (lf 1144019871287689390) (lf 139103053766869) (lf 679987)) (node (node (lf 58827831877675) (lf 138551351017536) (lf 58827831877675) (lf 58827831877675)) (lf 56630687899719) (lf 1013431976714698912) (lf 3211529))) (node (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (lf 1080969475564880044) (lf 14027448523) (lf 131407411765419)) (node (node (lf 14832378013) (lf 3375473) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 1761367) (lf 132507192090855)) (node (node (lf 55528894275619) (lf 1474612) (lf 55528894275619) (lf 55528894275619)) (lf 12953460897) (lf 53332690034719) (lf 8255266907)) (node (node (lf 1053944579064430763) (lf 126458065109076) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1035945575462789314) (lf 15772475619) (lf 3277077)))) (node (node (node (node (lf 145138219417609) (lf 3309861) (lf 145138219417609) (lf 145138219417609)) (node (lf 8707709976289488486564) (lf 125359358771296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979623499) (lf 125909249589412)) (node (node (lf 117658348617879) (lf 3490133) (lf 117658348617879) (lf 117658348617879)) (lf 1387141674136125460) (lf 12396716465226540220488) (lf 68727060930637)) (node (node (lf 10671579287) (lf 3391869) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 1843353) (lf 9372026984762097385646)) (node (node (lf 1026919682631073957) (lf 1835104) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1613893) (lf 140202833862815) (lf 14093884496544902529118))) (node (node (node (lf 1695903) (lf 3309873) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 138554169589866) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 130857387475110)) (node (node (lf 10404224882845128286226) (lf 3408225) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105565197238424) (lf 5704933443) (lf 132507057823949)) (node (node (lf 10625756950164884652056) (lf 102264782405656) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 69823350956063) (lf 122610245001371) (lf 1085498367919390896)) (node (node (lf 22542605918217) (lf 131953878499386) (lf 22542605918217) (lf 22542605918217)) (lf 125907840344261) (lf 193520556818464) (lf 3227907))) (node (node (node (lf 12013723795) (lf 3375425) (lf 12013723795) (lf 12013723795)) (lf 11216124826914795126824) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 1946378261) (lf 3457383) (lf 1946378261) (lf 1946378261)) (lf 855787295844221098) (lf 1744981) (lf 62129856929839)) (node (node (lf 11208532131) (lf 105564391079976) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 139103322218701) (lf 1728691)) (node (node (lf 10994736874783114616866) (lf 119860189937736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027736546106405347394) (lf 6778806339) (lf 3244301))) (node (node (node (lf 99516339626131) (lf 3424585) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 8117414157133615939732) (lf 3482023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 12618104419007622332438) (lf 140203907735783)) (node (node (lf 55528894341157) (lf 116560312827956) (lf 55528894341157) (lf 55528894341157)) (lf 6644342851) (lf 69825498701903) (lf 2072701)) (node (node (lf 7315234859) (lf 139652204838996) (lf 7315234859) (lf 7315234859)) (lf 44535120453701) (lf 15772442787) (lf 3277079)))) (node (node (node (node (lf 13423018121) (lf 3408169) (lf 13423018121) (lf 13423018121)) (node (lf 4228259887) (lf 138553498501216) (lf 4228259887) (lf 4228259887)) (lf 12175328513094859710530) (lf 57731273482311)) (node (node (lf 13745439023113) (lf 3424599) (lf 13745439023113) (lf 13745439023113)) (lf 12685058227) (lf 132506252353743) (lf 110016382146554406048989228)) (node (node (lf 14966579351) (lf 3506557) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 52232909840411) (lf 62129856946225)) (node (node (lf 56628003282983) (lf 1966192) (lf 56628003282983) (lf 56628003282983)) (lf 55530505150531) (lf 140202699612367) (lf 14093884494345342271550))) (node (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 139654889193596) (lf 16040452263) (lf 16040452263)) (lf 5436448837) (lf 57731273498665)) (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (lf 33539064487963) (lf 5839151123) (lf 139104127590605)) (node (node (lf 123708011454621) (lf 117657945423896) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405487) (lf 999920078253801626) (lf 974947)) (node (node (lf 10920940892388331913224) (lf 116561118134336) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1026932878649893058) (lf 15101321437) (lf 3350935))) (node (node (node (lf 7748434236364146507923) (lf 3506497) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 6376005711) (lf 109411845445267746617638954)) (node (node (lf 4093878293) (lf 3359083) (lf 4093878293) (lf 4093878293)) (lf 855786745484361882) (lf 1531270608053633044) (lf 69826572574799)) (node (node (lf 11476983971) (lf 119858042454056) (lf 11476983971) (lf 11476983971)) (lf 11806208975238779502624) (lf 9298167940976811344076) (lf 7986798679)) (node (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 6913024035) (lf 3162383))) (node (node (node (lf 810733705035423890) (lf 3162443) (lf 810733705035423890) (lf 810733705035423890)) (lf 11289668610479358230546) (lf 16040714439) (lf 62129722712165)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 68723570810925) (lf 14430134471) (lf 140203907735727)) (node (node (lf 125905424130211) (lf 125356405981236) (lf 125905424130211) (lf 125905424130211)) (lf 6644392003) (lf 52232909938719) (lf 1711436586065690684)) (node (node (lf 7315234853) (lf 126458199326806) (lf 7315234853) (lf 7315234853)) (lf 12101532526851584983048) (lf 59930162274341) (lf 3522841))))) (node (node (node (node (node (lf 548883) (lf 3490077) (lf 548883) (lf 548883)) (node (lf 15906218155) (lf 123159932829786) (lf 15906218155) (lf 15906218155)) (lf 14027399367) (lf 13134568226422339960868)) (node (node (lf 47830433718291) (lf 3178833) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 62127843434569) (lf 59930565189709)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 106115557187741) (lf 1843415) (lf 140203773485231)) (node (node (lf 125905692598437) (lf 139650057355316) (lf 125905692598437) (lf 125905692598437)) (lf 15235326147) (lf 105785658228184424664121374) (lf 16980476092))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (node (lf 4228243495) (lf 138553766936676) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 108203214755541699262988326)) (node (node (lf 1261025489527668744) (lf 3391835) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846776247694688404) (lf 1080978823360118984) (lf 132507057873069)) (node (node (lf 53328528793625) (lf 3441023) (lf 53328528793625) (lf 53328528793625)) (lf 9298010295745849426076) (lf 122610379350219) (lf 13577312604388730732592)) (node (node (lf 127005338443943) (lf 116560715481146) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 8265145767599913156766) (lf 17114579134))) (node (node (node (lf 5570224147) (lf 3391803) (lf 5570224147) (lf 5570224147)) (lf 62125695688745) (lf 15906480331) (lf 62129454227497)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 14295916691) (lf 9298240007368015970476)) (node (node (lf 1335331) (lf 128653061865496) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 139103322218715) (lf 1007667)) (node (node (lf 11879653513) (lf 126456722931776) (lf 11879653513) (lf 11879653513)) (lf 47833655337027) (lf 15101305041) (lf 3547567))) (node (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 6375989319) (lf 131407546245291)) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 14832803989) (lf 69826438291535)) (node (node (lf 1351717) (lf 131952670539816) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 53332690034775) (lf 8523833451)) (node (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 127008023109831) (lf 15772459235) (lf 3326223)))) (node (node (node (node (lf 1597603) (lf 3293473) (lf 1597603) (lf 1597603)) (node (lf 12684992677) (lf 131956025983066) (lf 12684992677) (lf 12684992677)) (lf 936859236700815496) (lf 130307497435301)) (node (node (lf 118208171532435) (lf 3391829) (lf 118208171532435) (lf 118208171532435)) (lf 29140480991253) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 10805829783) (lf 3195259) (lf 10805829783) (lf 10805829783)) (lf 139100906021045) (lf 1745097) (lf 9372026984762366017710)) (node (node (lf 1026915284316102818) (lf 1736788) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14161633475) (lf 123710025195679) (lf 2089087))) (node (node (node (lf 647215) (lf 3309867) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 981897982156300482) (lf 130857387704518)) (node (node (lf 50031738724379) (lf 3318163) (lf 50031738724379) (lf 50031738724379)) (lf 1581225) (lf 1728595) (lf 139104127639757)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244511) (lf 121510733373595) (lf 132507124990160)) (node (node (lf 126455515512999) (lf 125356808634426) (lf 126455515512999) (lf 126455515512999)) (lf 125907571876035) (lf 1843297) (lf 3187075))) (node (node (node (lf 12013707411) (lf 3162431) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 14832738501) (lf 1925227)) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 14698569923) (lf 62129856929895)) (node (node (lf 3422871587) (lf 98967321215016) (lf 3422871587) (lf 3422871587)) (lf 1144019871287689374) (lf 121510733455517) (lf 13651140118577370775602)) (node (node (lf 58827831894059) (lf 139650862661696) (lf 58827831894059) (lf 58827831894059)) (lf 56630687883331) (lf 1859683) (lf 3227913))) (node (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 1080969475564880040) (lf 14027448519) (lf 129207851638955)) (node (node (lf 12684861589) (lf 3408241) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 52232641372183) (lf 140203907735787)) (node (node (lf 29140078370853) (lf 102266661453876) (lf 29140078370853) (lf 29140078370853)) (lf 869299194305052832) (lf 53332690001999) (lf 8255266875)) (node (node (lf 1417261) (lf 128657088397396) (lf 1417261) (lf 1417261)) (lf 1035945575865450695) (lf 15504007363) (lf 3162391)))) (node (node (node (node (lf 145140366901257) (lf 3227943) (lf 145140366901257) (lf 145140366901257)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 1062975421309026468)) (node (node (lf 117658348609682) (lf 3539285) (lf 117658348609682) (lf 117658348609682)) (lf 1387137825643986964) (lf 12396716473473078771788) (lf 68727060930605)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 1646745) (lf 9372022478413690945710)) (node (node (lf 1368103) (lf 1867876) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 122610245099727) (lf 14093884496544902529086))) (node (node (node (lf 1695919) (lf 3309875) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 139653681234026) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 1071983720075411622)) (node (node (lf 10404368998033204142098) (lf 3440993) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 5704933395) (lf 132507057823917)) (node (node (lf 10625756967207516225564) (lf 105563317338136) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 69823216705583) (lf 120410684874907) (lf 132507124760752)) (node (node (lf 10920940892388331929636) (lf 138550948364346) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 125908377215173) (lf 1585320401457250336) (lf 3260675))) (node (node (node (lf 14161207443) (lf 3408193) (lf 14161207443) (lf 14161207443)) (lf 11216124835161333678124) (lf 1695823) (lf 61030076801067)) (node (node (lf 4093878299) (lf 3506535) (lf 4093878299) (lf 4093878299)) (lf 855787295844221082) (lf 46734814781461) (lf 69826572574823)) (node (node (lf 11476967587) (lf 109962437656616) (lf 11476967587) (lf 11476967587)) (lf 35738356162593) (lf 139103322218653) (lf 15168323762)) (node (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (lf 12027736550504854511682) (lf 6778806307) (lf 3260685))) (node (node (node (lf 117108525670547) (lf 3457353) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 14966972619) (lf 1062978719843958954)) (node (node (lf 1302559) (lf 3506545) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 12618104422856248573974) (lf 132507192058063)) (node (node (lf 10773132750418941878306) (lf 117659824472116) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 5033746499) (lf 69825498701855) (lf 208915598884972)) (node (node (lf 3288703013) (lf 119861129461846) (lf 3288703013) (lf 3288703013)) (lf 57729259987013) (lf 8634112179769926238370) (lf 3408153)))) (node (node (node (node (lf 368669) (lf 3424553) (lf 368669) (lf 368669)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (lf 12175328519692063703115) (lf 61029808365639)) (node (node (lf 18143619751945) (lf 3473751) (lf 18143619751945) (lf 18143619751945)) (lf 12148170917) (lf 132505178579145) (lf 110016824868412175078228012)) (node (node (lf 14966841503) (lf 3539325) (lf 14966841503) (lf 14966841503)) (lf 7084401006900703232156) (lf 12765696389844703002698) (lf 13577312605488510992464)) (node (node (lf 56628003266595) (lf 2064508) (lf 56628003266595) (lf 56628003266595)) (lf 55531042021443) (lf 140202699612319) (lf 115457101795695841518534718))) (node (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 7315497029) (lf 62129454243913)) (node (node (lf 102814874558611) (lf 3539297) (lf 102814874558611) (lf 102814874558611)) (lf 34638576050203) (lf 6107586627) (lf 139104127590573)) (node (node (lf 864779649745649816) (lf 119856968712216) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115691405471) (lf 990912328639266970) (lf 974931)) (node (node (lf 11342766245) (lf 117660629778496) (lf 11342766245) (lf 11342766245)) (lf 1026937276696404162) (lf 123710025212065) (lf 3416479))) (node (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 7449747535) (lf 109412288176133265261412394)) (node (node (lf 10478020867438799962132) (lf 3391851) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1548349) (lf 1531270608053633044) (lf 69826572574767)) (node (node (lf 12013854883) (lf 123156577386536) (lf 12013854883) (lf 12013854883)) (lf 1441187619047604256) (lf 8265136760400524181660) (lf 8523849851)) (node (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (lf 127008023060679) (lf 7181459523) (lf 3211535))) (node (node (node (lf 954848893111279762) (lf 3195211) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550840499) (lf 16040845519) (lf 68727060930667)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 68723570810909) (lf 14967038151) (lf 140203773485287)) (node (node (lf 99517413499043) (lf 126455917625396) (lf 99517413499043) (lf 99517413499043)) (lf 97322144410151951708749891) (lf 69825364451359) (lf 1711436586065690684)) (node (node (lf 7315365933) (lf 128657222615126) (lf 7315365933) (lf 7315365933)) (lf 12101532530700077023240) (lf 13134568226422340206660) (lf 3162395))))) (node (node (node (node (node (lf 141841429446674) (lf 3178785) (lf 141841429446674) (lf 141841429446674)) (node (lf 11879686309) (lf 125358956118106) (lf 11879686309) (lf 11879686309)) (lf 13490512009) (lf 130307497681093)) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (lf 837768498751226002) (lf 62128917192783) (lf 59930565189677)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (lf 139101174472891) (lf 1761481) (lf 140203773452495)) (node (node (lf 125906229469349) (lf 1523770) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 123710025195735) (lf 16980345020))) (node (node (node (lf 1679517) (lf 3195179) (lf 1679517) (lf 1679517)) (node (lf 7449468967) (lf 139653278580836) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 108203214782563847118569510)) (node (node (lf 1253527) (lf 3440987) (lf 1253527) (lf 1253527)) (lf 1581237) (lf 1080987069898670284) (lf 139104127639781)) (node (node (lf 53330676293663) (lf 3473791) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808193998979228) (lf 122610379350171) (lf 132507192107217)) (node (node (lf 127005338427555) (lf 117660227125306) (lf 127005338427555) (lf 127005338427555)) (lf 11953868503918762827842) (lf 9371954918371161194654) (lf 140203706269886))) (node (node (node (lf 3422773267) (lf 3440955) (lf 3422773267) (lf 3422773267)) (lf 62126769446959) (lf 14027432133) (lf 57731139051561)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 14698602707) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 131951596797976) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 123709890977949) (lf 811091)) (node (node (lf 792726454291169416) (lf 128655746220096) (lf 792726454291169416) (lf 792726454291169416)) (lf 47834058006599) (lf 15101304993) (lf 3383707))) (node (node (node (lf 29139004497941) (lf 3162439) (lf 29139004497941) (lf 29139004497941)) (lf 864788446912544936) (lf 7449731143) (lf 130307900137643)) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 14295802005) (lf 69826438291503)) (node (node (lf 29139809902627) (lf 138549740404776) (lf 29139809902627) (lf 29139809902627)) (lf 12953559217) (lf 53332690034767) (lf 8523833435)) (node (node (lf 837765199746654370) (lf 123159530176596) (lf 837765199746654370) (lf 837765199746654370)) (lf 963883583378350274) (lf 15369789635) (lf 3178773)))) (node (node (node (node (lf 13020446866) (lf 3391779) (lf 13020446866) (lf 13020446866)) (node (lf 15906218149) (lf 138553095848026) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 129757741859012)) (node (node (lf 86871620378770) (lf 3424597) (lf 86871620378770) (lf 86871620378770)) (lf 33538661720085) (lf 62128917192777) (lf 62129722662989)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 1745049) (lf 8855513644349823500462)) (node (node (lf 1026919682362613922) (lf 1753174) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 15235375299) (lf 140202833862871) (lf 69826975227999))) (node (node (node (lf 148439304618014) (lf 3178801) (lf 148439304618014) (lf 148439304618014)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 1053955576194228418) (lf 130857387704486)) (node (node (lf 50031738740763) (lf 3342687) (lf 50031738740763) (lf 50031738740763)) (lf 1581209) (lf 5839167571) (lf 139104127639725)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956091) (lf 122610245066955) (lf 132507124990128)) (node (node (lf 126455515504802) (lf 126456320278586) (lf 126455515504802) (lf 126455515504802)) (lf 125907840311491) (lf 53332689952801) (lf 3195139))) (node (node (node (lf 14161191059) (lf 3277119) (lf 14161191059) (lf 14161191059)) (lf 62126769446953) (lf 15906480325) (lf 61030211084363)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 14698569875) (lf 69826572574827)) (node (node (lf 6644129827) (lf 1376296) (lf 6644129827) (lf 6644129827)) (lf 1144019871287591070) (lf 139103053766861) (lf 1859795)) (node (node (lf 58827831861283) (lf 116561655005256) (lf 58827831861283) (lf 58827831861283)) (lf 56630687948871) (lf 6913040483) (lf 3178765))) (node (node (node (lf 10182836931263069331474) (lf 3375433) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1466419) (lf 14966989007) (lf 1071986469458690250)) (node (node (lf 14832345237) (lf 3441009) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 12618104422856248672326) (lf 132507192090831)) (node (node (lf 55528357437477) (lf 105565196386356) (lf 55528357437477) (lf 55528357437477)) (lf 4765294659) (lf 69825498701911) (lf 8255135803)) (node (node (lf 3288703019) (lf 131955623329876) (lf 3288703019) (lf 3288703019)) (lf 1035945575865442498) (lf 15504007331) (lf 3211543)))) (node (node (node (node (lf 145140367032329) (lf 3309863) (lf 145140367032329) (lf 145140367032329)) (node (lf 3288719403) (lf 128657893703776) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 129757741613220)) (node (node (lf 1253401) (lf 3359063) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 123709085573325) (lf 68726792429645)) (node (node (lf 14966579355) (lf 3441021) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 1008923978503880856) (lf 1974385)) (node (node (lf 25841275035683) (lf 1884262) (lf 25841275035683) (lf 25841275035683)) (lf 55530236715075) (lf 140202699612375) (lf 14093884496544902398014))) (node (node (node (lf 13825851550) (lf 3375413) (lf 13825851550) (lf 13825851550)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 62129454243941)) (node (node (lf 87421711769747) (lf 3473761) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399019) (lf 6107619411) (lf 139104396091597)) (node (node (lf 123705863954589) (lf 109961363914776) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705567) (lf 999920078253867210) (lf 132506990543024)) (node (node (lf 10920940888539839889416) (lf 139650460008506) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125908377247941) (lf 1585320401457250336) (lf 3293443))) (node (node (node (lf 12013756563) (lf 3440961) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 5436465227) (lf 109412288176133265261609034)) (node (node (lf 2214830101) (lf 3539303) (lf 2214830101) (lf 2214830101)) (lf 855787295844155546) (lf 186922681647172) (lf 62129856897103)) (node (node (lf 12013838499) (lf 116559507521576) (lf 12013838499) (lf 12013838499)) (lf 1441187619047702576) (lf 139103053717709) (lf 8523800679)) (node (node (lf 129204361732267) (lf 125357748158536) (lf 129204361732267) (lf 129204361732267)) (lf 113812943986883) (lf 7181492323) (lf 3293453))) (node (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 16040714443) (lf 1071985919098699946)) (node (node (lf 2214846491) (lf 3539313) (lf 2214846491) (lf 2214846491)) (lf 68723839311917) (lf 103367511432038389123694614) (lf 132507192058031)) (node (node (lf 10773348927599370608674) (lf 119858847760436) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 5570617411) (lf 52232909938767) (lf 1711436586065690684)) (node (node (lf 7315267629) (lf 123159664394326) (lf 7315267629) (lf 7315267629)) (lf 57729796874309) (lf 1876069) (lf 3424537)))) (node (node (node (node (lf 630813) (lf 3457321) (lf 630813) (lf 630813)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (lf 113813212455107) (lf 61029808136231)) (node (node (lf 1261025489527685140) (lf 3490135) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12685058213) (lf 132506252353741) (lf 132507057873125)) (node (node (lf 8191210140627843104918) (lf 3359103) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697964) (lf 12765696389844703002650) (lf 13577312605488510992432)) (node (node (lf 1324114368627269666) (lf 2080894) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 46734412161093) (lf 140202699579599) (lf 140203773386943))) (node (node (node (lf 3422724115) (lf 3506485) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 14027432139) (lf 62129454243881)) (node (node (lf 120407060603027) (lf 3195235) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665770) (lf 14430150867) (lf 9298240007368016167116)) (node (node (lf 1008894837821505688) (lf 123155503644696) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 140200686117051) (lf 999919527894007962) (lf 974899)) (node (node (lf 11879653543) (lf 119859653066816) (lf 11879653543) (lf 11879653543)) (lf 1026937276964839618) (lf 15101321425) (lf 3449251))) (node (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 5302214727) (lf 109412288167125515646877738)) (node (node (lf 10805813403) (lf 3441003) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 186922681532436) (lf 69826438324327)) (node (node (lf 12013887651) (lf 125355600674856) (lf 12013887651) (lf 12013887651)) (lf 1441187618913386528) (lf 9298167940976811344028) (lf 8389615723)) (node (node (lf 102816082649251) (lf 138551887888456) (lf 102816082649251) (lf 102816082649251)) (lf 118211393151171) (lf 7181459491) (lf 3244303))) (node (node (node (lf 954862087250813074) (lf 3244363) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170915) (lf 8781650092566125297862) (lf 62129722712141)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (lf 95507501207548606221221916) (lf 14967038103) (lf 131407411994831)) (node (node (lf 125905692565667) (lf 128654940913716) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 69825364418639) (lf 208915598770236)) (node (node (lf 11879686315) (lf 131955757547606) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077006856) (lf 13134568226422340206628) (lf 3195163))))) (node (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 12685025453) (lf 126458467762266) (lf 12685025453) (lf 12685025453)) (lf 14027399365) (lf 130307497681061)) (node (node (lf 1252017190694215698) (lf 3342673) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1482805) (lf 53331750395977) (lf 68726792478797)) (node (node (lf 6375858207) (lf 3162491) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 1761433) (lf 140203773452463)) (node (node (lf 125906229502117) (lf 1572928) (lf 125906229502117) (lf 125906229502117)) (lf 14161600707) (lf 123710025195727) (lf 139104060407996))) (node (node (node (lf 1679533) (lf 3244331) (lf 1679533) (lf 1679533)) (node (lf 7449600047) (lf 128658296356966) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 131407143526599)) (node (node (lf 1253525) (lf 3490139) (lf 1253525) (lf 1253525)) (lf 1482921) (lf 1080987069898670280) (lf 130307900350669)) (node (node (lf 35736342732825) (lf 3506559) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 121510733439179) (lf 132507192107185)) (node (node (lf 95668787273890) (lf 119859250413626) (lf 95668787273890) (lf 95668787273890)) (lf 11953940561512800755778) (lf 9371954918370892693662) (lf 140203706269886))) (node (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 14832771277) (lf 62129453998121)) (node (node (lf 120409073868947) (lf 3506533) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 14430134467) (lf 9298240007367613317292)) (node (node (lf 2885984291) (lf 138548666662936) (lf 2885984291) (lf 2885984291)) (lf 864796144299262110) (lf 121510733455565) (lf 811059)) (node (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 15101206689) (lf 3178761))) (node (node (node (lf 46731190542357) (lf 3211591) (lf 46731190542357) (lf 46731190542357)) (lf 1080961229026328744) (lf 7449862223) (lf 131407411962059)) (node (node (lf 12684894365) (lf 3309935) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 990909030104334484) (lf 110620845065368920025317422)) (node (node (lf 55528088969251) (lf 139649252048936) (lf 55528088969251) (lf 55528088969251)) (lf 12953559201) (lf 69825498701915) (lf 8523833403)) (node (node (lf 1053937981860438178) (lf 125358553464916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1035941177416278210) (lf 15369789603) (lf 3227925)))) (node (node (node (node (lf 40134926082057) (lf 3178789) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 139652607492186) (lf 15906349229) (lf 15906349229)) (lf 58829040083011) (lf 129757741858980)) (node (node (lf 117657945956498) (lf 3473749) (lf 117657945956498) (lf 117657945956498)) (lf 1387141674136125476) (lf 12396644407632502292552) (lf 62129722662957)) (node (node (lf 14966595743) (lf 3375485) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 1843401) (lf 9372026984762365821102)) (node (node (lf 1026919682631049378) (lf 1785946) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8338874188302428700867) (lf 140202833862863) (lf 69826438225983))) (node (node (node (lf 1433759) (lf 3211569) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 131957099724906) (lf 16040468655) (lf 16040468655)) (lf 1053962173398221003) (lf 127008761233574)) (node (node (lf 50031738707987) (lf 3375457) (lf 50031738707987) (lf 50031738707987)) (lf 1384601) (lf 6107603027) (lf 139104396091621)) (node (node (lf 10625612834976808796184) (lf 1245208) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 69823350956079) (lf 122610245066907) (lf 1085498367919390896)) (node (node (lf 1384489) (lf 128655343566906) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 193520556818512) (lf 3219847))) (node (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681343016) (lf 15906611405) (lf 59930565173323)) (node (node (lf 2214830107) (lf 3424615) (lf 2214830107) (lf 2214830107)) (lf 102816351084699) (lf 8043744303020015894674) (lf 62129856929871)) (node (node (lf 87650737709102135901454371) (lf 102265856147496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019321196232862) (lf 139103053766813) (lf 1859763)) (node (node (lf 10994520702001000833058) (lf 117661166649416) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027664488512367419458) (lf 7181475939) (lf 3195149))) (node (node (node (lf 10182981046451145187346) (lf 3408201) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959857203) (lf 16040730831) (lf 1071986469458690218)) (node (node (lf 14832607389) (lf 3457393) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 12618104422856248672278) (lf 132507192090799)) (node (node (lf 55528894308389) (lf 109963242962996) (lf 55528894308389) (lf 55528894308389)) (lf 5033730115) (lf 53332690001951) (lf 114248139091603012690067514)) (node (node (lf 3020251173) (lf 138552693194836) (lf 3020251173) (lf 3020251173)) (lf 1646665) (lf 15772442819) (lf 3227927)))) (node (node (node (node (lf 11275534473) (lf 3375401) (lf 11275534473) (lf 11275534473)) (node (lf 3288719399) (lf 131956428636256) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 18143619768341) (lf 3408215) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136010772) (lf 132505178595529) (lf 68726792429613)) (node (node (lf 12819095703) (lf 3473789) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 1794139) (lf 62129856946257)) (node (node (lf 56627600613411) (lf 1917034) (lf 56627600613411) (lf 56627600613411)) (lf 46734412128323) (lf 122610245099679) (lf 14093884496544365527102))) (node (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 139654083887216) (lf 12819226791) (lf 12819226791)) (lf 7315497035) (lf 57731273498697)) (node (node (lf 102815008792731) (lf 3490145) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399003) (lf 5839151171) (lf 139104396091565)) (node (node (lf 123708011454623) (lf 116558433779736) (lf 123708011454623) (lf 123708011454623)) (lf 11732417495893935505438) (lf 999920078253867162) (lf 1007735)) (node (node (lf 10920940892388331929608) (lf 109964048269376) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 954875284611965122) (lf 193520556703776) (lf 3326211))) (node (node (node (lf 14161240211) (lf 3473729) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 5436465223) (lf 109412288176133265261609002)) (node (node (lf 4093911069) (lf 3309929) (lf 4093911069) (lf 4093911069)) (lf 846779546229620890) (lf 186922681647124) (lf 62129856897071)) (node (node (lf 15235063971) (lf 117659019165736) (lf 15235063971) (lf 15235063971)) (lf 1441187619047702560) (lf 139103053717661) (lf 8523800663)) (node (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 6913024067) (lf 3326221))) (node (node (node (lf 117110136348821) (lf 3539273) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 14966972615) (lf 1941613)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (lf 68723839311901) (lf 14967038163) (lf 140203907735759)) (node (node (lf 99517145063587) (lf 123157382692916) (lf 99517145063587) (lf 99517145063587)) (lf 6644359235) (lf 69825364451415) (lf 208915598884924)) (node (node (lf 4094009381) (lf 125358687682646) (lf 4094009381) (lf 4094009381)) (lf 12101532530700077023300) (lf 59930162520133) (lf 3490073)))) (node (node (node (node (lf 630829) (lf 3506473) (lf 630829) (lf 630829)) (node (lf 4228243499) (lf 128658162139236) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 108203214782563847118798918)) (node (node (lf 1261021641035644936) (lf 3539287) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685058197) (lf 132506252353737) (lf 139104396091627)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (lf 9298023808194401697948) (lf 12765696388194831515674) (lf 13577312605488510795824)) (node (node (lf 96218610196643) (lf 105565599039546) (lf 96218610196643) (lf 96218610196643)) (lf 55530505183301) (lf 140202699579551) (lf 17114710238))) (node (node (node (lf 5570207763) (lf 3522869) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 13758980293) (lf 57731273269289)) (node (node (lf 120409073885339) (lf 3375461) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 14698586323) (lf 9298240007368016167084)) (node (node (lf 1008911880453079192) (lf 125354526933016) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 140200686117039) (lf 123709890978005) (lf 1007715)) (node (node (lf 11342766217) (lf 123158187999296) (lf 11342766217) (lf 11342766217)) (lf 1026937276964864197) (lf 15101321377) (lf 3482023))) (node (node (node (lf 46730922074131) (lf 3391811) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 6375989323) (lf 109412288176132714901618730)) (node (node (lf 10537361557) (lf 3457387) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 14295916741) (lf 61030076833839)) (node (node (lf 15235113123) (lf 126455112319016) (lf 15235113123) (lf 15235113123)) (lf 12953575613) (lf 9298167940976408625308) (lf 8389615707)) (node (node (lf 129204361715875) (lf 139651399532616) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 106993846205060452603936802) (lf 3260687))) (node (node (node (lf 954862087519273109) (lf 3260747) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148170899) (lf 1712209) (lf 62129722712109)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (lf 106115557187765) (lf 999917328870719638) (lf 131407411994799)) (node (node (lf 125906229436579) (lf 131953475846196) (lf 125906229436579) (lf 125906229436579)) (lf 13624713411) (lf 69825364418591) (lf 139104127525053)) (node (node (lf 11611234469) (lf 138552827412566) (lf 11611234469) (lf 11611234469)) (lf 13490512069) (lf 13134550210374361710628) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p1672699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b41e483a109da2a0426a4b5b96b62f8a5f9c24d036d2fc6126871c97df0e8426a4bed895a13525f5c6cd0f212fa626680c897cf0f042054be58d921e7a5f1c4ad09ad2f862a18784969304b45a44bdf885a14f242dc92906ae1f0e3e1885a97bb1b7430f4bdb8ada1e425ecc4ad09ae2cdc3bd4bd78ef6290652088c297ab123438d4bd3891a1c8a5e8c3c90c452f3e36e8620979b0e7c2fd4bcb872a0f0c1fc4bc9896e1ea25e3c6810ee92f1625884b314b11a0e2e78683074617ea542c3c1081614523d6c90d0f591ebe3d7839b15092996532802c94a70f24246871b11d2247c3ac8a528cbf197c32b8437082d2f0e0328290962301a458847cd8f9a00825e0c4ad177f01a426b4bbd874217ea5ddc2730f511eae57685fa8f531eac3d44bb9879213b25dbc06905212c261d085fb15d61352473c4c516111b9e01686e70fc222ac4734bb58392073420ac51d0a3602ac0578415082229625d9cadf0bf92ec61968796975f1cf4034816f052521e64848878863f0dfc21f83bc863b0c7c011831c975b12fc29b4b0197562bbc35a8b0097571e143c18557162d2cee24e8b3a95df0c545774ba9889211143064ba78dea06943164ba5974a154435c8780974b2c143c087830aa62bba5d1c79f0f460d0455d4b6f87c62dba5d0c44f0052154c3624b9f88960eda5cec62b173718bc37a81a69733284428189f6972f2e5c4e98503139d2e5e282850f13e92e5622583bc97032e045ca89530c8627525cac6470c8225725c9c6f50e652e464fb863513f12d8e5b1896312a600d431d870512bd2d8e5c886470c7e2d8c5144b9193b600d431e870513ad2e3e4ef864514492e065c08a2097132e1435c86bb17112e362f0861097172e1435b86b5171329ec0148b87862a1e125c2c7810f060c4c53d4b83801e028a5c0c9db0c8a258a5bfcb7d13ae19144af4b7d8c6e18e44a94b7b8216045c1b54a7b8a9e29ea5bcc47508d21cca5bbc3d90c552d8e3828034906f2d8c41b4ab38dea2aca5bac25b0e652dce39a8b71845e1caa439c8f110e52dbe379862a96db19dc3064b6b841600a25b4c77316cf2b744874b658dd61e7a5b1c91310312d862b68b3116bf2b5c2764b5d920a22625adca8109d9225648f889496b309340dc4b57959a22fa426c02d066e1f7c472884c96ab12542284b4d86320c5c5a64b538792187a5a8c5e30ea52d3e063805888b7116422d4b4d8d6a00a23f1c8ad0f7300b43dc87e296970ba415f4b49891a16d25a3c8cb123e21b2590cb2109b9222e445891311611ef63de8870968b1d5437187909687031c16c4b418d6200a2188c3110f0920863e188209037241440d4b3f95ba22fa59ec5710f312cee3588734962f1ad458b4b39948220e259bca4111192cd636985cd0c3d2cce2e68622966315b43ab8794965f11e43994b2d8b3a2cae382879e96530f6c3154b278f222c9656e88ae95e71e8457987a2964708dc01a4b21911a16dc3dec7bd11652c7e58e885288b7116c3c84b1d922620da58dcadd0f252c6643788c19226230258bc6b700511fde45c87f68ff724243fd4b158f2a119c3c947db805a02cc3ed87fd921a1ff2589c4290a75207627684650f211efe40e83550f7e215a588c4ad09b12c3e1718776961b1efc40e4b0b8e9620d448f88f69613164c583c4270a792c1635d802896071bc43d04b018aaa1e0257fc91312212bf656e883495472a8c48e47bb8f76233257dc59709fd2be6364862c95ef10a429e4af58f8620fa579c59f15e31be401a4aef862600a23e0c7c111212bb626c8aeb918a23c44474ae985262b9e4488ae5917220f2571c86f15c3244c4454adf951620ea56ec91f123921062ca84fe9027240c40947c58f8a210240fc81f10eb1f0443a4adb8d4a1e0a56cc4ed0f362b5e44c890512452b561ed862e90d31f74481886895a71d6425a8575079a13b2568c801105323944144acf84de0ba41474acd923e232a565c44b00512b261d085fe958f17342fe4aa188822a82562c215039d2b0e1b78435082e0e9c560c8791212218255fc6110c1e11343598028957b1844307844d076d2aee23c8aa895731c1c23c8034956f078c33a4ab58b9e19e432b4ab38de600d2558c6e90ce92abe2e786810ca92ab62e78681149a1954555c90f11b3247c46c4aa9847600d2553c6cb14252a96221853a9547247c40b4aa188861e0254fc751058a14da54ec1d305a92a6e1a2834300692a6637b879e952f24f40348976952b23c44684a45948a0012549c1630c252a461a2859f0f4d2a3e0a0811c951b031c29b4a8b8f7e2312540ca8111292a262cd859900692a1e2f48752950b1eb40024a838f76222c26b4a818f8a222252bc00502e2295a53fc4cd14fb132c0064a7b8a9a00a253cc30f14a129de187830d005129d61408a7385060032538c66f0cea083c537c443005129b605f8a5094d7058c0b04a69884600a2533c701006929963ed8a6380421f3e3d787ce94c31b2c31047a98f52001252fc5ef085219ca52ec5ef0be2003252dc06b14b3001452bc0210f5224243e64a5592121ea2529c8cb0c3d294635686ab0051293e13d82ff05a52936179877494970e844e94a498eb2187a1eac3d5148f10941c74a45805a1eb448687da94871f6c0164a418f7a245251fc38306fe19b251ec4c70992003251dc1a10c5d) (ReplayFast.packedGroup 6 0x1d341538979147a1abc0bc860e907f1eec41f8c5b854e25a241fc8c5006a0a6428385010a060d044c58505198a20fc46280350b3e1e7c5b28c5b0ea212ac6548b7f056232dc664c7830e6a0c5c1324cb7992e1dfc35a855b01da0a8c0b18cb39982322a62dc7810f0a2d3415842998b3e045c2808b65118a2a6c662850518b613fc28383c107ce0e243a98cb305321e0a659c6770d5e0a9c4c98c9716fe25344c58989125e0e8400785fb16320fe241fc8c50b2a13143d1879f16ca1be401a8113022e14dc29e84ff0a9a32da3ddccc5118a141414387bb0b2a13143d1879f15361be401a811718b51eee4628af3198a32cc41f88c50a0a2a6c3dd8783198f1abc4c94cc5918a1bc463087a10b3e330e27d8b230c6132ce46286eb0f422a6c659483f8a022314282883f0cee1e0c66187ba907f231441f8cc399462b9637c889186861e8241fc8c50a0a1eec41f85070a061e143c1844f09420aac65f8890918b167454c4891995e0a1c01a859f0f46045c62d84ab131623144c483a10c6e13544d689411386224403482dd15c9231664b88c519830e844c448c58bf62314478888f09aa13742578069127532fe12d86f90e6520fe28085050f761e0c357869f0cee20fc3788c610f4213ec655c62b0c6217b4652c237034d20fe5bf8ca5197a1e8c54c883f006a2dfc1a08caa994b1be465287a0997b167c2ce8034994b0cfc6578ca51957325c4a68cab02de17f446288f1111e32e416e8cbb937a26e465689b69973268c4d089a7195b12bc5f74ca59356270416e826f19591eee65986f90dee1bac3dd8ca50b2a13142a687a3006a044c08b853d09fe32de1c2842c994b1eec0778ca5004e140c280855a994b1eec0778cb30df21bdc143831b194a32d62cf8034994b1bdc37c87a3068200d23ddccb30dee1be441f87810d5e141c3dd483f84de32923ddc7bb0de2264c41f899499531c946544cb38f3e1e842c6859d0b3e329c2828347045a32c639687330d6a1282657c26f130932b64c98cab992e253464e89e917fe275a654c4a1088e1e02653c33f006932964c28ca3806a2a6c2cf87a2907f1e0433b86f10dd6325c16d883f0c6e0e842fd88c511e220ec650c291193701a4497483f8f021ad416d86f90dee1bac49a8b1700d203841488c9b107e274442e84af1126135a3ddc7bb1316327e280898c993b05bc64e8c0a98b7316c27f4c918012002c62c47bb8de21bac6488c970df21bdc36487bb13d627a401a87590f0203cc33b86b5162e033418780e1134609bc3b58c9b13c612d46524c9b951229ae29b8539071610b23ddc6f10dd6325c37b87bb14d61e0264bc5cd0b9e289a535cc930d6a12fc2738c99162e2346070853a8f771b2437886eb0dee1e0464d8c930df2327c273874d0ea2130426189950a12142c3ac820f0cee2c5c18781e911a228244d38c970ed609bc1e486370e961eec30f48d18eb2234465183c90c6e317c2b18a15194226a2468c75911fa23c446288d1194e18840c9800d14d62b1a653c637131132963a588fd11f223c448988df112e195432b8ad3082207246524c9f8f021ad458b830f193d32960e58a648fb324243ec4ca393b22684650c76904de1d2a64fc2870a16137c1dc800900160e0c62c4c9d95be0a3a64dcc930d6a19dc255873b096a139c1c88b171932038429d8c97140e0f2431b8c9499330dfc2164c978a16274264ac61f16ae17ea649c0eb162d324637c86eb0de2287450f89e70baa1e0458b830f01c214042858509135627dc4ea8a110ed609bc3ac83c919222fd425584b5140a2a2429b4bf58e962fd42764c918ac2158c5d68a04991f00b404387df11ca1fc2646c26f051d322e26a8aeb0bfd317e3ac8c5e95c718d41d083f715c61352644c2e9190f24543bd4c858eba1a043b94c838eb62f6a640c75b0ee531fe126872298fb18d42fd4c7b8d160e8463cc77318ef2cdc26a488d920a223263ac6fb0f3d31ce27583fa98e319043b98a410bf9230e48288c28feb24143fa4c6d98da2492335c66b0a7931be3ad868b166a30ac3b94871920a21c2636ca950c3d31ae3b1879298d301540644c6780120f8404684fe98cb17343458bbc9223244c4884c63809e0b4a630c6f10f3d317e276861f18bb2a5444d4c5b87ce0024005838918b30a143a94c57989e215a62acc010f212446488877298a70bcc3bb4c518e42313e47888ee989b12341fb4c4b84fe1d4a624c89115cb2b941484c47865a1e4a622c6791879310e36983c918832d7c3c84c3f800e002c2674c3d8b9e17f23eec7dd005930ee59285b0916f22e445b4c398eba19ec3b94bdf8012031c5ef4c379556195a61ac7510852297c167853c98671a2c2fd4c31985a16c2617c76105d21dda587c761161d30b644a88ae94ab001452a880498572b344874c298e36247648e8c27923e23a2612c7110cd9308e13d82d298432d9c3bb4c1f96ce1e4260ec5b10eee306e57f88b098331b2c2ea861e982f02a428e4c158cee1e0a609c3270f413046193871d181f1b243d04c0d97ee1d4a605c16f158d2fae3b18bea981319dc2fd486990d200b2603c12d0b6130160348292980712342d747bb8f7623e2600c923119f24144674bff82de0a3c56f8ac897fb249c3e084d497f717a43364bf9814e029402c4bf7800e00242f94bf5912e244c47c4a818eb2)) (q (ReplayFast.packedGroup 6 0x13bc2d785b101ee115c0b784af1b5617442e98da31112224c42e8af50a3a146c64680ab015e10cc6ca4da38ba617442e684d517c60e840318da29b5705bc257826f0fc2200c3a588a50f822bd428e851b17c623f464680ab086601a41728da9825e1edc4044da7895e09bc5708b1d113a1eec26a8be311fa147428d85cd0ba2174c2e783a1074601ac0348063015a36942768895115e16bc2d88455025e106443f88089b4b11746d1c3d11b4300144354d9f84de2b8458e87bb052632342e885d300d6018c17287a90f9a36761d184d49b3710646ccc7b110f9365e4ba856312e5364649e8d91127536561728a589b2720140974d91895e16bc2d8845b0fa6202409780cf01aa147426b888d1149363e3fe8a429b1b362c6c148fd85ba23f26c5c7670eca269a6c4c7671b0536166c28d87140615dc4fa4d878ace15b44f94d85943628042b18a0e9b0735744c241d583aa19c26c0c1e319bd35fe245848514c935f6203872e9af7265c34089929af3043c09e4d77846a08e40b04d75834a18ca6b9c1e31a5219ba6b8cd290cd935be01984731adb19d447281e49ad71d843ae89ae9ad325144a08af31269359e08c80909acb11dc1f64d638ebe1d745044bcf8baa1d545e74d61930a35746afc7551329357666a87949aa7354c6adca330d0228926acc99917d6265a6abc6cb0ca9355608a80c89aa728cc6a78a249aa3325c34085fa9a9f173c2fd4b35966a28bc3408a209a9b123400783fa9a9711ec3888d49805e169a6a3c5f10b4b09f43a945a18b4a00c42d04c9d8ec21d6c4da4c67898217bc3a94bc78bd618aa553caa714292cd633d868b143d247e4c9890112d1244e13f890d89861d4a47fc54711fd242e3af8761134d24260fe866e920f1d8461787730d1625e2482c2e90ec21a2c4808b390ee9240e33688e50d8d22e60a988b8920305bc56748ff8a46152c472802891fb09bc0b7828e91f7178c25f83af11ef10a41c748e58cda080c33a48bd825a0d7245cc1ff031122ae0b68ac6914f18e464e48a3898e319a450c6351669213e3ae8bc68043213c0104005909e0012016c8ab00591ed645587b4901722ac40547d391ca1f4a3dbc8e50f6d1ece47287b290ff239443f47b192061ec23f7c9030fdd1f9e48187e68f97240c3e5476f921a1dba2efc90d0bbd21ee486887a904b2434412480d92122032425c9091095208e48488228fd724243f547e1920a1f823ddc9130f750dee489837a829f244c0a7489d9226228a421c91310851f7e48f87de90bb247c450484790ba211a3fcc85d0ff1036e45c80da90bf22e44534833917222723b7c90b0edd2036483876e8e9724043a5480391fe1d2a3f0c8fb0e951f7e47b874a8faf23f43a545df917a177a1bdc85f06f509e64198278829f20340a740db9006036a016c7e100591f4e3ef802c80431f5c01047d18fa200823dbc7d3004100163db80048f6b1ed400247b38f6600123d8c7b100092ade2f88ab6976b1dac5da4c6f8c6a31ba614c757185133a63ac8ce897ff19145ff4c718d1631c264ac5cd1929163631b858c99931cf46644c0d80aa3032632c63b18c92f7e2668bde955b1d745564d2f8bc634ba641c75719052cd63aa8b3497631d9c5d84cdb8c6a336a605c63918152e9e2f68ba6956317a45584a3b8bda28ea562c75b14992abe3ae8aae83db07b45624c99887e32626a2c12d06ad350e077855f1a83009c1924d3f923a1e4a69ec4270cd934ee23d846d0e6534e6396846f0e6934de21385e90dfa19b2478c37d0c5d237e47888de9a6b064c1e0862e9a672b745f54d318cca14ea41cc9051071236e48988da9a5f1a9c336843f0c1934b608a82d29a5712742e44d298d421a8c0144d2783b60b423ecc7d90059349610181e69a470bec3bb4d218ae61e52032c06505f60a4268fc15305a11f5601088ab0fa934762bb84b509d9346e3a285fa9a331d441694d178eba345633d87749a27171c39a4d118e5a11243994c29891a30a464148ef91de23c445a4d0f95fe225a672cce50e3534365f58d0b96ce30e2684c13906d5341e3ad87748f9f1f243d6c7ad0009093e12780210f9e20ba682c1e105a1340e18287829133241444c84ee9a03056c0ac82d099ff1d3c2f185e703ce0b4267ec6c9078218aa67dc91d0e3933e63af877299ef0b5414081e699eb110c3614cf38dba1e42678c1e305a1318e1418c6299df13143a94ced8212037409e4137826e031408e4ce999d2187a613c71b1197309c4654ceb896a278a674c74509e1339e38e8ce58eea338e57f88ea99c30ec43064cdf85b20b440708a70968300b43ec87c68d7f1acc5a046bd8d7a009c35f4c0d80ae303266ec75d15692196484886499b717343aa86d30c4133663218bf099af1e4c66ac32d130d334e4c6875713393346516875713f1333e01280230d81333625f85490f0a2eb41a5c535041e0384550802886930d2c017834899972454459877701ae16c2664c7430e8e31b43c94cc787ca11ac23c872e996f155c2aa8028996315442a98028995315ac2da845709d92c26012802706352bce24686cb0c7619ec38d48f9935e0b8c4e2483f889212822c6c5cd16110a664628af30a0a231414c86f9045a1e7c2c68cb08f7723e43a54299918a141401a859f06821e7c2818ca90532141c41f87bb196e0ac46638cc8996f) (q (ReplayFast.packedGroup 6 0x1a9433687810f062a841e8437786ee2672452c845114a2ed415e437786ee2632593c6d3164e300a1bbc96906ee263a433c39102c62e321bbc26f08a636146da84b506ee2c044cb44538bc61a943c087830c1a112c1e8c0ef0ab50dde25a8d851b6a37841f7851306ee225c570892f177e262a1bbc9950bc212d413784ed09de0f046e8862f0d9208e43c889230fc20ddc0d382390bc2050c0a88da70c1e1eb435286af10ce1c3c22983d09bc30acc6f08833124e14541568d8c9bc312d427683c1132a17846e8862f0472377e0d38ddd8016054455e4ddb89da30b66168c02876703dc1d9899a9bb31f0c49443b3876626726ebc48114c90ece1d989689bab0f2462f43b3876626426e0c24d06a90ece6c2898d1b6a0ecc4c74db3879227421d9c3b312992c062ea86dd0f76217e4908790876712d413784d107660cb416e8b3112462484494883916ba1f8442187c3191a0a4427684ef057e35140b2803906ee02ac6d943b390be172c1d985d50bb61774580850d1b821abc30683b509c21e2457782b09ba711e41f24dc18c9612d46e08dcd89da20cc4938d589b8312d41e08dd10c5e1b2411c87910e1e248c493845316ba22dc2778da71b9a26626d3c083125d2c0642f85d50b96270c5808a290d5e18341da8aef09c21e22580c5d5096a2fac3668923124224944938b5d113a313c45b84ed1602142c4eb4b018baa17742ed84b50c8e12341e2871b1b9a193c057852087670ecc6eb86af0c1a13843c043b39602249c45b8c031b4e26dc4e283b30d4a18326d3c50b19722762580cda70f29217e25a826f17ea1eec3ef88030782248441a885f0f2a1e446e086c902c637446e98b011baa1b4c6ebca2f1972271a6eac9c31972289a580c6af1602185430783c90766178c4ec4dd397d61b745808a289ba317843154b018d5e183c2f08b011385373e1268bd29b9b00144358c0307a13726357860c9b8713041d7838e9b5f178430640f7932616841598daf01ed36e619a833314c936be6c2898d1b5e263a6d9c06f0f661fa26d7c99112d2253413784b51b6a05bc6dc8daf147236cc5984daf84de12d46e6816f096a172c2e78dc90aae36bc3ca8dc3146632dc47e8a51106a1e0c42e82010a3610343394daf8b9e174c2e885cd096a248c49088c316ba22746d74dcd8f7624846e5c795133937262e78dc91b8628cc47e82dd163a1e04429869f06aa093451b4dc982de2cc449188390f0a371e16d8c8c9b8b1eb43f680869b7305bc13784b51b6a36e43ef8803106a217c6e0cdc10a3936e64cd85cf1b722c7447e8da71b8728cc65c89ca9b4f369c66a4dc1856e32326dcc9210b9e26741598d8d1b4f265c65ccdb10aae15545288aef0f0503de6d38327197203dc4c24d9b8b9a173c4d686fb135d03de07b898d132236562b1898e81ef03dc3b6898e8fd722dc27688650b5d0de641a88fc81ef36544f38a1112f227dc502879f04de12b407b8ae1113a1eec26b84d50a360de403184350fd613b444a88af0b5e11546dc8d9b143936e663086fb1442287c60185dd1b470e9c00288628fd7135421a84d700c60de46d1886508ba22d46278d9b06f21b2450e8c610df6288450f85dd0c9e36941f9871a81ef12b41378897116213b427785af0b6203dc6d187df1112135c26a806900c60db41f88439074e21843f580869b4716bc22b837710ca222442e851d0a3602bc2198da31b3717642ea8d9a9b470ddc50e8c610df6288450f8c030bba3692432c37708ae135c26a806307e210e44324d95931626344c7899112d236544a64cb99b4632e26dbc26f0f7532e66c289a3136a26ac4b589a7134a362c3ca8dc1095e248c570889d16ba32e45f68be30a3a146c1f7839b00d6018c6db4da39b0a36d46d189f113ce25544f189e112e21e540b784b504de36ce491892111862d743f0889d0b9a17442e985cf1b5f147428d80af0f6221f46d984ec9b4736d46c28da313ee28044ab89f312e61e540b784af1b3e24826d1cdb5131e12b46d18a1112f22894137879512462484493888d16ba1f8444e88b709aa2f8c27683770a3616bc21a83f100c636ba6d1c4ad1b46260c4a589770f2a248c4908927111a2d7444e88b709aa2f8c27684ef0a3616c41d083a30736035401c8db89b47368c3ca8a1b1b2a259a6d1c26f095a248c490888d16ba1f8444e84ed0a3611746d14da78f4636146d389a9134626d44d5896b134e26946c584af0eae3704570889d197213545f1851d0a360fbc1cd806b00c636dc4198895124e22bc3ca87910b6203e423082271b1e02c26dbc4ed09de36dc07e87bb016209c43d887fe9b83268c4d48757134e12bc6c588971162248427684ef0b5e16c43ca879108ae03dc11387b90fa621ac44388011b861474452888d197213546e083ef07461b4c2484dc381ee010406780b09b83268c4d384af197213541f7839b07a1369e6698da69b7f27c43ab89e09b7b1d5c4f94dbb944a1d5c4fb4da79b6a369c4b44db9918211746db87bb04ea1ec46d2887d0fa218e420c8685115536de2e685d31b4936d63b3876d141d369e6d3898a9b6711746d284190c8a0e7c21b86029b631e043c2831514a1369e6d389929b5f1174432c3a710c221943d485d907a136b61998c8e9b4f263c6d3894c9b571eec4904da79b0a26344c88d95895e369c44b88b109da) (ReplayFast.packedGroup 6 0x367c1494603929a0224414826f1b5215842b6878f1c52385c42288550c061e1416d82bf015214dc262898c8c07153c30182dd162e389a714c2b30d921e0c3c082db0a9e323418d8b1d040e0804429872d0d92389c4e386cd0da627144e185e90cdd389e6a28355049a38726d4c94d105236a44a68e1712463572301cb1714a2180a70bc8c31072323416d82dd1c2e1e126d4c2b30f060b6c646883515ba360a414c16f1c4e20a40b78d5d0ac215b42b98e291b521a9435d86af14f60d2c26289fd0d9a27ea6d4c9f7098a0d2c2a78b171b5138a60b781630d920acc3c187810a9e0c6c1038e2913821cb430789c70bc238ae36989c29c531e0c10382db0f1e15b43648e29163a214c6a28355049a1cb470e4e298f06081c16d816b02ca1b2413785171c160a4403180690e5a387412686cd0db60d544298843057e0af40598ad103a138764a2850713f920a60b78e2710520cd470e4e27970a388670d8b89171636a65288d8f94421b3450f48298a2e24a43e189211086248c41489868c07271436689c68113253430185610ae615c42b68d8f1b521e4c193833319ae387c1378e21106a20f43fb8b851c362944044834b095613143ef8e258b9e27ea044c77f14f608241b58df5023e01a4574809d0fa612cc3f880889c4309bc14980691be938561d084dc9b53248c49288c31072313c70582e5191a0b6c16e87850f06153c70b8e15124620e464682db0f0619dc16e87851186385c2a7826f052601a41728e0b124a313c6d485fd0b9e19dc5c58a511c3228ba6c7c94d02de363c70f8cd69b1f25340b5816f0c0615b42b885730ac2248c4928839189e382c6c78b851c2a386e2a78b869c2b2e245c58e1b13ee14145c04d8f924620e470589211086230c0b5816504de145c6c78333065a26ec3ee8a43098a0d2c70b878305b60a440318e151c09363e49188391c16230c28b8e211b1e26ec70b84c50695388649188391c162484421826f0a2e1e0c16d8291057e018c05987fd130e24a43e183550482290a301c94d04de1e4449189211252230c41c87c305ca180c19a8e0f1c42323414982db00d21e143c186771c2e367c3f58b89127e141c4fb4d9f80d236a42fe87451b3d388619a879102de387c70ec9290f86383c4c342e585ca05ac64646038a2e25343c889231242210c49487c3105220e4705826f1c3a33547108c8d05260b6c03487850f06153c3014e1d8a2e25343c889231242210c49487c3105220e4705826f1c3a0b6c14882bf00c601a405987fb100a04bc61d4e23916e16c270ec517129a1e444918921108624a43e188291072382c13788c30f0a1e0c2a78e171c420a4c03486038c0636a45c482ad127d36a62fa864317162e0428989448c0701a433b8927116e248c4618e1d0c060e8c6d485b09c4305bc70fcb89132538764928c4f1c3719dc58b8b891442386638e871b048635fa70bc6770a9e29ec5288b170d7627144e389c10b9e05bc32185fc905320e4705826f065a0b741aa8c8d05220afc15e8241048e059403180b30ffe200441481d11c2b1ec425885db0fc1384e0348d45163e0a42708c4ad09dd383e16e812506ad383625687e09c1709bc173806b0521363e49487c31242210c491883904de0cb416e82bf057a0a441aa803b016608546c74e09821e0daa703c29101a20afa702c7fd104a0744160803b0165380e00783fc9c0317843074dfd8d1a122c38d4de982de180a6aac31515de2a84226853b1aaa139a666c0ad133633344c54db581a21f6e11087da86971e143c0834b0a6d369e5288782999b0acc468c5490f0a1e0410784bf199a234435286b900520384075853b09ce36462398c9891a315243c28781041e12fc66688d101d600a4550853b1aab01246aa48d1841e12fc2a484e70a1611341dc802906fe2342056c0ad12d13056374862a815b02b44c840f7908e24a2056c99d1bd203dc4a6899b1b6a02b46fe898f1b6a1e443648795065a0ccc19a826f131612bc60a8e010a0e24fc6c88da7116622c44a187e1113a194428d4e01895e09bc0348bbf1112224c42e8af50a3a0adc1484c1582de141c2828ae91b2224d445983a1111a1352574c06915d22efa056c923015a159c4f18839111a09bc2838505127627440348293052205940b582e7177e1374229839d0f9902b6056898e88a712c425987a8815b248c4468c15015a262c2578bbf0a0e250c229893e9beb0ab449740ad9c0202b252acc03128902b6491888d124209bc6fa8927116e22744c584af0fc214745df85b10bba02ac05780ad14aa04ba700c9290f86248444e884304de0cb416e8d45057a141c49b84af176937fe49b8cad126930560b78923107224841378c8d05b637fc3dd8c15095e191428289cc9bff248c41c8c8d05ca0b9c1378293124e22dc49087450ba6174428385051b3e24dc4e6805d0f6216bc24387d0982b248c4618c150bf9155e3c187850aae29426fec567131d37ee1b683d29bf31234366871a9bef0fc42d74df58bb612ec3dd4df38332065c5224df1890e16ba6f7c6110c1a08340c44ded975212826f5c1b9036e05140ce4de98a0203da45ec24d1179379e4c785671321379665b8780876728bc24689d886ef106443c87cc81ef03dc1d9837713351fae2568923124e22345ae87eb0fc1378e44584d49bc322dc2d74da78bc6)))) (q (q (ReplayFast.packedGroup 6 0x3a8428783510b56265c36689890c8e39a441c8b5d0fea24bc4c5806905ce39ec7088b83100e02140994b87974a154c5c34db19b62154c7554221844239da759ca8b0fad3ac63b383330db61e4a582c6b916093abe43a883c9d5b0e741fb4eab9b62369c1898cb09d531b343c94ea78baa1eea752c021110d3a8e1d1868d1bd13a8656d8315174936e62f08b2898e71d9c1968e771bb21e52404c2e7001e0b943b3857f0afa36e43c986db0fa6290c4048e7b0266122463980a09b731e3c6dc84890e3610ec701422190aa214c428883910862b741728c8d057e088415e4e9f8c3e1d142764e9d90263a743e686910ee53a7617687769d3709243914deb9166332c6f887cc90270bac3498774812f2d744468e11012e2f8a219c88d16ba22dc5f184331c21094e3ec87dd105a204c6f5825303ea0bac3ba4e99825a0d6a74bc68f0e393a562ec81970c413a4e1bf843f07713a461968d449d1f306c2db4e8d8f961f42745c7c311753a2673f83f69b3f058c6cf43c387863a0a743c12b0b613a162e68a2c9ca708640db47e78fce04c25e1c8390521088658a879302ca04041108a430d9a2f0a00dc26f121e1f1415e8221057e245441c802d0fa6290c4158801003612cc71980b302ca394a59ccb39052131b625e84bf1b092d1637183c718da2d12741c4b709d93a066178c1b0b5d39fe44a886c9cfb12b427643d3801e0f4a702c6cd1c0a290a6aec7671ab90f4e70183fb07260f4a73dc2e705ca298a73cc32d1cef0b746e04e75865a1e5266bc76719ad398673085349ce71a743064e718c2639be45c86729cdb0cb4735c2dd1a8939a6244867d0e35399e2f88752815702ac28e4e65801e0fe2731c11500b1398608a853a9cbf10343364e559086214a6fdc00f07f637ec1fe47db84de0a4415f82bd00c604043ed4e4d8d4a1e1a5e1c82503a10b9e13782e71785388e1378e289c0f071c3374d93866a0ccc52148d789020f141fd403f807e25a2418c6971155205619686e0900b10f425046e185c6351201fc03f133910ce04b85b0811317344c9403f929a264401f82b3011232742198805131d10ce21984bb95ea246c6174433865a0ccc19a826f05d23234172829102ca263c2b38c2f121e246442e8add116e12ec370805d086512ee6178919116e243c56e88290b621f6406a8d928867159c41485af1486298c3d684330976146a402c5670c9104be09787e78fb22012020c0fd008202ca01fc03f1339194e08180f9014101be083856b148500fe4c88653011200fc1598c9d00dd192672c879480df145c13782e9102a30bc48a890f10721f1456e8291057e1e5401d857301661ffc3f3864900dd205613782e91a46245448788390f8a381a370cd2316720192324c5710ae609bc1748c2f122a243c41c87c515ba0a4415f82bd0f2601743ed403f807e2532207ce23123100fe32982b30112327401f419d8da6266204dc039097213ba01fc5171cbe00fc174826f10720a4402e8065191a059448082e510360ccc19a8c2f122e243c48c88df0f8a2b7445b819d0f22026c72a87cd0582208c37087d881371e441968333066a09bc17488290b6216bc0168a43013635fc24388151062235c3248e04833b0ccc19a826f05d215c43c787dd14861ec45318e05081e1a1c2ed8654807f20e4174826f0522145c6178919116e00fc06a85b10ada393201fcc2f123222dc4878add0f8a0cb4199833510520ba441c8c8d02ca2404137829105ca206c3e9802d0fba290c3f48809102a20c446b87cb14c63814037812f007e16dc3f08d7f090e175412980130339397e48a8c2e8dc31b840e846498dba094c0cec649033a06da72ec16514b1396e25c804109dd395613782e505221edc01d88010165194e329899c9c9703e42d8465381120acc64e8e4b1caa264200dc26f122a243c41c87e10f8a0afc15e814d0ca6074400d816b0166018c14a4e599242395e57f8c2e9cab30bc4878add0f2a15c42b9879305d209bc3e282bd04420afc48a8839111a145c72887d314862004059806b052a135c0a38e329ca701ac14a4e518966018c26b4e4b8566022464e8e4b1321393e54a87d6903b15f440e4b5f8afa2d7c5a24e4b929a30bc48c88b7121e2b7448a8839111a0ccc19a826f05d2323470582e5052205940318e4a9c9b24bc283898c9c970e5c414c57110510e5e3ec83971485022604489689aab15243c08785097e35541a54e498b9e25f2723cb170f0539164bf86d312f5390e4be86cd12fd390603380a29c7f1e143c186bb14f50e5e3e683970f5938f643d8a429c77174c2e887ac9c7315b470840898112264271bca170d9a2852044c089133538d65df8e33896212cc3d64e17907a1f0441d8a8b1c2d38c61c886109c5f178c3074dad8bc237441f08abc999b05640f240ad866a36b2044cccd015a02243b3899c9c5b386c5288b84811302244ce4e2985ba384a713c4ad140138866248be29c3b0e8426c4e178742191426a8745159136a610d822503650e5e258839709a9367e1c886129053116c2d746039162300a044c94d011220a43018d9f0ada2e141378e210bea19dc70d8b8b1b5201a457482930e8a20ec54585fd0c862e0428289fc9b53294470e86cd13f6294428389429b3f2e14710894d170a367c5c58e1b14a235626cfc67704de248c49088c31072) (q (ReplayFast.packedGroup 6 0x1c942e44aed8c86387a2e8c64507422bb42e84f2b85de05c414b4f29896a158c2764f278c720f241d08e649e4b0b7413788a6900f12d479245d182de201c3a38ac8872b0e542e885fe9e4b15dc2774f23825a0272790c2ef048a35fa78fceed0e922efa78ec32f1e370cc45324f198eca15dc3ca4f17896a158c2774e398eae38e278ac53508f619b2789c70101f716643d340f981f203ec3ca4f118eaa00fa787c24d05e6339a786caff10a53c263b087748447088c7844f0b829605141474f09842e0d52783c39314b13c1618582a29e071d747534f018ebe1dda77fc4af09ad3bf61268efb891a1c8277cc2ef02d60a3a0f9c1f306a93a3674680109def078433a4ef584760d32779c1e106860b62778c2f306a93bbe3668c6a9ddb0bcc0348291107a20e43e0891509ae1d046294eeb846a0b62624c06918922f0270bc0691c2d201e0b78645100d3ba659c87749dcf1b3466e4ee5834e18b2771c4bf09cd392e2b387650f2a147419380a905a5383e1b784169a4312bc69048498ade392a17ec7b710920bf25c1c643170534860348c4086570cac70743358ece0cd46904b3d8db22cf2770c43917d93b7e2be835701aa2f8a2bec0d917c5027e2be809e84b3096411e4edd8b121e8a76dc56318053b660f0866e988f1d9c62345f795fe1dcc57087bb0bee135276bc75b18a5203e08d811505a905ce229880f02e53b562e885d30f51385e0b78e170525201e1d08ac905261d144034a49879217545244ed382de190c1268d6d10aa0d52616c4ad185a2ee2768c12d17823b3e44585b09d9b0e840b78c8a9d970cf43d14ec9980622cc4588b5d15fe13b43a087729d8f188c762c0851be53b0e1d1839b14b13b063ef890e9d7f11cc29d4ebd82260d1a6c4c56d1b112ee63ac8bb894931b2c5244ebb8d2e0bd43be4c3d82e230f275cc6a90d4e00a275bc02500461b1262ecc5d0c452d1e5a383fa948b0f2c1e68a449d6b0c5c18c802895971e0c3c0831706322b2a759c7831d5f1e0430780ef16d53aae22687809d4323442a487850f020c34187844d005139ee25680691892136273cc6c90e590876169820105b1052610e8149039d397661182d70466349270fc2f302de35b270ec6430b9e1b342fd8e0599b2371e46088ea9707173c7598b829b631a2c3b94d6d918620e42fe8747051d0e9621a83a49a473acc2fd4c6f888200a2622c5d3182b09c43f04a5782d2295a247c5e91829118e17c86970ee90fc62e982710f75041e3aa8c6f0eb61a2c691875b0da61d546b6879108c60fc43c98c45020e18d42e6868b0e361f643dc888310d63234231836d08720f3c2b6848e9adb1d6c3458b6887e30fc43ad868b1a47244447543f18da618d42e6875b0d161c6c1f88c8d8bf631ce54589170ee5311636986350d16088c10c8cdb11961c72620c2e9174b0a44573cae709ad2c6e088808c94c317ac44cc5ed00190196691874300c9202602e8273052119262ea8a608bbf1d3c6b644db8dd218b2232c57713ed0fce130836a878b12bc28e425380362532099c14703de074204fc6d9078a310200dc133007e16ac04f899907e6144428485030a1e006a056cb1b121d006e13782e90ece02b41298c2f122a243c41c87c515ba2edc15f8793127204042bb801a815b02b472b88531cf10fce4cc809f0b56144428485030a1e09bc174832d015a094c25d8333066a0ba41378e0b159e0a44172816500c630bc59b839684a715f42318459172e24e4323800f176e3abc1fd40ad926e27844e68647185e245448b890f0fea20e44388c4f15ba202204fc7670a221424281850f013e192413782e9185e2454487883915ba262c5db80ad1271027e174876704de25144f689fd13b62edc03484ad013e003c41d8835107a1f7c48a8923161a22543e087950f2213b426c833506660cb430d846507e6094a056c4bb095a1d9c3c88beb0da61b6426d8c2f00c62454056889889b7364c174876704de0a540b2816f185e245444687e109b60dc42ef4851921e217428d41338266253215ac7c110050886256895482671d9c137803f02660ad44288a3513920cb416e822090a3158413782b31332144428485030a1e2e9442889bb13c224e416e8e79163e2eda5d2c5430f021e14584820f0636038407385390b9211a425148518ece09bc2bf857d0aee26f419682dd1cee215442988511072210c56e8c8d05220b9415f8eb10f2605940688e049733083c18d42b5933609bc2d589990a221424281850f174a2e0415a8b99127227840b780691b620a4c4fd883b15162e0a15acba50a1e1424288857f0afa15dc62282b5107620f454587c1170624fc5e089e6856b1d9c15a892311862e0c49f89e7013e275215ac6cd0ece3ac43c98c7302de2e0c64688bf056a236455a4c73927e279c4ea8a431cf6027c4768e68988b3114639883d0f82371c6d889429b8f36c44f589d9095a01a470e4ba58a0626342fa8ba48fc7190c5c145818fc61602639cc4518e605bc6e34c739b622f845044c459b62287a5d2c5771c3e263a099c1331749027e00784ad00d209bc44687f510721f8426c809f05260b9c172839d06e2020c72e4ba5933231cc4c34133807e26644cd850f02662e046d88d591246230c6d8899713262e0e0b78c44900f2b9c26c41339d42356449189250a0626342848511189e) (ReplayFast.packedGroup 6 0x412e213842907c9412668d886ea08f0e841e490458c6e3252821c4ad0b194106220842ca07f158c2d7503d895a3b043b9503b935605bc4a7491f923e253281cc117068d40de29e853501c6032281ac0230abd40ce4d8868b135540c602780c8989b19041d08c4ca05f18dc31a89da9d0725fc741897aa05b21c41fb4a5b896205a452d443d88d210f4252502b863e14f429a80e30896157a814c7691833393c60c5027825a3b3c5df4f2380d23c8a812c0eb064916762ce90238e021e7a810c7030f413a26256863507920e842468e891771407e11d870c994f0d046534f9382de2ba27a3c23900693a764c38eed125d3876776893895db1d644ca428d95da257a0fcc28d03f121963a2886485f30bcc17c4d898ec23a7200dc1af003531ce31b8c729aa319e470e4c41895e310261ec3511b11094e3c5825297bb0a1c7c94b018eaa2c0220ec5ef08391c2e3258d508e1318d47a346858d0a30f22aec75517b9156638480330e150bee2ac80250ab90be617d82f89f3f19047cf401b8f16006a63cc75d18f13fe63208ff8988309bc6204d898eae3622129c28704a53e4e3c5803e96031d8c5804dd58d96375274fc7591d3d107620e8f92903b1d5c40e4d2184de34826d6cdb91b5940363ab900c9f17173c7c54e758ece39d2751c6431d45401e3b0881281571db40554da586e636926b7c47b1add2f762ea8bdc9fc31d8480348318c7220c2524c63b14913de62e78f789f0f1b747c34f198eae3c62403c757100d35d62f68d749f0b17c47c243a586de0e926e1c5e51b8533361188ccc9f3711c47f046058c0a3e6a7a2c1531e892c6e0278b1aa03b31ec4c44b7796ee00d2182c3050f09406e39f879091e323c41db50198eaa15b41e483f71d3e21b280bc2810ea540562b385aea027003c0dc501185521452807c1510c5d0e2e1c5842aa01b15b45f54433922a10cc48c4df98c8e37e2805cc3f0ea540263b082e91dd1401e1748774a00b056c0d34c738b9a31ca801c15b035940060a9818a9fff0c2c3c34b4196820042420c4c51081346e57088c11a351f3e00880630f9d09461ab835d043209427fec33d0f413fee1c383ec9a37346c26a4ff9874232327fbc5d3028a17f27fac6f10c593fce00480789fe330843c94fef8c8a003c096824d091a16d445988b5103621c462781b91c0617e45e94fed983632027f5c7570ada12b42768d0f19013fa63e480129fcf17343104fe582a2062a69fc6cd1a7e33627f1cb6719013f861c283e69fbf13243a94fdd8d3e1e02112c225148533a61e48ce885ef0bdc3bb4fdb873a135271ac2451c693f66349824b0e393f5e1e484b710d93f562658752903b225456e881c951b13345464fd38c8e2d660078b589fa30e443064fcf924624844468aff09aa3f363b98b6d87222db27e5c7611f930b8c3ba4fc788b2119c38d4fc5885214d2608cc1106a93f0e126835c9f830e043a94dd58c7617546ea4fbf824616c238cc71906b13ef61938d449f77031c16b4fb98d0217f27dbc0a700fd3ed6179829081ab0354752cea509213ece4428490991b1a2c6464c798cf631e27d8ca95124a320a7d7c4ad1ba93eb6289850b00fd3eae0968c3a9f530e0c1de4f798c823de27d3c63b17a93e96063853a9f472bcc7d0c8eb15fe30e27cfc48d07421c6c6e385fa98e70e842c685fb0e8231ca7cec38307713e6e1c18f4e9f330e846454243896a36ac78c41b79a02069a029c05300a21d4a0cac243032a06da7cbc7410f213e562ff874705253e4e35383ad0cda11e41c74f9184f6261c7c7c2e313092ece322816f176623f27c6c30b04f60b427c5c6790ca907e63ae8aff15c21d0426a8e5100d607e43be4f8992521f0c1aa4f878eaa31aa72ace5505793e160f186729f070c1c18480289d8f046c01a44b7959a225474f84ed09e61b8c3a284b709723b1a74fcacd112a3a7a7c0c2a70552005a7bfc0bf01e13df628a801708153dee1528df5178225a27bcc67917793dde2f386129eeb113c07780289ee722743b2851b078a1e5423080ff0076034411387d30fba290c40087b11c7602c413a87ba9ee33db42a98cb1162e3dbe18687829edb1e143c0830f162d2f3652883190f09212e0d1862c866f1a545e642f985d20be419b884b0f99035e6f885af0b62120406b8a649ed72cb47b28f69806a167c7b3c3410f453d96383833f0f413d8e2f285e700193d8613e8f5f84fe00320fcc1f914ae10ec7aec02111c61a6275fc4bf1d7e2eb27adc06b1d0e222c5f1487f883221fc4004f5989163cda7abc04d00f93d5607580789ea725bc4bf89730c760f2462f8e838d9625f271ac24b14c9028e1b68e82802b01a40968f33014638d43e480149ea303bc07182d49e9f11341dc4f4d8eca15dc3c84f4b887e10aa134c20704d13d2607080c89e8f1a2c5634f4583fe07927a1c0e506d53d06074813c9e7f038c0654f3d85460a9c0c54f3b90ae313c5e94f398afe0cc43cc4f378ada16ba79ac2f30ef9295e1d1839b14ad36a609d85c8915717340b6816714b236a20b3cac71156059a6d4cdf3148606cc0fa8a6294b306646d4862082db05b40b3c16714b115f625684d902de3ccc1cd8293052e1d1c139857d0bfa1ec40fd87d09e6705a413882928ba301a42e844bb89762b3a798c5e90dfe3b62797c6fb0f413cb62bb8bea8e4b))) (q (ReplayFast.packedGroup 6 0x28c436e8a2aa2bf2b7444a87950e821d8c4ec8a27177227ea8aec59922b729fc29a5159944a27c451989df147228dc2e78ff8a2af455c3b38763135d455e4da876b146544de0249136a2ab35ac4d9876b1461454e59a8774a2a328944f889df147228b46ad8c729aa7354c51c514f93820bcc4bc514d89f60f928a5c24d1381447e59a911f1445452646088eb1312265c4c889991bf225328a3c281046e45160ee8160a2870d1401a511f946219e451a510ba216447a8a0cc9d0ece26ca89fc7950f26445c3699118a27b08ec119866ea23f447c51c513b9abe267289cc11b022614e21a7c03100660d3a89bc0df019107a601181e897a3441c5008a2d17a2277a89aca491197232c579513392f625cc4be8a4912dd44c60ad8752a25f257c4d689c31cee25ea896ca13135a270c4bd8e6b128144ae4d889c712fe285c7118944a25327b425689fca24f27ac2ea89e8a24b269425689a2a24700cc018834c8bff325c2ff5121943e27dc50e89d5079215722ffc5ff0e1625f40b78960a20f441c6688a00a23f1d6c3b18a30a23b287c36e8a1ca23728e44ff856d1431440e88189f6a233284c2b689f8a22f28dc4fe856d142d44562f68752a21b443450051139bb242ca888cc4f220135a66b48942a21f28a41e489daa21b277c51b8a331baa28b2668c75519a12cfe59f900c992f325c50f85d5143944268848a00a2171d6c3ae8a32a2132fb44f851078eb23342882c28119dd440e2b68a1095db2bb44c65101931226644cb899515e6264287fc30f005111162038445076d43f6227866c9ae300a42118d70a0b709ec33786a11a5204467c1905a812708dc1a6404f8222013c04950fb8b9e348a87cc3c9095a0fdc43a88028647009401383229f8b0a0c16c412389963f12050c1230b62041405046df83321b7c3104c198baa306252dcac91ca2137452d84d4a1ef0c5c35b87829e0b09ec78250f5897e3afc64c853aa1e72fb426a84af13e543c613b87dea1df1bec3d350ed9ec21d4a875c06912d1022e264808b09fd43a62f090e782f22af25b6cc4f10e61c6c5b683f69d1b04ac0968e8ca1cb1784316431f863e102a5f7c73b17dd438e2f08b76a1c319ec78750df8fc619e470250dd8df21e8286dce231281436633d8ee8a12b1c1484a4c4180d2267c62089c89c830f840064aa99e8e18ba123c47b02362aa20f9c1f3048e06e2093c1271c81435e399872b0412099286ac42903c9339e1268ce6a1370b8c370885315fe426a869c7010f4d43467a784e6a19f11ac1f2504d8e0a4132866ccbd098e13fa830c58b20c1432e0ad815503894326256875717e9431e22790c706d603a4156802904060b541688ced02120a0c2a180caa18f113c104802901c63d4416982290502099c34f81e69d5b3b8475650c586821e82534ca690a6d430e25f8bad14d314d405f8a68a1831d6c48a8c52a17f1d3433a88e5199942f6266800ca1770d5458f828e9a4f0c3469350b98ed61da44d34de38742378c81f50b78fc62b7c4804c5582f218425e7c6dd18aa2f3a85ac6a71ba218b483181590ce942ce1268e98969b1e145a687809ba718b46e9862e83bf077c01a50b18b461e9a857c75102f60c5c15150ad8e0e1e82855c2d70226032a854c75100ee0a8a181c303060200a2853c7850f020c3c582441188222992852c74d156e19bc53c820f08861b1a0fbc5cf109e1a0461b41f383ee07ca851c1d705a142863d087a3046a427e23d8034a13b1bb43778034a137145c485877685fb07ec17e4f3f85ae0b440898f3ea1330b4416981db017e00a284bc6f3212b0f6431850938d3e19c2848c54b0a8e00a2847c4b50ac62ee27dcc5cf1f714236105818ea1173ad43c1820d054542262b087a2a10f1a046395085824a15bc20750838816144c00b508194a219ba83fc30f061a0b0c0148a7b084614e283ecce30e3540c623a84c50a7a210429a80e3206141ee023808c9a5b046c6964481878e12041fd50798e9e18bc5e390778472069a83ac5470a7541ce8398a390ebe283a839c75b0eca2832837ca350eb628da834cbcd20de1a943bf8a510d5a038c076906904f60b5c0f18f3ca0d341a44c241e58ce619b411a81e4a0e3023c08e506fa0d21e0c18589849d2f092c74b506d8dd635c433887a10be241ae11981e4a0d31db45e6898f20cf15342a78eb51b4d2f365e687809f2f2a5449288d310661b4c3ab856d1f2e2ee2832c56d1885398e3a7874d0232398a831c471070a10aa830c4230052151405c8536a0bf05e46bb505d8e0e1e9a818c1112061416e05f82d6a0b3045c02c50578cee11fc3954f37834a00d2752c56d150212b43aa875b12462484493888d16ba2bfc45b8bed17c613b464087771e6e0e8c06c83cd0d2e3a927f6c7330e5a11fc33b8fed0b5d070e0e18016a0ab11a44025045895a31ea66ec72d03fa099204bc0970b61307e25684af12e616544ba42ed8a0a3e6a10acc4716ce3f2a0f7c3a12089036e3dd89210f3502be3ae8c1f19090186642891711be3374557890f10ba313c48a88c312321a042e7875d191a1a0c2fe871b0e3a0e6c0a381ef090a08546bf8a43104a21ec71987ad03da105c057806101560bb42d680da89eb15fc3ca810309e9414e2c38034a0a33f2c827cb671ce91b9e56e885d0f2a1e4428d822708c21b9a826c7070069) (q (ReplayFast.packedGroup 6 0x271295bc49923ad4ad68cc827b03fe49ea959c5cd16a54ac62b689faa55f27d44bb8e7b12794ab618182d4a55725544f589e71372437c4b84c5193fa27d44e789571376300c246824d18a222d2927d24f23794aa611a82310c654a9e0928a42a54b0c3454e4e1f9c3e2452951c8b718054a5e94b8980a5431e1c29d8e610ea60b147a4529fa2aa48a2940d11f250228d2948cc9725214a762c9859700694a6e23d870ea533162c01a529793ba27bc4b28a231c2e251a880c8c111d644028b8d17113894a568859159223e26644ca92812527041c4c95281946227744f78a2325022862948c8c3119e17ec890528fa51e353c4be51f9932647e44cd528f9a9e37a44b0528d93b225844fd897d13d6250c945c4ad0ba14a26256898ca50f222444a9204a47f173c51848f99462271450a894311f247946a2484f8b9e48fc427528586d6097401a521fa43e1e42941c6792503173c3668f9ea4ff25c40b78954a4fb25f44f589c5142a3c8c4a1527b9f060b42906c30103a6483293cc4ad177149de006830119e149d65138a3313b227ec50a8a2f23ba3e5c5a952738dba265a539ca730ea549c633982cf0ea549be7d2800c99e30a0467842c7858e19ca8bbc28122ed49b68ee8790a4d7031416c4cfb97d61b3467d514588ee11ec3194f37850217b479b9144a4d3075c0b0526793321f8c4a6506593b228bc8328a14986f1d7433d8c371a2949961798d14833f1d443a6819ea14700a418090a29f8728bc4e28fc312c145de0f182d89faf2764513894312c23f5c8bb526384f61d4a930d1150019497e13d85ed02ee06848a2419f806a067c8a2470b8e162904427525d8a5e0b6292dc0c50b1614e292cc6cd133145168a28034a4af166c01a52559f0a0032929c66d1d0a1c42928ccd3248d493e01f9219243626ac4a7896b133e1b3486f524d92b626fc6a88a14a49744ec9234d4980663522924c107135545ee8bd89f0a48f00fc4c24f15a2764632612ce851e2a30928c5d18b1ab1490e4c29243144249164b1897f02de12ea921c907123f245441c891ea48328744af89c311fa25ea91fca410bf548f68888916a4771c0c01a5239895a322a91bc2a3055201ea91ac7510a763984634504fa09e2c3a919cb0f16ce311a918cc9d0eee46a44da896b1dae267a917c777235225ac629899ea45b46a4903896aa4571ddc39f8761134226b45a989a4a4531ddc3b988f90cf626c458789c6a44f13142c28534a44b1d9c73a8e2b0f21488e623896ca443268419689b6a43f1e548f286dd2429487602d82a2a43726c4129897ea43326bc129897ca42f21d44794afb898a2bea90ac9ad065a270a713ce2713e148462c592110a7147160ce879097b72f6c62389b3238a26a2909c25312d1484608485c8a41f0ba44b44f15884e3c52906c255042138ae71589c6a417038463442c1884e161c29a41f58e4207d438d421f85820afc10f81d0a41330bc4d2520785e6267a902c98917722652901c9e913c22ee44e651f38ea235dc53f4f4381d63d0a07dcc9923e603ea8a5d14b12b9480601a8d75001947d64f391f513dd3a1633682350ce506760ce8994986728947428c32a3ff26c4617897ea3fb030c00651fb932647e60838998a3ef3f844bb51f593da041c4f451f388ea3262829c58b20a507662f881d90ce52f6e4e589bb137e45045ed407380e600328f6c53523da14ea8f8ccaf12d147be4fd8a1523ca2cc28f6c115226d354e5128a331472354c5208c84a3d726ac19689c0a3d33a4c1dc844b0a69479e4d9832d139147964d7832d1389478e2a48b94a3c333b41b551dfa34a1ddc64288f8a3bb477436986cd144d477651486dd145d476e8998c2b2365476660189b6a3af161c23e51cf84f6473a84fc233045a084251fc38306fe132c339913d147e0b3429e811b213d47560ed86729867289451b8c331471474e4fd856d1429467e08d919ea3a329d43a94e259c4a27da8e7c281031947363a785f1234d466613d9198a39744f40ed866f0ce6109c38851c9932e19ec4cc517fa2fe28028e3c5230cda11ec38851c5990626928d0c4cb2341470e3a98d471ebd46860048429234147064c191bf976e25228dec03f136946ee50d89f11306272c8138948a373151401451b7934627c41298970a36b30bc8d9c97f187225f28d8c0ed01de0a8a899d13312fd46be51889dd13fe28ac5248a34a35b08ec3cf51ab922600328d4c2e905c625b28d3c059001946964d58b0f1381468e0bd800ca343466c29e519f8062044c64c853ca33b3ad462c519b81c6044c06451999f060a8a8cbc113001a133429b5195818e00328c9cc011f0d464654691690a69463e01a84731f4b13347d2517793b2258451389fb22ee250a8c6d187133945f689484ad22f9462e4928c4f2202266a8c4ca331472277c51b8a2d1f46286a8c3c96904a626128c2c4ff0a0e2c6a8c1c9b31472094c4c04e439c86260a8c0c43f06fe0eda8bfc9a504a625ca8bec67b13f545ee51989df146e280451683c9095a17543658c5ea2f3388c4a35177879239928bacf87079230042ae5173946619ec51b5171937626dc4e18a49138d45be13782dd057d45b60198346a2d7164c01a516986fe00328b3d03b12d545964ea8a1f12ba28446fc8a2096332c647014c9587923252023c0470019458e1be83e4a2c3) (ReplayFast.packedGroup 6 0x149e2ec8dc483b329ec29386ad03b14f3e26b937980d64de29e6c9b1129e2fc44cf53cb92be25842ea895512ae25844a584ad26a94f264dc896d180a24ca791c9a9134625ac4cf8f2312614f1e23a842ca78b28540968942a787002c2f28c58a783150c3cf93b7278213345f087a31e924f0c80f53c18f3e150c9e053c388ea14e29e0c53508ea407c3d153bf942e27b44e3897f1e4625129dec9f713fa3e2c4fc86cb13f945b6018916c819300c40048425019214f2568cad101654eee4c58969177e24ba9dcc9790b9a25ea97bc47908ea4bda9dbc031005e1c329dac20f05454ebe75c86610a8a4eba9d9c53d03b247f269ec7011a794ec68dc90610a694ebe05c8538a06311e481853ad824640d486a5209a41225ca983c6770ee543562148123260e43529d5c17f0019355e2ea8d569c3325344cb86cb1c31239621388e4a753109c48153a7a34a4e963b9877720661a2c17189c6a7471d843b949079452241c4d650fd884643f29d0c025089e2fa29cfc9ef13fe2f044c0539d868a4e16006932d899a4cb296bc5e325ad41b6375869d20da4e14395539b888214f2982c76126094e665d68ee3022644da861c4272185424e11990930a463f72229cd2925ad051e2e687610eee2454461931d121e1f1444683a1159231cc26a84dd0d2e1d2425882bf057a03440a384529c0f0b8c3b08aff10863f2c15e86771c0d4d563b59354a72f32144ff5393a7262752969c52525a54e5681a92cea72728744f3927913ed4e464e689cf12de12b49aa538f935a26944d0912517714e364f489e1256627329c5d15523bd4e261a193879b020032784d1a91e114e165b28599094141b6012802720d94e0e56789688cd71d34063866b1f7501de0118076a6ff16c49bf53818b2a1e7a836d06d005123de26588f6a6774cec4ee506d884641b29bfc9bf161e26a29beca95189e1b5c7f382170e394dee0ed936f14be00329bcc06314ad4dde2a484bf0f0a1e041858eb5089a110c6d0d1ed1dc50f3e6d083ce90b7216c7c353738b9a4dca9baca510a9e29e43c25373958e295c2fd5371895a217a9b7c1db1f75217e3b3885f1b6f1d9c6db536d88520032698c0bf1a6204429b5c05b2115419e8338bcca6d300349b3c0c72662239c9b2c33b26c70ce401a50c391ca430a9b0c107142d4d7e0f18160a6bb24c44998b0f128d4d6e4f6810713dd43c64fe810713fd201639888050ce1114e3e6845321e21ea29acc6a125c14cde0c5815702a64cda934c28124d1382608d8e08a6af08cc169535584de1f7a695c301060646e46954be98a6a2fa429c535395d6302a5d5c54917563f743c08b171926038487a8ee283ab34a437781d4a6a30c0c19c836aa69f2fdc9a6c2830ea54d2e4eb89d919e71d8c6795349934a09bc4b95347935209bc4bb5345939e15b44e9534392d639d44b64d9387920fea520c30321311a166c9841688c71a145208462a6831a546404a5b9186223452d533f874223045708a5a978b137426a806b1789435600585ef21a94cf64d48c2f12ed4cee4d08b0f136d4ce605f91b92606039c2e452e188463e1282cc28325c2416401a53378222108c33953358bde10a496b8ed9258d4cce05f853c822309ec0888028a6471d3429391d4910b12749914491910a1242998c4c5018e0a0c97088e705b2165c0f080349b0317c41408d80a65f3e14678842306054cb614192e09e370cbc78d44919486124409285b2a6571a5498e8a4119014c964188a412649430e84890c2a1ff09ec7c1909881ab29ec26b85b10b5e07ac06a4d27a132349c87f53299d6a1e1a441c88309214c9e1148670a64b1a5c17a8d0691ef17bc47b419983321b947f353238d42108c2a08450a64329ec534531f88461142800c1ff20013c6e17b8f1aa63b0e8c34a85faa63704ac2db4e0f88be383a084c10901bb037409d531982de3ee298bcaff19094c564d686dd135d4c4603a8ee29c9b4c440c38a7b1c994c4e522861ea623082c35285e302fe3ad421181e4a61f28bc50a83b30e35488e911896aa61b00c42c58a6aa617237c49253098bc610a49758123260f14f40718eb899cf0b8c6734a938cee2a4a972c4cd189501de25f8076910f29fc625800c80ef01dc97244938f72221c249530585d209bc15e4e538332394a249c3f907f610e42494d9390f6364a981ca690a721d4433282d6a603471497fc75b13354bf63698994a5f742445d652f9895a262a97bc38f00194bd62cc8a98a5e700d4978c2cb084a14f28e9c30d14f5457e56e915f22323e1c8e94fbb85063eea977cfff030e29ea976c4cb25d710a41c7866d08f2494a974cf8503c60584213866f04721c42973cb690f254b9684884e6a59f09ec06392cf15194b8e26585370a6a02fc2108028a5c3031c546821d05a614f484891b901de11042af43d587aa003296fc3011a0249a296ec75105b14b6e7a8855e9db31bbc76c4d05a27a34128dcc54123714b667cd84fea5af109c376866ca5ab151c8cc52d3843a4242968c425006940d60139034a59f14f42208f83259b308c16b92cb8466079a964c20b0649459648a89171186313c9479164a58f132c01a80c50a794b164ef8a1b1df628da961c56d13c14b0666a899c87e715142e283f300514afe3a8852904394af64f2848d13994aee7c1827b246d4ae6519897d1dae))))) (q (q (q (ReplayFast.packedGroup 6 0x4d6c4f34133932a264489d899b21f251540998968a8ab0aa44c29453933a261c587891b0f862054497545180d22f0e5e190c0a89f12b473a944b9b6e24828b3c9b7210e271287cc2a505560ab489d9166a0af12b42e687d715160e8431b92b321f217ec3649056a887012406f807aa7d329142764ad195a228e44e5894913064f9e1378eec95a3450481d826f15a23e1a81dc9731302507c4b64147a7ce4fa431b81468267145ca218133136a26cc4cf9141245e0bcc48a888d10723c7c49882af23e240ec1474133a88600fc15793e10b9a04caa21c9a328860abca255449a892268a8f3cb371e3d45e651c89c923ce45e2a26c9b7126601a470a4f8793fe446c4e48e1d9da2251a568d22f122a1f842568e1d137504ce4ce914119aa04cc4a389c91c462602099ccd523e248c48d48915121e20e43f08add0f8a12cc7c383350f260af415f896927061b940998e0b15a1512e4f789f1126e26e44b892311e1a39b2a24c9ef13e227844dc941f8ada413a9f2c99d131226349f28992a2cf1fbc8b38505283d511e22784470e6951161748bfea83f00fc4d58b7d283d459e8f89443007e44944b5916715d224c2a21c03f1345510631f895ca87f26944f089f51376388c49c543d84de12b4624893512861dac922543b934a253c4d08931079212340078b4695c726948928ae3134150e65718988a86f26dc4dd84ad15c550d64bd897112f225cc821896ea8135024514543393ea312449e52418f3e1e043308538a25f44bc58f9240a86309344c9816f21754ece9d9874d0ce550be606942ca25744ac4f6542d801213349e3853ca857153453d8eb5041a1e0aa14c0e101ce29ac29c84690b91509e71f86b91d6950965f085431c362bbc550844924222fa2a11c9e912f6284c86d89c2a82b26c451b8a2913da28843b385cd28454f864e089ab12f228944f38a11127e48ae1968e22a033260c4ef89f11396286c4a48f1d87421234034812d16412cfe38a8b851c5a19dc64b91dd1f3d205e2e686d32456205c9f094151e3a2cfc347868d0742123480c89a5188e4cfe99f8920a82b25cca0a896e9e3b3c7440b53e193a64f844fa4f1d8b9a2cfc1d08f9f192a27d259fc9a1139e4d149b84817939a27844f28f9727191fbe01f89ac8f971c542e69425167e38b4788803f237a2694892894f22ce26a44cf86d30ada093462f83cb079a1f2c3f782db0f0e19dc9e68dc718151fbe126856d0da6173491c8f5b07461fbc45390bb0d1e3c723f7c74304e609c43c887b112461f443478d6c8f9715b453d92391da23d6c0f583a30fa21f2c3f780130372206440b8ae115ba22547288f39010e38e259fd157167e26d44c189671c4e28cc1378b82967f1c54788803f243226944a789a9167e1f8aa12c715236d508e51b89fd222e443c8645421856a1352a0fc5cd007e3c444d1894f1342459c49883a11c2e1d24645541d92a625bc79289b6a83726ac4bc8bdd14493b364c189df12ce389c76654198a862f843c08eb50886112490893a0a82f277c4f88f9f143550562b68e88a4571b4c4db89bb137e3e5c9594b4b934a26d44d5894f135226bc4cf856d049a19e467d4847a1ee29ec5a6484595da0ba45a58845108e233c48d922a919725fc4bb896f2266232c4be541385d22612870d0e112ad0886110895312ae504c4b050e1937643844fd4f1192d63c444c154138baa49167278b5298cb264c4b48985248a1a2c78489151186302c4a64bd797ae3192644c7610b9a12b482187e1191225baa08c76112e24e3417488cd15fe1deaa07c9a1208f1d648235245a48a26c2a06c3a11a453e6e26285370a6a3e6c8c2540ba43628daa04c9fd13da288482189daa80f28d43698a38a80b28843698a24a80726cc4f78a39280328644a389c91302479c711539fa73e251a9ffc44f0d8d4ff612a823ca7f727c45008c4912914a4e949899aa7f30a949fb53d3a7a626322d2c5e70b494fde3d1879f22da407a9fad1dd0d9628ca634c0e318d14fce9d691c2a26b279489a89e0a7e3140c9f7c9891332265c7d18990968f2d1c30f5275a20e49d44fd874520c9221e2f184c5110d4c260488058910f4c246a38886a7db0e844ef4205840a081c15153e18eb20e8495993e111994c964c4868b18ca0e845458c95122e3f2c4dd531d8d16268c4dc938d18563f2a83ed07d0ee53b7e76f89b4a49328644ff84ad146a2774571c3c9091a2b8a037d31d131a173446185fb073612b43f0827704ea25344c881670f5a0934743812b00de0d62793c7a30f3e299e19f834114cd3b7e92489b09a17288450f8a1113ee342c80644f592ae25cc1378bfe83330f2466a85cd0eaa24bc793886f10da21dc4c388c115c22b7456688950f864c9419b8edf09ea06629f5c15100194fa64e09103209d4f9e4db9345209d051e3aa93e705c60cb45b0814713c12d863aa83c916c14f9e4dc93e513750886110895683331d542e6819927ce0f1c53253e78eaa187c3718a6497b747bc36e8bdaa7cb15b454053e385ba2ffa9f0cae117d94f7e48a8d068bff0e842ff53dd94021b744fd53db93b21b744ef53d9a23a28929ebc9eb0dba27c29e9c8cf27a54f564c5899b132626246bd83a119294f4e5a98988a7a312fc2a4834aa0631e7c81887a28d731ae42a6878098330f2460c5031a062407a6e2c66302c1) (q (ReplayFast.packedGroup 6 0x3b745b2879f25ea1be42878511068e0ac408981990e9a133426590e700191c8e16e826f1891007e4cd899519122f5c00f8723134626a44d289b5134226c42b68c2c8e4726440378c8917ae441c00f898b15a21c8a00fc01f17ae441c64e8c8900de3f4494f89a9134a26d42b68bdb15ae4e3a94fc06f17ae441c400898a9fa3178c34e860d0c1e46040c3817f03c92006568880113192b462f193f2900332744c38b0f122a4f54446869d1fa22fb200fcbd72722441c64493c300de145c400929f15a202544c891a92462245448b890f123222344388b5d116e26342f1801ea72332245eb9107272201ba9e1c9a9134a26d4918856d122a2d749c75391930a00fc9e18b6d8bc61a74306860f2302060c0bc81e4900351244f2412fa302183200fc64b189e17d43ac84ad17da0e4430686771d7203349f7801f079249e47ed848d0c762f4c5b6856b0ade16dc1fd812f0f6731fca32401f8f8a1d844b7939104de39442eb85d90f6600143da880110c620ac1d3801f0872087c740810101654fbe256875917da1d844bf89db221e09bc7289279072613c481e856f0a4d2f5e5eb898491eb208447a4bd7a81e262c644806f17ae264439185e327dd1c8e4c68987095a2c3c48a8917123222344388c4f116e2fb41c8860d0cee26244cc83c9091a18ec7ed83fb18fe1c8c2db946584963a325ebc2a917ad503e4c28aed131632240379465012a51ac94f85e3132226343b0922f122a223448c88b7122e2fb41c8860d1d720334a0789c7136e300c1e4848d0c7615ac2b785b716da04be36b812ea81f25a44c48999091a503a94fd23d253d51ae8d4876123e22d943cf86f90dee1e8c1a382af022606643a684ab099a132c6f6800d157a05f413287350cee1dec48a94698fc2519e2ea8996a8cb322428a546382fe2af2a30c60d28bf4604a22ce8528233d14339540f8c760f243b0922f1d02245448b891b0ad615bc4388b6d0f860fec36486d70f4e1f6419387c71cee0042644c985191226444c38b0f121e2b744c68c3d13394fce64e93d5161e261a9eac90f15ba2f6c4ce4ad1a60e47c49ad923115a224543a2888d177e25a29e1d1f1193a48bc9c1c915121e2b745ed8e27146617543f04c77993a37649838c77264b4d1c9ad4c77993a4c9456885e30d3a1d14306839118ed4d6e8d489bf12ee514450d5325993a48c4568890f0baa2b748f78a32a60f24f44998939283e25226ecc9e513c226e44f88971126e0cb47368dd91661322664489849c63058c7184c7798ee48ba944d16d0f4d40ce01893b70f4e044c8cf85370a7a40d422086c3085a17943064edf821a04fa6e2c4ad27753226644806f0f461e7c28993f70476178c4c5834702263b7c15381ab20661d4426684cb001a05fc6e2860ea067178c9f94edf8bc61d841588edf09561334265800d02f2183c3089307072231da76fc5e30ec214f4330922f0c1e24540b1883927053226289898517af1e8c037879f0dee1be45b283470226262c5eb81e98f461e7c37b86f916ca0a9c0d58c890e9a1d4426684cb001a05fc55f81e902c13226089919f0a6e14f4220842d0bca1d4c14d861097af45548d482b103321d3426684cb001a05e430786110cee0e443bd89190f8212ac26a41998a6e14f4220842d285a4f0a037c06f133504ce25687590b9a04ca037c06f0a06264c037819917ae26b44d190331dbe26943cf850f0d92503a5ebc99500de4a240cc935b205e2bb43b085ab1332041c345899d0f3e1b2415291f1286a504464482e917ae2e5a944c993130a26549ad928903322bb44cc81070c6a26743cf86c926494d6e287806ea63b1a2c4cc5289833201bc4f489e713da4d6c4f0863513e21d643cf86c90a1e4c720ccc06f1316066428782a505560ab4281899323e22df4944912512d6253c49893a58ba22682944c5cd2512273c4b9944512ad4a263b08aed20ad2df64fc897b12be250494589d6833301bc2818985132a264c576806f1316263428787610a2212b4944899d20ae47c41538989129a2df40cc528996ca1e7c364905723e20a9c5be93d4a4872ffc4ab50578b9a12b43dd88cd20ae2622727cedd194f4bd465341339c9e415a037c99b00de04cc15282ab248501be037899a89a728ac2838513249101be4ca89930b9a04cc26982a7131601bc2829289134240cc63952898ec24a22037c98515da17344c58761130e4e944cc82e3122a245c48c891b0d1618d446188b70f864df4037528993323fe44c44c65a5121f82269cc6509a61cdc917945d922a223439d93ba89a704cc4c58c6509a624fc4d589c127ce25e2269d45d09a6262a632c13328ba0abc63244d392d247c4269899f1dda24c2269d1f10b9a46a43b08c2f1332245434586350fc23ba42698c8ca8bb26b45148a1d12f6516c48282af12bd516e4d689e9138625ec9f38940955f275c2898940826704cc3d192f5194e266c09987a3064e2d9455782a913224e2c48d87c3130a51664c386e1125d2abe09987a325ea1e7c37c92d90d922d9464b9155155e4e2a96cc4c50a0a00d4089811725b214f2557caed122a47c41a38aaf0fc2044c20684ab0a792abe48a89170fc2237ca2c84ad13ee2abc4fd545993ce2abc4f554538552514a706ce0d12454d8650c8a1114264d8450d54579ff21d1463d5455947227fc88d9370a1f3) (ReplayFast.packedGroup 6 0x2ffe64b806f22ae070c4cc93e10812141480c91dd17fe268c4d489af134238a633c8f9e97ff070c8ee84c500de266489d91572582335c491892112521fd446788db0f8644b445083c1230a13fc29e8081081a3e2c93e4409a3e244ec4c28dd925823c3425687bb0fbe2484444913f09ae25240348982838700440e181ad9fba150c57185131fba1a7c3c18a7b108e150c57182070e5a1bbc39a820b17160ac420481c5035a07642f89130838700445c588470386150c5f0878116122c5c07380e10b92126453544699c7e1abc71487810bca29ec10582070c2a111439a41c38022070c234851315c511a65c5878106961e1458b86b50996038429c8a6b055e4f1c019846921ad2b8e2a6854f14f62c5c3c1820711f1070e0088b8b108e070c262850506960ac42a6854f14f6097c58b88f98e6a34e425041c38022211c8f8806f22ae2e2c4c292c1038638fc357878114f6081c10585150e6a101c30a41c3908e070c47c8b8b15c637620e1c78106961e1458b86b5099603841de853914d614545bc847108d2070c2054ae3992e44ec2a78a7b162e097c3c1872d05b61b244b493fb0f26248c41c87e1052212b4034893891f344ec01f406f802201bc47c906727f123e6008806f11f21e7c3d1823b064e2ffc7168347022649042a6854f14f6150c8d08da714a20b6c10093b30cce3acc44382af0a2626644b4898b206226b44d58ae3135140c68f8912f233640c4a188956a3372704a1b89bea06312b4a18895d2872256a443c98523e2221a786d43f12e52ffe008806f11f21e8c3cf93c127ee407c9db8b89170a0aac1568ba306be11bc23a93a1002e14543c2840b285e466c8f184cb0a7901be0088b8b108e2d9414c879f0f4608ec8f88347022601bc3a684ab1c522ffc4c28c9715da262c4c38969125e265c16e9355106a2eda5ffc2af0a262ffc4c24e298d721abc7594bffa3e2325c4c58bff132625a44a693e313112ffe4e189c1137627144db876b02652f2650f89d917fe2582443c9870333262c4b489911c5224ba037d2f516ca0d2c29e81990a9a153ca17842d162e002c1c6919d0f050046008850300de004432f881585560a94925465fa72223e2199cb0f1e1a2052037c99b06660044282865f11f201bc9f8899480df0044262888700dd23e63cf90310f46167438192d88cbf197c4cd485b8c7e259232fc06f066600442828fd1272226144ca88f913390cce4cd885b002201bc283938f098a145c19985e3275a1d4c55e865f2649216e008806f10b64e3c5e4903090b701bc9c78ad10022145c283939124460ccc4d9940113dd0cce911945b0666268c4f289b9126e27ac8d4832d025a216a9c8c79f0f464bd437c92d8a71f1414008532582aa0032911d38f13e133d63068cf5071d221e9d68f9b173e221a719ce330c7e18ec4b14e3393b618f44a948f9932e1d5436e9233130d197e262805500a2239c1f384fe8667516c19989a9264a24f2199d38f0eaa45549188915122e243c48c891b111a237c56e88b70f8620a490f88f90ae6175436e92230666267c78f893086672b746359355066612c4521887b1c66073432f538f9396260c51c89b527ce2522909d23d245d2f2626285e3275a1d4c55e8155050a015402888e707ce210225cc4430c19007e25c8bc88023007c15280109c9f112c3064c49891a3a02533cc2f166e2f023a5c93d2722250a008c01f00de00444cd898d130a299c3a58aed133a0aac9094a678e96144476e8f670f3e0aac19f850f16c6299c364898523e225a457682e9131631244a089430baa50f23a5cd150e96263268ac50f15a11d2e4c289951c9e262c64e91f112d212b42888aed05d224bc4cb85d50e962bd45db4b6d85562532008c99b00de2db49c78c9d1a2a178c00889a3135226946c989b4802326340378b6d271e34542f18c9d002227a45098d93145900460378b6d271e34542f18c9d23e22bb4008898b1322364e2568fcf033a320a008c03f035e286c71389f1130628dc6178915111a21c43f08bc11ca2175c2ec89490f521f1c008851313be123431d8d929a2b32748f88d15275e26b268acaed131a26549f789e513e225c44f689eb27ae320c1748b671a294fbe9f791dd27e6248457f91b4a7e7320c4c853efa2e628cc2ea903ca71f2db400f87a30f3e0aac5d1833f055a145453382ad002e47c4386896908de102c1c8898d282639ee4c58e7b1be92db6576801f00de2db49ea938f13294f562f1869d0c1a2b4492393c384c6101c39a538f803e47c45b6938f275f26a44d29125136a26bc9c8c56d16014e3e00f8b6d15da329a94fc23b0e25329e155803e96db329c3d1401f803e266a568cb6d1911007e4c2898700de007c568929f271e441c153899d132a0b8c66a8999129a1b4c1268f89188d4e3e94f850f1fa2261473cc987054e26748838c9d131a262c25689951cf251a44cb89890e8e253436e863f27a539e619682e310aa245449183551f961e4c11f86771cf14a7e76e879f04764a7c0f4834697af01a44468839162238c414b4ad1930e2b4400f851117ad2b46568801f253e01ba06ec5c901ba14e294fc50f1dba1e7c11d93f7068e178c9d7860d0c1e4604a084ad1803e2b440374c898bc61a74306860f17b746047374ad195a214444c38bd7a3e226148d4898b133a25a4a28892e95a3))) (q (ReplayFast.packedGroup 6 0xb7413784ad18a62454487888d16ba1f1472887b10ffe209c10f80410166040427742918f9a1ea40318290a59b1b4c42f52c59b3a05c45318ac780d6135a0b8c68f02e22b1a7b9c4af1ee52b263ac8ac8a56b0b74a1841678c72059a89fc78b227d426e159909a9a7f19e469f4c958c6e3252121c76504852d7e3ac8b5e979f1d8c5e7477f8efe340a905c637241547362f791cc8a3f12bc28f518f8e2a463a957c6fb270217a47978b2d0f3e167c95750f7a1ee32c45a652b38df61e7c2c485e90b1e1e8408d92af964618cc01a82330cea44f42219062915718e445547db88ce1f6a373c7650dcd3c6e3ad8f1aa2cb2e048b244b78eb212da452c769114933d62f28cf4a48b0a944b4515f8eb24912698cd3100514166063905899a333448af513fa20e44fa6f1c4ad1bc542d62f690b4a05317548144c438eae310a69fc7631a7d232e30b88ca992b1d6464a4ce78ec2339a914c0232671456688591589ad735ac91452659ad6477a121c7570485027e3ab809e96bf0f345af4b458eaa2d1207bc76701ed2b8e2a18ae2a49718d49be52418eba4992910c27b2599431e14092de87e715041f950a583c642925e7c755179d1dfe3bf90c6a117009c8454e5d84f639720a2c755028903f63ab80fc88c71d74231520b8eb24aca1eaca7f07a947ce01392b4a2fb13448be51978236465a8e6c74d239943a600590e88dbf175436f4b538eb22d4a0fbc75d03ed147e3af851ea0f3002c83c500984de402279cc7571e7130f61598c3c83ab008c0ea4cf38eaa33ca8d0c7032711466e2c88f66a31f185c9fa514da31e2a328a0d1a1024544be2578bbea0bf179c82f5075897e41d26b9c5f11ae5383e21a8e0ea25b1d348f950db88ee45327d9c2c524153dd63c5914099a31e2c6684f4b86fe3d2a78ec20f1ee93b0613787611d8230ba717c6a51c5d2f160358e20959304942d693e8878715bc09285b083871b5c1118620828b0cbc372879881fb15b4679406f8d3a4b5a00dcec1245d004600880fd20ce00440e180fd0786006c0378e2d0a0a32a428393e12482492c0a289a31352267c498896b1e3a26823e7c3a116411f2e09685b683d71b4c2e68f9f0d1a1a3c31a87550ece4cfc3c94173a442274c4db896f1c4624d20a2c1c3002203f471683c300de006c28285072482492c65493e122763e6c960803f14f606bc0f5942323e21d9c36985cd0c6a335c49189291186223446787e10f86336c4c587cb07422b242fd81450d1a2f140b947cb93a626dc4b78e6d12690f0e716854328322f843c08b0914a2038407385390b92143c21384a28037070c00880fd1c5a01bc92087cb1952419c883912d012a3ecc8988817135a27a4509897b242a44644eb8a1d0ece12b400d913f091a0e843208923111a21c45ae8c4509b20ff41e187ce902f44c4369881713ce440c4ea8979095a310c4d5873f10bd205e81788169f6744bc4bf4ca98bc61a94306945f0c1d1f2e3e582a9002203f43e58e4d07de49040378e2d038632a44c28995220e2634369919a9953441c50b89b1145227b489489fd138e251488b8a210ece17340968e751246249c4468b5d0fc222dc6ce84ed04ea09dc2da8ca907961eb47d947cba48201bc00880fd0386441c3e587ef16230abc92347ef9c5a492c58887670fde37647158e450da60cb486d8a129623268c4d489a5224a267c498896b0ada409a3f7c6a50bc618341c891071c5a1d9c6ec8cd72582248c786888d12d22c4449747cb87de01bc00881c3220e4abc157941b28161fbc31a87caa55f4904037801101fa38b40e1912da25a4f82706c76704de38344df89bb0ada4dc2896d10723e226143b392c11bb244fc7868923125212b43f087c30b9a44b2925cf7d136139362f186a51c9a183a920c06f133945ee50e89e9142628a45138e2913ad03de1968c4701ee45ba5a0d107140228b451989cb143628dc4ef86cb0baa18ec1e48a49091a45ec5a388cf0ad615bc47692c5049a09145a051e38e9a132c55e42ed85da13fa8cec4430d81466e66b8927116e26442b6918d8b6224bc8c3c12d130d44c64fc8b91102e27da897c9b104de5052818c9bf138a38a44db4e0d865a311c7068f0c9efb271c78ac32d22552d2e500894913061c8c4e540fd802203f4204c54328322f843c0820f284a2c24a14831a81fb01bc89d81c3002210241a587850e9a12ac26282db16962e24a138a7f01fa0abc8c391bc81fb050c8f8913b22ae0ac44c28179258237643088f0d07224abc78a91dd19ae15b4491892112522d7442187c31c7213b415f82bd225a24bc4cb808301fa072c5224f159292260c71189ca969700441a587810f0a083c26584c50386333c3608aa1089a11245f4803107da2d2c5848bff85520a9c7be4b4b855a0aac7be440980de455c0e180110a9a153c53d8b4b171238fca138b0504163acc30a85cb0bca2e7c282851308112d2e0e1806f16960aa489d8bff055646325ffd13b055e493a5a5c01114f615340e1806f17fe0a9c1528eb50f0619dc64b913b22ae262c5a585051702264c4cc899d23ba3c543c98cd724423e7c4d44f159242330468d4b4ba276265478a89ab136218d45a54f159316325c89d915713324fd44c684ad133a335c491888d0fc2135c136936a97ff01bc0e18bff05563c5280cca2112fe25144ed8e1712c5) (q (ReplayFast.packedGroup 6 0x18ec5a944818a861e0433b826f220e11a434f91571316143c2408a011376273c4fb93dd065a0e8431b879b2522248a240c4ad10061eec419892124f226dc4ef93db065a1e6a0d8c011003e266c2c585870b1215840d8898b0902127a258d1070961127e88385110556127a258c26f095a2fd41e4910f259a277a24fc76105d209bc14382531c4e2c2c8e044818ec20a1c0d8898b04de441c240898d0a1e441c25688030f762fd4419892107924e4c4ef8d1526951206174826f0b06143c4e782ab248506c6883810103620e9650089bb209e27fa0d8c4ad04de441c14384810ec2200c3ef87bb1066243c49092791e1200d433b81b106262bc44ce4313893e2dca0d8c9b71cea277a0a3c25b0e5904064dc89f1209e27ba00fc011003e26543a387390e7e158414385cd0baa0e940808147134a268c4d489b5135626bc3f587910da64f544d841478e720e940a38100835b1d1439f8a39146a310c4ee4147850e329a080c985074a35242ea85cd0e72172c2b081471a9606b408089f713f627fc3528e2f1e8a19ba0d6c3a5050e1ce40a3873f0e8a12c42ea85cd0e8e06b40d88513062632a48328a328627289440b8a2083630a1c5a593e10fde2714391874a835b0a1c39f8745096217342b081ad0a264b040d88a171436310c4e941b18b9a1d1439f831314722d844ee41ad8e8e1ce414384f5260e0c4c9ad4147874a17542e687470e8a1ce439f814708d206b464b4147850e12c40d88513028e2b449c18c2f1461051e5118a25028e28420d8c28727c231dc0d844b1934626e44f089e513e23764196851316c227321d2c5d50ac216642cd83a50c3220fc42f84b110cb2e247168c9690bf115c4d7483f88ae27ea258c4b10baa00d419f87a10e0628c45178a15185a299c4ec8513128512c689384578e6200d21d2c59b0b320e942ea85cb006a02244cb83cf8d4a1c0c89e87a0874b262c2b08985131a266c2e6899106271d1439c873f050e48bc7408915111a2d7443284ec84471ccc41f872c81ab088c86e401f932a00442b0828701aa22a400f91070626269450089e113ea27f43b386d30f22217c4918921124a12cc25888c3119e2bfc627920913fe2e245c289f7172219dc59f8cdb11421c6c7fb8457079d0c4e4c2898b003e22a42b084ad220e0c4c7168999231e217c4ce43138b06501ca2a401f95da166c2cc88a9003e0e944d289b1006a0ab41894861881e1dca189c33f0f421c0c143893110c20c4c70d813c90c326bc8aa89b30cf62f0459b8772874b22a42cc859b003e0ab41d24731867e40821d2c59b0b320a1c1d28e1b1af200d4189cb851c5a2e2419f87a1045e0dac1558aef06263c740c88443225a14ec6068f48874b09bc39889ff12720ba40348b39185d007e4d1803504de0cfc3d086c9045e1c0c00f8b89170a386c4f38677074a0ab409e43a586d60aac16d88a712a9007e4f5876b04de27844f689ef05d230dc33d91350eee073448a89170fc2237c00f8d5710c20e9473d48a99152186488348a9930a2e2c454898a96832f044a448a9931a1cc62c1899a8c3316642cd8291806a0cfc86e40d595da261400880d5131609bc30c8561050e1cc424088a90a262d044e789fd140227d44dd863b091a1b4c8988767244a2bc416e8923124a249c2588ca91072233c62788b724ea188473481f51d0e3c2c1484b41915202542568af1143628dc4ef8b411d1232a45124af1a8964892454c28716963df43698e0c8e63004406a898b0c3215842cc859b0e6222a44c64a818d9638a2454c987115212b44cd8513055e38cc4cc89890792317c36486cb0f42265c35283470bc644f2456ca211502276a454c999055e09bc01a8993129a4ad479283270cf21e8438189968e63262c4c689870e4624ba27ac9c913fe1c8c4a340d581aa2612111c69d22790356008898b0c32158414380d5007e0abc1114133931204cc4c94481939227fca278a38844709bc0d881ad22ae26746b08c65124506c68bc8a1881ab186406a846913350356008861913160a1c06a8513055e06c44dd89f7139e0b7427a41b18ac21864137898b0b32166c45484ad036200d44db86f921ba0f248498bf50ed6265a0d8c26f05ba1cc4508939313aa25747ad88971136227c1e4863f15c22c744398a950f860a3c77c8ead0c460cac3e68223036212043ec4731915a15342a78a7b09422c5c3c1820715e21cc2456cb7f050e1e047ee8ec10cee22fca0e83a1251d22a64ff80351446277425686f907920e8431b92790f422fd444b822d046645544608c09100903562cd85990ac222b44c3826f05ba22a406a8514982720d444a9278915327d401a88a9127103561f784ad182603545088ed1127d035625682dd04de1c547098835107a22543e088b709da0f3476094331b3a0352760c2870f023f7433b8f252795384e16e826f176e23f44954c1398263f7434f86eb14f6097c3964c1385ba09bc4cb9355106a3282456c26f143227244a3803505ba22a670986f9182518664c2898b131a160e2568ec088cf00240058284843f112425241019402413c4dd40b38a262622020c5d90bae17543b084ad01661a4c1259007122a245c4878b5d189e1f1408084f109da087c02086d30429087e23384590e3d01060828583115222b43fe87b900820ca48b741018c32186c7ec40b38ec2) (ReplayFast.packedGroup 6 0x3a9459888490206091c45944f5850634b410e902500b11246256875b0e462d7c7528b311906089c426432f92d2266c4c6898b09ea26743ad84ad065e27045089103204e314c49f891516ba144c9c9432f895a1d6c88387150e96284c4e18c53122a243c4468c4515ba20745f68e5116620e8419784908e971d2c4c847af8f2a1e4419386c91b011d2e4c387238ada12b43ad8c53122a243c48c888d16ba311456e88b71ca205142d78ac90b611a162f78fd488a7109c9998452892315b42568ed7122a246444688b71b3a2fb43d784908c331f7c580890f2571175e01780c50a6e14f42208d43206a157c16b80ed20b2160c216800b03cd160e21481e3001913d600d84b195ca4bd492b8ae522861e8a20dd0f113ed0f3e87c89f0862726144b48313284e106c0088561079e1624883922512422bfc240c987161e266a20dc0110b12143c7e88e7913350f3e008858913390c4e4ca896900221624883856113160c4c4238543179a455c4ce91dd131a4b043cd892316ba49e41e3c50f13110c4e4c680110b120c4c1d2c7610ece28e2189c0110b120c4c4cc929313390c4e4c580110b12441c2c3858b0ac24b044ce87951246261c01a899b16ba414493c8677062626221bdcae115fe3f345f640418cf21b2c54588df249638f402042f78bc639ca00dc01f248a006a097d02100690356203860c8113144c49f401b932a261400d85d50b9a1d1c3a287390e7e00442b0801f0112035409782f713263934519921f28d2248a17bc0111a96173439c85cb0e7e15844c583a505ee0dec4df89cb1b2627221bdc7390baa1d1c2e592c106f6286c50a8a191cea381c490412f8e72260c09793b912fa32a428987ee81ab00442b085990b3603541e39067284e325a1e3c0110ac226344c5898713220dee4cd83758bb2175c2e687390e7e0b8c3bb8915123222345ae88b717da2f8c93c8e110b5e00e47708da281ab17542e5897312e225dc4b693b912fa00d410980d5079e260206ac5d90e8a1ce439f82e30eee245448c888d16ba22dc5f18e1109da0f0c01c8a44811300442b0808901aa211c4c587390b9a0bdc400899a85ef288c512904f1381035639c812f08d24ee2044c0110b32166c2ea80890b9600d406a89968037265400d8984848f2d7471c401b803e262c00d80110ac2091c4c6899115da25a48339427054e261c4cc89971326253431a86790d961dac2568c5f17e20f2c47688f311861f8445b86830bfa09dc743816c848f00442b08246814712b43b08b0f122a24644468b5d0fc222dc5f68be3014609dc13a8e870b621ea409687e500d9091e123899a84b3306c601424792d226441548987125e2c3c0d8c12d081d006e00885610036441c0d88847130625cc3b39343095a09620d8d1070ac2266c4c3904f133904be4c1903b12ed006e00d884712d1006e008801b20220044289899b0b32166c09790dd006904be1938247068e08b409786770e5904be9d1891b0f8651644c8401b92e6307c4c087590ec247c400d40419f161a0c20b401f8022007c0d88041130904062a186a50f0101062c485870ac201044ca88650e8e172c39f85cd0baa262c4ce850f02020bdc4cd82e9220e26644cb86d30f22248457f87750cee04bc92942f78b9a1d1439f83c713ed0406143851102022b444cb4101944627dc4ea893f05d249e444b8b1d176d01063a38589220e1584020854317c21e0416d837b020227a45169225124620e41ba41018e8a1cfc2e685d502020bdc287851109ea106c3528a2f1886276220dc5cd0e8a1cfc1e3ca21188627521bdc4691fba325a17bd1270d4a279a080ca250d4a28ca020c589220e15840208a2d1386413c51540418a2e15842d58589220e040439f82870b9a1754287837b008248944918b5d05ee27fc93c89dc85ef441c72c92248083040439f8a01146e272c51c89df24f2010444b8aff05ed0dee1bd841b15a247944fd83c713b1106e8f589f713aa0f1e3ca8ad724f10dee5128ad114650cc65eb892e8363004400f8589220e15840d889e913f226b451684ad04de1d9c6db87df124222fc198837b14562e247168b8b143a289c5148f790a1e275a1bdc9e913f212b488389ad145a1d9c13787df106a0ba41bac511176e2502198ce75138506c6008801f0b12441c2c3858b0ac206c44d29125134626d401a833106ea2e247168b8513564c5433b90470a1e26821bac9a3134a0a1c7ba850f13420f248f890c8866326d44d185170662150c3c0850f134249e444d8a9506ea26c4369849e86eb19dc4d184690d3e26ac98a90468663267c1098f7506ea26841e4927921922d7c44b8b5d04e209cc57089231fb61e5467983310f72290c44087ad08360e4c1bd43759eea0a1c1ba89b10da61e4412cc25912450dd64cf89b31eea0a1c1898677158a245412cd1f10fc106c6008801f0b12441c2c3858b0ac2145c13781b10a861e043c2867709022e247168b8b15de455c2ac84311316143c12c8a01139e27f44fb8b9127ba27ec7bc83a103de22fc6918375078e2b7446c879b0d0a4ef212cc4ad115a200c3eb87bb231e20cc54a88df124249e44ec89df006a27545c18ab50f36336c4a981c7064e064c12c44818a861e1416d826f0902262c287851109ea12c43b389df182646fa27ac26f140226ec4fe89390da62edc57e8bb0893f)))) (q (q (ReplayFast.packedGroup 6 0x26441b8863d0c9225321b8c88d1ca21d645f68f1f119e192411283710c320fbc29346198bea368c74a894c86e31d641e583710c3d149e2568b5d119e48144c4856f16a633a41c98526829322349dd403996ba22344c584ad0002006c01c814912ee25fc4c184691c7226040408c830eb62f8c7e7805b0e9a1d3c2f285e7169e00320a4c0391316000442f8149132100e601c898b0002006c17786490c321fbe4b2863f13ba1ed628982b08c3322343b78f1f17da0e4441282798962251201cc8cf16ba22343ac898b095a000400d82b30fde206443d897712fe260c4a584690ada38e474a898109da2fb4641875b07962f8c1c88fcf00720bdc2e587b504f2186243dc99113162064000814910bf1fd44cd4149911a1dc41798bed0722217c17b906f146e05243bb485f85e61dc48858777121e2b74641899c9033006c3b7801b00021fbc4c58819111a2fb41c8882593324bd4412874d0e9e17942f3800d018e2fe2412c6110c1a37bc45c86bf15360a0405f82d89033006c00087ef13160bbc4cd88cf111a1d6478f8bed1ca22514495839115ca3a5417b92f5128600d42ea86df01e64c4a406cc0712591fd623489988fdf19244c5476f896225fa384c59b068a1e8a324c2af111a3712197cf13065d15f67478f3489a71c7462b835c86a7178c3f28d3d0e110cbe453803485df38fc146c6b914ed0896348848b0e36338c79a41b3953605c601a859b0f4500064b489930002261a035c1290b6100ae45988ed0e4200ac2b98571263638d2015c92311da22cc01585b480032634000899480571e641a9872080032644197898b00d600ac00d84d3000215b43698f5b1d1205c41464001a20e08941f7800082e32534126857c80031dc4159851712ce09342be8855116623b4000864b02e215ac2b781b30dae290c3b782ef0d1a1a3c38b931b14c50bbe12686350b9a12b46058c7f117e231c2d687df0f820d741448be28367093431a82ef0e4219dc2d6835d06b60b6c193878719e24dec53d4171849a15f4459816f095a18d47ad86490dae1b540d98c0b1d4605c438b8a63254e16d20d9c8bf1192225441084ed0c3a06ca324cf5b049a15f4476816f0b9a12b431a82ef1bfa1c8462f868f090a0f2c53187cd0f9220343248819112e233452c81b91c22290c04280128c931eec1f88bba8afb05bc25686351186223440d88391d4615f496281b900d23fa2269c98b065e01ac26987f50c9208962e684ad0c6a277c74487ef0ad615bc437886d11822b8456692c517a2089490547f590e226243f7c3c91899134e4c5832f00d6134c4ce86498ada1b4c3244001a31e00042b686499eb60a32000c63511da463c6fe88dd0b9a12b451986790001134e1f782af035e0054497432f865e2662177ce05181501ae0358992848f1b2c2468a490c76309a035c9690056006c03093750cee0cbc28b8987132201ac4c64015911a1fd441c801480d7262c15984d310aa22cc46e88ed133226541238635078601ac17782f11c3101ae31a8c1104960914126806b12c1091e15783c30c6a1d64324888f1516492c0b887ef025a091c2db47ef8c6a250c035c6cb00d61c6a324c6351782250c365871d0e36092c122806a89a7325c461888d0fea20e42698649144e1f8c7bc895f002a0abc4a04649895a2b1c63e86350bfa394452b44d3911a230c5148c0b12c62f041578944848f04b41e185b11afe15841788fbd0f4501863c091d30f0500ae197801b005625ec4b9897112ee25b44bc898112fe041c4c1880112f625fc31a897d23663a0c842806080570cbc00d82b30056091c20bca2b23f228e2123d361220e1fbc8fa8247143a27dc4e094051dae05265b38c8280570cbc00d82b30a2e00ac4ff8a19145627bc4e48a23146a12b43ac85cd0c6a49244008a31223e134c36588dd11da37f4000c71d0e36092c122848500d615bc7ad8c5f0faa00841e5882b1102105c32c81cf029200043108b5726e501ae24286cb0c6a17343ac84ad148635fc412887b00d63d6c56387ab1c1e222432c8acd02921922384c035068a229a269c8390fea223446183ef144628d450c8a310fc60054269894680570cbc00d851713161c244fb89c11422288425682f310022cd450f8f350eba31e448a802b17b1200641f88008057288450f875d2482245c48c8c4f11be22dc1e1802a90032a6c45380350fcb217c14180c71de500ae5ae8a1d0eb2325c3f287e1005615ac13888008e130cbc4c5801b132a26643458709122a1dcc3ae877d1e6a0b6c4e2883f153633c43a5803503c23eec42f474b805e166c432939c8e131a2c2e688c3111a1c2463e874b13764de45f1474b8d16230c605888d1e3e1d2c4ab82af12711d2e44688c3095a2b1c728874a914f00bc2cd80c5265a45dc006886588524b1a42fc70303c246842f784290ce920fe2cc8f13084e1c0455b8a7f22ba14f481a93ff059a19c240bd177001920063ac84ed01362912146c5cd095a18d462f83cd116623b44918f59028a3ce43ec8e970f99091e12389f92232270c5148ed11dae1a2c4a08915055e0a32123c107048e43c23f7ca2d13e2389c4e58a25146e0bcc34586350efa2454461888d18664f3c38447e59442287c59a8af31586355a3a5c68b0c6a4dca391d03527fd0cbe00d832f09233db42a6854f14ee391a123c75b0922) (q (ReplayFast.packedGroup 6 0x259c4a4806702cd236607e8996890b1a044cb4041931605dc13c801b0002236428b8aed132a26444cc8993223e266c2568635132e1b2c61c875d18f241f448b89190736121402088b70786261a470c9c5278a3f0a46cc27b06161e0c3c28ccf14f650ac1018fbb246d22b66718cd882f7001c2a78a7b02f648da454c56d08d11fc64dc89e713da27c44f58d3f12a91fbe5088a17142a34fc4ad4469a3ba1e620bbc01b000205dc3f684b108d11fb613d85f103c61fbc82d86ed006a031416b93591f0511a6000801b04f611a43f6885f1a9205dc00d800104f6211c234885b0fda1fc484e885f018e0d3401a914d043a0b4c2368f1d04ca1cba3f8c85f04f634b43f88e6290bf031c3a6866b0f8e14f242dc2a7000120de97f87908fe3016c16d87f08feb12b45ad47f193162f8c4468915133626743ad87768fdf1bbc0f0905a8fdb1a14006417782ee000400d827920ce20020bbc01b000209ec0bb874d0bde17c400680c705521fb43358c231a9234b41a647ed818e09ec7c1829f084601646b3853c8fa740040c5820b1f751f2618587c926de00323e4ca7b1ffe1aac69841778036000413d846903c605dc0b082a7035608dc11c8cde879f0f3c4f441778036000413c84690f92078c0bb817b266e04449ff8443156e352c29c80c51dea0a7467847c983c6001c13d830b1f1a0a9c16b80bf14a248dc8e5933688d3006c23480008f8f108c7c1476f8d8e4ffc55246e3899610a461292eb1d0a471c815446984f61d4c34290bc84f3006c13c84b108d116b63588ce088d309e400d800108d216b43714719a392266a2d6c5e70bca1d3400d8001284e3d8c15485ad004e40d47d28a8d08e610b2371c01b000209e4234942704f61d4c2668a7f02fe1b5236bc6d714551a6e012869a8daf28d44ee824714611b563078611089a4aec34dc0230d8515be12389b688d3509c0e143538bc609ec0bf935e84f3006c000942704f609e4234856f06a61d342f285e71ec6031c2d6821d0d66061c81a8307232e427c8a645ad84f64b3c0638d6724420a7c02c435384f6186c1a9800b02fe2afc01291b1061202fc0888c2303ba0d34018842d22710d4e30d83530b59186e0118187157d16b67c18029017e48821a9c6b106a515be154800086a7183421f835288d309e4000942708d22672277c24d19f511a64c891070ada356420ec92115fe266c8e48c8084f3006c000942704f6178c13c806f05ee1a7476c860f02fe061c20e90ff1f0600a451f834d1a5a0034266807120b110762118353875a112c93742798002178ca13910704f10cbe2f186a708463a149298c25238e107429e80c724a909e64cd898b132226743ad84ad0ada3f3c98042258bc609ec0bf81e325d21aa4353811083f3178c35292ef0c1d07c653d81db23aa472c01cc52b05a90006000898c802718ec77d4001932a264400d800100260bbc4c58039139225b40f884b10386271c36589c483e31b243ac84ad139615b4372875b0dba38ac4e285e30d3a01bc17b8ed90cda19bc1bd80350722225c079858317da13b401b88890c36291413887de82072b941a292f5006900e600d800100260bbc364898b0072266c081879f0b32166c01a8ae51331040e4b486cb095a07c44468bed1e3e39441c881030bc6265a081c75903e22d7444686d50dae040c27784f10ade29149dd8143055e37ba081c2f3191e04941e18103116222ec57f87c30e323cd20f8c6d50dae22cc48a83c31e6a1c5c34986910b6e04ac53240399316004c01c899d0dc61b944b4856d1dae3b4448a8919111a2d7445b8e511c720f0c6474039803611a400040138002006c01c89151246004c4df82ef1392320c4e581c3138a12c461c89c68387021c0cdca9b029f166481140878fca0cba009c013132100b610e81e68027006c000802d05de1f1c01c891511da004c4a5876f13021c5431e8bf1236619dc1a940138036000417787c70072245447688b31316004c043863f1299021e1e48759095a266c1798f350eee0f0c39f87431f5e2d4c776856b119a234c5708833158e3f6c5f68e5117c613c44128393010e07e43f687f114c61eb43e981f10336053a009c01b000200b417787c70072245447688b310aa262c00987ef05e61ddc3a18eed129a18f40e14013803611a4179877707861cfc3a18eed129a004c0e1c0b304f1004e77682f3044a3f642568759049a2f14710872106ba018c2d68d7f14c61f3462f81c30f920f2c46a80130f5220840ca446985de266a016c96900021f1c4c58039124623b40168469133a320c42d885e88d30fbc23487f51c66123442f8721049a259a016c039005a248c4544649947225241798eed0e861dda016c7c70072262c00087f5005a18f44a6402d8ee2248c47688b3005a149c0a2ced1125d00b63ac85f5012a25344ce8bf1049a15b407e8f390f2205147ac87211eb61d0c242802d0fb2238434d8ef9106e19223e3c7c712d122a64ce8c8313351f1e4c58039122a000400d82af0f8d2096246882490f72b8c7b6485f8eb215b480d8fae904b38d439048199e3e24ba3e3c2ef0f8e224c57a899b05e6314c3a18ca08f8f0bbc4978f1f133500e601c89868c931f1c3e6801302d606e230fc88d178118665e0892e8a4f15b44ce4039807225a21b8c3c91a9900e600d800105de266c01c80011316) (ReplayFast.packedGroup 6 0x1ae65482a7132206bc4cc913b133a262c6ac8927116e249462791dd08d224bc03583b302e618ec2468e6900262f3c3e481f5042e04b4127417382e626821d9c3b3138900ae4ce898b27c211a4817802a88d311a44e141eb9422285c4e98f79142900ae89d899d132200ac4cf89b91386271c4db89c112da33540f5402b931626544cc86d3160235744918925124e21c462788b7005625bc4bc83a1091a37c41fe81f51d1a16d2015c6d3132600ac4c44b018da626844b589ab005717340154469a42a25044bd8e231359010600084c5008211a4283850523124a5489d8b01056209ec2d287531ec62c6c2b0918a964b38cc514895f0c8e275a58dc001098a4e547cd4b01808211a400085051602158420e4b0b937e285c50c8a15248225da20ed189227610749804b0188d200040208505252a0a9c2838f9b206a350c5808007265a4b2c7dd4b019f36131458082ed0a7a02fc014844f0896185430681790bca0032580cb1b1ec602343a9802f022e33da57ec53d208214da234c041000211a428284a894af325c8bd43b3942a4f141d985b491cf239c4f844a994ae262a23ec53508fa15342544af1a55627b2568ca15145e27644a18fef12c12b265c08a111442287c4ea895d17d6247477e4ac393d62a968c9855c9503287450f87550aba30046354a5b932629664b48997130e266486f894c94af325c4cb8993132a26444cc8a81131129164e39031138128fe4c989970cf22662473cc97145a289450d8a3713be2a04519446988d2179c2f2874f284e010400085070a0a0034473854d0a9e29ec5cf8a77160a3eec0ff861491cf031c2628a8d1f4a164c27e842d00b2009403f47c98b6a2c94679466b932a33cc4cb448b92d2265c4ca892f19e62bf4602446993160004262875305060a041369427008219ac283807d11ce165c09f8a75253a11a4582854f091511a62b0913b0f9229ec292860f254a058c193846891cf14142628f9b0a9a37bc8b483b70a7a0df48c24469933a11a44918839115725a4602892e89df265c4c3899909de2532400cc0313111f269508787084229da3b7c37d1bdd19ae00084c50ea60a0ca1385070a0a01f453a82b51f36165c09f8417160a122e1878f7e882f18343c383ad14ed0ad62a78a7b160a060c307404180021314020827b1a8e2d443a986850f92003499880c710be239c2cb80351dea07847dd8f83060e108c3b786708083000415a8771008217bc2f8800d133a105c3358d431519105e06388e70ac2165c400803505b607847dd404180820ad43b880010916105c882800c9093082c0c8448b8506122a371c20d0321105e02082b50ee21b8c33b8723024626742b084168917131499880c711ce122c06388e7098a2a342eb8d430e46341401a4801a2761dc43ad8c212601149e10783248917165c01a81e1227a3eec107876e882f44ec3b88c81121e2b7498042b5933607c69ba806080570e842468f9f0d1a1a3c52d802a8083262c0208001098a2d4413685071d3a25a2020c0410002178c89d84c516a20a0c1408177139200345158a19147228d4214940700de157c05f853d11ce15840f892532602144c1578677124a38cc4b28c4f17e107c64c089c9128e1414034812d13ba1234590839109f60e3a037c5e3184a121429d404182ee178c3528a7703e21e1a01cc03923a90006000898c80370ad45df400180360a94000401b80de006c2588995131626440379107008200045c5899b1326149c155871512d22674256875b16be17346fa8f7b129a3a940348889111e2b84446863916621fd456687df15162c344588ccb265621241e5827311550f3e0a4892280df000415280410002006c400806f065e262c4c9899b132e3dec59b8c84865f0cf413cc30505561dfa037c0411002325c8838279223e0cbc9b083cf082e442c81e848b0ee6245448788c315ba01bc4c18a25146e0a2c31a85fc84f326444c580010036200413c899c9153259c7c9894884f30c14155877f064e441c13c88a890030104000801b1c5a200402080011c5a105c46cc99d23f6265220bc41700830004152804089172f8c444888d15ba24543b9917300df15b4936404180360104258800100822e2400d806f131626444ca848b1335216e15685148917265c4ce86dd190609e6491888d1ef501be2f1806f05ee1a7476c860f04f2322445c85ad07560c0c7dd8035001a0cec997427984c64f0c6f687348083262c4ca899100022e24020827900360cf43d185610f421b244cd8aed055617d44cb875d0baa12b44b48999129a47247d18c790c7a40f483e8c5f04e209cc24583cb1b4509e613c898a865f442c5098a29145a289c515900d0cf62da213cc001171201048838991221626742fa91dd0ada1e444918921111a2bfc4cd877723662f8c14487ea808300045c4801b0386262c4ca899d008226420bbc177065d010613c80410002178c00d885b064e2364997848522ed236600085e3008209e442d8327220e006c2fa832f06064264136856d12d2266436987eb1905216e2568fcf227d121605f8eb8865f29fc197427980821d6c4ce41778d4e4b82020c0011712266a000c98d1316010400d84b110b609e40008041108e05dc4ca899b2216441c2568c9713220aa44c98485207a1dcc48a890f1186223456e8bed1b3a2f8c1cd803d11b2))) (q (ReplayFast.packedGroup 6 0xd3489e8a7f0f8e19dc16d8511133a261c4cd821b0eb6341c487891b15ba1f0c07c83568d0b178c16c86650c1916060918a8d0d090cc6308820d0c19089600080610be600040308031220e0bb4112910b06620c9c4ce898723ba1e4c4918921119e2bfc8d7874b08d10cc6062932d011e04742e2925b0a6e4c348c084210ea2110c00682d902a63dda112c00100c20bb4018802f0e22031407985ab102a205c193821b001a13341418b508437441c4c3899d0bc6145c14081e3044a19bc16b867705b6266c3ad8d07122a243c48d8add0f8647143c98b1506aa391410d85810662262a40bc815018a4cb440b4815805e00c4432474b8a8215148dc8c530eee2f7c03d913305b609ec0c382a288d3031492d8537261a46043a684b885db144400040618a862f840308305061e29dc2248aa10b92496c288813a8003000428282ec87cf266c4c38999129a22b43be42ed800207bc2ca939105da00040f7859500220f9c234883f095111a600081ef0b2a00441f3846905da00d43f284a888d300c45488345114e4eda20ec0310bad0f9e2ca879f03e21e8c384901f157611d45af42ed800207bc2ca8011098a0bbc17683e7270211d423c8b5e87cf165401a83430f450bb643d80310e9640ca0f7c1ef102a00aa14ac069052907be0008505000200ac0f7846905da158420e850707ce164c89d899b253a097411183390d9208d447382db23c20b52473d10b22a21f26610879087cf00040158bd703de11a41768561083a141c2cb8593098a21ec15284fd07ba003494e85e5067209746f78ded0e660eb411a935119da4ab21eec283018e00d402c87c701d63eda1c4cc2b0ab90bb601587c903de00047cd903508d2131428388e7269e0e2400582810ea6057c1ee833b0672023401a82ed09fe11ac29e8abb017e157c227872a87bb0b4416c83031e3a461422383e708f21caa1c4c507098a00341c4875307ba0cec19c92f287bb13140068ae31e82023417684ff0a7a0f747d9928491cf00042838f9b098a2f3c1b0833b0672511c01a855f16f24cca3e4c1ef00023e6c81a846917ae00ac262929510f61dfc3e485e5001a031c996853d067211040f383031f751f26262887b0ea609ec0c4860e8eff113c36144698002141423445f3933a47e44ca446983de00ac00084c50efe11a42f987c916b600323e4c5970b264d8c9984469800213149b38b5b08d21a8499a800c8eff07bc3e4802b000213143bf85930b2e2d6c5e8477f8f9207bc00084c516b61dfa3e4c00103de131443d87c902ee2d4414184690b2e164c0159363000207bc262887b0f9205dc5a8828308d2165c2c9802b060600d40f0800d05aa10a4292806e88d3000426284691f3507be0008505000200ac2838bd703aa0cec2628b891c5a4d3c046833903de0f048b584fe83df00ac5c58bd7164a07541938e2d03de27a456189f083df00ac5c58bd7164a07541938b850cee2e24716913b11ce47745408a5703de2a944ec4bd7855600aa5e8c03506720784998800d0bde10a452f86750cee1b244ca91f9146e28942e69416979f0004262887b206a4cb4571808d05da13fc29e800d017e0e241be855f1623113c3064ae3806200bc062800d258e079c22092ac8eff0004262902b00563e6c391936907124bb2234c55f017e4db429e41d58efe0c12015c4690022158401581d5108e0aa44cd8ae3133e514c4df4ae3a27626747ba8d831336249c45b892115fe2644a298931025a4dfa0eac00108d200442c9856100562c440ea850515c613143c2878116122c5c070853b085a0024005838d050a33ba588d13b1622488ca018f751ac22e464908aff2461075600084690022165c2c9802b1fba29ec29181d5006911a6234850500012d2e13d9237017e1f1a58dc29f0f8d21ee2f390168f8f4d5c16b46859ec6405c00645f38bde10a494e86ef1ded11a64ce802b09221a145c8800110f611a4262827b0ea6266c3e385f30ac219ac49388b7163626e45a589c28be70004262827b0ea612447cd9035071217cc0af8111089e111c5ddc7350e5608bc1324389871a0e245af47c78f8e15843358927116e261c58dc99110bf16c4096892e8f8f179c58d8f628d0b000423484c504f600ac24887c916b61a1442f85930b2e266c4c58989132a264c006803518e642740f086771f761f1c3384b91855211a64ce802b092211a44cd8b5713152dce4f78947252e2604511896513ba2da63a485d096c30054491487b800214144ce82a710f52d7e26291850a79217e13d8685098a351c3a9885f001921ee43d802a967f4ae46428b3f138121ee4c582af10f6266c5abcb57130d2d6e1408e6696af24bc4b48b4fa3ce3b5a5a5d16713812cfe6408ed725721a044bc4b01926a250c843893e8f9313142f182f70d3a460476c9271253a14f2020c9871336314c4b4402b933a00044cc8505008200ac23480110ac244ec12789290f861f245804b398e362cd624689909603284c4e1921512be42cc4a047c9808200ac00885612276093c4928c4f0da626244c88013130e09344a644698a0e0002015c0010a0a00aa035c9a913ca26fc49e897705ba2eda015c02b0002010400885610a0e44ec153922313363dd4980892115fe48ba015c04100221584157806b132212a402080110ac20abc03581af20ce00aa127cd5d1309) (q (ReplayFast.packedGroup 6 0x1cd411a825f0b862a7c16a425f805e00cc11a8f4705b20b440e280bf259106a6153800100de144400c8f7103520d3401a8499027615148dc825f1a72080c1068527038a400c16841a980de000401880c5035204341898713071217243958733041246e21c4c49d0b864c32189c00100de024c7b883131a5248a41c1c47f133a26344cd898b130e26544c4899312d243041e483a10c6e40b2189c00100de06a440a800100de024c7b8831304be07040de91b927622a3492d91970e9a1d442c1816086270c9c883872d0d9226744c6899b131626544c489930eb6415c1e48637199106a606280310a223dc49968817011e1c4c08e85c50b8e484498684430e55024e000806f0352161c2c5809305da00d415883131dea08b41198b3b0e5a1acc0884313862602fca2186bf23e600a424e8b7116750c4e13d8c2305b23e0c1148b3a851b08b43994255801637ba049c06f00023dc40d4858b0b0e144400c82a7006a0954885825b16760a3405f85450ac226741c18ef50126051c0e2867702c605e41898a7f0a7610341c4438380de00040d4851100320a9c2c58587006a095412d8b3b051a02fc1c1438993161d1c4c689951312265c93c86dd0caa236c44b43838ac214444ce803504b616f439982351e8e0b640e2826d02c60c4e245898a84ab1a742f18ed8835301bc0008f71035209540198499069a4cb41898511027615042a291b9044a0ac2189c4990a2204ec2a291b90d7e097c69c413b8b92042409d853701ce346212ac00100de06a412a83130a220e0c01a83890a8215148dc8bdf04490e265468389169605fc0c3845888d32a340ee81d308b34b8c00643899f060c2424e8da8870714441584313800209542888019006a096c59d828d0a8a02fc535428d84b61afc014814703063d1c0e2425585ee1a748c09335173e0edc24e851101b906a60008f71006200bc0d484690e2615142e186bf0e5506a617b8815102e46045cf913882ef0e0c1db40ad93fe27bc51589dd1462458401a8965128e12b41e485d5042618fc007855d168e317c46984590afe21d4249406f800201bc00fc01f248a0c4a037c001015a161c2c581a900de16ec2a091b9006a09549a8406f83520c142f981a9060a02b42b0806f13160e248859107090901be0d482a5000206a42f180ad055a01bc296842923a101be0bb83030bc6161c7d2806f24a601f42978eb9027203c20d4c0010352150c2f980010352150c8dc80ad0a8a150429185250b16161c2b0855907120a3413d8f830f8e00d22acc5e303b63ae433941a9815a15842ac83890352264c34289230cd51a164c588c3132e26647bc89888ab306a40f885f2859f1d0c3b189eb179225f2146c99b2216441c8e482ce8353000414680ad0b16158488381a92216262c1c48485a4da248c5ae898d095a48121c4ce2722190b3e93689231242233c57f8388851b0a343c241a983522d445ad806f05064db20d4c4cb099a14bc296800d156e3bd48bb40ad800202b403085f281f30cc4537860c815b121400080f900c20aac0d483270a220a9488591071336267416791dd015a15620d4c001035246e42a2854101f20aac0308485265a08942888489059d15668948773187245f44f54489a5f22632167c99b22160b3c4ce8b2523ba26644c491c9091241f20d4c00101f20aac242806103520c9c19d83390a22156425582a513360b3c4ce868513d228a44eb8a27073a31e2342cb25131a26248ba89968ab32a3443d853525a200320d4ca8d000203e415584850ab201843428f6303511a160008a8d0a22023c09b84ab0ea229fc34280bf054a0b3c21890a2859f266c4ce8b25131a26544cc8989132e47244b4892f129a0f245248dd5001e2a9446688d50afe2bfc4108d071ca60be20d4ca8d10f61d4c29b8535232206a406280bf059e12e4014800d27fa4b422c0c75b25cd12160008061090a17ca20dc41b13f1121600080f90e22121421381770b021d449b28a40890b048c5469255090a14e2388c1770bc615148dc8eb903b6472c8ea852b25590e263889170844b061c95d4221a37229a207cc00100c203e42f9421b945a28044ef9047144903e61128001043646e4110834d01f21d3453f817d228d03e6000821b0a8203e41128221069a00cc5ef91b910f600342f28753059614f48c083308443000410d91b901f2018499692bf10f600342f2875304da09ec11081830662183c1c88677071227c4713874b946e28cc63c8a388713442c8ee89951332265c2ea83890ee62454467898d092b29244c4438993fe27bc4ee84ad0c76457a110c99d164a442c88391dd1336476c4ca8999132e0e2411090e10cf60f2478789b6871326544cc8997071230e210dc00100c203e48858225220e086c3a68495064e29fc1a6914702fe26744cd91c923ba1e4c4918921119e2bfc8b891af0e232b1489944958436132c1f48751151a03e42ac8225000201840068685017e14cc38882d103ae07740148035092a475a388c74d0e224b24293860e8e2305fc8f146858a72087416c918103ba054c01a8f77083e1b0a10dc87b23222a3400685e506624b8a07cc00100c2178c07c854523723ae499191d5239621ec214938481f32a34091858101f202fc2998eb924a903e600085810ea205dc09183b70bc6089403091070b5614e434283271dea) (ReplayFast.packedGroup 6 0x5e403743f3a65a33c4006813b87ae0eac47b4133a65a00042f081330206031401a813b034621ec29a862f06c70e140064133a65a205c0918035026600320c0c0010bc2145415482af003e002c2658def0ea60eb41b1401f8bc20f940c08abc802300042f0801f006200cc06e83e900220f64871846f07e608948418a8d0762024c53b8d0087e7178415a81a122b500460198011044a07e21f4c47508e218aa112c54d14ee06da0fcca8d0a6a132c9f591e281bb18b423c862e803f000400f81f10bc2037453d8331257e0eac8e840dd820602fc582860d0f0e0ec453b401f8002178400f83e9044a07e406e43e9800217842a68a7b257e1d4c1988363876e458c83c42258bc22a3408180bf160a183c306841722c606069f5862e820714e4535843f097103763528e2f17b6183200fc0010023178487482b5151a003497186bb082d0006000850f0002007c2c480110962000400f858900220184081879f0d923b741a28ecb0a0614441128a9b0e0211d42378c97223e03742ac848b0a8215148dc9409285e4aec0b18181110a0d8c46185fd13250d8e476891517e230e44b042258b121e7c364834515361c0423a846f223e1af406e8559091646e4a1a82f31e6a245448d888d10721f0c4c582250a7a12ac26b806916022502112c327059a0b0c1aa823f0422058c64d82968207000400f858900223b74112810306c5089600f80010b12004476e834506863b2c3cf82a9006a11d423780dd067215042a291b9099a08921b1c001003e162400880611dba0d14765879f0a222a6c380847508de03748dc83390ea2132c53f8529173e05f40eb8f7702220b5a19cc53d018e0b2c7b1875285db0bcc4c3428da7b6275a10dc0270a8229a200fc0010a06007a0cfcef5051a0d3200fc0010a1e007a0bbc63d17e1051e51c8a23146a27244b28d3f146104ee017803314fe05e40cf413992422bfc4c38ac512d104ce140905f1b01044634d8526812701bc1ea407d85062d0a037c3ab0019007e000801f01260a94049806f00023dc403e833b067204cc155899b0a2200d44c581390dda044209cc885133a04ec0a34133800200d424c8587022202b469c86b30d7e46e409c8724822312642c3873304c20d8c8dc85c880fb01bc0008f71012601f42888111055615fc4c581330d921bbc4428147992e26244c98b7d0bfe22fc5668b53131904ce037809300fa04cc000413ba23a49cc5be413384ba344439985c726a1044612e800116764d4409c86bf1a2501f603780011ee201f40498111055614448298147006a1bb48858c9708ea12644cd86c9015a34e433b8133027605dc46e8657038e0b443a883f30a6905de88388cf13262dfc9c6821b13262dfc41f898882774a3450f413386ce34aa088c0010556322438984990b0e02b459d8d390606342435f40ad84c246e41b485c880fb01bc049800100fa3dc42889053265a02b40478137006a1264399872b04c246e436292e3083e0fa2056d053102e00d424c85bb0e5501f600085110556322403e849d0606044439680ad04c222e40c4828105a1044624e83030d661afc39491b9027202fc7a180f0815b18540bb860e80fb1ccc39582610d621afc8dc8303027202fc07885c9261a01f483d8f570b0e0f72049c06f00023dc404981330b0600bc176827b015a1bbc11a823b045e0b4416d8f83093a150409d8561220e144439a899d0cee229c34240ad800201bc049813305da160c7b880ad045a08cc08847119f060b0c78e84430a711a1651c916109150446688872d1f0604447dd80230d0902b600086a11f06127413d851101591a8613d8c2305a202fc0639001246d02b64ce803307d600bc0008715220e16ac38887330e56158411486a105a20b6c05688a79312262c4538b7f28822872453c993074226343858fd6910b2dfc4c948758b7a1cca3f6c75b0f2a2d9c68346a18d4234a41df80bf1f8a1fb241fc8c3119e17fc89047ed9b0223dc0064711805e1ccc1168257237204ea2c1c00120a6160a342c20d257504ee288813a87d30fa495b45bba45234a22c1c133012601bc0008f7105da160c1a68031018a16ec38988150fda0eec8cb800d110a46e47c1936e8b7709ec86b849d1f060b5c66e820323724c0c3624583800201bc176851104f604cc0498f71265a0c4c2c18147006a126469c86ed02763adc8dc807b23e5160e13d8d110e5a3e0c87f86c51d6e083491b42ed82660bb4158457f93fe27bc51189dd1302259494589468ab326e44e189bb136e411c4e0448b93fe27bc5158a23208e27721c1c75b1fe10c4e13281fd040e0b420a3c031102e1c4a099c2a700de00047b885110266161c2c5803504b60064049814704b6162c2c38f710b7a1ccc39a8f4704be0714140820d031d04ce1538132835346e4971413380de06a412d802f0002024c7b88133028f3bd41c18732826701bc0d4825b005e00cc00085110032024c7b88313017e04240a38d290a4e04cc7a38725038a08348dc41338e66170c23482d10ea209b429a840d026627a44dc89eb27ae122a099d10b0265051e12d80010a2200640a387350d921bbc12f85c322161d441368535081a04cc4dc89eb091727bc4f38aad12e112164fd89bb12e627dc55689fe82672634099899486270c4c22c91b91e3a2a7222cc46925ba14da189c25b028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3400081b70ea2132c295800d0c6617fc387912d046a0b4417f830105560642319c001036e132c546852b001a0044182910b0ea212ac00f8417020622b42ff82ad017e0f04387912d046a05f4168802905b60ec44cc860d0cee18cc4f88a01130628e44a4806917b118ce23e899b1a2e171e0a4891488fb11f44f5452b836e00441828a8d0002205c3768a7c836f2a340008535036e0f5453a926088fb28544fd8feb14610f561c288ac836f0044546812324ee29a2008c001036e13141ea932d0022089601883e309fe141c0464011800206dc26283d5265a2984008902b044a1c8c234901707cf40d40068e41071e11042af8f512552079a1eac001036e089426280110a9a29dc1ea83e309fe14146318a6108f90f562a683d50bd214aa1eac54d007233bc5ef82811c8222b2112c4c5151a14dc53081f78ea60a047209184836f00040db874f0bd617b400680c7265a2a3410e8a7a836f06dc0198031002200040fb83d916ee11bc1f38225265a0f540058a3b172a420a1eaca7f20560f52112c3e7000206dc019803103ee2ddc37e80dd07de004453d8225257e06bc3a9827b0b8d0f9e0db8001006600c40fb8b7708de1bf436480dd07b2004454685bb001a340451d82db21060ef42268a5b1ffe0f9a2c1c74b13e10f9e88f83e7132507de0db80110002160c350847d265a442c88f9159250232046858917121e237c56e81f707be003453a9115095614a416c81c719a6356488b934518f63b9c4f541f7802211f400086a122b24a0488f8c81122e313c9968033006207dc26592d120560e3a0fbca75001a1d4c51d852917020b4c16c82db038e056431986c903ee4c3a23ec001006600c42a68a7b077e4afc3a98281050629d497b83df25a211f2350cd3700721c8a2c1c1b70022000454684590b7600341dd85830d7a235435090cf08e211447c188dc8d43456494086bd223e442c0008a3b17021a8466982db1f061ddc20f8451122e243c23f8c4f15ba356488b871b0d661b3495848d5802200040db845922b21af42dd83bb151a003453a88d5219e11c42288539017e00a40eb82d1259249a40d08cd311cd23568ac911f000228ec5c08cd311a9239e88f8b8111a916ee019803109964b4429a4583800206dc22c8a8d002229d400685830b760c2c46ec2a70d4116ee1e08753095616ea46ac98d132215b427745bb81ba06844ce8cd30b7627f488b8dcc8b7716ec4cb48d393e2277c4c189671292174451245bb8d9a16ea2c1c001151a06dc0068a3b0022116406e862b1a021b24669830b15e2160c2dd8a37130628cc4b390df144916ee578858314b216ea167c73f059d16ee8818ac888b32a3437e8123270d06de00081b7265a29840db932d0022000422c87230b7611a445683d714ea003441fc7530bfe14a4775870e8b7700440db84590e4616ec885911f22b24a046408d0b121e2b746698d59222e4d14320898b18f60e843a28c8c8b770004234c8171e6200d222cc1b7265a000441f85bb115a0f5c53a800d0ea617fc387912d08b211a405f82d1053a4b22456c62f0c5608e438745bb8b760f941c284cb0a6916ee25381b7002220fc35e932d000216ec26587530a6e031401a9079114f068c31745bb800229d400683bb0ea616ec387845908d244b405f853305a211445b5483fa65a000440b8123001a1bb63768d808e532aa490046ed8dfe00d20dbc001036e1b562f483f30a9a14ae5ef8a6087e700045468a60836f0fcc00081b714f64afc3a98a750a5615661eb90788a5706dc01c800114f64afc3a98a7500220fcc8e7854d14ee1a842959079258e0f040e985590c5a1b2411782110cee0b1a2acc1d30456084433b82c70d6615644f689f10d8b1b344f546b39c6e286a2acce43170215644fe8963144228bc4ed816f0b9e0e8491c45598ab21b3451286858b9e3b322acc9d9143e0e848248c4c858f15644cc41b787e600440008a8d058e06dc3a884cb001a17fc3878469225a0b441868f8d032117fe31681a502b249ac01a45bb8c6648040ac926a87e700042dd83f3000217fc53d92bf0ea600e453a83d70a5618bc0d192c68073153453b8a7b0a9e29440ed80388bff00041f983ef035e004454682c7036e132c00681a10c5a1c3c017925f0b8f0abc4cc8987131626444c9898d133a25a44cb892f16c240320dbc7530a6a14dc0db8a74858f171c3a88d270d56108c3c382c70a71171e3a99321153e1ab43c343f380020fcc2ddc5e914c22f7c2a68a8c8aff1b3471443f3800200441f9854f14f64afc3a982810506003421f857f0a5729ec1c2852b0c564a94387457f80024b1c0d1862d0d9215fa2c1c9c1138a173c522457f933228fc2acc98b132226244cb89930b9e3e7a293cc4d13b1122e4f389f7144a440c73e443f94a230d21f9ca8d0126132c29a8537036f0e1406281338c5e3d1c315409387ca28ec00640118002178400884c510f61d4c141800d1c8218bc3158b5f20f2068c23a84290e1d004600085e100224cb40998031006603741f481b707b2144c0498b771476054437e86d5056106de28a81f905520abc6a181b682670004008932d0bc206042898133056209ec3a984cb082e43fc1f983b11621105e2f093ab0da90fce87f83b10d4e2ea498f41338022000499681810bc20a9c09990351a860fcc3bf860f0c1a) (q (ReplayFast.packedGroup 6 0x31c1348a8c802300040a3801103ae002c5d3819100621bcc5b78b770c56433c1a683610e6506460c88001028e075c5d3828100161244008832705960cec062841d098a076422083e5054e114c7c183070e22126c13283f30c521cba1f9c2db0c5a1b241f944538502001c16b8153246e00948d88a6a88830a04315862f0d92056416b82db07e72674669910b0f260c064908aff0eee266a0ecc1d70022051c248828100020b2c19d841d098a334c062819122160c9c0ec82d702b218b43648459133907666a18a6b004a35020c8c1d70502051c248800100220c9c37481e31ae60c14316866f017e0b2c0d086770d3a0b5c19d819105b613144ce8cd313361fb44c8856d1319075e000814714fe075c37983e90c5614f41ef919483af051c248801100020b2c19d8117018a075c885832724c610748cf853d04da0a0c206800d070a18ac83c862f15f61b24669898b03b226743c984851326248c49084ad0fc217dc91f41d983762e320ebc49103ae29fc22941d780020b2c19d81d8828f00040a3803303ae1d342f585ed0bd200340638a8d0a7a1104180903507cf157c0f380ef1f750c060a381d70e9a00042f685eb001a031c29e8a8d088217a40198031002229dc7dd8d251a060d320ebc14700220c9c1f381d707e6175c00083052216131466984ab006600c406e81a102a20a94319830107b22ddc364846f21060e4415685828c67442c2628cd3095600048f18b8d21c60ab41c886c90b07160c1e78792860b109c18245d787ce16ee140911500010c06669911f221645649408d0b0ee6243c8b28add06021e4c3ca83a125861aca293c773122a243c4468add09aa0e8418043058dfa2ada0ebc3e705021d4c1f983050a52075a202cdbf0fe1075e140854d14f629dc0eb82d687cf00441f3814687e70044891814687cf29fc0db875325e200320a3c001028e1d342f485bb07e6031c134d39b17bd0646140800124c6107401a8f370dc63cc20a3c01107ce0a040058191064e0004165833b018a10742628cd304d2442c1ea88ad0c5a0f941ff81a102a205642898b8d05ae447c0a382db0eea2664487891b15ba1f0c4708ea9139637044b3426980020b2c062833b005e0a0419381e305ae09a420291391e3a19ca202c001098a334c2118f83080a4294364899d25fe11663c9843f9242010657f8040880b002c003801f0a260ac451d81a102f210140e2441da4c6175a1f3c01126ca06440088001059607644568a7f018a498c20e853d070a29d20ecc0c5102a003426681d8859704cc5918abb0c59076693185370a7a350c22084290abe003407682830f8e41620c8c0010daa00440008191050244540ec83d50c5a2c8c06282ca87ab08ec38742cb800200440c8828119de44540ec832702b20b5c53b854d020614e4206899d0596264a1b1c99724b22962165ccd31332265c36687630cf2173c32a930b18d50766140907f03b2078c3c38a6d05ad06460c881b7899a4d320c8c00d09961d4c11282cb0a9e14f421f83d4802300040088491265a0d8c2628a6116de0bfc0db819086c70044248932d000229841b1803100661bcc06e8b770c560f7c235800d050236040d081591a020b6405f83e706ca1cca1f3c2db07820c4c66386770d7e1d4c25583e713e2277c4b38a2507422e3c6a943e799a6442c4cd8777122a22345ae848b131626447f584d506cf0e844e7436389224cb40008363036e0a045d38035018a0b4c156836720e106de248932d000206dc00684cb044a40d45718133006a0f5c12e86f504450d8e248932d000206441408ba70bfe00d437480c5043a0b4c1b1802501de29aa1b1c3250552023c547419189224cb400081b7001a132c1128191070a4b1c29e86f5017e18b42af822b089e111c39742258a6a14dc0628363026506de99684691a52003405f8a7f15ed06462489035000218bc315800d0dea3d1c26581e7018a498c6a182d4802300040088279265a064426282250002064426281b705ff0a0488a41f7942a28bc2938a1e836f0004008827903224cb42dd81b705fe131481583e703ee14da17fc4c5265a000423487230a6a048c3309386836f131413c932d10f607dc7208537036e22b20c8c001002209e499685bb0322116431986a10cca03740058b9504f234040d08303088e0bfc3a5c3d921050bfe88582ff22b119962dd800114fe003481583df148d18ce019903501ba18cc3bf860f0c1a054422581e725b518ce37e8d811ba20f7c00645bb94c2000222cc19108b216ec140883f000116ee22c8001002209e49968191206a1dfc295800d0996498c88f88ad07820f5c8ac847d2502342c642890f0b762b7418045bb922a230c1558b8122ca3ee41d0927e8a57183c30688ad06fa112c53a800d0606347a22cc1910002004413c81b70e4611a20dbc27908d21a9c75c8a41017e3d443a886650a7906460088001151a0c141f9819108b216ec885800d036e1af41f48535095614ac1ec80dd03f228ec6808391054a0b6c2c1911f132e266c6858777122a230c933928f12fe190c4a5452b860a1af41dd81f885ff4a04685911f05b60bfc3bb890f22ca2b7418083a113c227944f6900d13d50c064e789d313b640344ec41f981ba3404181845108de11ac31541b78b762a3400080dd07d24fac68081f90c220ec418141918022) (ReplayFast.packedGroup 6 0x106000801100720184248856114fe498c05686e9091e074c1e08d71017e04442cb81f9001a10a4336867719a601045008e271396260c51c84ed1a1e3cd2020ccd325fe010444b898d091213b2088c2cb032200d2056c001007229fc9318491002202b4017858b018a07e40068111070a398481a8d4303ce203a088c001002200e4056859719a6124453f92632216158431586c9133a10fc41b40ad80c20b2c056800d006a04e403e40ad80c2002401a81d90dea063443a4039802200040568039050244542978181005e046c8bb870f0bfd00e60db8a7d022206dc0568011026e031408d800d03ee00e458941f78222004405681370b2e334c2c58001036e003401785610e1e22b431683c107ae0e140d38e61056a153453b880f038e07dc5008e27143628dc6ed89de83ef08843a0876313f607dc73f84ec844335644c98923124221c45ae88db03ba07dc3668ab483ef07dc4f54209946e289432089de83bb27f489484ec826f000400881b70ea600340ec81330a860e145f08fb30a7504460568011000204443a8852f026e0604017811b05b245dc0ac870f0c59060601a81dd05960b6209bca7f0223000417f80ad0022000408881370ea60a0c00681d90b2e06041eb83ab11ee22b20ecc5a71c8204ca09bc111015a0044000813703b2169c09982cb266239020ecc1370222498c00880c503f200342148e610e4619b436480010b2e1584669898b03b20f041eb8515055e2e0462884ad09da264c44b8b5d15c2248c26a883727d907e608c811b09e907662cb8561085223dc73083910896262c1df85131332076450c8f87130107660ec81f90e821d6c8dd41f98ee61ddc345914e83b3334c48a890f111a2b7441b9108826f04440568011000222b409b802f1a9204e4165807d1c8104de00080ad0022158401a8597018a046c4ce8cd31ab2248457f8137034729d4016c02d05b104de88f83d719024a02088c00124c602b400885850b1604cc1659299032204e409b807d001a0df4306867713361584669811083231bfc0f0867500fa4db20c6c22f045618b20a3ca251ef2277a09cc231046a18b209bc0110b0a334c88f92630ac2266c088c99d02723562056c0110002018623b847b0c5500460088001015a17a42f685eb0e9e1d3403081110062140c00680c7151a1514152851100fe4c22030c001015a17a43a680610223064453040618022018400080ad0bda17ac0188033001a0d3499640ad8022000409b81110de612641f487330e5608248dc85c90a7214440568108822300040088137031a0184110826902220a04005800101ba05440ac850f23c60eec35e81a306be0d8410882d7237202fc0a38028834703740a883e9218e46e40fc4147883e2d52088c269098a0884140800b000e00040088137031a00cc018806101ba0fa40d0815102b20d3416c8d010a52051c20b81110c1d051e35e850f0776051c5aa8f82828f0b6c88f910b19a6266c3ba89151186051c3ba890f15ba068c1f3821a828f2e040a387f083472e044cc81d9034509a62dd822084af28844a289630ba2276a112c6c513d908860088061000204dc53f818d006603741f485350a7a15048dc80c7001a140c1ef838f034e0e44885899b0a1e0efc0c1860f0cee1dcc48a888d13162fb44c641d79186180414587e0835327c45a08a00831b0c1421386fd11ca29fc8dc8534826f0044000818d03ae04dc003800b05022e9c01a80c515fa131428785110712024c1f2862f02b20b5c16c835f021a0ac42e485411f0504de0008011031a075c53f8191001a08940d4854104420c0c1308257006a0cec5bd813684430044000818d03ae29fc0c8800d0352089412b92c7070a143c110425784ae170c5c942218002063453f801103ae0644112800d0352140c0309263221618ac09986c90dea03149638c990662334c28885c51336023c08e8327133a25a41c1879313160bcc8a78923111a51320ebc6e9091e074c11081a9098a09a20e9c1db0d4619ba0a3c14704360d8c9f6928e831b074c0008011098a063400581d704d222b20e9c5bb0319068e3b9890f15ba245c627891511861c7410d928f07ce10141d083f313bd06360eb801100c2000453f88ad24c60644006822506fa0e141eb91b9258e14f401782cb03460cc435e81d3241a0aac0c641d38022018435e911f000218b411791b903a629fc931910b083a0b44108826d02c6063415784531336453c3b98915118620e49e482f312fe25c44be8f7912dd114e4cd8777122a20e41478968883b00bc20e41a383a600bc931822b034637bc35e818d042210767d9875287e71b344ec43e799a626641f389f11c4e31ec4ef43e78f1e356210dcd8f1449076652c914a83af0004008806103ae086c0f1828103b2131416580c505ae0b6c1f386c907e60c9c20e4147828e260c2298978828f264c2298a371396051c4b344538eb61e4c490899915fe1a2c683441d99a610744cd4441a63a264a20ec99d0eb61e4c490899915fe341c345899287e70004262800b000e143c00f43e7898a002c31582698a1e0f9210dc8170dd907662dd81d7802201840008a7f043608840eb82cb265a11a400686a9085200d437f890283af29fc40a8a72828f1a2c76940118002051c24880110e9a17b42f48a61018e2a340c8853d206a00cc20f83e68323))) (q (ReplayFast.packedGroup 6 0x15840a7899b1ec64b4c16882d90d7a0efc4c982db1f0614c422883910e1609a203ec0fb00fa23440c183d59226142c8aa92131335060e46887a30b2a2fdc285801907aa07141538985133618240c190911dc6016c1ee91c920110f76465897a87ab142c2e580fb11a21e8c2ca814f930a266c4cc89970cf60c8c171814e8647270c4df856f1375053e59289970cf6053c4a0895f1426270c126812d09a5053e4cb8aed164a26449e988ed15e6262207dc0fb029e0a462cc8b2a829f03ec7b2813d871200d207dc3dd0a120a441c4850d097e03ec2e5813d0066166476587a30f3e197c19386c90e0211d415291550a7a0aac28580a916c6266c8f8814f135a21144bd414fa3e2232c4cc8aed108a50ec4d4413d829e03ec3a783dd0a120a441c4850d006a0cfc39882ab0f461e8485085950d9208bc03e850b0122455400484bf164a266c4c282a5133204f402c8ced06d60c8c16d8a271426275c33d848d19c90c8e4cc8b2511960ba44c491c9166a339209ec4bf226e3d0c271813d0a760dac191842c829f0e2425f83d50b323b2c0a743d587aa03ec1ee850905220e2401a833f05561e8c3d085950d920fcc00685e707cd0fce07d838905220f5401a833f0f4616543d086c90a120aac1ee85e507cf142c15283be87bb0cbc6aa43d594ba03ee1c484bf0ea60f54003828101f600d42cc814f8f3e11d481b40fb87120f540a784bf0ea60a04468815504fa0a4419f8edd0f461e8415585950d92142c1df860f0c221a6c07d84e12469053e398814f00690f5625f875307120f5402a83dd07ce166475f879f0a8e50b21f3c4bf07120f543a9805507ba0a0c468891300120a4401a8afd067e16542c487a105561b2428583bf1bde138487a43dd8e6200d42cc8b0687ab0e2425f83d50b3200342128ecb206d0f561c4845707a90dc631e837087ab0aac25f875305220e2401a833f001a3b743d187a10b2a1b2428582a5050a0cbc1df83af1bdd0efe4cd8999164a264c88f83bf12b6257c4b08953048e255a1dfc3bf1196440460543bf93ae289c509897b077712343f18dc70e350a461c492f505210e262cd8f6686c71bfc425430587ca04ca0c4cabd1bde062401383b686030fa41c28132858b268c89289a1135626bc1d090fa851719dc306911e84f31bfc33a419f80821c240cf426995a22712110c00b006a0f943838d74833f01040cf8599000200d40eec7071121068e2e78e28833f00040208181165600d20c0c34320b904de8a58354818f1c141ef862a80ff2cac54d40418002004402085eb0bda17a403f80c50236064203fc00100fe01042f6874d002204dc06382ab054a0ab453081810b2613f41ee41818b4e352428a81a7212d031e09b807f000201042f485ed0e9e004453080c7036e00cc37a8d4909f618c45918180826f000403f8011033e04dc829419f8002004403f85bd0b0e067c0d1803500fa08a45c941a380022984020407f800201042f485ed0bd600440d1859309f601fa0d1c1a303ba000402085ed0022169c6a4847708f618c415581a683f324f449a857f128507de5508fa483bb00440d181dd08ee13ec2d341dd800201042f485ed0bd61d3c008807f0066003406381b7869a00b20d1c001008217a42f685eb002216142c3850f07ca01fe03f8b2307aa18c203fc07f006a18c40068181846201f203fd29b046a01f4006404180221584000807f092201840208597023606043a88a7f1a5a17fc66982db0d9226740e9899a83030044020800100fe00e4155811b018a00bc0c086e922ee3b920c0c0010072010401780110b16165c062811b0556060480b8191805e068a0c0c00b034e18bc1eb885a826f1bd412e8b931a2217049a8407f80220104062811b026e45dc53f80110072010408d80c5026e45dc527800100fe2d44141800d03020df41558dee83030aac83c407f802201042cb8039026e046c13c858b0062158403f819107820f941c28e61206a4ffc33686c90301064600880410b16165c03f803919a6046c062813722ee000413c81190ac218ac364898b0322003414180591a5a016c16d81dd03a6280450d8a37036e277a0eeca3513fe277450c81b797c6222c601419188520e3c0db8e6080ff004402080390236031409b9177149e04640c8800d0506016469680eb0a2601fa0e9c75b0f9106064c58cd303a6060451a8a2313ba286462681d98f7a300a0c0c75b0f22248c4908b5d15fe07740c0848a83a7280450d8a371472277c512868b1d9106de22583be832304dc21480110082162c0008039023609e4730903527fe19b436480c5149e165c2b083d7071e0e4466982ad131626644ce8837124624844468aff17da4e7c4fb81818d16320209bc0110082046c062802f000206040168751026d060601780310e1e0a042ff4137802201042cb8cd3000200bc08d80c5005a29d4141803904f2442c018858b0ac222b41e083d7070a39844c590350efe14ac88f899d250211f468580af0a4e1b348944111a0020b5a056c1a722890106008800100c200d4165813900821d4492e404180020bfc000801100c20b2c01a813900fa06340998039001a07641c280410b7e0daa020c0390606150429d82c50ea500e60088561000200e4248806100820a045d380350b2e031408d8d2d22ee17fc16d86c9133a334c8858301106d) (q (ReplayFast.packedGroup 6 0xd1e4c3899112d20abc856892f064e388a19cc01913150c8e00c80010b3616642f082cb21590c7634185fd0bf63a1c1cd816c85df4af44f641818f0a06043c041eb83d62792161c02f006643bc2f482ca81870024061803484bf097c29e428f825a15f2135c5e10661097e238838515f908fe3ae86551556454a119c5e10ea504be097865a844310e42d741c387ae0e3a0c7c5e3066105f62f3817d0c1d060e58280290f0e082c3074181999e2e620a7c20f2339030e0618afc825f1cfc32c40f98bc20fa464c860d0d3603e207dc4871bad031e8fb89a880f317ac06340198a160062025c8fd15be1f8a00cc501003203ec03c85e90df604bc0c085990b36012c01a9163255237440a7866e83031bec2f490ef038645040f8404b80f204bc00c84bf150e1bec2f485990b3623fc11084e723da012c9b6412f803212fc5438b5b0fca0a0c097800d1512219203cc01901f612fc0c085e10ea601e40c183af031e070c57e9163060a0154317802f012640120c7c5990b360c120c1c4bf06621844848829b02aa139c025828480f312fc00c85e10ea60bfc1779263050600341d783310c2218346f79091037614342738ff50d3601e20c0c01901f606040c786f10305063e0c08509003203ec28688d1223e2664119818385221e7c3d0859b068e08dc0c782ca830308fc00c8181030508fe2cd8599003208fc3838a88847f224401a42338d92266c93289171232313c45b8233137e27044db864117a908ce4c88989091a1c6c2db8641025a24fa108c385178d07c61f2862a83871c1494441b38bd61d4a0cdca11180627520c7c6310bd6436a0c1c291036505c62e78bb2825f12fc2cc8701084e430c29e85ef2329021e24688b10b6d01f6004800b050a319a03bc9171312313c2468c7f1299006600c807d03e2021c0cd807c8033142c03b807d01f612fc46881c300321e8c3cf83270d921c0c1a38509022614f429b92fb1336198433486670a96138407c812f1386271c4cf89bf136e270431a8761235212343458ce4825f0c74097823f0422058c0c191a523fe1a2c0b84183a3e2245441c828f12d104be097885310ae2bfc6278907234a47fc99d933d0d1640bc5e9412f9de225a200cc07d0b32166c097858901f6060c286859b027e23440e1831d0a16006403e84bf0f3a0d1c0c78233045a178c3a988ff0cde19d41f98eb90a62012c078418f91a2142c4cd80fb130e01f43ce80fb0b360d1c2808d67030645b45918233045a006412f80770646110400c81c3030601f425f81c5031e08340138a5f0772139c02d82c304d50c8e25f852511fe138c3a785ef234d0b0e8f8891510723ed44b4425f897e17c4865875283870a9c0c1c07d030607c40e1418381f6060c12dc50d0561060e280807d03061e8c3d08f130b3648ea0c1c50b01f645b425f807d1a8e0fac0c185e311f646aa0c1c07d01f612fc0c1879f22821c0c8f4834720724e648e1811309c647320c1c4bf1a8e03ec2cd879d068e08cc0c1825b1d26053c338425b91ee4c440064183a122148c47f84e30ce21d3c10693b480ef01f497a850b0dd62d942cd858900ee088c12d803480ef12c403e8b650b12142c83686eb0f420c9c97a8bab01f6097c119822d100a19dc694814f00ee14344c3899b132a264c0c1826b9f9626120c1c9150306230c4958c0b125905c67848f3512d5053e74986050ce901f607d84bf00fa00cc2cc92f50f461e7c9e886c908ea140429a853d212214fc0a7833905860b3488f8171054e142c191826b14321b5c4ff426b87ba48f479a4171a7a21af4135821102c6142c0b8838d145505c688f899b164a325c0b8898c8647271c19189c4871b325c5148a2713ae28743ae8c7082e326245a98171119a284498b8a1482e3294c51782471331053e03e859901f64bd49fb407d80fa053c38692570f3d053e280850d00fa06cc03e80fb097e097c0a782a702e207a61a3879d022614f457e800900160e3462c414f81f601f412f814f056205c41a3879d03d1053e07d807d04be1b245d591550a16325c442899b029e477a12fc79f0f42166c1a3407d8a1201f428586f921ba08b4111418392361f0c4c286e11321053e576891527a6265203ec02f00fa1e7c3d09381164614341168343064e12fc0a787530a16060c07d88d1080a08bc12f414f864e0d0c116818311a2142c7b1911f0b9603ec2b083e71326053c4cc8aa7132e1b2c191894112be3fbc4eb418391a203ec1ea85cb0a16266c4c28183029e08be4cc89970d9626520c1c019054e07141ee91a902c62b3c41d8b1d1072313c54a8853122a45c45858d451ad101f6286850b030600bc364823b1e8e08bc11a807d0f4616541f584bf0ea609b413487a30b2a03ec4cd83bf080a09ec14083dd001a105c4c98269223e325c00c84bf038a058c0c7908d00460b5403c852509ce0e4430088bf11922b3457a9171051f0bcc1474417875e0cc467a440580320fce15390cb05090efe25f825f04f60a041df800d1b860ebc298852309ce3d5416a425f964a266c4c2814f1332265c33d83230baa339c4af41838a1600bc364823b1e8e08bc11a807d04d203ec3d185950e9e060c00c83e7054e08bc11d825e87cf3d8c88f82a7130a266c07d923d1e11060e28584a7030509a625f854926ee1e147508f5509cd060e592874f0b96) (ReplayFast.packedGroup 6 0xa9c2a0855f0a8a142c28783ff1b9202d22a2d0cf07ca15ac0d380dc816b178400682a70abe0aa42a0861b054a14542d6802907fe0f6420182f7171a0a742b58035034e02d47fa85448ad706345c9455f8bc22e6c6e8455b928e272474889b28a8b488429845418bc200342648c4a8a6326444c3899d133624bc19989848a5f40249038ee88a4b149448d452b932e26644c389850d9a2ec2294ccd71309149e49485258f86148e4c88969125e261c736898489fb28fc5ea44f58ec61d9450444e39352268460189b089a71e143568cb0896321b444a908e894f061c014449192f22814508848b895e409a243c7830f020c3465844859daa176c34c43f187e209c434c85dd0f7511f61798bc288e32fc448e8cd688d30fa4216445987ae0eac20544418e9e1d441c7443f8b4600642d3443d889e156a20fc4d7083712bc25689f2880b106c500424184820ca474c43dd944a389c4f8801f0f550ede26084c300190ce61328229045a0b42163ca7f0ea50a462578a0e847f154475a41e59722360a0e7c9851fc225a20aec15b0ea21d3c06e862d0dfe19847308034827b006433a815d0bbe41ac019802f2161040e2f18eb90c26061c0bf8c6f03c9024e0e7865c803f27c49f68a248033024c00f85890032000414883dd0279024e00c8001003e0a442c483dd18c2067c95984091dba3af4081801f1dba00640cf858900020f7475e83b7047e1e7c3648291256610246308503223e0ce416384cb099a143c0498b81130e0ee44cc42c7803e00640cf858900024acc76e83dd1d7a0edc11f879f0d92318429e840d058e35aa1dccfcb19ce24544b0895d12a6230c7bc423f803e162400c8001052231840cf92b30812040c00c8001033e007c2c48c610f3e1b244d192b3135e26c433d82910a0626ac11f84cb099a143c1dc89a10126230432088eb279908fe00c819f003e16243cf89ab1b36000463086c9256626bc4d8867b133e4c5c29e88eb081a10fc11f82a705e6053a1dbc01f0b120064000819f256610244cd41038bc203e4081850f0a7a15048dc84cb076e0cc21eac6a312121cb21c4c1870c1d0b9607a80cf0fcd09ae34386890fa105860bf860e829f46a44b5404b8bc243b200fc0190096000463a804b00320004630814f033e09ac2f080f9003e13143a985350a7a1104634401f803200040a7804b18c21c6400c800107aa09ac00f843d08b20e244c380190002053c0258c6104d6007c1ea843d08b211043a885e114fe058423486c909560e24079819f22aa262c4cd8773122a245c48d8839189e1f0c4c282e305ca0aa420f899911c20e4463c42e5a3e22664171898d1322265c4a68969049a0b942028bc51afe1c7a0b0c5e1034205e462a860f02c2113410186c288d3012c00c800118c20f54135801f08b2110426684cb029e03e42f087a721ca44e49f590350efe183a22cc5e116ee2ae41a3401f809600640008c61087a0064000826b07aa00d422084cb099a007a220c0190002053c13580f90bc2012c29a853d206a1dfc05c8e4f005110f600c8291000109ae2388389029e00640cf800100961e8c3cf832704d61bc488f89870a2626444cc86c9131610f44cd938b122e313c234843f88b226aa21ec9870a260a9c8f88199130909ae00c800100961e7c378814f04d50b1e48b88df087d09ae364911f058d07a68d8923682f70e141f2414f80320004025879f0f462cac37d8471022605ec220814e82f7178471f86b902063c74759414f88e20064000804b0f3e1bec3d18c6103d21d4426584cd001a053c1358a7b062e05ea135c0190002012c3cf86fb08e23184364838903d21334265800d04d628ec52d41e980961e8c2388113071209ac00c80010f3e1bec5958c61033e0f548cf81e90a7a10f45ff4471803200040258b2b07aa00d2135c0190002012c3cf86fb16561e8c3138ab90882044c12f84cb07ca0ffc238826b14f6040a238c019033e012c5d187a300021e7c37d8ab90882044c12f8b2b09960f94289898b064e1b24630898508d226420a7c7810f0a053c89c4469930e26644c98a3f125e388c4b482a7129a336462b90b288b333644a74457906613c2229c0c515f9110626281170226097c420443f932e264c3b58f8b133110e60ac81a6884b27944dc89711cd624da20fc60d01f22e34198877f02fe456a20ec60d06621dfa1f9c17f14fd0f361e683f2882f1c7438d8ee11c69101616e826f0ed60ca40e58e551ced0fce2b58e7c877f0efc4e243eb8bda068406e43e793ca292c50843dd8e0e1e7a1eac01900021c1c025879e877f26dc7bc89c0877326847bc89aa871b39a4412431f887a0c7a1bac2df14c50d1e2f0813280972a24025801900020d1c79743638bd20d8a1a3c019000217a42cd85990595012e00c804b1eca00020b6c39b0c8605b47dc404b8b32006402586f90002437411b822d0c62088c2018b9286470dd4051431d933e4d544b6404b93320c8c18e804b129a190c4c9404b8032067c1918001054e262c0258347143d012e025898a863b0c8c4cc831d132d0d1e4d789c512fa0e341a38960871b093413782dd02de42ec19390ac863b006400085990b36067c19c804b0ac20aa41538987132626444a6892f215a19e42e78327059642cc530885510b200dc46188b70639012e4c28347130e264c4b4804b1299)))) (q (q (ReplayFast.packedGroup 6 0x1840c68ec684831dc42408501048227ea29ac75f0eee0b6c28d851d081a02a45fd926504f60b5c0fe833886eb006448a8919111a22dc2d88541025a14142808cbb13810cce03a82a9016a252449f89390666006448a893b0a0a14044468dfe82230aa4088892e86670aa403a8949003224ec37880b5127e1dc41528c8519f24d744a1867704f62d942478a870e56100c1c390da82230a944c384e900ea0a9c00882a5025a16c44588aff161e26744c286f115ca04443d041f398ce46aa03ac2a70ee21e2c14f850b0022264415280b5054e1dc43c5829f066601d4154801106ea07cc5d385ed001609ec3c59263097a31b46698dd302b214d401883e50c561b242ad856b85b6074a29ac15904f60d3468082d90612032a1bac4c306ea0e162f4926286eb24bc3ad89871bce35ec096886083e70a9c3b8878b053e0034260833314c2498a03ac4bf24c617ac13d9115001a07cc03a87d325a90cce15387710f160a7c3ad82a900220a9419984bf13220e141ba8984870b02d4152877324ca19dc24785e90dd215ac1c2866c86eb246c3e1892f0f16166c370898686670a941548011132224bc1ba8567137a0ccc4d3437586ea246445b91870b610dd63ad877102121dda170c2e106e914c615f8db505790a6e51c8567141909069cb89f683e3084444c83e903e107ce25f827b0ea629849888e931f4904463cf90d7068a11b421f40fb8bd60df45ce40a185360a7c28280b50222211c1548011054a261c4c8892f1316007e4c784af025a166c00f85670b6222cc44684d51982264a00fc967136a2e3c4ef801f001e1354447889315c22c3443987f90f8622c47018127048207cc05080fa853f0a6c05a82a5053e14c4839899b0a6a272c4f88a0f095e15f45878773136a19dc2c985e90dd2498c33781e3147915f64f88915111a1354282801e8a6b0a944c382a9125e004405a812d1316379c4c784af0b6222c457f889d0ee6146c33b85350b2914c615280110552067c298456b8bd2470a1f3c9e507ce135229ac5e90dd2397a14dc29b055224ba240c9e7190a27aa14dc29b033e02d4088907300220a9420d8d85053e261c4c6812d0b6222bc56e88b115fe22cc4468993131626744cd881d1b3a3aec78d8b30822309ec7b6830b0f062c5c8d880e302210a6e00882a505520a6c4238991125e26144c38d85131a04b44ce8c3b18790a6e15282a919a60a7c14d8949126224cc49c941f128d0a7e00889908537166c14d899d1eea2cc44908aff0902261214dc9ff140226ec19989a4840b15b45988ad71cf9004687b8010807315dc73e4011854e004400585eb173a0e1401c86e90c5a069c09c86748317389c00c841a807302d4284850f054e0a9401c819f053d00e605a84cf016a140c153850f0a12106c4cd818b054a262c4c9894d1312165401c864507421eac16d8f912439062e00882a7001617ac5ce83df070a140c284850f016a0a940b1829d05360a840c58205041a1cb439a86f50dd216f42e18789053e4b1c267841b1316264c4a6856b1311133e4c983218b9e265a14fc0390213261c7c7899a8023143c1538503054a0424008829f0bda403a14fc0b5054e0a94281850f0212004419086f105420a6c14e900102c6123c284818b173a009c102820d0b961d349e3873521ee16f42e185350836156c14f898b099e26ac4d0894f0ad719147cc455b85ae0b440898ef487bb0c9c168859a864318ac31885ed034e3f94115820d0e5904261f290cf006615aa008c5090a1e0a9c2818511016a0a942478011173a172c3a6874f21ee0c840cf85a319a6442c2dd86c90de61bd4084802d036e0c9c08b800d00b2016c4c5855b1dfe222456e879313be259c51285930c8a0f722adc5890ab50426a218109054615f478e8725022a16a22ddc631034e08ac11b82311a2249ea2d1c6f115ca16660d38630864343dc1538011173a1d3c2e5848f0a12143c28180b5054a0a7c16d82a300b60c84267c98705c6266a190c9ab1342268c4a789b3135e44943408320853f02d4153850f0a12123c01cc98b1326265c4a689891336165432283a1109d00462478509054e140c28880b5054a001c13e85ed0c5618bc36486f10de63d1c01c829f099e162c00885988b374b044c2459999a616544c3899d133608544c245959af6266a267c509000e09f428184ce8b27356c51c4589940a28343408a088abf27741d08a228837106c4c5455b93e6157c50289e312b228242ad89d08b070e843d5457d85464664183856e853f0a7c15183171d6a15be24e8bba853f0a7c03d80ed0f1100e6378827d0a12143c1538503016a0a9433b8039108e1ad475a82a300b6262c20d8993132e25344c4855b8b9e0c861d086450f5500e62f6827d000e3adc91b820f064200e4267c4cf222902d62f080b5001605fc2ad850f0a122af22adc56f1ba21bc405a85e1001605fc700857f0d5e1a7436486b108d22afc33b82a904fa46c430882a5132215f4669899d0ab6510c4cd85830ac214e46c3458399a63f8c41b455b8546466416d8529124224a457f87c31902156a2bfc5010a0a2af22bec4df0b4915be2f080b502fe18441538ba700160a941ff8abd0a02433c1f2856b8de6435a2afc41b19d502d605a85e1054e157c1be8387171a0a6c3a94545896a263a2a0c93913ea301c4dd40b58bc2) (q (ReplayFast.packedGroup 6 0x1f9e2f186a51d5e2b6a355c5e9195238bc352844f14ee18343c39181013a39ba2ebc6ab0f022a8422585d68fcb24743c845918b2200d21f2c3e5219e2cba22bc45710050bc600585ed1ba5095606e862f1ba6458c12a42739e560a4c799829704e60bc476143998f5a0e6453147dd8e9a131c26287d38cde19d4221842a8f93067c4f28a03095e17422efcd9509d90f16126864718fe19dc2ef41ed8b9a0e6c1d188cf095e1d943aa8cdb0da622843f087910296248444e88db078a146c022845d0f62209c43e84190cf233ec55a8bb503d91b5636a89e48f7b1d043a284af141628344e88ff914091ede1418fde8f33276c4ee89d5020e275a3cbc2af10191e4e4ed8cad1441044e16b82d102260d323c7c9bb137e271c3bac9b7185a270a22ac6d31e990f0e1e185af0162115443f448b8916262a04ec09d0556067c17d844f13161dd4245c5071322261c4c78969091624ba3bfc4910efe168a248c93f092227023bfc77f12fe18044ba477f87421e3c3bf89bd0c02271a3c7c9450c0224ea3bfc069025a3b3c26e47759322262c04e82ab033e0bec22782af125e261c4b48ed113191dae5df8ae11162409c8ec4761987e4452391c975137a280c813893a8cb32cb454d838d965a1e8c8568cb4847723bc2d7409d8556067c17d844f0ac202744b889b913ca278c2b285670ad2158c4f889e10f3e1e8c54d85050a0e0a64596859d0d920c9c4e6893713da27a44f5863b0e5e22d445d8c4f0f860e341788d44813b1584155819f05f6113c391879f0f4608ec1938345006a2a6432c89910836365c04e82af125d02760348bbf130e224c570812d0ff21f0c4588999013a04146a285b706b60bc479046598a0a141c32c93bb15c222c44cc892f1322261c39789888ebb25fc496897712da1cbc4b747238e46267239bca1b139628dc397c48d0f951c8e0cf8de68e3f093c4ce441f96ba223420d841f24051c764aa89e713d2173431c85fc8e3327c44f289e305de4052388cc810e1b2cdc77f470b895e3bfc26a8fdb00ce017c783470990a233e211ec035034a077c37f823c8de717b40d28d770c591bb64a486cd128502b605680348d8b17a422190630d891b8e2b389e48dc32894508856714091b5e48587748dab0bbc2d746cb86760b42362c6610c551b0e05c853a8d7b0c0c19d836a89b717a426d46b18f1636146c582870a4e360a351ca0b13fa25fc4a28a17146a158c096875f081e314a06bc22701ad1a8678c8ad7100d1a6e66686748d332174487464f8e8a1cfc57f889d1902193c28d468f8eb23ca2343d0911b41089e3c882270f291a0e246907c8ca7466c39885bf806a163c81144b1931200044c784b1132226744ca85bf0aa7140c4c642f98ca60be2258c48d09610c3e2438b050aa60c3c3c24669933a26346698f4c8ccf191c586887317e634d41fc4665933a261c084859b1f1214a232fc60f0c1a06ec270844b11e119762f186a50f0218342258eb28cb7143c32a82db09a632bc5db883d0f8201a470a89888cb312bc4c746558f0a154c6d34633a2da1e8423d87a28c5304fc0784627874224d2309c9411452284c5a489d6889f0c2c3c2844f0c260064310c5490081113e18587830f0a113c2ff827b000e186c6d380291cba1876024908a8c37008c0768f3c8c270c2c3c18785089e17fc13d8f3f040632dc01481e901da054c79e460584f60c2c30246098f321cdc3cb4605a1563e32300cc03111632b22ffc27b06161e0c3c28adb160a1aec07191b102fe48822fbc9971ef2264a2f8c68b19f1177e8098d9f1c0509c63a3827104e61ec46f987dd0dca18822eec6cb02ed176e3b48ea68baf1a942f18e7089a7134c24345c5895e2ba22d4c7510b51134e53c84d28b831a942438ca88b7f12d43b28577188516ee459888d225d09ae1c987b104d516a619e82d28483088c12090d68b47277c4b789b709a216ac49a817300822744257851f8ace409a21ecccf0879121633f8e9a87e31d947b9879086b30e84322848d16323de216fc48d0c863fbc701887710e21f0c47690b30f1e3bf2144c32d0c822cf419a8eb11c6a1f643e682df0d1e3cec1ac406d8bc2374401ed0770c5d000e57f8ae10ebe12bc780877309aa07ec06c843b0f9a1edc01087e910c6238c28f800300da0a241f884850f75000e001803d0bee0e9a28fcae1095e135421d875f113a0e841c9869907e201b401e803b0f76193c28f43f195c2135421d8e5107e21ea22c9c75f000600ec28f83c508be10622bec75f0af916262b685630afb267400c898e8963267425885671bc2249a2adc501131514d64c4892f1322004c4a644b1932a267489d86d30ace1d943c844a1854a4eea1b8c4b106e11206398859d1ed1004e126863b091a003c09685b7116622d440d8871189e2fcc1fd861d00250e163ad86d30c760ccc2b6874518850dd68e4907c86673ec45a9429f9ada4f7a088cdd107c236e42f08dad02a206ec0c440758022264403a81110ac231844ce42418942009c132411180ea1dc415380b5054a04441998241053e272c5128a01097a04b42d888b115fe2c3c64289b5070a28ca120c11106660aa400880b5054a00641ba824113e628149578c851411090615280b500220aa4088833306ea1bc41538cf90cee1cb4395847f0b5e22c444e8535095e09045b285e91e5e) (ReplayFast.packedGroup 6 0x25a202cd1f10896082a00fc0c30d6e1a7c0e08ba1196e0234393801f05321e843cf80a506c208b421f8265013a18ca00fc08d01861adc65b8a7b03821a7c5d080db00b20274131801f055e03a202cc1c101861a7c35b8ba114f6036c65b808d162e038c78e867700b2007c076898d220e325c6c2841b0446260c5078a330ed20222111cc97083613d44b480898f76225c11189e72726006c04442238fae2a2c111927f0e39088e40187c10fae2a2c5e094210742088c6058aae844724ac289895281db09b48f8833906c20b4a02cc1c101861a7c35b8ba114f6036c6c28cb7083602343938b1701da038c05082ff04ca08b41158229031a18c47a885cb0e9a1d3c2f588990782112c02c8bf90102088c39e934909da227c3fc803f1e45088e0e183df08ae088a17fc41b06c2334c0ea91f1089625a44c98df5132e0bfc4c5430b9c9225e2111c97313c224e4712801a81b7030c04686b7196e0704282801f01b60aac1b081d5070d036e00f80c30d6e32dc53d81c10d3e2e84111408d81861adc65b8a7b03821a7c5d0801f011a0abc04e82ab01b60a3607482238916379c4ce40e999a625a4358899c81b7030c34f86b714f632dc0e08ba1011a0274225801f23e20abc3c5829901b6062c0d480a50de2325c576820a814b1e8408d879e811b007c0e080c30d3e1adc5d0808d0532036c052851301d206a601a843f0df21e7a074cb1701d23c74158834106d502960468299014a030c35b8cb7038219dc4ca899313162634821898881b734ec54c408d81861a7c0e080a5003e1adc65b8b1701d229ec5d08f1d0d6a19dc06d808d0a0e262c4ca93e513210236046829111a50236158836b03520d3c28a8de7011906a694f8222811b0dac19393510d7a00d469d81a909564d3c04684ff08d62aec39941a989ea44ec4c983cf0f360a344ca858d1315036e89d869f0382325c35b8cb7162e03a453d8ba11e3a1ad433b85050a26106c6c281a9002e0ac418584f506d64d4435e8327006a125c39986c908f2036c205826d1f523f045ca41a99306259c5128a2d26a606a2201c6e10922279a1f2c11b0f410f7e1ef8a1b0eae27d21efcdbf07be03ec3ab89731f2624e21efc8a91305070e6dd941a81f725444a5894f125648ac4aa40a5803e030c58b80e901c61adc65b8a7b03821a7c5d08f1d014a0ac41b580fb0a0a070c559833b070f47c414142ff8b9e006a141c969132625346fa89891c2e262a0e1c22300660f8c5b786310bda069a07dc51501f61ccc2018caa81f7106c19386c90de22acc6c28cd30676112c4ce83cf0f3502962838513014a106c0e1874f0ea209b407d82ff050600f400683c107be088c36486f11566361466985a1023a0c9c1c383e509ea036a1f2c73f15b238921c3c967144a27c45198b8f0d09070e0e1800b0bd61d4c1c3803c83870f940e1874d0bda2fe400641c38ea630fc01e40fb8e9e119c1f28dd30c5608e4802401f81861adc65b8a7b03821a7c5d08f1d162e1ad4152844f054e0aa400f878b053218cc0c58515080e10bc3a7875104fa09fc006844701f6070a223c44b192e111a225d0b9135e1db4504444795da09b440187c1106626444c6898b21e6177c1c883c10881007e0509157192e112c282801f088e09b48d88163110a325c4c58cb31325007e4c584af137a280c00f893a85230a444f84447933a379c89d8c9722ae111a225d13b1b0a106c203826d088f1f84491871e880f46c430d815720150c2e64b915723e21f8440189230f824eec156859b1b95082e40187c12775081e4fc8577140d056e2328a0481870c2c3c0878301de082c0148eb515de29dc10387350e5a34e42e186c911f21414289850b08060f4400c802b091e1bd431780c302b61d4c53f8a3b0561056e0ad8284818700648ab84cd0186166c6698561133a149c3cd430b8f021e0c077874d041600a475a8aef040e1cd43968d390b8623e42858fad08060f4400c802b091e2acc37a8a611cc6030a105c0ef004e511c2a88555088e0d945dd809d054e0c6a0e0c6af04161e043c180ef040e0d94014844b088e18540e08bba84171abc39a87810f06170ca2380ef11f200a4203820b0c290b8611c822b0e59037e4bb8c0712d9012633c864317e234fc3b188eb11b63e2c6a884350e7a23a456e860908be2ad44218aff0a2e15ec28c8c850092072c15f82e11485012633c864317e223b446185cf0bfa058c3b188eb11b62ad40e386231336261413d830b1e0a0b5c02480df0c09188e86f89688bb325bc7bc8970829717643dd814b0c45189e31389368fdf26a419687ee807b00f431546559db623bc406423f979a08fc32a47e792e6365c2b680191305175e2eb87e69097056c3b048278782209a423c56318590f1640d8871189e0f12420c8411329211600585e728c5210629a8986907f26a44cf8931129e004c4d0483b901a261a413c6c91ba1209661f85a48bff15dc4c743d18f020f443c14319904a0c5c18c8b0519621e02038c27f00e20a8a081c5ff0d4a2f3456d8acb01de040a412c7830f0a1aec658459180e200322c7c58f0b2120762f08def0562144c036818907be458a40bcc3f10f520363238efc900f403448e8df8900b1e8c3d093b708f711ec21f47bf8c8e0934171832d0f7e2d623f8ca3d24c51fa615480710176308c07882a51dbd))) (q (ReplayFast.packedGroup 6 0x223457f870b05ea1dda046c503098a12f400f80e720e613242638a3d09561d3415584f9011a15fc9f5862f2276070c4ba897712e2260c4c0897b0ace3f3c7888cf30f5e25f20e1c01f1336131425e80e70a060234263874d0afe058c4ce84f909924fac317913b003e41cc51e84ab0386262c4c88fcf06c224ec4a089310ace33cc3d7894286c33f3c57491f1132a379c67987af132d070e89d8ca6811b25a415584bd011a131415584bd131e140c00f8b730956039c46984f920e613242638a3d0ea21d341b081c316de1ca4317833b02b2340416c82db01520f3c2b387770d3214721e7c93d13a6256c3e48a1086c3131415584bd131e140c00f80e720e628f425589910c2e234c2b383cf06c10dae5df84d50c4e24fa1b0c8d322761ebc1b087908387070c4f4436181864f620ccca0b128a25fc69089b0824f049c54187f281cf140c1b58387097a0d84262801f01ce101c0cc8a9b0b3a12a404589870a6a26620ccc4bd06c20dac2628387003e12ac203832722da088c33b84131316039c0cc89868827007c1b58407059e407c27b879e833347c40cc89ab0b1a26821c3c4ab098a12f41b084070826231454d84f716ca0e1a209c361080e12f426284ab0292104c45989150b3a102454d8447921648ba0a7c9750eba26040a7843d98363c02217c947177e27ba216c9b9177e24ca209c8b3122a1d742048d630823314c4c34409946a27244a38a190e5e27721c3c44b070e266a203c4f70f450f6e3af8682877f26e4499896d188226f21d6ca35128e260450c876b13dd0e5e4a28fa312850e1e2e3922e86d70d841b582b086f3060421e822286d728f427c8a3a86c33dac27b84bd0a062644262874d0f3e1e8c7658341067e47c401a86f70b3a26644ca898b131e265c4978969131212347d1863b00d244bc4cd888f11262a2c4398af50bee022c4a68e031c620a4a1a7c97f0bb225e2076c0ed13d50ce642089988657159c3b543158b462732167c08b0a02178c352860d1c5e32a48c0844f1cdd05c6193908881cf270c4a08a2913d2284c0b889d70256039a146c5e721cd022e28189910a02007c045800105560abc153855b0a0a26644c3898f125e25a44c481cda25e04ae445872e81db250c504912f12f9039e4a08bbf12f5022e28085e101161edc073800d21d2068456a40e7811619642808503013a1784157801f07c22f1c28288a701ce178435586a5075a2ea425c845081cf0b3c38780311145022e2f082ab055e140c280801f01ce37444538a3b147a141465482a7059e13fc648800d011601448268cef0519039e28189910a02140c15783db0bc20f8455e8163030a0c54316898b23e232a4874800d006e22ac4c38985107a22dc1ed801f131647c40738ab90b3e1e8c19380190eba112c58e885305ba0cac41e87c1106a1f1441c8e6b225642ec1ab82bd127603b44a18245049604ac0e688a50aca0e5a073cb1d01cd0c561ed85010bc20f840dd8abc85ff12bc9dd40e790a6039a167ccbd253509fe13f8e4100790a662f085e9077d09ce209841084c73cbc63a811b0c6610fa12dc26f100508b61e48c5d177108ae26880e2838728740e189d684471e0c58483d0841701a4645889315ea09ca0e1c97b12be17444a041c18dc6278a0b8ca07095e27a2076c937095e24ea074c5451319038e4c980c392d225344c5892f0ba22622046c387056102264b889b913ca25544d1893711fa2c7c736405992d6268c4d593a5129d00ae018802f0e25007e02c801f169a030c58b8785062a1ed4046805901862c5c00f8785062a2d347b6869f0cee070401582b10a22141c0c580891306289451989b51396277c0b88966811347c40e080190c66112c0d480a50de2038a015c05901862c5c00f8785062a2d340158507056100ae074801f0f0a0b6c5a6805901861a7c0e0808d059e1e2c58b80e1062a3db435a867701da14440e191f119a6082c01580890fbe25bc4d0895306f226da015c4ab0056106a105c30b0b9e2f744d740898f16334c3dd89210112262c322940c81db007c3c28b4d00b2030c58b8315056103a63c580c3162e007c3c283151eda166a06dc93312da17444dc408d80b2007c5a680c3162e1e1418a825a8113256c598895680b3030c00f878519262d347b686b50382022425580590a16036a02cc2af003e3db40618b170f0a0c545a6808d00b2166c443402b805614ec29b8473085a17ac648408d8112007c7b680c30d3e140c284841b0812162c00085870b7a2acc5ba80348113030c00f87851eda016434f9157055e2d348f882db03820234281850919a6022441a84cf0fbd02268f88089131502360618b17003e1e1418a8f6d00b2166c1578b4d011a142c443408d81862c5c00f8785062a3db402c859b055e2d34046888681cf148c4ce408d81862c5c00f8785062a3db402c83490d3e455c1578b4d23e2039c0708c930d6a07045d5850101b616843a684c109860034047811d011a038e64b80e2811b0fac1824059855e007c5a68f6d23e2030c58b878501ce324c18a86b50d3e070400c82990c66112c04681a900b2029428586f1192e036c25580e395da26544c8898d13120f242c48bf481b7139c7a78f9d1921023604687250f3d02362c785bd197d01663c582990316006431981c1035202943788c9715da0162044c92f176e) (q (ReplayFast.packedGroup 6 0x1ec2838182828f07dc0a3898a83ef2e0446088eb132619e40fb89cb1436259c6e789de828f07dc0a342058b36334c4cc85cf1b5606020fcc99703ef264c4c5899913224a0c4c4418380f60abc00c8cd300f607140e18041003e04940fb8b89170a2e0433b8311030507de00c8cd300f6071400f81c30082166c0a181cd055200fa0e6c9af135226c44cf894f13421b34777891d1019071600f81c30032010409282ad05520abc2cd91f10a0a334c92791b7007e17d44d4896b134a46f490d81810ada1faa0c0ceef23dd05e64c381250fde264c4cb82051a7e255a07dc9f11466084451b40db811205cc0fc83a1249a03ec16f80da80f7071403d8009038600043c081810bc2509c35c8b0508d205e415841818f021e14107807b099a0d2c0e2801f0386000400c80410302467436082a71cc2113422481f70a0a07320fbc01f0386000400c807b038a01040c082a7099a1e043c2820f233a312c1a585610cee0b6c0fb922719a626745c084ee83ef2e042e5898b03ee28dc4ed8a2122922ef20fbc98b03ee28cc108ca1b1292277c512835912cd07de0fb852b229224a414c81eb0f863a4449741c580f6133400f81c3000200640208b89170a0aac3c2831106962bbc550844d089239840e292270a0a038c01f81f7935e268c49889a9136226ac4a783591341038e39d80e2838b0aac0e682ab038907363a5850f0b4d071624480e2830747c401f82c480f7007c0e1800114c2073400c804100f62e245c28ccf246a1d4c265800d0f0a2bbc2248cef05560c4442486f319a6060c01a9211248d06ce5198983146e28945c18966830700c403093a080f7070c0008a61039a0064020807b03662c1491a81830f0e183c3a983f3161106ce0e18001039a01ec5308179284e0ac20bcc01f0386000400c817914fe14ec0708e3e82f3002c146817907d6068451d8c550c5a1004387818d038901ee00f81c3003201040c0801f03660a9c03d41b3804a333c994407b839a070c0008019008248d403d800d099606ca03dc1c300f600040e68019008248d488a90af00523aac0e180010032010491a85ed19de002c3c08449131a084400c81c30082166c6698017024a262c4c881f71339084628794192422161c18241f78b562a1410241cd8f02007c0e180010032110c0e68211113211a20fac3e1178d073623a870f278e00bc5308300838704a4468419b93be091c5164153817a00320a1c0191339049609280192216455c094c0190c42067c3c2850d14ee07dc134407f80fe1e8a092c9970ed2263a073d0a7196e1aec7b740df937a272c4e18567011b1d945934059846e06aa002c5031322039c4ce84bd131612ac51e84c7098a12f4073808d02a6037c002893b098a274450584ab0e9a13a402c82ab12b101662468bbf15c222c42db81290b5e15c42b9888f10e6313c4448acd0c8e174400783fb1c0628141b68391073a016443583d30eaa1b4c138871b15262ba202cc0210f721b6c0fa4005895628f426384c5097a039c046815301be140c3a682ab0ace1d940a18059033625144958c03091a22cc45888b5111a22746278ac709aa394428d8393073a00143d48881024a1f320cdc567225e2b844588c03133101663b2856700b224d4897888915c22b74458819b0e7a2ba40b18abc8337276c01f8beb09c61ebc4ec405986d62224447889315c22b745458af51162095c601819b126a254c5d787e3007e27643d7805882a7050c4bf892d12ea25c44b78983091a1d942b38c030c0222cc45888b512f2223444e8c4f09aa135c28d8393073a019c02f80050f5222043e68125051a252a092c647090a07d436c841881bf023428180e7097a28f40a184c50e9a04944b6897f125a25d44bb897112de260c06f848d044a1cbc04588b3116a0f144a54125811a140c07384bd098a12ac09283150382054c201898b044a0e8450589bd12761234096806909b22b844588de70b69054e25584c5097a039c281808d024a0c540a9808b039907064f88a0f129216ec39b415382a6070c4f84153a0e6070414b856702a60a6a14bc3ad052e24cc3b589c6852f409c6298259128907064dc81c113de1b5460d8c52844b159c3bf41cd897a131c3a682cf157a12f4073808d024a0c5426284c9098e1d44255874d02c64fac0e68b2509f218ba0e6c22513e2283c4a48a37039a272a112c225137224cc4de832b138d08961128a0b128a147c4f64225852e24dc112840712a90a5e246829700d224ec49586ed0ace08ec406429789ae22244498add10ba2bd414b829305b60b7439e812b1276392c4984407901a23d45ac41258a062642046c50301ce12f47ab8a3d02861314263875109561d3400f9073011a037c09289bf127a27945018a19079f314c034870c824b050c00f80df20e604944dc893713e207044f783618362314a092c143003e037c0e181251392251c14d9026838725244e58649166e2efa092c143003e037c092856702a726f45a7893a824b007c18a814301be41cc3918153085a0dac72884d5158e314c55e8393121e24640b187b110ba22dc25d87ff0a3a16c409280b082a7007c17d907311122b84446885d1162245428d851d0b62111c3b98777081a02a408f867705b63e1407882d7167e054c55f40dfa0e625b4496897512ee25c44b789831302159c06f88b31162) (ReplayFast.packedGroup 6 0x1dca0aec0bd0bc6025c75c86a50cee057428587a10a0a262c17d847b104a04540878071053a0a8407840718c220e441d590f3001a2234038891505b61b5c4cd415d8f4602f20a1c4a508da45b486940bd854a178c05e82a70d4e3e0c04b86a50d3a19dc0a187f1133a263c0ae81778aee26320aec999132a1b4c89d9073238a24844928aff189e261c0bb8c8112c9050e13d85e303c605fc6789147022504ee78c898c817b1a9404b869d0cee02f2063c4b1133102fe49e8567127502f683982a50b36267489d899b033a4b9a05ccd85083641cc8e28fcf1315025e3548019017e075c04b80b9017a07ba05cc097054a1aa405f8097017a178c97280b900321a940eb81e90cee066c4cd851519a6166c4ce813b001a05fc5c683ff0286374205ec5e3097e077c48981f0817313142f180b9085243541f0929d255209e205cc5e319de16947af40978bc6031c04b84bf0d5202fc0ef909103ae006475c850b0ea607e40ae8285017a4bec28080b90b4d025e0fb80190d4a075c05f8677012e266c4c281cf28ba00fa04bc6770d4a02fc0eb8019018e07dc2f186a903f207a41b18035012e14542628cef0b2e09b486a8abd02c6266c3b98915107226144b4892f13160ba414a40978d4a00640eb80bf0cee07dc4c88505133607a403d8773123222dc48a8cd31316263404b892e83ef075c2898991055e1a9434e81d7017e19dc2f181f683f3109c37e869b01b907de4cc80190a0e07dc66991bc83ef06b40f481f7134a25cc8bf8957139e191c246907d0f1a3a020fbc1e90eae15b401f91b713420dec30141ad9472460c3ab89fe81733ae405c86c30a6e198486d8dd0818f1a744cc80010d4a1a740eb80bf0cee14044ca8019133a142c00c81e9035a031c0fb41ad8da6286488d89ff13ba06b47cb849e83ef26d44d089a9070a2692063c7550da6142c0fb8921124a2bfc6278fe1018e3e9c4b741f782f21e420f8c5a5001907a61d28c9d1365077e25f8429075e1a1a0ebc6a923723ae42f181d70012133405e8537058214242c2858b0002143c18241d78d5246e42f181d7001a048c21490530a12000409c827883af075c35491b9017e3ae42f180b90a1200040ae87530a66077c37e90bf01b9075e35491b90bc6075c25f84c5000207a429c86610a1e07c20f4c58b0b0e14b40efc03503be09e20ebc6a9237214ec16090610cc200d40eb85090001075e0d290e4817f067c75c80bf0d5212fc848853b0852073653a8b50838b00d437e8b76837b049483485d68367155c1868a791bc902b62f486fb1e5e4acc63a8263014a0d0c056843f08e62ada0cdc2af0bc2144c28682a9103a377412a418380160f84036417d82360b2a0bcc50100f505ce2848040828f447c64b814723ba1e641998c291451051e519819b146d036e15382ab01b5050e36492e681b7010428685090a020054092899b0b2a24bc4c88969130e01ec096840f149901ee4c885891319010615782ab00320104153807b002a140c91194030a4a4e2a03dc2a70032010400a812500f625a4669899d1336262c8f8898701b601a46bd852e81b7250c49a893f1272430423e85cf0d020e8425681d680f70054153814300320104092850f00f5032631681bd0e6501ee9f09403271624544878add23de173c340807b019237644d140c9819226ec5a7897281932b7444684ad0eae1f8418e93471e3e15b49a1407b926e24c4496893904de1d5c81e406b80d214ba02ac6410f55005602a8015054e015403d854d0386007c0008a7b002a0c5c0f48125003201042a181b300d603243a98fa9222a060c2cd8cd31332262c06d899d02f20f0484184a508de00cc2cc40db803207e407d40c980321d3c136827d1ec200f41eb81cc80d7015400a81c3000201ac3a7808984fa09fa035c06b038601ec53d8055002a0c5c0f48001222a022401983e3034e2d7c23a86308113070c0008cef14c217ac035807b14f6015400a831703d2187457e406b8a0a070c03d80550366060c2a1801f003201042b080fb0a56248c49388c3116e07ac1d985b1028e271c096894480ab01ec2a685430a9e29ec00f81c30002006402085e10d7618340be81c514fe1d4c02a806100d622b4282837d173d015653f801900aa0df406488ac80ab29fc234800d00aa14f2035cd4925363b9200ac1c3003201040a191f1011206bc0d9807b0a86060c00c801f038601049f080db03ee05cc4d789a3126226a44b586cd00d6068c00a8505124640344d2417383ee06cc03d85430306006400f81c300824f8406d81250b360814282821100d60bbc49b89e5084a3a2c3e5406b8d9a05cc0d18f7915be01aa108ca15128627ac711897c840b4f846ec8f0d0eae12b40c0892112522c743dd87c300d6173c1858e6b128507de0d9898681b7271c51b8f15136102260d9807b0a86060c00c801f038601049f0924f0e721cec39e83df0a0a03ec04480db203106ce03d8543003e070c00c8041024a2e2415582a523e226640d98505050506ce8f88cd3036600fc89241b3836600fc90c89ab129e2e0c4b541cd933a262c00c81cd095a265c0a38205144107364e789f713ea07344fd41e98ea2132c26691a303d1073694189fc838b178415a418380f6150c0e280190386010400f82ad055e0aa42cd81830a0e334a0c1c03f039a46f203dc07b0a22))))) (q (q (q (ReplayFast.packedGroup 6 0x40400a40bb9c5a0052006c0bb001902f6060800c80af015c006405180a20032026c04d001900de01b800c80130024065408f8012023a003c007019502e61cb893c80b3025c352869d0cee0164037815d017202f4066899b0a22143c06340df92e627cc500893900d21c42063d0731316267406389f312721c440348972818f106c06340cd8cee1a743528eb9019a025c02c806f02ba192c05c80bd0b56106c3298143026a143c288832723e22bb41df899b121648b436b8915121e246c44688390fc21f143e1898513160afc15e835706aa06640a680f5048a092c0e8882b10161f540988fdb176e25ba05ec2ab017a1d0c0ce810512ea283415780de820b26443af898113fe272409e8104833b27bc3af89e2817b0aac05e89ef13c626e44f289e10ee6158c48c88b7055e301c49b40bd817a04f43b98915111a0abc20d84d7152e1f9c5df89390fce2efc2b1893a827b283450c856313fd02f615580bd0ee6260450c89ff139204161578e1c817b106c48a888d017a2604157842e817b0aac4c88919116e0abc4c380bd0f2d02e6352899b0d4a025c0ae850300de0abc02c869d0cee02e4240819d12d202f605e89bd027a041205ec0bd122a223440c419d82ba262a06fc9bd1dda24ea05cc2af055641cc3b98919116e44ec4cc85050eba1c644c885a30382037c39780b882bb140428685090a16016404b86a50d3a19dc0ae819d1322077c0eb898e83bf27fc4b989cf127226ec246828e83af12d42b1920516ba22cc76d898882bb0aac03740c78bfe2bb48e280bf92462d7490240b9926a24f405f8a5480df01bc34e815d018e057403780970d4a1a742f185050a1e267489d80b913350576285869d0a1201bc04b86a50cee2c9489d907302ba28d451c8a2b141a501c4ee81d714310576839815d1339075e2b387e517a9057659289991322262424692fd20f904fe07f8a42827b26f425789b8820b33e459b842c817b3cd467c897480e32fb44c5406f80de1a7409e80710a0e120419c4071827a02f40378059012e1aa435386a50d3a19dc2f18071020a1cc413381f2820b205c0ef407193322c9442d81d71316263409f899b15da057448a8917123221c40828c4f116e26244c88c0309d612347568bd307f61ecc038413d817a01bc3c58059012e1aa435386a50d3a19dc2f185130a0a005c0c581f10e62099c0f98f27027a0b6c1af87a10e02087c0f783911bde102c00583ec83df262c0f784d4827b1cc4704803508f635bc2398c3f027a1d4a0f9cecb1ffa0c0c704847a83e3144c02c82b083df223448a877d1335077e4cc8b2503de077c4ff41ef93322c9409f8991133607bc3c5818b0ac633e448a888d16ba480c87983911bdd077e4fa89f312ae273c4dd8cf9049a077a0f7c95912ea27441268f3503bf338c5e9413f937a04fc4dc41c797aa2fc44db419d8d46271a0aec90b245a1de2082cb5d13223c5c4c7405380a6023a05ec06f012e1a9434e86770a16140459280bd0f461e842b086c91336266408289f513e60f6c4e741059312041450383db142504161e48e9f11d22ce205ec50100de016435486a50d3a178c19380bd067a1cc41a080350e021e7c2b08473133204f433a8753038e12ac4cd850b020a27d44d289731892273a082d205112e2d7442188b3020a0574601897682bb4c144c2410592de4c144d040bd8a1614040378059012e1a9433b899b017a48b44c686d70a8a057448a40bd8bc62a6c380879f08e611dc55b86751b860034164890c80df142409a8653012e3ae406686a50d3a19dc281810480b3025c75c86a50d3a19dc05e805904f601bc15386530a06142406681058f16062c576850f164a261c0ce8915122e22345ae8c4f131a26544cc898913160f245dc84f10ac23f1c082879f0d92105a0cec99b02121b5a037c2a700b209ec04b86a50d3a19dc037850d0a16140415289991336242c4c6854502ba24544c38fc9107e26b2037c2a900dd04fe4df85630f1d01c60ce8aff1322021c4c4406f8d4a016413d80bd0d3a01bc24089990a0a2102037c287054a262c4c6807b13222bb44c2899b130e0c8c4ca4059817a1a9c15382a9002e01c47c1813503be016409f806f0f3d04fe2f1817f06a636048a381aa80df1a9c7c18d2d0bc61d4c04b8eb90d4a28f40f9843f05f611dc23687e900de102a02cc69d017a01c409a86a50d4e3e0c0ef8ffd0552178c3a982a7012e3ae433b87a10f3e01641a283430ac20d4c09f8035147a07cc2398aed130e0bec33a899b059a03c402d841f1166245436a86130a821dcc3fa875f1b65077e38187010cc600d41a282d0826b050c1a283430b7d01c62f187530956025c75c86a50cee01c409a81df02fe211485484bd05b6266c4858c8702bb2bb40ae41df8ea612ac51e8aed1336242c3b9891502bb2d744c88989131a26541e485de826b01c415282a90bc602f43a982a7012e1aa475c86a70d4a1a7433b86330a12128c422838b026a050e3d187a10e06163a09ac2a50c6641ac4c3899b0cea1b24381879d028600d40b18135236217220a1c90b164a050c4c28b2505c61dec48a881b131226645ac894c828724c44a28ce7125501c628782a50bc60a9c1548017017a1d4c04b8eb90d4e1a9434e8677028605748b685050a1620944c580710c163fec20541d7911a24544cd819d9216) (q (ReplayFast.packedGroup 6 0x20c9598009000e140c284850f0a22178409a814322da0ac40cc899b04c626620ccc5e10de23fd46e881bb22c62e320a1c5e1067e0aac13441358106178400480070a1e144400f8b8722da0ac4165817d021a040c2e48cb10d76197a081cba90945020e2818083131902664b9934900d20b745738bb6810700244c2878b0a0614240c5850f0a222bb404c810310de225c46692050ac204d490285610032262c4c4898f125e26541e485790aea13c40418143129a18fc00783f9072637cc5f28624828706bc0ee41358012001c2878509003e1e7c5c386330b82407a081c0990a062bb400489850f1614240c5850f0a222bfc4c58989125e265408189970ca6261c58785c11335040e00c898f0eda176c10b91f10632266a07ec1030bad02664c985030a12143c00c8099132a03f4570898913160e8487940fd803e1e2c0c58019112e48142b08b65132e262431b898b0432266a04cc9950032140c288850f0a121e2c0c5899915da40bc07e85cd1316262449783a1079213c409a886f119a0fdc1fc920b01321c5c2c1413587422b8487940fd8b9a14242878897113623044398a95131626241d083c924160fdc38b85fa8013001c1a183450b1e00d43cf86f7133204d407e8143192e00240038345068600d42c7879f0dee1b243c585030a12062c28785110aa6264c0cc844f090e19dca1a898b13120e8432090470f5601a44a0419993de28ac4ee911f0abe32520a1c009061e266a004c007068a0d0c01a858f0f3e1bdc09a8009119a2bfc070c997010b30e44cc4009800e0d141a180350b1e1e7c37b89990a06263407e8135078e265c5248994800f1e2c28185090316143c28880190286154c04280fd0f4206643d186c9276e15842c78235240a262c44b8aff0372113c13d899b05b20b440708009000e0b6c02b87530b960a9c59281c91f5e28a468b8a268393276468b89da83731e8c2b0878b0316481444b8ae1131606e430c8256837325ec4f48941250e2f02042c5530286140c284850f0a22021412881c903722614092878b0316006457691f104ce09ac31d897b04ea281a135c26704e209ac4bd827593d234844a0426b84d6265a138ca0718322822135c3c92051098e3b889850032077400c81af04c609ac136c25504d200cc01781a5060a1dbc1a3426b84ce191c4c7826b13ce42dc4b8426b843225e4690893e84d3377c12a426793a225bc4e68d211269098e50489eb128634844be41c98a2224bc0a18997078e142428181c904a21dc404287150286049428780190cf6265415382a51316098c4a68109130e07b448b877a84c72e0410c89928393094404289850aa6050c092878b0a0614240c5850f0a22006430b875904c648142b087a50d92265c0e488cd0929072646d8ae10baa19ec781865704ea07244c78989125e1c2c4c5426391362a5424a889b152a225c57f8ae10eb228244ec89eb12860f2431d814b10261c2a128c99b0aa609443ac81b9028604943c585030a12062c28787a10f461b242b085b90f0219dc902898b112e098c18c8993208e2622131d1f128ce1eea12bc97d0baa3d4a128c1b91329087e153884500790216042899884330e8434090f315d6353a10bcae115fe176c13a870b05d61a243bd40858286265c0428b03132902162a98143024a140c284850f0a2216ac00f8985003202140eec99b125e263c4c5894d1a42316a042c01f0baa1d644c2878b0316006404282a523e21f7c444898b12d237d4897898e810b266c4c3875905c62624497898f131618fc0078085024e2b8457f85db21e61dec13b827504d506665728198837342b40ccc58f0f4503f603f81dd0b1d024e28681251af6264c4cb80930a1224bc4c880fd0556142c1528501129a26244b4898d00f6003c322816f263222fc46388c915ba1fdc45b882115ea06d40dc8901042e261410f899d053e2cc46f882f881fb26544c8850b1312244444b819901fa26720ccc019131e423c64f4093932e143449781251af6261c04982b10a1226440968075132a06640f2c50b131106664c8891101fa267400c898f03ca327a07ec9210a0203f44c64085801e2334042409384ae261c286892f132e264c38a81251af606bc1538969012605a6284899081270bcc2e7812d08c6293448a89171236230c41c8d6d11be1f0c2fd880902d23514128835d105a20bc10c88230f5206641b782e70125095e4c389930a1a24bc6bd82570a12036c4c8898f025a33e448c88b702f216c212bc2b1129a18e403a899483a30abc154894d03a225a2123cae5118a328a122c0c5149d08b63ab8d1c844b007c4cd421f8de23ff2108c6770f1108161798f0083f3044431641f78e5e07ce0f688b483e3191c63f41ef8cf6201a0f6c00f0bc22c3433388671fa5021636f808483cb158c618908e810b0f2425a875910de225c2788ad3010a124a021cb5d119e13b42798b3300863b1209ec567095e18d409e8923111a07b426a41df8ac610cc2f841d7a88a183a0e8ce1f149907064d981e90032242a0cec5731f7d000e57080031dfd066671d85fd0bf605a41cc414d8b9a05320c8ce0b0fb5057664e81e4824f019c0934107820e3a920a6c759045901263668048827b1d5422a413180160a32082c7571e5900e63ab8038820302f40c840cb94fe4642063c7571e99028615380a08183) (ReplayFast.packedGroup 6 0x2140cf8505130a07440d689990e7a1d5c6df8973127227ec174806921b102160c081bf0a26267428281050a1e36140e480ed010a36f20e4c9ed13d636fc6864085830206fc2898505133a041409a8085018e26644fd867b01bd03b609a81251b0a1e44042c9231242223457f808501d906fe08682a5037e067c0e441bf821a0a940bf85e30a0a334c0e88985102e37bc1ff806c82ff01bc0bf4105941a28d44ff8a31020a248c446939e821b04343da417f8bc606fa086c181133a043409a817f033e14144c2859b19a6335c490892915fe1f0c4cc898713360b8c68b8355049a25820bfc5050302266c4ce817f030f05dc4c7417f821a26740928cd31ab224840b0caff23921dca086c181133a178c0bf80650a1e14140b082fb03aa2614931881700da0f5c1ff818700ae18343088eb9053a1f1c16980f1021a07120eac99b03aa262a0b0c5e3012e058416341d58eb6334c6c2841b1f9e35720c3c5e30542164475c860e82ff178c037860f0c1a061c0bf81dd076200a41d5912303aa3e0c0068c2283ab06040ea41dd80023d2c92941d5930a26744cd8987133244ec0ea895f0da648ca0ead13b049a4bf433241bf8c1e183445c83b1075601c20c0c1810f6a077428781bf030226740ea865d037a1414193813508363614669879b12460ab40a441dd830207264c281c903a3143c01f41c98a0a334a0dfc1810182067c28292508363334c01f4181889e0604726801483030a9418c844f03620aa4282899d030226120dcca3d0ea506062cd87671332334c0c08991124e22dc4c38d8510bd06c62f18e2f0d4a0276a22860d1e960ec41d580331e8a01c2032c5591ec10176345816f118e2464479883d072a17f46f481dd00ca1d1c2e9839f0fa20a4c02e87b08107000c44b407996d2385a038c66f0ce611d4215404b826a020c038804b131901c64c8807100f2012c4cc82ab055e02744c340a58556261a038c07900e2029409a86c9133a261c7fe82a5130a142c4b4898b14ce37d2038c94d00f247240d881bf055201e44cc81b900f204943b98915111a08bc36489930bc243940c9839100e106e609281b8837f142c05241b98c8607420d8c99900f2012c4c8809d932e01ec49781b1187101e6364822f009602944cd81b903e21e7c3d0850b023610fc019847700c2425403c846d0bda069c15581bf0c66102c04e8eab077906e6052822f026a1b242f08dd107b226740dac79f02fa1e82052c04b131a02943648999045e012c0f881b5133626444c4899903e200644c78edb11622bfc8e48cf8836b0064092879f0f421584193811b087e00cc23b80610c6618c43a785ed034e0abc0748991125e263c0da88bb130e2d244c441b58f86261c4c4812d1a8a123416d85b50f0622c4692889d182e0b5a07dc8b70e5d0296155822f0096266409a80a5133a264407d8df4832718440a88dee81f7262436480fb1ba1044623b879e81f7253424686c90bc218b40c983c10c8e003c1fd8877104206d40b18b8d22c611dc5d140a5931249141438135132226740dc8998809714040e4822f00960ab42828111055604d436480a501f5072609a808282231404364822f0096178431682a5022101de4e289d9142a1cbc4a1404b845e26643648125132e1b443678507039207c400c80070a02012c3a684ab147a18b459481a102a20e1c6d6911f170201dc10f83e68097140411786c9009607ac0fcc5e103f107ae02581f1000e072400c85010a0e265c4cc8125223e0824282834f043e07ac10d82238f7a0daa10fcae1111a22c448a87730811086e4f7893713724af41474209918e2a2c3e089170ee628344c08947225e27ba025c1f1000e072400c8999132e1b3c368822f0d920494153804b223e14141048b81151601dc48b87731431012e0fa804a84130a9c28081f1000e00640e48999132e1b3c368822f0a0a07ac5c0807683e304d44ce41c98a0e08bc4cc81350d92140c28281c9054e02944e589490d6607c428080fa814b1e7c3d080a5165a330a0e4c22f0a06005436482090f3e1e8432c850104462cb40be81c90c0e36b2104c6c9026a08bc28385050a0600544cb89991306272c4a486b303e2086c33c85cf13be082428089f10522085e034858283e3022c2f08db91ba2259c31689df0782064c323800f091a0fec40f8bf283bb191c124869317a50726003801506f106e64cb8993129a1b243cf856112d21f8c95188c6835f32042b3825880ef01dc4b2895912a625744a885f112320aa445b872f125501de88f812500ee27744e4848d03e223cc15488b7081101de30b8077138226f44db85f1091a245448c82a910e222dc4998edb180637ec2b4886880ef01dc3b94199958210620a3cb81028d062e53a82328287253441d8988826b266436689968207261c4a68995132e47247d085dc8107001c4ce40558d163f2a003c0071326140c284808325660154003898b0022143c00c898913320e842fb88c70f8243ca004c27d0ec1001e041805500224acc00480070a1e142428185e106320a9410f916d059605f40819163021a10742e440558a2224bc02a801f026a00244c2878b0a0614240c5850f0a2200644c5898912d207742e8899280ab04d404192b30a06142428780550a2224ba02ac78b031626644c58989147e265c4b4899300d20e842e78054826b))) (q (ReplayFast.packedGroup 6 0x2844c6899302ba12b40cf898f044a00e41e0848f1af6046438489690e222454031c063188a3692087c92115fe03de0ea899881cb0a1c5ab899c81b30abc4ce82ab054e2d5a060c01902fd025e04b810f230236ba04cc4af15c22bfc44e8fdb09aa1ddc61c839301b21f443e687b110f2164a029c97712fe24b44b7897112f204ac656404981ca050200ac99b0a1e0924094809903d214244c48969000e08fc00a898f003e012c4ce8985065a0d4428882a7132e262c497894d095e191c1268049001e049c04f8c4708e22494494867f0cfa313c3e187d514c61c841ad881100a62c34241812102ea0654521409f800e140c6694099825209244cd850f003e06b44cc8007133a03044c282dd04de0a1c19687670a2216ac00f85090a06106c654804b0132311c07b8923124224a441c88430f86262c5db82bd06ae24d44a189390396027c17240998eae36fc04c8938835b0924094899b0a1e07a42848993130a085c0038015131e2674137832d035a0c8412141ad835a140c4f041ad802a263c28884af0a06273c32089fb139e24e471281ac842f262c288865b125d04a64cd850f0252263c243867709a60c3c284844f0a22007c4cc899712d2264c4978989131619042e782168493266c287898704922e1c4c94251855614241364249854a14244c582ab0176263c25785110185085e2578216844b1d5c44b8b5d15c2248c5f6822509ad0346490889d1246223426b80d10a39091622d87d9110508b645988af16ba2b741168827018d0906118843882bf001c3788c610342057a11dc1a10f4d08d62f2837f0c1906c615581b0825f0aec0974233930a1e2c0d8421d8bc61bec1618dd10c5a34bc831866d216a069a107c5e3019a183a012c02521fa108c5f490bf1cc1080e3d1879f068a1bdc06d41c7838e2f544a94201891a2f5490b83fc83fb076c79e41dd91d623a457f8add1b120cd43ec41d787420b7a077c12d07421904246872f164222cc45888af00ce223468d8add17de1a3414440618bc631d40308f2e80fb191c33c83ba80e729443568cb70a1601f41db807321a101c63c0878301de2c2418d83d1040201f403841cd888229d20d0c033005e10fa0cccc3f1a8d029e1b784350332029a0c7d3dd13f1057e3cf824108da435a0a3cbd51311043e04b81d68217123411d8bd481bb00cc3a9900501b903ae4c88993130e2664497894d00f63fbc4c440db887e00d48d687a2818b03144a840cb815e0eda062c9b70c8e271a057c1a105e1029e21a83a880cb032c00a80cb015e002c0c780c5005e006428080650ac2046c016874f014e248457f910b0232266a053c01919a62674335883701b6069c57c4065818a032c2808019133a442c0538065031e02bc25f8bad04be152c66980eb133635ec08c890f0a1614340a0811d064e160466886c9178d03ae286808e819702bc25f8815085217bc730909103b64754107880e814f02bc005818f00ca031401784bf00320cec0af802d0e9e029c5d692fb04be15242a392ad040607f4065810b09fe0aac28588f9007a051a065c33b018a029c5d68547255a073497d40a782be0cec12280af0016031425f810f0196139c0758023014e3fca087c10f067603148488547255a07360fe86bc828f4d8420281471335057e19d80af018a12fc2148e6120ea42440ed92ac823335ec3b940af818a02bc5d6854925f6006453a821d0676057c0ed81dd05b60194193899d0a02334c4cd875b0eee243c56e807b0f2902be0af8a75097e046c08c92d3015e39820afca75018a00c425f845302360b64080815f0ea502be06282d3043a108c8bb80af005103ae005802f097e42440f38e6109ce203c2108a7701d60c0c192418f818a00bc25f887b031e424497d8e61023608cc27381cd084210a401481e701d6203a0e6c87b039a0402119c4bf075e073487a418f818a12fc0c783af14ea07348cf821c831f03140c7821d0e9e0cc20c7c4bf023600c4198818f0bca114a117c89d15fe30e43b987770a3a146c349869101a60dcc22e8376844b0e6c1f841158f420b6408a847a8383049483481c083d308944cc41c183d2070210dc75b0af9082630886150e9e179c2f286bf0b220a8a0f8c5e300b20bdc39584991e9619b20f5c75f19f21ddc28d851d03f610dc0698f5c83d3242c3b68a0c83bb00bc08941d58be2264a0e8c5e90c564ea40bd8902837f06fc4cd4137826e067c29441c98c220df455e41bfa03a264a0dac6fb0bd204463158111036906b633c8216834b178c1c4417d87922d1a030c06102f9061e00c8677012e442c3b940cb94fe032c6c8853a815f29fc07780eb0d8610a48d340658a7e03142c58bac80a7311c5518fd28013141404285f31332334c029850f1b0a0a940768085133a266c02a800900af04d468580af132d00264cd8cd31b0a03b44ce85e924c6002402b86c9030e20da02bc5e900ca18ac31683d700ae069c3e381e1061229c202ad3a716ce360a029c2a50a1e02144ce8001033e0aa4032850513320d2402a86c9026a17a4163862d0ea6014c0ac81a5217e19bc0e284230a6614b4363811d004605020c3c92115fe36c44c94137830e1e4202ac99d1336334c0cf89850b3614a4490892915fe1f0c4c3805505c604da082c0850be503b6839819f03d1021608682a5030206fc2898125133a) (q (ReplayFast.packedGroup 6 0x2400e8003131e00840cf8985072200dc01f91b5055e245444684dd21d624ba01bc991133a00dc2b8807b0ac21344004801d0006263c01080010ee203e40cf8985054e21140c1806d173e0f8c29c91fd006a084c4cc8989132e47244a681dd1bf100de2688009003a000c4c780210096067c4c2899d1ab2074c49082e915fe46cc1528d6a804300042f0819f012d000e00e877109a203b4257803d000617847e740039322267401e892115fe32043b884d101da159c257889d0a3610dc3bb81fb0a3a034c49388b71246233c00e85f52276000c01b836f0042218c1d38c031bee405451481eb07ea157201bc03d1246223425784d4800700f449388b71246223449084af003a264426a8715133a2bfc640877109a203b42b384af113a146c21b877703f6147406986770bea0e443e681eb0c2a18343fd864f02ae17943f08037057202c47df8002807b26444ce8567095e00740048771007a015426a839100ae0bdc3354057933a44ec98040559322002400e803d133a159c257877109a203b42f080550f221b246e8862d078207240a880570cee36bc1c884d480af26742b3877109a203b411387910f2a12bc67c87091fd62454487891908c2217445b851d01fe290c3648617133a159c25784d11312263460181f509aa266437380370726028432887ad182a25a202ac01d0bc226444ce8567095e00242688cd3131213541c8860d0cee33e448c88b71806266405080518a0e4eea01ec99d0ace12bc2fa877109a203b44448ae1111a217445889150a3614746408777015219dc16d80391abe26242f08c030c1e26640f580a10c9a00f490786090556261419388b905a900e60fd851d01a6146c21b87950f22089c07f846114c900760048991133a1dc426880ed0072263c2578567003a44ec4c48993132a015c2e68c730c6e22244468ccb168a1a5434b8add10ba298c3ca8227027e147200ec991133a00e44c7801d00121dc426880ed00a2015448a888d00af2624656899280ab320408c867705561ba426d872b05c241540d381590ce1014607b899d0ace245448c888d116e20043c9403980121dc426880ed0002264c01c80a100a100e600e84d1001200e2028c98928ae266201cc19f23e20aac141401d801226244c98991133a0024028898f0072246445b890f0f8a245444684d1033e166c4c2801d0ee203b45f783a1105214a419a84d509ba1d24259898705c614c2028c01d133a1dc426880ed095e159c4c98989195a2224570888d10ba22c448a851d0b6232043bb805101ea07ec89d80d680a31dc426880ed0be201444cc401d92422bfc01c801d131d0146050803c80731dc426880ed0eee00040cf922d01424e9a00ec77109a203b44ce892115fe04643258777190207ec49388b7113a12bc2b3851b0a3a10dc069801d13aa300c7ae401d8ee21344076899d12422bfc2b38777124e22dc491888d195a26dc1798c0712de0aa449a4009932226742688009000244ec4c785670a0a015c028801d1aba413c4dd89c3020e270200ec0571322036400480390e2a26742688001131e159c257913b07de1dc4076898500aa2454487891915ba217445b87910f2a089c4c9851b0a3a265423080ff0b9a290c3f087fd008a02c400e80cf048a16ca02ac05100121344000898f1e02015417682a912d1015626880090002263c4c8899d1e020b6c3b880ed00ae046402880d900721c542b3913b01ca01544b487950f5e09ec19383dd05a6076ca218f3c80a3015c2688009000214142d0899101b200e438a899d131e159c89d877101da0d4415282ad007e261403187910f2a1b241938fed04c209740378f0105b60da4028406f89a212bc2e340519902046433b8cf10e56126c24b8029006a02dc08e82d3011e0142031c567095e248c49080d1111a2bfc26b899319023c049a0806e80af14144c880d9001200e438a899d09a200044c78567095e1dc417d913b01da015c1a882a5036226140318923124203444468aff21e6135c6408f01087601be17e80690005018e2b384af0f221e5436483271fda098412e836906ca33fc2d6802900c619dc67c8711121e016c42e8c1701e1018e06a872a80af264406c800900721c544ce84d10002263c2b3913b0ee203b428980e512d2015412787910f2a19ac13d86c9064e0bdc03785e3034a337c6be81e104c901564908927116e261c2d8812d000500f62088968807313443b881048013141402a803901b226743b884d101da01ec669806300ae00242f48233033e00f41ec83d701be1e443d786c90c5a1f4c0f081a681bf13444ce805501b2018c3b880090466067c087898e807b17a401e862b0c5e0a040ac86c90dfa3d1c2b586ca80c7334c02a803901b226444ce877109a203b405082ad007e26140cf841b00c6123c2e3811880c70f041ec83d700c619dc6bd8f3109b61ba40d385e902b21f4a031cfeb01bd015601c80d9133a1dc426880ed010a1784050850500f6334c0d88985033e106c7e787910d9218ac31683ff032500e606c899d0ee213440768055010a1784050850500f6334c4c6815d095a0dec0cf8fcf112e263c3c88cfd00710156282861701b20fbc4c8899d0ee21344076807b19a6048402a8009033e26344c98999131e106c2f8868b122a1c244b48feb00c61c42090ccd30c2e26743b884d101da) (ReplayFast.packedGroup 6 0xa601089950016005c0108029164a13440018aed00f600644c7875f095e264401d805118060bd445988b1119e107c117814b013100ee00b898880530a9c00e40178016007400182a500f6008400c898f0ebe12bc4c88017055200ec26a83911f0200a40b0889680532bb43af84af132a266402b88b1045e1a3c4c64017802e002c00e8003054a09ec0108aed00f600644c784af1322134432581990052144c023803d09ae016c79e82a31f02009c0ed820d0ce2418c18f403d8016000c00c898f111a245407b402989a2000c00c801d0332192c00b8771054a09ec0108aed00f60bec4c78991055203342f18b511a5e011c0d2866d005208d41c5804d001a00c43144017803a000c152827b00422bb403d8019131e264426880170c9606643818701006a0d1401e82a9019a178c5a880470c1a308c1c080bc807b000c00b87030e0200d41a284d1003200740cc864b054a09ec0108aed00f6263c4c88513008e34b4168803d03f9011e159875f095e0b6c7c18777086224544878919111a2d7442e88b709ae13544c3851b0a3a1504743809b06de0f0a01ec049288604740478046802f0074154801d054e000c00c898f095e0074152803b09aa0e440058021002e00f202bc5af0a8211fc5f38e7c807b4edc40280db157611bc205403b801601ec4c88ae1111a22c448a8987133216c461c93c4801700740108003054e00ec2898505002e0a9402b827b04062b9401e8d2d02363e0c18387a1022a126c5dd86eb03ce11340058d650815015e00e80030076141403d82a5050e00844c8898500a62d94375863307ca06a2029caed132e26544c689870baa028a01ecae5040606a423d849721ad00ee00e84d12022000c00e8507054a091c4c28019131e1d7c4c88771130e24bc084812d213605c460e401d92d200ec01080030032263c01e80530a0e12042828057003a44bc888888e80af000c01d85070032263c12389851a4224ba029c03b0a0e000c00c898f0ebe014a01dc98d007600f601089948077264401d809500422bb40018019131e02cc8478847010500ee4b4892f00422bb403d80030032263c3af84af132201a48978889111a2b3444a885d122a265428d851d18a610340548987007634844c28ffd067a3b2c36481a108f603cc4c687f5079a396c4a683cb1be600f44c986391fcd00f6576801909a2205c00c898f095e1fd490283c1018200b408083ab039900ee0018019131e24bc897875f111a245462980a48043018400181b51af6008402b84d10032263c3af84af00790086152807500c2018c02b84d1004201ec0018019131e1d7c257899100de046448a890f1232230c446885d116e135c26a89870a3a301c7438999007608844cb899302da24aa037c0190df617a403f806f0c5901860018061000601dc15280b500ae008403d8019131e1d7c257899101420e4426a888d122a0382050c7710bc20a2c3b98919116e463203bc02100ee1344001885b00ae018c00b807b0032263c3af84af132225a4050888915c2223442e88b1122a14742d78f01185e02a423f82db130a11642d4818a8143134417f407780c6015c158406380ae000c00c898f0ebe0aac1538053930e25a41e7892e807b171c3b940218042015c26880030a0a06d40318d7b0032263c3af87710556331410f803d04460a9c02940638a0a008400182ab0bc206d402b8019131e12bc2688771198a04c415380f9147a018c0c581f507c20e3c3838391219a13540408893111a1fe448a93bf187249f2031c00300321dc40a791f11d3900860018f6b0006015c2828019131e2644662806300960084050406380061bec2828cc5016213440fa862b21b6018c87740218006141466280b1003201dc01086fb043a13ec3154077800633144cc40218006015c2828cc5009600644c78991004226242468077187219ec48c83db116e191c3e5892a80ef01dc4a181f312c100864db80c500422712050c7710ebe0282058c77100ae000c00c898f0ebe26442f485e1009602866bd8b810232087c48b8793189e071a02bc51300ad01fe00c823b0c5a069c802900a80af015c001807f1606266203fc9910e2a015c0018f2f055e0e348448c0f055a066c6bd8b8102162622037c84b1949018e00c85e9058618ac3168ca5200a445461f815907c61f7202bc4d10a2601bc4c880030a260abc0318c61133201fc02b8919116e141c4c4809780f6300a031c2af0a26000c0318507055a057a031c51309a2018c037c50710b5018e4cc8513000600644c7875f095e1dc40318659033606fa031c11b22da141c21f40578032263c3af8d6b043a4e9a02ac3c12105014621e8c02807b271c4e09457136d00de2f180cd28c2083a010c67b07b5007605c893480132b7442e87950f22089c28d851d01fe1184426400393221dc426880ed00120074001898f0002008401b873b1312265c01e8999009647242468c3918f241f448a83910c8e22345c6894d030a0abc9dd403d806e334c39d84d10006263c0cf8985000202844b48c2f122a2234028403789a2000c4c7819f130a00044ce877101da00dc050803f05560574917922d19aa2454487838310721f140c88968806f1344004801d1322000c4c78021033e00042f0899d0ee2012c01b8daf0516061c2c089170b36313c4c48999132e37e45b6403789a2)))) (q (q (ReplayFast.packedGroup 6 0xaac4c3899b003e26644c884af002e24bc39788b3054e052200bc50d002d00764ce898b0006266c00f8999002a26444ca80012276263c6f3808c802f262c001899b0a262624157894d055a261c1548969003e26643b880151322123428685071316263400b898f1bc619544c9865d0095005e00c819f133a334c5ee898480232624320868b130e086c008892f025a005c4a682a712d2293457f8086802f123407d88f318fd0046001850d1315003628480031315002e1f4817a800700444c980030a060084005801d004a263c268819f130a17a40088173002e001c4ce800d026a35ec2e5877101da012401388c30bf60e844ed83b9136d009e48a8fcb136e271c82289ba804b00444c984af0006001c4ce8011001600742f48d7b1902245444684d5001a04d44878add018e16ac1d08b96802f000c003899d001a002c00e85e9026a00446bd802109a22e040208503131e320400b890f1442287c0ad8dbb1a6500760018007001a2364008c0110aa6000a008c4d100161784000898f095e000c003899d001a178c09a80210aee02fc063400b80160a94008401789a2106c00b8c810d16276c4fe83a117fa031a00bc915121e223456e90f3018e0d9a008c0030a06005c0018007002200843b884d101da007420d81be803b000c0038cd300220034268899d033e261400e8d7b026a08544c3401d8006001c268819f0b3626140008021002e334c008800d0ee226744c9898702121a2c3f682150ac21b24316802503a1005e0068998802300344cc800b0042007426882a7108a004404481b88023263400180070042002c00e82a909a20a9c422806d0392058c4ce8011131e067c00b8984802312b4001800719a6002c00e877109a203b44ce8517002215dc7e7827b1b1900764c387710006001c4ce8021001a1344000898f003a266400180072276002c00682a7133a040c013898525fa48ca013c059008d0076257898d227615dc9028ad72601005e4c4892f129a1efc4c340118006001c66984d1001600844228771001a0a9c076899d095e3f3c09b86c9009618b40d382370462337c2cd813a801b002c3b884d10006001c076899d002200044c784af002e0a942819107001a3f3c09b86c903e219ac2bb93dd040d00360058003002e13440108845054a14441538011000e1d343a785e30bca0074016802b006a003458d91a6801b510c00686bf004e129c8cc4035806a0d340db8313001a1afc69c402b805e00ac86b849d088a3e0c08980bd041207fc910402d8006001c00580110a06441c15284d10002263c01e899c803b005c2f1874f0006001c00580110a06441c2688021108a0a94000898f0a222674040804f012200bc08b802d130a166c4c386a1031e48ca00bc0030a06000c003899d0042002c00882a70a221344000898f003a19dc01c84af0092005c2f7803b00661bbc013872d08564c9a024c2a5001500e600582a5007200ee001800700160044281910709a200044c784af0a220a9c010899d0ee2005c00e8677004e00ec01ec985130e05dc8274027804e15ba01dc27b054e1344076899d1f06044c80081db2332099402d872d1dfe1b244448add026d00e6005800300221344000898f0ee2001c076899d005e00e4364909d0232243c56e80c70aa500e6001850309a2002c00180110002263c2578511054e0084003899d002e007433b872d045219ba00ec4af09a2320438889151186223426a89930c4e0e6c1d183a100be019c4a9816713ad005e4428d7b1312264c2c68219144d002e0018511002e0aac01c8003002e0d4400e802109a2001c4ce80e312d2094c4c2819f0a06002a01cc01d002e00841558039131e12bc1154039804200742688003002e0aac000819f130a140c01c891f1af6073a01cc5e90dd2136c24783d5199a412c5584017804213440018039007600f42818017131e00042f486e9091e0ac41ea80c9237216f409190ce807b1444001403b92d2007400185110ee2000c00384d1133203b401d819f23e2264c497868b00d500ee010877109a2000c00380ed131e12bc0df40398006144400e84d10072005c4c78041056100e62818002803b000c281801d131e12bc010877109a2000c00380ed133a334c01e803b131a15dc902889716ba2bfc44e89231e0200e4640403d80060aac288801680130024444401d800600842688001003a140c01dc5e104d900de2f0850304a10076001809f00060aac268819f130a00040108007133a00dc364801d19ad00de2f090e51ba206ec0e440218a1e000a00ec9211cae25a200bc969125e261c10289150c3e2632005c003000e334c4c7877109a203b44ce8999132605dc3458c81121e12bc00440038016266400e82a7002e000c01e803b003a008400c898f0ebe12bc2688771037e033401b80478bc61fc40f183530cde08e40d5403d932e002c01d8021247a30e201dc505002d00a68e4810a802f01ec00b89850076011c01489bb0a82306c5874029808e00f401d8991000600644c78021003a002c03d80171332261457682870052014c06685e3013a083a023c2a9003900f601d8991000600644c78021003a002c03d8017133226145768287131a00f44eb89c305c6014201ecc2d064626da01dc2a5003900a64c981df125d005e0058999002e0074152807b0042264401487751375) (q (ReplayFast.packedGroup 6 0x262c001899b003e26640028001002a26444c784af132a00844a68017125e26240618013054a261a002c0090ab600444cc8017125e002c4c48005130e000c00a8991004622d43974023801626240088999000600544c8848d002e24bc0028987004225341268647001e313c586887303da2f4c7e983fd0bf2264a008c0050042005c00f899b00ea0ac2005c505001100160048505001200b40048023005e00c401080170016264c2f081830a020a9455e81f9000a06240aa8b511ed61c3a005c2a5004600242818991131200844a68017125e25a403c898b13321234323803b120a01744c288b700ca19644c79015133900260128021002e01ec0058715001200640748027130e00444cd80ad024a00a44c5850b006a03aa014c98f132200844a68017125e409c6038969116222ec227889d0f86261428e90b3056e22f2013c009003203a44c7800b002e24bc4c8807b004600844a683411e5e265c09280271316000c4cd832f130a0a944b493bb23e222242e2885d02d6059420a40278e2a008c1a08c0f1e5e00844a6850b1312191c01380291335009e2858771054a00ea004c00b0e2a009c4cd8009005600d4152850b00750026669807b131a122401b83510176263c152899d0eca008400b803f00124eea01bc98b1322005c4978987006e113c7688968806f261c4ce8021129a005c49789850b36444c6ae402b804e266c669899d001601ec4c88021129a005c497802b089e26143b382a5130e166c8898d8280671c544c8898d0042253400b898901d632e44cb8a3f100d00ae00587150042005c285803b01d5009e4ce800b00f626444c6802300422534001898b004e264c321868b03ca000c4c580f3185206bc36c86db131e09643ec80651b122612013c00b0e2a00441528021129a26340058991133a1c54001898b0a1626240f789970bc200446698023005e00fc12a89850326069c19d83b5060633c2005c98d132201ec011802f0042266400f899b00ea000c4c5802b133a334c01f898500ca263c00585e10a16009c11682550d9216c40c981a702a2074c08f84e109ca2afc16d80b701e1002e4cc801f13360084001800b131500ae0118021002e1bc486282b0804700ac4cc8017004600cc4c580031336005405d8991131e12bc01b85051ed626244ce848d1bce16bc459888d094100de0119245131a00cc4c58003002a01ec00b892f1322008c4cd80bb131e00ac4cc8021129a2f04447889315c22a2c57a88b1180640fc4c4847f006e264c2f08039030100de034864302de3e545d787f507220152019c50b02d200ac0118989006600ec010894d002e25a44cc80371326191c49785ab00ba22dc2808096806f14040158999131200cc01180371322123400b892f0bc200844a68647001e01ec12a8193072207641fe403b92d22664010894d1312191c00b892f001e266c00a8cb91322265c025807d13261784280825503260e4427083b504022bbc1084033854a008e01280231316142c011898b0056008401d80170a0203aa011c03b132600ac008899b1322261c4cc8021129a005c4978023131203ac1ac81d7132e4abc4ce4023805600f42f481c500661bfc0c68139059604cc594823d210219d433783d70342008c3628a7b14fe054c29b403d933200844a689930c86264400b892f009628fc5f888f30a0a22dc03d8c06807700ac4c889871332005c010894d125e178401a81f713120434282803982221c1406d40358022266c32e804b1332142c4c38017125e26440108989028603ec47940119322008400b89871332253449780031316004428581f713110046001898b132226644c9850b002100ae010801f1566266c001898b004e002e04984db0482123c2f4850b0a02002c5584027803e266c001898b004202d42f0850b1ba24394280819309be03748b14021802e24bc0128991004e01ec0108999003e0a9c155899b12d2261c10d8360804300844c4850b18b6262c1558987004e2634012807b1322005c0a24021804a005c01383ef0a2a005c010802b13360aac01a82a712d2178401383ef0196009403d892f132212344c3812d0b6a22ec3e188af15ba22c446d889d0e2a070c32e898f01d2265c092804b0cd21d4c088870501ce036c4c2846701e60b7473583290156374c1ae81bb0496183c1398677025e148201ac021004e0fbc057802b13360aac01282a7038600d42f481b300e601c201ac9930c820094013807b002e24bc4c8848d0556261c09685b5116a313c38a804b09f900ae1538017004a2644013807b055625a410d892f06c2261a013c02b0042009c4ce81b50a0a331402589991312265c01289910a02022c4c581a31325009e0138999005b007c015c99b0006156a013c0a5004a14044c580031336022c4c98991002e24bc0138969089e14144c280ef1311009e0128991002e24bc09685011316000c4cd808b132601a42828989091a1f3a012c00d002900860108169055616ac0108179002e24bc4c3812d004a266c10d8c1d05e6316a012c5ab0042005c497801f0a0201ec57680250e8203a400c80bb133a261c7d591c4804b0aac00b892f004214044c685ab00f6261c09685b111662d7428592048043005c497898b0002000c4c78015095e26441558987004226241538969204e141403d4021931600044c78003002a) (ReplayFast.packedGroup 4 0x266c00389910032263c10d8017125e26642468371002626344c3848100960dd2001c001000a265400b8021129a24bc3b8801f002a26644c8850b1312000c00c898f00130dc464f4003803e26640028995133a1b4c89d8021129a18f43b880151322000400b892f1312003c2468009000614043a2817d131900263b880151322007c4cc8989091a005c4978021129a003c0028995133a1b4c89d863d0e7e04945a382cf07922632001c771002a262400f8999133a000400289950a02263403d8c4280030014010898b0006266c00f80090002021400e8988800300144ca80090042262c001899b0016261c07e89970baa007c02581bd129a266431e8017125e00544c88001131e12bc152832f12d24eec8f88069111e2e9400d8c4f05b62bb43c185050cee051a005c0091316005c4978003002a26444cd801f13320014000898f095e2654010894d0026262428281bd00f600a2004c98b000600544cd801f13320014000898f095e264c004807b0022261c0058029089e0702008c005132a264c4c580031336007c4cc80151322005c000898f0012263409e899d15da173425782a5065e25a49dd89850f821db412d40098a0a0022005c021002e00144ca85cd129a262c001899b003e266431e892f0002263c2578969277605bc10540099326))) (q (ReplayFast.packedGroup 3 0x2664280850b00650036012800103ca26440018001000a26544c9821b1abe00844a68017125e327c00786390b9a0f242c48333096e2d1437288bf115e21b44188bcb008637ac0ce87d88007000400289950042253400b892f0006266c008899d0a16262431f8013131a0f24006899100f60e144cc84b710da39941c882f7132e1b742ea8332801b000c006899a80271404000401180020794001899b000e264400c898f043617d400084d1000a2654010894d002e24bc007863f0a022634074807b0792423c44b889b113a21cc28d88d71cca029c31f83c9211e225c57f85d518be193467c400b8042253400289950c7e) (q (ReplayFast.packedGroup 2 0x267400c8007131e2644004899b04361404285898d15da01ec07489890792423c0a6800f00162fd444b889b032e024c460889d10e6192c19b851b0a3a2f2c46b8419008a3662004c0010a16007c4cc800d133a001c4c88019131e000400289950042253400b892f00122622006c003000200344cd8015003e) (ReplayFast.packedGroup 0 0x5c4978021129a00144ca80010006264c2e68639001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672699 : (runProg 6 (evenMask 217) (s1672699,get4 s1672699 0) p1672699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  intro h27 h46 h58 h60 h64 h91 h116 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u28 := (R u92 Z1375 92)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1672699 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1091 70),Z4131,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,(R Z2566 u58 58)⟩,⟨⟨Z474,Z3670,Z474,Z474⟩,(R u121 Z1260 121),Z2016,Z2758⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1509,(R u124 (R u108 Z2252 108) 124),Z2846⟩,⟨⟨Z882,Z4061,Z882,Z882⟩,(R u65 Z1675 65),Z2404,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3515,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z1126 7),Z4149,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,Z2616⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3733,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u92 Z1309 92),(R Z2059 u72 72),Z2782⟩,⟨⟨Z745,Z3882,Z745,Z745⟩,Z1531,Z2302,(R Z2884 u64 64)⟩,⟨⟨Z928,Z4078,Z928,Z928⟩,Z1707,Z2429,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3589,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1168,(R u70 Z1940 70),Z2659⟩,⟨⟨Z618,Z3776,Z618,Z618⟩,Z1453,(R u121 Z2098 121),Z2802⟩,⟨⟨(R Z791 u72 72),Z4026,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1570,Z2357,(R u57 Z2924 57)⟩,⟨⟨(R u92 Z988 92),Z4095,(R u92 Z988 92),(R u92 Z988 92)⟩,Z1746,Z2470,Z3337⟩⟩,⟨⟨⟨Z428,Z3632,Z428,Z428⟩,Z1204,(R u7 Z1974 7),Z2729⟩,⟨⟨(R u70 Z667 70),Z3816,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1484,(R u108 Z2154 108),Z2820⟩,⟨⟨Z840,Z4043,Z840,Z840⟩,(R u92 Z1618 92),Z2382,(R u57 Z3112 57)⟩,⟨⟨Z1045,Z4113,Z1045,Z1045⟩,Z1786,(R u121 Z2516 121),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1099 70),Z4135,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u108 Z1843 108),Z2577⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3707,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1275,Z2023,Z2762⟩,⟨⟨(R u71 Z714 71),Z3866,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1513,(R u124 (R u108 Z2261 108) 124),Z2853⟩,⟨⟨(R Z892 u66 66),(R (R Z4065 u27 27) u91 91),(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1682 65),Z2411,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3522,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z1139 71),Z4154,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1895,Z2639⟩,⟨⟨Z580,Z3752,Z580,Z580⟩,(R u124 (R u92 Z1417 92) 124),(R Z2063 u72 72),Z2786⟩,⟨⟨Z752,Z3886,Z752,Z752⟩,Z1536,Z2309,Z2901⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4082,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1718 u2 2),Z2434,Z3317⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3602,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1176,(R u70 Z1947 70),(R Z2668 u60 60)⟩,⟨⟨(R Z627 u69 69),Z3783,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,(R u121 Z2106 121),Z2806⟩,⟨⟨(R u1 Z804 1),Z4031,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1582 u91 91),Z2361,(R u57 Z2928 57)⟩,⟨⟨Z1013,Z4100,Z1013,Z1013⟩,Z1754,(R Z2485 u128 128),Z3352⟩⟩,⟨⟨⟨Z437,Z3645,Z437,Z437⟩,(R Z1213 u72 72),(R u71 Z1988 71),Z2742⟩,⟨⟨(R u70 Z674 70),Z3826,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,Z2170,Z2833⟩,⟨⟨Z854,(R (R Z4048 u27 27) u91 91),Z854,Z854⟩,(R u92 Z1630 92),Z2386,(R u57 Z3122 57)⟩,⟨⟨(R Z1054 u69 69),Z4117,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1796 u67 67),(R u121 Z2525 121),Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3495,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1105,Z4140,Z1105,Z1105⟩,Z1860,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3713,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R (R Z1292 u28 28) u58 58),(R Z2034 u8 8),Z2767⟩,⟨⟨(R u71 Z723 71),Z3874,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1520,(R u124 (R u108 Z2268 108) 124),Z2857⟩,⟨⟨(R Z897 u66 66),(R (R Z4069 u27 27) u91 91),(R Z897 u66 66),(R Z897 u66 66)⟩,Z1693,Z2418,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3550,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z4160,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3759,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u92 (R Z1422 u91 91) 92),(R u57 Z2072 57),Z2791⟩,⟨⟨(R Z761 u8 8),Z4018,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1544,Z2317,(R Z2909 u128 128)⟩,⟨⟨Z954,Z4086,Z954,Z954⟩,Z1731,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3321⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3614,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1186 u8 8),Z1952,Z2712⟩,⟨⟨(R u6 Z638 6),Z3789,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1476 u125 125),Z2117,Z2810⟩,⟨⟨(R u65 Z821 65),Z4035,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,Z2369,(R u121 Z2944 121)⟩,⟨⟨(R Z1027 u5 5),Z4104,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1769 u3 3),(R u57 Z2496 57),Z3375⟩⟩,⟨⟨⟨Z453,Z3654,Z453,Z453⟩,(R u57 Z1225 57),(R u71 Z1997 71),(R Z2750 u125 125)⟩,⟨⟨Z682,Z3830,Z682,Z682⟩,Z1493,(R Z2194 u44 44),Z2837⟩,⟨⟨Z863,Z4052,Z863,Z863⟩,(R u1 Z1650 1),Z2390,Z3158⟩,⟨⟨(R u6 Z1067 6),Z4122,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1800,(R u121 Z2532 121),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3509,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z1118 7),Z4145,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1875 u5 5),Z2597⟩,⟨⟨Z529,Z3719,Z529,Z529⟩,(R u92 Z1296 92),Z2045,Z2776⟩,⟨⟨(R u71 Z730 71),Z3878,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2291,Z2863⟩,⟨⟨Z905,(R (R Z4073 u27 27) u91 91),Z905,Z905⟩,Z1699,Z2422,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4167,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1918 6),Z2651⟩,⟨⟨Z610,Z3763,Z610,Z610⟩,Z1434,(R u57 Z2080 57),Z2796⟩,⟨⟨Z781,Z4022,Z781,Z781⟩,Z1562,(R Z2326 u125 125),(R u57 Z2920 57)⟩,⟨⟨(R Z977 u28 28),Z4091,(R Z977 u28 28),(R Z977 u28 28)⟩,(R Z1742 u66 66),(R u108 Z2462 108),Z3328⟩⟩,⟨⟨⟨Z417,Z3618,Z417,Z417⟩,Z1194,(R u7 Z1967 7),Z2723⟩,⟨⟨(R u6 Z650 6),Z3801,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1480 u125 125),(R (R Z2141 u44 44) u58 58),Z2814⟩,⟨⟨(R u65 Z830 65),Z4039,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1611 u64 64),Z2376,(R u57 Z3013 57)⟩,⟨⟨Z1037,Z4108,Z1037,Z1037⟩,Z1778,(R u57 Z2503 57),Z3382⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3661,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1237 u27 27),(R u71 Z2003 71),Z2754⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1499,(R u108 Z2198 108),Z2841⟩,⟨⟨Z875,Z4056,Z875,Z875⟩,(R u1 Z1659 1),Z2395,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u6 Z1076 6),Z4126,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1823 u44 44),Z2560,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1093 70),Z4132,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u108 Z1830 108),(R Z2567 u58 58)⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,(R u121 Z1261 121),Z2017,Z2759⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1510,(R u124 (R u108 Z2255 108) 124),Z2847⟩,⟨⟨Z884,Z4062,Z884,Z884⟩,(R u65 Z1676 65),Z2406,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1127 7),Z4151,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2618⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3735,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1320 u122 122),(R Z2060 u72 72),Z2783⟩,⟨⟨Z746,Z3883,Z746,Z746⟩,Z1532,Z2304,(R Z2885 u64 64)⟩,⟨⟨Z931,Z4079,Z931,Z931⟩,Z1710,Z2430,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3591,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1170,(R u70 Z1941 70),Z2660⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,Z1457,(R u121 Z2100 121),Z2803⟩,⟨⟨Z792,Z4027,Z792,Z792⟩,Z1575,Z2358,(R u57 Z2925 57)⟩,⟨⟨(R u92 Z994 92),Z4096,(R u92 Z994 92),(R u92 Z994 92)⟩,Z1748,(R u108 Z2472 108),Z3339⟩⟩,⟨⟨⟨Z431,Z3641,Z431,Z431⟩,Z1207,(R u7 Z1976 7),Z2730⟩,⟨⟨(R u70 Z668 70),Z3817,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,(R u108 Z2156 108),Z2823⟩,⟨⟨Z845,Z4044,Z845,Z845⟩,Z1621,Z2383,(R u57 Z3116 57)⟩,⟨⟨Z1048,Z4114,Z1048,Z1048⟩,Z1789,(R u121 Z2519 121),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3473,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1100 70),Z4136,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1848 u116 116),Z2586⟩,⟨⟨Z513,Z3708,Z513,Z513⟩,Z1277,Z2025,Z2764⟩,⟨⟨(R u71 Z717 71),Z3867,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1514,(R u124 (R u108 Z2263 108) 124),Z2854⟩,⟨⟨(R Z894 u66 66),(R (R Z4066 u27 27) u91 91),(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1684 65),Z2412,Z3211⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3524,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1900 u69 69),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z590,Z3756,Z590,Z590⟩,(R u124 (R u92 Z1419 92) 124),Z2064,Z2787⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1537,Z2311,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4083,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1722,Z2435,Z3318⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3606,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1178,(R u70 Z1949 70),Z2700⟩,⟨⟨(R Z628 u69 69),Z3784,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,(R u121 Z2107 121),Z2807⟩,⟨⟨(R u1 Z806 1),Z4032,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1583 u91 91),Z2362,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z1019,Z4101,Z1019,Z1019⟩,Z1760,Z2488,Z3353⟩⟩,⟨⟨⟨Z440,Z3651,Z440,Z440⟩,(R Z1214 u72 72),(R u71 Z1991 71),Z2745⟩,⟨⟨(R u70 Z676 70),Z3827,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,Z2188,Z2834⟩,⟨⟨Z856,Z4049,Z856,Z856⟩,(R Z1637 u128 128),Z2387,(R u57 Z3123 57)⟩,⟨⟨Z1057,Z4118,Z1057,Z1057⟩,(R Z1797 u67 67),(R u121 Z2528 121),Z3422⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3501,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1110,Z4141,Z1110,Z1110⟩,Z1866,(R Z2592 u122 122)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3715,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R (R Z1293 u28 28) u58 58),(R Z2035 u8 8),Z2768⟩,⟨⟨(R u71 Z726 71),Z3875,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1522,(R u124 (R u108 Z2269 108) 124),Z2858⟩,⟨⟨Z898,(R (R Z4070 u27 27) u91 91),Z898,Z898⟩,Z1695,Z2419,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3560,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),Z4161,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),(R Z2646 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3760,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,(R u57 Z2074 57),Z2792⟩,⟨⟨(R Z763 u8 8),Z4019,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1549,Z2320,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R Z973 u28 28),Z4088,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1733,(R (R Z2459 u46 46) u64 64),Z3323⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3615,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1187 u8 8),Z1958,Z2713⟩,⟨⟨(R u6 Z641 6),Z3791,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1477 u125 125),Z2126,Z2811⟩,⟨⟨(R u65 Z824 65),Z4036,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1595,Z2371,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z1032,Z4105,Z1032,Z1032⟩,(R Z1772 u3 3),(R u57 Z2497 57),Z3376⟩⟩,⟨⟨⟨Z454,Z3656,Z454,Z454⟩,(R u57 Z1226 57),(R u71 Z1999 71),(R Z2751 u125 125)⟩,⟨⟨Z686,Z3831,Z686,Z686⟩,Z1494,(R Z2195 u44 44),Z2838⟩,⟨⟨(R Z866 u2 2),Z4053,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u1 Z1653 1),Z2392,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u6 Z1069 6),Z4123,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1802,Z2537,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3510,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1120 7),Z4146,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1876 u5 5),Z2606⟩,⟨⟨Z538,Z3721,Z538,Z538⟩,(R u92 Z1297 92),Z2049,Z2778⟩,⟨⟨(R u71 Z732 71),Z3879,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1528,(R Z2297 u46 46),(R Z2880 u64 64)⟩,⟨⟨Z911,(R (R Z4075 u27 27) u91 91),Z911,Z911⟩,Z1701,Z2424,Z3237⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3568,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u6 Z1924 6),Z2653⟩,⟨⟨Z612,Z3764,Z612,Z612⟩,Z1442,(R u57 Z2081 57),Z2797⟩,⟨⟨(R Z786 u72 72),Z4023,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1563,(R Z2327 u125 125),(R u57 Z2921 57)⟩,⟨⟨(R u92 Z979 92),Z4092,(R u92 Z979 92),(R u92 Z979 92)⟩,(R Z1743 u66 66),Z2465,Z3331⟩⟩,⟨⟨⟨Z421,Z3619,Z421,Z421⟩,Z1196,(R u7 Z1968 7),Z2724⟩,⟨⟨(R Z656 u46 46),Z3803,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1481,(R (R Z2142 u46 46) u58 58),Z2815⟩,⟨⟨(R u65 Z832 65),Z4040,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1612 u28 28) u64 64),Z2377,(R u57 Z3106 57)⟩,⟨⟨Z1039,Z4109,Z1039,Z1039⟩,Z1780,(R u57 Z2505 57),Z3384⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3663,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1249 121),(R u71 Z2004 71),Z2755⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1500,(R u108 Z2201 108),Z2843⟩,⟨⟨Z876,Z4057,Z876,Z876⟩,Z1661,Z2398,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u6 Z1077 6),Z4127,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1824 u44 44),(R Z2562 u58 58),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3469,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z1095 70),Z4133,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u108 Z1834 108),Z2573⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,(R Z1263 u91 91),Z2019,Z2760⟩,⟨⟨(R u7 Z704 7),Z3861,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1511,(R u124 (R u108 Z2257 108) 124),Z2849⟩,⟨⟨Z886,(R (R Z4063 u27 27) u91 91),Z886,Z886⟩,(R u65 Z1679 65),Z2409,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3519,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1129 7),Z4152,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2619⟩,⟨⟨(R u108 (R u92 Z563 92) 108),Z3737,(R u108 (R u92 Z563 92) 108),(R u108 (R u92 Z563 92) 108)⟩,(R u124 (R u92 Z1414 92) 124),(R Z2061 u72 72),Z2784⟩,⟨⟨Z749,Z3884,Z749,Z749⟩,Z1533,Z2306,Z2888⟩,⟨⟨Z937,Z4080,Z937,Z937⟩,(R Z1715 u2 2),Z2431,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3593,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1172,(R u70 Z1944 70),Z2663⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,Z1460,(R u121 Z2102 121),Z2804⟩,⟨⟨(R u1 Z795 1),Z4028,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2359,(R u57 Z2926 57)⟩,⟨⟨(R Z1000 u116 116),Z4097,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1751,(R u108 Z2474 108),Z3341⟩⟩,⟨⟨⟨Z433,Z3642,Z433,Z433⟩,(R Z1210 u72 72),(R u7 Z1977 7),Z2736⟩,⟨⟨(R u70 Z670 70),Z3823,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u108 Z2158 108),Z2824⟩,⟨⟨Z847,Z4046,Z847,Z847⟩,(R u92 Z1624 92),Z2384,(R u57 Z3117 57)⟩,⟨⟨(R Z1051 u69 69),Z4115,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1794 u67 67),(R u121 Z2522 121),Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3479,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z1102 70),Z4138,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3710,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1286,Z2028,Z2765⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1516,(R u124 (R u108 Z2265 108) 124),Z2855⟩,⟨⟨(R Z895 u66 66),(R (R Z4067 u27 27) u91 91),(R Z895 u66 66),(R Z895 u66 66)⟩,(R u65 Z1685 65),Z2414,Z3228⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3545,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z1144 71),Z4157,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1901 u69 69),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z596,Z3757,Z596,Z596⟩,(R u124 (R u92 Z1420 92) 124),(R u57 Z2067 57),Z2788⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1538,Z2313,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4084,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1725,Z2444,Z3319⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3610,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1181,(R u70 Z1950 70),Z2703⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,Z1468,(R u121 Z2109 121),Z2808⟩,⟨⟨(R u1 Z811 1),(R (R Z4033 u27 27) u91 91),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1585 u91 91),Z2363,(R u121 Z2942 121)⟩,⟨⟨Z1022,Z4102,Z1022,Z1022⟩,Z1763,(R u57 Z2490 57),Z3372⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3652,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1216,(R u71 Z1993 71),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3828,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,(R Z2191 u44 44),Z2835⟩,⟨⟨Z858,Z4050,Z858,Z858⟩,(R u1 Z1644 1),Z2388,(R u57 Z3124 57)⟩,⟨⟨(R u6 Z1060 6),Z4119,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1798 u67 67),(R u121 Z2529 121),Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3505,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u7 Z1113 7),Z4142,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z527,Z3716,Z527,Z527⟩,(R Z1294 u58 58),Z2039,Z2770⟩,⟨⟨(R u71 Z727 71),Z3876,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1523,(R u108 Z2271 108),Z2859⟩,⟨⟨Z899,(R (R Z4071 u27 27) u91 91),Z899,Z899⟩,Z1696,Z2420,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3563,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z1152 71),Z4163,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),Z2648⟩,⟨⟨Z607,Z3761,Z607,Z607⟩,Z1430,(R u57 Z2076 57),Z2793⟩,⟨⟨Z769,Z4020,Z769,Z769⟩,Z1550,(R Z2323 u125 125),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R Z975 u28 28),Z4089,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1736,(R (R Z2460 u44 44) u64 64),Z3325⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3616,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1191,(R u7 Z1962 7),Z2721⟩,⟨⟨(R u6 Z644 6),Z3792,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1478 u125 125),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2812⟩,⟨⟨(R u65 Z826 65),Z4037,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1609 u28 28) u64 64),Z2372,(R u57 Z3010 57)⟩,⟨⟨Z1034,Z4106,Z1034,Z1034⟩,Z1773,(R u57 Z2499 57),Z3378⟩⟩,⟨⟨⟨Z457,Z3658,Z457,Z457⟩,(R u57 Z1234 57),(R u71 Z2000 71),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3832,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1496,Z2196,Z2839⟩,⟨⟨(R Z870 u2 2),Z4054,(R Z870 u2 2),(R Z870 u2 2)⟩,(R u1 Z1655 1),Z2393,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z1073 6),Z4124,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1811,Z2541,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3512,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1122 7),Z4147,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1879,Z2613⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3722,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u92 Z1306 92),Z2051,Z2780⟩,⟨⟨Z735,Z3880,Z735,Z735⟩,Z1529,(R Z2299 u46 46),(R Z2881 u64 64)⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4076 u27 27) u91 91),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1704,Z2425,Z3257⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3569,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1158,(R u70 Z1935 70),Z2654⟩,⟨⟨Z613,Z3767,Z613,Z613⟩,Z1450,(R u121 Z2093 121),Z2800⟩,⟨⟨(R Z787 u72 72),Z4024,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1564,(R Z2328 u125 125),(R u57 Z2922 57)⟩,⟨⟨(R u92 Z982 92),Z4093,(R u92 Z982 92),(R u92 Z982 92)⟩,(R Z1744 u66 66),(R u108 Z2466 108),Z3333⟩⟩,⟨⟨⟨Z424,Z3620,Z424,Z424⟩,Z1198,(R u7 Z1971 7),Z2725⟩,⟨⟨(R u70 Z661 70),Z3805,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2817⟩,⟨⟨(R u65 Z835 65),Z4041,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1613 u28 28) u64 64),Z2378,(R u57 Z3110 57)⟩,⟨⟨Z1041,Z4111,Z1041,Z1041⟩,Z1783,(R u57 Z2506 57),Z3385⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3665,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 Z1251 121),Z2005,Z2756⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1502,(R u108 Z2203 108),Z2844⟩,⟨⟨Z878,Z4058,Z878,Z878⟩,(R u65 Z1670 65),Z2399,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u70 Z1086 70),Z4128,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1825 u44 44),(R Z2563 u58 58),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1097 70),Z4134,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u108 Z1836 108),Z2574⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3696,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1269,Z2022,Z2761⟩,⟨⟨(R u7 Z706 7),Z3865,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1512,(R u124 (R u108 Z2259 108) 124),Z2850⟩,⟨⟨Z889,(R (R Z4064 u27 27) u91 91),Z889,Z889⟩,(R u65 Z1681 65),Z2410,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3521,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1130 7),Z4153,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,Z2632⟩,⟨⟨(R u108 (R u92 Z569 92) 108),Z3739,(R u108 (R u92 Z569 92) 108),(R u108 (R u92 Z569 92) 108)⟩,(R u124 (R u92 Z1416 92) 124),(R Z2062 u72 72),Z2785⟩,⟨⟨Z751,Z3885,Z751,Z751⟩,Z1534,Z2307,Z2889⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4081,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1716 u2 2),Z2433,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1174,(R u70 Z1946 70),Z2666⟩,⟨⟨Z625,Z3782,Z625,Z625⟩,Z1462,(R u121 Z2104 121),Z2805⟩,⟨⟨(R u1 Z798 1),Z4030,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1581 u91 91),Z2360,(R u57 Z2927 57)⟩,⟨⟨Z1004,Z4098,Z1004,Z1004⟩,Z1752,(R u108 Z2479 108),Z3351⟩⟩,⟨⟨⟨Z434,Z3644,Z434,Z434⟩,(R Z1212 u72 72),(R u7 Z1978 7),Z2738⟩,⟨⟨(R u70 Z673 70),Z3824,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,(R Z2168 u122 122),Z2829⟩,⟨⟨Z849,Z4047,Z849,Z849⟩,(R u92 Z1625 92),Z2385,(R u57 Z3118 57)⟩,⟨⟨(R Z1053 u69 69),Z4116,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1795 u67 67),(R u121 Z2523 121),Z3415⟩⟩⟩,⟨⟨⟨⟨Z161,Z3488,Z161,Z161⟩,⟨(R u70 Z1103 70),Z4139,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1858,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3712,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R (R Z1291 u28 28) u58 58),(R Z2033 u8 8),Z2766⟩,⟨⟨(R u71 Z721 71),Z3873,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1517,(R u124 (R u108 Z2266 108) 124),Z2856⟩,⟨⟨(R Z896 u66 66),(R (R Z4068 u27 27) u91 91),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1687,Z2416,Z3231⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3546,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z4158,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1902 u69 69),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z599,Z3758,Z599,Z599⟩,(R u124 (R u92 Z1421 92) 124),(R u57 Z2070 57),Z2790⟩,⟨⟨(R Z760 u8 8),(R (R Z4017 u27 27) u91 91),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1543,Z2315,(R Z2908 u116 116)⟩,⟨⟨Z951,Z4085,Z951,Z951⟩,Z1727,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3320⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1184 u8 8),(R u70 Z1951 70),Z2706⟩,⟨⟨(R u6 Z635 6),Z3787,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1471,Z2112,Z2809⟩,⟨⟨Z814,Z4034,Z814,Z814⟩,(R Z1586 u91 91),Z2365,(R u121 Z2943 121)⟩,⟨⟨(R Z1025 u5 5),Z4103,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1768 u3 3),(R u57 Z2493 57),Z3373⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3653,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3829,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,(R Z2193 u44 44),Z2836⟩,⟨⟨Z860,Z4051,Z860,Z860⟩,(R u1 Z1647 1),Z2389,Z3129⟩,⟨⟨(R u6 Z1063 6),Z4121,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1799,(R u121 Z2531 121),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3508,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z1116 7),Z4143,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),Z2594⟩,⟨⟨Z528,Z3718,Z528,Z528⟩,(R (R Z1295 u28 28) u58 58),Z2043,Z2771⟩,⟨⟨(R u71 Z729 71),Z3877,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,Z2276,Z2862⟩,⟨⟨Z902,(R (R Z4072 u27 27) u91 91),Z902,Z902⟩,Z1698,Z2421,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z368,Z3564,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4164,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1915 6),Z2650⟩,⟨⟨Z609,Z3762,Z609,Z609⟩,Z1431,(R u57 Z2078 57),Z2794⟩,⟨⟨Z775,Z4021,Z775,Z775⟩,(R Z1555 u27 27),(R Z2325 u125 125),(R u57 Z2919 57)⟩,⟨⟨(R Z976 u28 28),Z4090,(R Z976 u28 28),(R Z976 u28 28)⟩,(R Z1741 u66 66),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3327⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3617,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1193,(R u7 Z1965 7),Z2722⟩,⟨⟨(R u6 Z647 6),Z3799,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1479 u125 125),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2813⟩,⟨⟨(R u65 Z828 65),Z4038,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1610 u28 28) u64 64),Z2374,(R u57 Z3011 57)⟩,⟨⟨Z1035,Z4107,Z1035,Z1035⟩,Z1775,(R u57 Z2502 57),Z3380⟩⟩,⟨⟨⟨Z466,Z3660,Z466,Z466⟩,(R u57 Z1235 57),(R u71 Z2002 71),Z2753⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1497,(R u108 Z2197 108),Z2840⟩,⟨⟨Z873,Z4055,Z873,Z873⟩,(R u1 Z1656 1),Z2394,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u6 Z1074 6),Z4125,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1820 u44 44),Z2547,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3514,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1124 7),Z4148,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,Z2615⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3724,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u92 Z1307 92),Z2054,Z2781⟩,⟨⟨Z739,Z3881,Z739,Z739⟩,Z1530,(R Z2301 u46 46),(R Z2883 u64 64)⟩,⟨⟨Z925,Z4077,Z925,Z925⟩,Z1705,Z2427,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3570,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1163,(R u70 Z1938 70),Z2657⟩,⟨⟨Z616,Z3775,Z616,Z616⟩,Z1451,(R u121 Z2096 121),Z2801⟩,⟨⟨(R Z790 u72 72),Z4025,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1569,Z2356,(R u57 Z2923 57)⟩,⟨⟨(R u92 Z985 92),Z4094,(R u92 Z985 92),(R u92 Z985 92)⟩,(R Z1745 u66 66),(R u108 Z2468 108),Z3335⟩⟩,⟨⟨⟨Z425,Z3623,Z425,Z425⟩,Z1202,(R u7 Z1973 7),Z2726⟩,⟨⟨(R u70 Z664 70),Z3806,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,(R u108 Z2145 108),Z2819⟩,⟨⟨(R u65 Z837 65),Z4042,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u92 Z1614 92),Z2381,(R u57 Z3111 57)⟩,⟨⟨Z1043,Z4112,Z1043,Z1043⟩,Z1784,Z2511,Z3386⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3666,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1252 121),Z2011,Z2757⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1508,(R Z2222 u123 123),Z2845⟩,⟨⟨Z880,Z4059,Z880,Z880⟩,(R u65 Z1673 65),Z2401,Z3204⟩,⟨⟨(R u70 Z1089 70),Z4130,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u108 Z1827 108),(R Z2565 u58 58),Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672699 ok1672699)
