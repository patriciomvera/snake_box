import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 128104447402121) (lf 125356808634426) (lf 128104447402121) (lf 128104447402121)) (lf 9445602263833815416992) (lf 138553297944732)) (node (node (lf 3422773267) (lf 3490121) (lf 3422773267) (lf 3422773267)) (lf 29140480991253) (lf 57729796874311) (lf 128108608643271)) (node (node (lf 119307280490633) (lf 3375485) (lf 119307280490633) (lf 119307280490633)) (lf 66524279119897) (lf 14966972615) (lf 1056877)) (node (node (lf 1297071879269613592) (lf 13422960712) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 68723839311917) (lf 8120901719) (lf 114852675792889672658288700))) (node (node (node (lf 172037) (lf 3391779) (lf 172037) (lf 172037)) (node (lf 129205167022243) (lf 119860189937736) (lf 129205167022243) (lf 129205167022243)) (lf 15235342531) (lf 6376005665)) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447573) (lf 128106595131529) (lf 8121032745)) (node (node (lf 120407060603027) (lf 12080021509) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703145) (lf 6107619411) (lf 811091)) (node (node (lf 12013887651) (lf 117657945423896) (lf 12013887651) (lf 12013887651)) (lf 106115557138605) (lf 119311441666201) (lf 17181687998))) (node (node (node (lf 110512261243017) (lf 3408183) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906250925) (lf 15705227350) (lf 15906250925) (lf 15906250925)) (lf 112713432342723) (lf 15772475619)) (node (node (lf 87421443301523) (lf 3539297) (lf 87421443301523) (lf 87421443301523)) (lf 1396180759362289686) (lf 120410416439491) (lf 1117020816129196200)) (node (node (lf 4093911069) (lf 15301640197) (lf 4093911069) (lf 4093911069)) (lf 67624059232283) (lf 102762974726248130400632852) (lf 7852564533)) (node (node (lf 125906229436579) (lf 15436415016) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372703) (lf 121510733439131) (lf 17249018049))) (node (node (node (lf 918828892453732484) (lf 3506497) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3691405331) (lf 16913350780) (lf 3691405331) (lf 3691405331)) (lf 118211393167559) (lf 107598678058756990325784612)) (node (node (lf 18143619768341) (lf 3506547) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 14027432139) (lf 8389500973)) (node (node (lf 8117414157133615939732) (lf 12886007872) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 122610110881943) (lf 141303956185273)) (node (node (lf 1035927981128999046) (lf 102266795671606) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 106115691421873) (lf 51133398294605) (lf 3178761)))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 138550948364346) (lf 128104447385737) (lf 128104447385737)) (lf 5570601027) (lf 192420910940246)) (node (node (lf 14161191059) (lf 3260747) (lf 14161191059) (lf 14161191059)) (lf 93091568025198314593337380) (lf 99135754527527676485861384) (lf 127558852821158)) (node (node (lf 7969822190145161576596) (lf 3473789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279021593) (lf 5436448841) (lf 974965)) (node (node (lf 864779649745649808) (lf 15302008932) (lf 864779649745649808) (lf 864779649745649808)) (lf 95507501207548606221221916) (lf 66526426882073) (lf 141304224653533))) (node (node (node (lf 1220741) (lf 3408169) (lf 1220741) (lf 1220741)) (node (lf 128655344099490) (lf 136352864600136) (lf 128655344099490) (lf 128655344099490)) (lf 1613893) (lf 12987084340327049003088)) (node (node (lf 99516071190675) (lf 3391835) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571364) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 120409073901723) (lf 12482723845) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 14430134467) (lf 1859795)) (node (node (lf 29139809902627) (lf 15704719384) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 119311374549144) (lf 8658067577))) (node (node (node (lf 237573) (lf 3522871) (lf 237573) (lf 237573)) (node (lf 8707709976289488486564) (lf 15436824666) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 918844288368394372) (lf 15772442787)) (node (node (lf 118208171548823) (lf 3506533) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091751) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 6241624093) (lf 1916933) (lf 6241624093) (lf 6241624093)) (lf 1414197357163462682) (lf 1761367) (lf 7986667575)) (node (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (lf 12819325111) (lf 122610245001371) (lf 3187075))) (node (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (lf 12550840499) (lf 127007486173379) (lf 128108474425541)) (node (node (lf 84628054252200188107210772) (lf 3375481) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136309) (lf 14027432133) (lf 130307900350669)) (node (node (lf 14966595743) (lf 14630838362) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 122609976533143) (lf 140754200363192)) (node (node (lf 1333122668064743460) (lf 117659958689846) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 106115691323553) (lf 68725718605853) (lf 3195149)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 119859653066816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 14967070927)) (node (node (lf 12013756563) (lf 3391829) (lf 12013756563) (lf 12013756563)) (lf 93091568025198314593222676) (lf 128107132035271) (lf 1908841)) (node (node (lf 1269787) (lf 1105925) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 114912791199888) (lf 958515)) (node (node (lf 1306097771362943011) (lf 16912621692) (lf 1306097771362943011) (lf 1306097771362943011)) (lf 106115557187757) (lf 66526426865737) (lf 140754468831452))) (node (node (node (lf 1237127) (lf 3457325) (lf 1237127) (lf 1237127)) (node (lf 7315365933) (lf 15301640276) (lf 7315365933) (lf 7315365933)) (lf 55530505150531) (lf 12987084339227268874272)) (node (node (lf 810731505810817156) (lf 3244383) (lf 810731505810817156) (lf 810731505810817156)) (lf 846777897163456660) (lf 1663051) (lf 128108608430249)) (node (node (lf 981886983952629915) (lf 13422362629) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184537) (lf 981902380672499858) (lf 8389599349)) (node (node (lf 29140078370853) (lf 100066832859176) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 104576584825608357357961290) (lf 8658067521))) (node (node (node (lf 1417361) (lf 3440955) (lf 1417361) (lf 1417361)) (node (lf 105564995911824) (lf 15436906596) (lf 105564995911824) (lf 105564995911824)) (lf 1026932878649892996) (lf 59930162520133)) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (lf 100617327796375) (lf 5436448843) (lf 129758144315562)) (node (node (lf 12684861595) (lf 16912449541) (lf 12684861595) (lf 12684861595)) (lf 103916399648939) (lf 103367511432038939215151126) (lf 66528440164409)) (node (node (lf 8412526040113556504708) (lf 12080283700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 999920078253801626) (lf 3260675))) (node (node (node (lf 1319057) (lf 3162439) (lf 1319057) (lf 1319057)) (lf 12282388643) (lf 8486430125394151096454) (lf 130307766132901)) (node (node (lf 88520954929301) (lf 3473785) (lf 88520954929301) (lf 88520954929301)) (lf 31339772715033) (lf 15906480325) (lf 139104127590605)) (node (node (lf 12819095703) (lf 16644104312) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 999917878962077846) (lf 8389615707)) (node (node (lf 97318121824421) (lf 15704965174) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728433) (lf 8389369933) (lf 3326221)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034107016) (lf 136352327729216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161584323) (lf 1004422578034032798)) (node (node (lf 46730922074131) (lf 3539285) (lf 46730922074131) (lf 46730922074131)) (lf 103915996995749) (lf 119311039013061) (lf 66527500738633)) (node (node (lf 1270064574820999186) (lf 10200743941) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136902151184567) (lf 5839167571) (lf 974899)) (node (node (lf 15235063971) (lf 102264782405656) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 5973286937) (lf 1153060608667254972))) (node (node (node (lf 40134926082057) (lf 3473717) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992683) (lf 16912449620) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 15504023779)) (node (node (lf 47832446984211) (lf 3440993) (lf 47832446984211) (lf 47832446984211)) (lf 1396180759429439538) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 2214830107) (lf 14362001413) (lf 2214830107) (lf 2214830107)) (lf 9150449853405433594008) (lf 48933972254741) (lf 8389566565)) (node (node (lf 88253503491431971867082756) (lf 11274977320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 104576584825607806998102042) (lf 8658034753))) (node (node (node (lf 1679493) (lf 3375425) (lf 1679493) (lf 1679493)) (node (lf 3557187619) (lf 1917158) (lf 3557187619) (lf 3557187619)) (lf 179226167271490) (lf 59930162274341)) (node (node (lf 7896026202252887867526) (lf 3506545) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 855785096552530070) (lf 6241755205) (lf 8389501029)) (node (node (lf 14832378013) (lf 11275395112) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 122610110882003) (lf 113643491687329514818043960)) (node (node (lf 127005875314855) (lf 15436513332) (lf 127005875314855) (lf 127005875314855)) (lf 1441222253865304096) (lf 6241869909) (lf 3482023))) (node (node (node (lf 1543675923) (lf 3375433) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 1646665) (lf 1062977070778040484)) (node (node (lf 101715094462601) (lf 3187075) (lf 101715094462601) (lf 101715094462601)) (lf 35737953542169) (lf 14027448519) (lf 1067481769849749676)) (node (node (lf 1318945) (lf 12080783412) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 48934106603593) (lf 2072701)) (node (node (lf 101716705222823) (lf 109963645616186) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545776) (lf 139103053766861) (lf 3326229))))) (node (node (node (node (node (lf 548883) (lf 3408153) (lf 548883) (lf 548883)) (node (lf 101716705222821) (lf 15436562490) (lf 101716705222821) (lf 101716705222821)) (lf 1597507) (lf 138553297830044)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (lf 33538930286613) (lf 99135754527527676485877828) (lf 128108608413863)) (node (node (lf 119309428007061) (lf 3391869) (lf 119309428007061) (lf 119309428007061)) (lf 35737953443865) (lf 999913480378728646) (lf 893009)) (node (node (lf 106113677910169) (lf 1187924) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311901) (lf 5973401625) (lf 114852675792889672121417788))) (node (node (node (lf 303109) (lf 3457315) (lf 303109) (lf 303109)) (node (lf 102266125508770) (lf 125357748158536) (lf 102266125508770) (lf 102266125508770)) (lf 14161633475) (lf 8657805393)) (node (node (lf 83417800140907063963435012) (lf 3490135) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101716973625493) (lf 119311039013001) (lf 7047028777)) (node (node (lf 120409073885339) (lf 12080685108) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703129) (lf 5839151171) (lf 811059)) (node (node (lf 15235113123) (lf 119856968712216) (lf 15235113123) (lf 15235113123)) (lf 106115557138589) (lf 136903762043033) (lf 17181687998))) (node (node (node (lf 6198790635083801870468) (lf 3424567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992677) (lf 136353804124246) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 15504007363)) (node (node (lf 100615582834835) (lf 3391845) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091763) (lf 129206509461699) (lf 1117020815994978472)) (node (node (lf 6241394717) (lf 15301910628) (lf 6241394717) (lf 6241394717)) (lf 1414163272303001626) (lf 102762974708232082422267924) (lf 7852433461)) (node (node (lf 99517413531813) (lf 15704850472) (lf 99517413531813) (lf 99517413531813)) (lf 12953575607) (lf 121510733373595) (lf 141304224751809))) (node (node (node (lf 1302673) (lf 3522881) (lf 1302673) (lf 1302673)) (node (lf 3959840803) (lf 138555109113976) (lf 3959840803) (lf 3959840803)) (lf 127007486189767) (lf 107598678076771388835266596)) (node (node (lf 31338296188951) (lf 3539315) (lf 31338296188951) (lf 31338296188951)) (lf 35737953558581) (lf 13758980293) (lf 68726792429613)) (node (node (lf 10805829787) (lf 13422878792) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 119311441649815) (lf 141303956054201)) (node (node (lf 1035927981061849222) (lf 105565330604086) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 106115691421857) (lf 68725718605909) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 109964048269376) (lf 128104984289417) (lf 128104984289417)) (lf 6644342851) (lf 122610245099727)) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (lf 93091568025198314593337364) (lf 119310502125765) (lf 1044962122311188646)) (node (node (lf 7969822186296669536392) (lf 3506557) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94298575369917379513745432) (lf 663629) (lf 1007733)) (node (node (lf 864779649745617040) (lf 1884305) (lf 864779649745617040) (lf 864779649745617040)) (lf 95509714830349899919622172) (lf 5973385289) (lf 141304224653501))) (node (node (node (lf 1351813) (lf 3424553) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 138551887888456) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 12986931216839938277408)) (node (node (lf 99516339626131) (lf 3440987) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 120409073868947) (lf 12483338298) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 14430134419) (lf 1859763)) (node (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 136354006220952) (lf 8658067577))) (node (node (node (lf 630829) (lf 3211577) (lf 630829) (lf 630829)) (node (lf 106114751766697) (lf 15705260122) (lf 106114751766697) (lf 106114751766697)) (lf 8412634141899923931268) (lf 8634112179769926238370)) (node (node (lf 118209782161559) (lf 3539301) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091735) (lf 1053955576194228418) (lf 129207851638955)) (node (node (lf 85837127663781805736280084) (lf 1917061) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559987) (lf 52232641372183) (lf 1684412239320891446)) (node (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325087) (lf 999920078253867210) (lf 3195139))) (node (node (node (lf 1695903) (lf 3195205) (lf 1695903) (lf 1695903)) (lf 12148170915) (lf 127008023044291) (lf 128108474425509)) (node (node (lf 84628054252196339615170568) (lf 3408249) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558569) (lf 14832771277) (lf 130307900350637)) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 999917878962176198) (lf 140754200232120)) (node (node (lf 10920940896786378424328) (lf 119858981978166) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 141300197744817) (lf 6241820749) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 125357211287616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 14967070879)) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (lf 103916265447603) (lf 128107668906183) (lf 8121032805)) (node (node (lf 50031738724379) (lf 1106053) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297269) (lf 114912791167120) (lf 1007735)) (node (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 48933972287513) (lf 140754468831420))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 1351139265865949220) (lf 1884244) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 55531042021443) (lf 1859683)) (node (node (lf 810733704834072708) (lf 3318163) (lf 810733704834072708) (lf 810733704834072708)) (lf 1499191) (lf 181424519471170) (lf 136904835899593)) (node (node (lf 981886983818403986) (lf 13422862408) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614182553) (lf 51132995625029) (lf 8121131109)) (node (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 104575551798932480008470554) (lf 8658067521))) (node (node (node (lf 1679505) (lf 3244349) (lf 1679505) (lf 1679505)) (node (lf 1466419) (lf 15705342052) (lf 1466419) (lf 1466419)) (lf 1630279) (lf 59930162520101)) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 5167996997) (lf 1062978719843958954)) (node (node (lf 14832345243) (lf 16912523388) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 103367511405016791359471638) (lf 113643749955258445950943320)) (node (node (lf 8412526040113757855876) (lf 117659824472116) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1441187618913452064) (lf 990912328639266970) (lf 3326211))) (node (node (node (lf 1450129) (lf 3211591) (lf 1450129) (lf 1450129)) (lf 12282388627) (lf 8486466154191170060422) (lf 128108474179749)) (node (node (lf 84122774184073) (lf 3506553) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136297) (lf 15906611405) (lf 139104127590573)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 999917328870719638) (lf 8389615675)) (node (node (lf 101716168335525) (lf 136351656640566) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728417) (lf 8389369885) (lf 3178773)))) (node (node (node (node (lf 873787397950718084) (lf 3211553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 138551351017536) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 6376104017)) (node (node (lf 46732801122323) (lf 3359063) (lf 46732801122323) (lf 46732801122323)) (lf 103915996995733) (lf 128107132035269) (lf 66527500738601)) (node (node (lf 102815008792731) (lf 10201636888) (lf 102815008792731) (lf 102815008792731)) (lf 101717107875993) (lf 6107603027) (lf 1007715)) (node (node (lf 11476983971) (lf 105563317338136) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 8120901657) (lf 17248805055))) (node (node (node (lf 1188972293469052932) (lf 3506485) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15906218155) (lf 119861129461846) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 15772459235)) (node (node (lf 1252030384833749010) (lf 3473761) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 11437512781245968695318) (lf 120410282221763) (lf 1117020816129425608)) (node (node (lf 1946378261) (lf 14362386518) (lf 1946378261) (lf 1946378261)) (lf 9150449853405433495704) (lf 51132995510293) (lf 8389566549)) (node (node (lf 99517145063587) (lf 117659019165736) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 122610379350227) (lf 1056833))) (node (node (node (lf 1417373) (lf 3408193) (lf 1417373) (lf 1417373)) (node (lf 3557187603) (lf 16644882552) (lf 3557187603) (lf 3557187603)) (lf 113812943986883) (lf 107598678076773038304280644)) (node (node (lf 7896026205551489900678) (lf 3359091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 828762948696850582) (lf 7315497029) (lf 7315693645)) (node (node (lf 12684861589) (lf 12080701492) (lf 12684861589) (lf 12684861589)) (lf 102816351084699) (lf 119311441748167) (lf 113643749955258445145505848)) (node (node (lf 127005875298467) (lf 15704948788) (lf 127005875298467) (lf 127005875298467)) (lf 1441222253865271328) (lf 6241869901) (lf 3514795))) (node (node (node (lf 1812111379) (lf 3408201) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 44535120453701) (lf 1044961022799544484)) (node (node (lf 119307280507017) (lf 3219847) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023605) (lf 14966989007) (lf 1135037413930401964)) (node (node (lf 35736342732825) (lf 12215001142) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 66526426882133) (lf 68726792364093)) (node (node (lf 128104984289447) (lf 12482936890) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545760) (lf 139103053766813) (lf 3162391))))) (node (node (node (node (node (lf 548899) (lf 3424537) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 15704997946) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 1826911)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (lf 31339638464533) (lf 99135164195684672269221896) (lf 127008828350631)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023593) (lf 1712209) (lf 860241)) (node (node (lf 106113677893785) (lf 14362484822) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 66526426882121) (lf 114852565098911132447113276))) (node (node (node (lf 565253) (lf 3227941) (lf 565253) (lf 565253)) (node (lf 128654404575394) (lf 15436677192) (lf 128654404575394) (lf 128654404575394)) (lf 15235375299) (lf 6241787937)) (node (node (lf 83418980732527781374738436) (lf 3539287) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996881045) (lf 8560262142083443769540) (lf 66527500509225)) (node (node (lf 102815008776339) (lf 12214255621) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184565) (lf 5839151123) (lf 679987)) (node (node (lf 8338730055520019054755) (lf 125354526933016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472885) (lf 136903761928345) (lf 1818814))) (node (node (node (lf 7379382255801213173892) (lf 3473719) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 138552827412566) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 15504007331)) (node (node (lf 118207768879251) (lf 3424613) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957927) (lf 129207314800843) (lf 130307900334283)) (node (node (lf 4093878293) (lf 1884165) (lf 4093878293) (lf 4093878293)) (lf 1414197357230645298) (lf 102762974726246480931749908) (lf 8121147479)) (node (node (lf 125905692598437) (lf 136350717116456) (lf 125905692598437) (lf 125905692598437)) (lf 12953575583) (lf 122610245066955) (lf 141304157634752))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (lf 3959840787) (lf 127008023060679) (lf 107598678076773038304034852)) (node (node (lf 48930482233367) (lf 3162487) (lf 48930482233367) (lf 48930482233367)) (lf 31339772813353) (lf 14832738507) (lf 13429788191944442740780)) (node (node (lf 10805829783) (lf 1106004) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 122609976631447) (lf 136904835801273)) (node (node (lf 1384489) (lf 109963377180726) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 51133398294557) (lf 3227913)))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 12885590080) (lf 128105521160329) (lf 128105521160329)) (lf 5033746499) (lf 14967070935)) (node (node (lf 12013723795) (lf 3440973) (lf 12013723795) (lf 12013723795)) (lf 93091568007182266614972436) (lf 128106595147973) (lf 127558852591782)) (node (node (lf 7969822190145161576584) (lf 3539325) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719541) (lf 663625) (lf 958563)) (node (node (lf 1335331) (lf 1917073) (lf 1335331) (lf 1335331)) (lf 95509714816837451367415836) (lf 8120901717) (lf 141304224522429))) (node (node (node (lf 1613957) (lf 3457321) (lf 1613957) (lf 1613957)) (node (lf 4094009381) (lf 14362001492) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 12987084340327049003040)) (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 12885426181) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 14698569923) (lf 1728691)) (node (node (lf 29140078338083) (lf 138548666662936) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971869) (lf 136354006106264) (lf 70926889590849))) (node (node (node (lf 1207006484530167812) (lf 3359035) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 97318323159184) (lf 136354072559706) (lf 97318323159184) (lf 97318323159184)) (lf 1026930679425286276) (lf 1876069)) (node (node (lf 100615985488019) (lf 3309933) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841255) (lf 1053962173398221003) (lf 129758144512202)) (node (node (lf 10805813403) (lf 16643981317) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 103367511432038939215151174) (lf 2039929)) (node (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819292319) (lf 8191345281055680184474) (lf 3219847))) (node (node (node (lf 113260302041222) (lf 3227973) (lf 113260302041222) (lf 113260302041222)) (lf 12148170899) (lf 127008023109831) (lf 130307497681061)) (node (node (lf 84628054252200188107210760) (lf 3424633) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558553) (lf 15906513101) (lf 139104127639757)) (node (node (lf 12819095707) (lf 1884295) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 999917878962176150) (lf 136904768684216)) (node (node (lf 1333122668064743432) (lf 125356540198966) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 141300197744801) (lf 8389369941) (lf 3260685)))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 15436611648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 14967038159)) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740197) (lf 119310502125705) (lf 7047258185)) (node (node (lf 50031738707987) (lf 1187845) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719529) (lf 114912656949392) (lf 974947)) (node (node (lf 11476967587) (lf 98966247473176) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 66526426865689) (lf 140754468700348))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 11879686315) (lf 1917012) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 6778806339)) (node (node (lf 1237015) (lf 3375457) (lf 1237015) (lf 1237015)) (lf 65424767508503) (lf 113813212455107) (lf 136904835899561)) (node (node (lf 981886983952621714) (lf 688133) (lf 981886983952621714) (lf 981886983952621714)) (lf 7084382990303170461848) (lf 46734814781461) (lf 8121131093)) (node (node (lf 55528894308389) (lf 105564391079976) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 104576584825608357357961242) (lf 1056889))) (node (node (node (lf 1286277) (lf 3277117) (lf 1286277) (lf 1286277)) (node (lf 3691421747) (lf 136354743648356) (lf 3691421747) (lf 3691421747)) (lf 47833655337027) (lf 55531981545509)) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7010591510958326464662) (lf 7315497035) (lf 129207784521898)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 103367511432038939215052822) (lf 113643749955258445950943288)) (node (node (lf 100616656707747) (lf 119858847760436) (lf 100616656707747) (lf 100616656707747)) (lf 1441222253865304120) (lf 999919527894007962) (lf 3416479))) (node (node (node (lf 1712273) (lf 3227975) (lf 1712273) (lf 1712273)) (lf 12550824099) (lf 8486466157489772093574) (lf 130307497435301)) (node (node (lf 119307280507029) (lf 3539321) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136281) (lf 8707854109071898132676) (lf 1135037413930598604)) (node (node (lf 14966841503) (lf 10201735192) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 1777753) (lf 8255135803)) (node (node (lf 92919941079177) (lf 138550679928886) (lf 92919941079177) (lf 92919941079177)) (lf 141300197630113) (lf 68725718556749) (lf 3227925)))) (node (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 13422461000) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 6376103969)) (node (node (lf 46731190542357) (lf 3408215) (lf 46731190542357) (lf 46731190542357)) (lf 99517816152213) (lf 128107668906181) (lf 57731139051561)) (node (node (lf 120407194837147) (lf 11274616837) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297257) (lf 5704933443) (lf 1007699)) (node (node (lf 12013854883) (lf 109961363914776) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 66526426767385) (lf 2097374))) (node (node (node (lf 1188989885655097348) (lf 3522869) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11879686309) (lf 125358687682646) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 15369789635)) (node (node (lf 1252047977019793426) (lf 3490145) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 11437512781245968695318) (lf 129206375243971) (lf 1117020816129425576)) (node (node (lf 4093878299) (lf 14630469637) (lf 4093878299) (lf 4093878299)) (lf 9150449853405299277976) (lf 102762974726248130400632900) (lf 8389566517)) (node (node (lf 125905424130211) (lf 119858042454056) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 122610379350219) (lf 17249050873))) (node (node (node (lf 1679517) (lf 3440961) (lf 1679517) (lf 1679517)) (node (lf 3959873587) (lf 16913318012) (lf 3959873587) (lf 3959873587)) (lf 118210990497987) (lf 107598678076773038304280612)) (node (node (lf 7896026205551422750854) (lf 3391859) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552431766) (lf 7315628109) (lf 7315693613)) (node (node (lf 14832345237) (lf 12214919222) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 119311441748119) (lf 113643749955257345633878072)) (node (node (lf 819747502366670982) (lf 136351522422836) (lf 819747502366670982) (lf 819747502366670982)) (lf 11806492703664571351072) (lf 8389369947) (lf 3547567))) (node (node (node (lf 3422724115) (lf 3424585) (lf 3422724115) (lf 3422724115)) (lf 31339638579221) (lf 48933166964805) (lf 1062975421309026468)) (node (node (lf 119309428007063) (lf 3277179) (lf 119309428007063) (lf 119309428007063)) (lf 31339638497305) (lf 13893198023) (lf 1135037413527748780)) (node (node (lf 4362346525) (lf 12483436602) (lf 4362346525) (lf 4362346525)) (lf 35738221977629) (lf 48934106603545) (lf 114852675792889672658419804)) (node (node (lf 101716168335497) (lf 117660227125306) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595480224) (lf 138553297944780) (lf 3211543))))) (node (node (node (node (node (lf 1161964990027153412) (lf 3473689) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 128105521160357) (lf 136351925076026) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 6376087639)) (node (node (lf 12013707411) (lf 3244363) (lf 12013707411) (lf 12013707411)) (lf 93089501971846011145191444) (lf 99135754527527676485877768) (lf 127558852821190)) (node (node (lf 7969714099905612644488) (lf 3441021) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023577) (lf 5436448841) (lf 1657395038865129552)) (node (node (lf 725166411895472272) (lf 14630920282) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570810909) (lf 48934106505241) (lf 114852675792886373586534460))) (node (node (node (lf 1122437) (lf 3375401) (lf 1122437) (lf 1122437)) (node (lf 128655344107691) (lf 15705112648) (lf 128655344107691) (lf 128655344107691)) (lf 8338874188302428700867) (lf 5973352481)) (node (node (lf 86321931657363) (lf 3359067) (lf 86321931657363) (lf 86321931657363)) (lf 6936804533563976614036) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 120407194820755) (lf 12214902838) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 14698602707) (lf 111830139851395718072385586)) (node (node (lf 1351717) (lf 15436283928) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 136354006221000) (lf 2105473))) (node (node (node (lf 7379454313395251101828) (lf 3506487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906349229) (lf 125358956118106) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 15772442819)) (node (node (lf 100615985504407) (lf 3457381) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957911) (lf 129207314768067) (lf 130307900334251)) (node (node (lf 6241361941) (lf 1884293) (lf 6241361941) (lf 6241361941)) (lf 11585104750433446281242) (lf 102762974726248130400518164) (lf 8121147447)) (node (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 122610245066907) (lf 3162371))) (node (node (node (lf 1302663) (lf 3391811) (lf 1302663) (lf 1302663)) (lf 12282405043) (lf 118211393151171) (lf 130307766132963)) (node (node (lf 48932092846103) (lf 3252619) (lf 48932092846103) (lf 48932092846103)) (lf 31339772813337) (lf 15906480331) (lf 139104127639781)) (node (node (lf 12819112095) (lf 14362402902) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 118211661586583) (lf 140754200363224)) (node (node (lf 1333096278779002888) (lf 12214501430) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 141300197744825) (lf 68725718605901) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 117660629778496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 122610245099679)) (node (node (lf 14161207443) (lf 3375445) (lf 14161207443) (lf 14161207443)) (lf 93091568025196665124454420) (lf 110514274869385) (lf 127008761233574)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974313) (lf 114912858317001) (lf 958547)) (node (node (lf 6644080675) (lf 16644186232) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 5973385241) (lf 139104127525053))) (node (node (node (lf 1122439) (lf 3522857) (lf 1122439) (lf 1122439)) (node (lf 7315234853) (lf 14630469716) (lf 7315234853) (lf 7315234853)) (lf 46734412128323) (lf 12987084340326780502048)) (node (node (lf 702645114753925252) (lf 3211615) (lf 702645114753925252) (lf 702645114753925252)) (lf 846776247694688404) (lf 8560262142083443753096) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 12885991488) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184553) (lf 14698569875) (lf 15168323762)) (node (node (lf 55528894275619) (lf 98967321215016) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 1794139) (lf 1056893))) (node (node (node (lf 1286289) (lf 3391803) (lf 1286289) (lf 1286289)) (node (lf 105564995944592) (lf 138553095848026) (lf 105564995944592) (lf 105564995944592)) (lf 1026932878448541828) (lf 57731139264549)) (node (node (lf 118208171532435) (lf 3285391) (lf 118208171532435) (lf 118208171532435)) (lf 105015642841239) (lf 1679437) (lf 129758144512170)) (node (node (lf 10537361557) (lf 16644087928) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 103366625961301253300994070) (lf 70926621139001)) (node (node (lf 8412526037914533249156) (lf 109963242962996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 864796144299327646) (lf 999920078253867162) (lf 3227907))) (node (node (node (lf 1187977) (lf 3342661) (lf 1187977) (lf 1187977)) (lf 12550856883) (lf 7896134315035445444742) (lf 130307766132933)) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524816023607) (lf 14832738501) (lf 139104127639725)) (node (node (lf 14966579355) (lf 1917063) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 972895731106496662) (lf 1153058409375531192)) (node (node (lf 10920940896786378424328) (lf 15436529718) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 141300197728441) (lf 6241820701) (lf 3293453)))) (node (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 15705047104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 14967038111)) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (lf 101716973740181) (lf 128106595147913) (lf 7047258153)) (node (node (lf 1270046982634954770) (lf 1187973) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 106115288719513) (lf 1728595) (lf 974931)) (node (node (lf 12013838499) (lf 100065759117336) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 8120901705) (lf 139104060407996))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 16643981396) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 6778806307)) (node (node (lf 47832447000599) (lf 3408225) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501828630) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 1286173) (lf 1089620) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 51133264076869) (lf 8121131061)) (node (node (lf 55528894341157) (lf 109962437656616) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 104576584816600607743361050) (lf 8658034753))) (node (node (node (lf 1417349) (lf 3350935) (lf 1417349) (lf 1417349)) (node (lf 3959857203) (lf 138553766936676) (lf 3959857203) (lf 3959857203)) (lf 179225227747394) (lf 57731139018789)) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552530086) (lf 5436448837) (lf 1941613)) (node (node (lf 12684894365) (lf 10201653272) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 103367511432038389123694614) (lf 113643749955258445950812216)) (node (node (lf 127004935774371) (lf 125356405981236) (lf 127004935774371) (lf 127004935774371)) (lf 11806492703664571351072) (lf 1810525) (lf 3449251))) (node (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 8486466157489704943750) (lf 1062977070778040516)) (node (node (lf 119307817394327) (lf 3162491) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542185) (lf 14027448523) (lf 1135037413930598572)) (node (node (lf 8191210140627843104918) (lf 11275477032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 5973401685) (lf 1702428837122097210)) (node (node (lf 128104447402149) (lf 105565599039546) (lf 128104447402149) (lf 128104447402149)) (lf 7121298999747529801888) (lf 68725718556701) (lf 3277077)))) (node (node (node (node (lf 73733) (lf 3359011) (lf 73733) (lf 73733)) (node (lf 129205167038635) (lf 117661166649416) (lf 129205167038635) (lf 129205167038635)) (lf 14161600707) (lf 6376071249)) (node (node (lf 46732801155093) (lf 3424599) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 119310502109321) (lf 8121032777)) (node (node (lf 102814874558611) (lf 11275378728) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 5704933395) (lf 1007667)) (node (node (lf 15235080355) (lf 10201235480) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 136903762043081) (lf 2097342))) (node (node (node (lf 1188989886728839172) (lf 3359031) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12685025453) (lf 15436791894) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 15369789603)) (node (node (lf 1252047979033059346) (lf 3514795) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 1396180759429439510) (lf 129207314784459) (lf 1049465172316979368)) (node (node (lf 2214830101) (lf 14630821978) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 102762089264516544363790356) (lf 7852564565)) (node (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (lf 12953575611) (lf 121510733439179) (lf 17249050817))) (node (node (node (lf 1679533) (lf 3473729) (lf 1679533) (lf 1679533)) (node (lf 3691405347) (lf 16644915320) (lf 3691405347) (lf 3691405347)) (lf 127007083520195) (lf 107598382910851810972958756)) (node (node (lf 1253401) (lf 3424627) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 100344827939109294114947140) (lf 8389501005)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 122610110881991) (lf 141303956185305)) (node (node (lf 1035920284480454790) (lf 138550545711156) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691421881) (lf 6241869853) (lf 3383707))) (node (node (node (lf 1812127763) (lf 3457353) (lf 1812127763) (lf 1812127763)) (lf 33538661834773) (lf 48933703852103) (lf 1062977070777794724)) (node (node (lf 119307817394325) (lf 3309947) (lf 119307817394325) (lf 119307817394325)) (lf 66524279119913) (lf 14966972619) (lf 893033)) (node (node (lf 4362346521) (lf 12886089792) (lf 4362346521) (lf 4362346521)) (lf 68723839311925) (lf 5973401673) (lf 114852675792889672658419772)) (node (node (lf 128105521160359) (lf 119859250413626) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933327044768) (lf 121510666272924) (lf 3326231))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e042eb85dd127a252426385d2978b24543e183fb07fe1da41d381fb04990b5649689250046008400f874505aa254439887ab0eae23ac47887d50fb220d44168bc516de2484143836707f60c540f34bc5924a24b416a8111178a24a45e4c26f05b20fbc1af4bc592a21cc43a287ab0eae23ac3ea883500462c1c5b7892085ab24545e2873712420e94133830d07ee0aa416a823d03e209325e2c1110f7e2f144908bc904a6095c494839506bd2f260118021051a20d43ea88eb178f1ed45de4bc5874a0c341fd4bc38f6e2ef20f3c1e712392f061cd835e977f09bc16c4bbd8e8a1d5a5ddc3130ed52ee60f5891c975b00940108bac976f07ac5dac91d176707644a24bb191da1f5c5d7c85d07a92cce0f38b330eb52eb628c85429757099c18982d897530dbc3c04ba7907207ac5d2c7d910592e8e1b383d497430dbc1ea460b8c1613142ea4b9f922a24441df83c5125201b43b9861512a22e763df879c97371efc3cf4b998de601825cbc6af172b0cbc3b44b9383b22e4618a82dc971f18343d24b8b8f022dd64758b59920a240a590c93901c602d45ac894d16ea1c24388894517160ae4492817f125a2e3c5908920971f24544888b6f078201b423689350e7e25045c6c6390d4e1a1a5c5cb8b123a008c00f883f0fbe209c0f34b8b8d5e05fc496832f0ed21f0c4a8873b12692c96592892096eb24e45ac894d01ca038c05a8b75171a24925bccb7917152e364a2817f125a2d8e18c87c107860b643968b62971724440bf892d06320f0c16c82dd04e2077a5c4c31d128a076435782db166211ac5504b15804a008458a4b7f84ae0a325bcc31d02f205fc49687c107860b741ff81fb0ed12dd6012802300422de438b8719128a2dd448e817f125a1f045bf832517121a443b44b75804a008c01086af16ea2dfe4908b7396e60a325bccb7916fe24725c4c0250046008400f81eb10522e1e3ea8b8591222dc25c1c6a70ed92dfe012802116fe209c41487df0faa20fc44882b917031c945b84b7f8046007c0f34b7d864a1da25bdc59f0ecd2de65bc8921128a1abc5ba4b798046008412a828d05722dde556883296eb0ca43b48b198f822c625b5c3bf15492d6649c80e501c602d45ac8925128a2ce45b54b6d84ce1cba5b5c02300422db448e8b6b0e2e05fc49683c316de24845ba871905192dd6012802116e720ec3ed889716e3150c49a4b6f84ce0c3416c4b6d83b205fc4968b69862a0f0c16e4b5996b224743a38b690fbe20fc15c871116d71a84011801f03d61d64599cb3310592da6011801f104e2d9e35081ea96b31d1c012802116b21c4439289350a8622443ea88eb16cb1ed43ab4b598e8e0ae441f87df11d22d644a2817f125a2ce400e891103ae2a443ab87a716c724544888b630c2a185c0364b63922a24442b9846d00da2d861e287a296b32d844a28b590d2625025b0cb390eb12d7e3ea88eb0ead2d7639b8b5496b71f7441e4b598d2218e43444b57874e01825aac8eb120a20d41464b5384ce0c3c16d4b518fb6225a5a7c7c30ed52d362a18b4b918e235c44a4b49851a2d1e44b8b45917e20ea5a1c90511212d06194876c967f2b7c41c4b3d91da23bc4694b3b8c1a15ca59cc73512692cde2ee8780966b21fc599c8d711e12cc6488801d165f09cc596c27100352c8e18c876885231da41928b2312410a1e143871105212cae08b877502312ca63ef884c964f1efc3c84b2584ae008c0108b23851a2c863a18934963f0c643b54b1d8d4e1d9a440c7db11012c6e3738792963305fc4964b1788ca1a2a43ac8e710e92c5628d854295db2bb441a4b13874a1002588c26706260b6a587c7bf161b0e943c94b0b88ca1ab42cf868b0e5215ba584c7370eb12c1e12b837505112c16277806096071cfc21c866095eb139457a4b01910623e44344aff8cf619e4278844895fb088436a4afb8e6a1d4a57cc1d70d5e1a2a57bc64500352bd6273879095e714f42298429084d2bc631f872e95df230c576c90511d52bae04b854095d3069c33e4ae787962b9630b87a495c704ac2e74ae195a21e9256fc7d9118d2b7605b82ba95b715442a08ac99592226a56cc04d0fce2b5e3e4887108ad2b5627986cc95a70d543974ad18c2618440364acf8c821cba566c7290d992b2e3ea88910a812b263ef888e958f19f433b86b503952ace00381b715652b162fc806095870e7c5544ac184ea09dc00d4abf8d9e1b5412384e700c12af63ef883f05711fa602687cd0fd12aee3e4809b0f8f1f1c0034ab98c8e131c3694ab78136028455ac007156701343e388f90fcd2ac615c8aaf91d22ab6487883e95571a4c32e4aa98dde1bb40304aa7898a18442e54aa584d20e3c1af4aa38e6e0a22550c72b15092a7e36c8a9d86fe1dfa54dc4650ad52a662608426952f044404b8094952b1df4549c7d7120d1d7620d84170d991d6e3ae87090eb52a46294852b00352a3e0eb868a951b11943474a8b819615ba544c4650d0d2a1e2328a8583b21a2a541c2d10d1d2a0639986930ea929fe0e3867a94ef29dc5384a7d85f6278a53bca7314ee071c53dc9e314f30c144d84a7794e60bcc17781c7136929d62c08597143d29ce17082a914e329bc4f182fb139129be17482ef139929b652d8a6b8d262942533ca6714d316342c08a2c94cf28dc2bb8a4294cb1d4c39987351461) (ReplayFast.packedGroup 6 0x17b41a08950918f0bb4181892517122472415c2e10ed5121624289350b3e24c43d3802500421ef44a885ed0a1a203e5fe853e8c47224448288b6890b2fdc48a8911003a0bb417c8303124a248448e8bab16220754548856f180215b2000c93917c6000405a880f090a2f62148c6231122225c3ea87db10760a444928319177e2eac59289288c47245401280230042007429f85d70bda25443ca879106ce0e941d483a70dae24840308743050e1bc42a1883912821c843ec88c70cc512162cf8931126a121449680250042188c415853f1122225c3ea87db10760a444928b6316f10a46603876905220c945e64c0790f6009400f869117d12f3612a89209057008c01085d70bda25443ca8367074a0e544908929050e095c41b83470fae2142311c0250042007c07788030faa224429f85d70bda25443ca8367074a301a242c0250042007c0bf8bcd01de200c40387d50fb2224443f853f0bb2188c49e84850a4e18344154bd9901e24e45f180b517b230364968bf112422c7c4928255004a008c01089350e860a3441d87db112e2c542a1893d0a2e18342b64bd9901e2f8c49a87bb179b0094010801f02fe03bc40188050faa1f5c448885d0a7e0f5c2eb85ed06ce1e544a84b2b82fe03ba417c5ed0a7d203e4078bf69057114c2b9480f8f4e2f8c010801f02fe03bc40287d710ba0f6a3e6c3130ed90d061d2879482331f7441740e591de20aa024cbc50f01000605a8021003e04440728049000202dc4928bcd125a04641a08bd912990d060888bcd125a2ecc0888bcd125a1c7c38580230042007c0778803100a201c3ea87d70fb220d442e882d051a24845db87a707ae0d9c1a08c09125104662c1800180922cac40787cd0ffa1c4c38580e50042007c00080bf17c604644a682f501de20243ed88f316c904665f180491656203c3e687fd000202fc49c80e502321c7438d870b004a008c01082e105e20b9c176891d124224b43e08bf10ed2167c34886b5126a24c44a081e7969a2c0a08cc021003e03bc38f8713157a2002024c0e5016a012405b89250b06079c4a68c0d125a3044606892d0222008400f80ef10061f5441a8bff124204645fc892906ce3022608c301181f2ffc4904c0d8042007c5ecc30701de20243ed88f316722f0a5e2ca93106d079e02480b7124a03942c180b503ce0b845d9892d07862eac16e892105fa2ed25d9c2f90606248448e8bb316212ee654988928ccb248417e8bc48cbf197c386866483cf037c0118021003e03bc40288070fae1f6442e882d17b22edc4908bf906ce2ee4496831907860fe40f382dc977f0eec5df4c0b83b21a225dbc023003e2c4418987690d222eda5dcc54902220d9c604892906d224841898bbb0ed22ee42d44c0984de0f241af4c0797f224825eccbd917ef1f0449640e78d5a2512024c93901ce01245fb4c05925a2ffe1e18b6e97ef2454488879f079a01b45bfc6150f39046601180210e6e2dfa024cbff17ee012400080e7056602fc3fe87cd101e046408b80e5016a30141848301123a24845d98b52980b1e9c010801f01de200c40288090faa1f5c3ed890310ba23cc5ec892d07861efc5908b6f12a21c244908375166d300e0ec8b5297ff166c5fb4bf98046008400f80ef050e0ad44014bf7929a012400080e7056602fc3fe87cd101e046408b893901ca02d4012802300422f8c5fb82e117f22ffc49689350bb214fc44b87db10760f0c5d582d905ba248412982fd0e860a3c3b4891d06ce07ec1fc4c0182ea14040364bff804a008417c89211776167c49a89310bb214fc28687bb17fb224c3188bfb8fae22e25fcc7c10f4e0094010892d0f7a25441b785dd126a14fc39d88970f021f6c4854bf7804a008400f80ef10061f5444889350bb214fa5fac7bd12a12fce419884d8fbe21341a24b71856a216a073c92516e2039c4964bb98046007c34886b917712fc6192876a856b241441a40e781ca0ad40734291804600841484be98a1a122215ac0250042007c3848717056a2f8c5eec0ef170f2e1c40140e797d2039408880e717ba0bc417a891d166225325f7c90511852f76010801f01de20043ef883f0572095412e892116d624a2073cbe90aea039c5ee8023003e1dac3b38325065e1a44490891d04aa07ac15c8bed955a209a5f4cbe90e8e1f044a64be98f4e0394010801f17d21efc3e08951129a0bd45e980ef11e62fae45f880897d31f045ee4b7197c62dc25f3c83f10b3243c42c4be58fae23b2406c8f910192f8e2c7893497c323b4477885c97bf1ae45a04bdd8b3625325b8c92505da0394010801f01de200440187df0faa20fc4488b7097b71d1c3d68bd297b31e9c1ed4bd78e8e2f4a5b8c02500422f5c384871716e12f5e012802105721c445c045478c1a173a29fc53f0e1e151a5eac61500d92f4e398875697a309a41af4bcf8f4e1ef44a6874716432ce43ab42d58e6e1d5a072c111016a038c0728b21016e24940bf892d05aa2f361e1891512222e6c4a887710ee624f44948bc915a21e82595c04900022caa16ac92d124a05e41e182d49797008c00f87690d2207ac5e2c91d16632e5c4a242d5925a249408880230042007c16a894d06322eac16c82dd1242094c396826f166224a45e289510e7a0dd41468835106e1f543eb8829120e2f2c1ff81e78ed207ec0f34bcb8f4e)) (q (ReplayFast.packedGroup 6 0x2b6e28c87350e8a2b6a665c053009e16ec2ff4cc9967223a2663c6a50eb13316349898e998725fc660c36912f932fe3a18c4c997b1d143a4898f062625ea65dc093025d32e605b8550996f12b44c04cb580e201bc0318955020e043c165808f01b932ce0278917011202ca654c88f0e9202dc3ef889b0aa1309e654828a884b0194028879f0f3a1e4c3c88425069a088c0d081a3184e1b32212c06500a61b4436785bd084a1322658c4390a7932be3d7877c995b146429e4cab80e601bc18e8c2e99532ce44194ca78a5e04b2652c6050f39328e4bf831912f5328618e82da993f0d9c3cb4c9d86521da264dc5190a812fde5fb865c98a301cc03782e105ea314264ccaef0cb9325e0ed868e992b076c3454aab8e662aaa649c17f100d218e26585d48fbb1f744314c91962225ea647c5190bda1504646cbb90f09322e28687af0e0d322612e82ba95272a4c4624c8780e601c43a4897b07861f041ff4c858626099c1544c838f763206286870698ff1d1c4bd898b05c20c144bb8c7d80e601bc0ec820e98f7094c1338c7995ba25ea63bc6d70f2d31d628e851f15692abe55782ba98e709ac136801a98e3013c48b82a9056209b40574801907e243c4004c6f86ce0aa23e5c8fb0f9531b623284a898d705fc1ee4c69816e154a633c22d07b9319612a82ba98c70ca410c4c6180e601c417d82e9188a25fa62fc36907ad317617d825706d22a8a62dc5d90a793166358868698af1f9c0264c5580e601c417082e907ee0eec4bd4a95952a23b2629c3bf07f9314610b81d912f5313e2ba859f0b4a26144ba8c4d8a32312e04f854098931ac41848976988f1a6421c865a8f9310a425447c78f921f1a622cc3f12f5310662088f29887242c620cb510a8130fe1e183fe987b027c1454c3b8cb62d2c29e460b8a4e182a613c72f0846309c2df879098731c5438481b5186e2cfc32e4c378e321c2404f81b505fa0a3261ac8f911050ece20b84e3089d0ec61d9805b076130ce04680d498630c54617c1d9042d2d5e1d48b56985b13b4274867698570c5416b4c2994aa1a5453684651451309e57a84c8984b13bc2244c2389de113a610cc21136e1a5c5114c218d461a544df4c1798261bc43798c16983f1a44015802d12661a7460ec9471837250c60cc6390cf5305e5628061182b0ea43ca4c138f221e4c1d38ac498230bf401c80ee981f149c2ea85cb0ae6022c2fd812c958b17ec5624c0d87861e82603c3a505553016231868698031cac3474bf58e8a1cd43ac8b8517e92ff649a8b798e6a2fd241ec83d16f21d525fcc4430cf52f0e39b82fb17852fde577875297eb15ec5d64be983aa0b6a5f1c72d05b12f765f2875297b31a7c3a94bcf91ae21fa5e6c4610ae12f2e1f282aa96ab1cdc01180210e8e09545aa8756976f1b5c33b4bb583b60b6a5d9c6070c592e7e229868e97132e143ad4b878ae61a143974b85968623aa5c0c24300c12dce195876896cb1f7c44d854c96c7168c3b6489f91de227a5afcac90a992ce6487889a92630cac3b540e781ce24c2590c3c30f3d2c663d3879e81c718ec3974001800225345f180e306021ed439b80250046008458c87170e322dca58cc73716be1cdc0128023004220d44488b8105191f5e3a382b881c7038c49287d7125a02d460747d78002253459c8001129a0c1c5f18021003e2cac012802110062d8c3ea87171709038e000894d16722f8c000894d1242038c590892d05ea2c644a883a50f2a175c3a3802500422d9447587d511221f5a58cc2f50e8e1eac58c875696430bd43a38021003e1ee40bf80ef10121f6c4798b2096f31f7447a4b6390121f6c4798b258f721d5a071c0e3125a2c943df8950964b1e9c000894d05ea2f8c5eb8b1991d61f544488a918cca24d2416c025003e1a7c5f44665804a0084417448584d20e3c15440e380022f8c071895102fe00044a682f517c6008400f80ef10121f6c4798bce81c71e9c4a682f50042007c5eb88f30fb620245954001800202dc49280b501c612145d9892d0cca02d400080b7124a038c5d98c048fb30dd41a344858fb21212403c50d0c5d1f665888bf706062ed2242c92105f22fda071cbe3016a000405b892501c6121449687d912420c643b488070e8225043538944900f0c645df892904ae008c010828d106a1f544148bca8fb3000405b8925016a2f8c0718c05090b05fc0128021003e03bc40188070faa1f64448882d176e24845fc848506ce25443ca85d70fad231e29086070b691f5e29f8934890b0dfc5fc40e3924a038c3b18b1917ee007c01080ef100a1f5c42e848517560b64490826f17f20da449444858f4e0f5c3de83c912a20dbc49440e39632038a148c72b0d9d038e5fb801f004203bc40387d9105a20143eb885d0f4e2494071892117f20dfc5fa40e38046007c588826706261db41eb869106ce07ac15481f7123900065f180b51272000414880e3118e1214148491182561752148c9110e3a1c2c0128021003e2a442cf89351262150c44887d5100603bc0bf892d173e0a42548c9110e3a1c2c010801f152203bc0bf8c0c952300940108b8692231c7438587c1125a0094010801f02fe2f72000c93917c602d400080e3090a231e463892d0cca0b843b48691118e24b4415859f126224d40128021003e244429f88910faa21ec5f449118bae) (ReplayFast.packedGroup 6 0x2fec3ad4c51861231444bb4d458f7a1e726a1c7bf181922f645f88bc9a83014c02786029a7f2dd43c34d3d816a0aea69dc5570f4934e61e4879e9a6f0d9c5e84d35834e1972699c521197134c628b872e9a5f20a40f44d2d8d5e262a3eac9030faa34ae42d83d49a5305fc65c8d27916a18b268fc3251a3d34963e0879e9a471f04039807107860c641ff4d218e4a0aea68ccd1912ed347e039807107ee1e6c2004d1d86ce1e0268dc77306ea1e0268ccc31131516f62de86cc97531dcc5d448b5967222d268bcc8912f9331e66389809a2b33842a847db8fb6211c15e4d138e622a0436c8a949a231e040da890d16b60a22687c98b19e22602686c62d0f02342e5ac88b69a1301c403780cb1a0f0c7c0864b2d95ee11ac596872e987f01cc03887bf187d34163da85970d3e33fc5fd87529a0733cc2564d018e0618a267fc7b50a1a165c3144cfd84aa0a2246cc8d9117933462cd8cd08aaf014c02785570c1a17fa67dc5a3126133e62c68afa99ef071c10c4cf580a2006432386d50e5e09bc1114cf388ca262a678c07500de1194356859f095933be2cf876c99db163c675c17f0c5933a604f828c99cb162c671c50d0c51210e477884299bb1cfc0da8289167e2c0a665c7350b2a027c6208758989f19043664af380e601c417082ef162625fa56dc0cb02191f7e39a8595060e1d5a2abc053009e180c03180650c3216f44c189850aee155c66586050bae255448b8cdd0e56313c4c785ab0e6a1d146718af304ce09b400d80dd0fbe33945de87590f4e1ee456d897e99cb099c4bd807300e201bc17082ef020a25fc14d8cc38f7e1002579c98f0e8a1cd439585770c0a175c4aa891712f22bcc4bd827300361f7c5e18bc712fe0b843df8c6095e7094c66147df8a3223a447587df0faa226c4488af30a99330e4c7897905d20acc3a287350aee3394661875699cf1b544c64ce58f6a263a671c983131e1cd412989850aee09ac138897912f60ba45e38cc3931e1d1447487df107e263c4bd897905d20ae2627c983130a15dc28c85d700e201bc0318955009e245c3de8c4f198600541358271016625e44bd80dd0e8604144ba8ce30b51330e3de898d0e5601443cf86d506aa088a627c72b130626142bb851912aa1d9462783310b4a2dcc18f833312fe26044bc897b12ee1d0c3a48c7b1986077467289890cf619e421486d70a7a1a8c44b88d999061f6c46c4ce58a3210e44c5853d0d16223c2298b6499871cac0328955003206742378cbd8d16262a63dc051122e065c0e54c4f85c2260c4c285770a3225d42d48c4f12f232f4133897b1972337c63d4c4f85c2094c28c8743189e027c44788970fbe1f6c44d883b19720a2c4bd831904de330a671cca9189d338615e8cdf914622fc4234cdd99963372325c015002e192a66ec98b159e263266dc8b70c593366210841b0951335e4bd821719ab07644c54af792aa245c3218af699a7099c65bc6390e5d3116038806f05c20c1c086897495b701cc03883a508020c8435089768aaf33544c1898515b6263c2bd87350aae146430285d719a625fc65b8975188a2f1c47488eb0fbe1f5444d88911972326c4bd809f17fe25e2622c07300e20b8417a8c44996f15ec3a287350a3201d4038806f021a041c191832d05c2025c4bc89771936223c44887df0faa226c475854d1612114c34886a5196d334e2bd87450e6a01c403787b919a533564c1898515b6263c2bd87450e6a155c30285d700e201bc029804f0f4e180c3df897f19a733444ba810d020e0b8404b8757170a326a668c30702fe1d5c3168bfb97f623b256dc053009e2b6c3de860295b72b6c3b54b5f96be326a667c98b0d4e262265cc74919713336353898a998f1ab44c54ca388a6129a56dc5571996260c4c285190c0a175c029804f0c0615dc3de8adb12f22eec65e832b064a25ec4ba897f016e05fc2a8889b0fbe22d46514adb8ece260c2bb82e100e201bc027891704f61d0c56d8975020e0c7c19980970166021c4bd897719361cbc12a88970fb620ec146828b036a0d9c4c486670f252b6e3a185770a32027c64d888f11221f7c3ea889b100622dc56d80b712f60c644bf817f19471eec3164adb85c21544074874902fe328a2abc985130618142eb806312aa014c02780b50c0615dc56d898f0f7a33343b589790aae0b843a1897501b6027c18c8c9b12fe22440bf87d5100603a256dc9850aee02d428c807500e201bc39a874515b6154404b889b198e1f7c4bc888f11d2027c29e8bc312ea10a44bf810f065a0b844bb8cd11611155e4bc807100de013c48b855701860c7c059810e8aaf02d44c189850a3201d4038806f00c62554029891712f603743a48255002e020c08782e1057a211c3ed88a30aa2155c2bc8453130212b4359844f094d3336038806f00c625546668cc7131e2eec06d832b021d331e05a89850a3201d4038806f00c6255439a87450af6154444d87df111e23a429e8429198e036c08782e1064e334a663c429130a15ec3a28735199e09b400b80c312ea335466b89810872262415681c712ee0c246634cd7930a1d1403a806f00ca255425784a70d2211dc624875899ab01d403782e1061e334e3ac897719a31a4435284af1301333e038806f00c6255406b80dd0622043a666c0b5130a018c4aa8097010603745dd898f0af6))) (q (q (ReplayFast.packedGroup 6 0x37bc4f3889b1bce274435b80b517aa1d242a48965155e0fc468b80d91c1e28dc6f48890955f37bc4f3889b1bce274412a80b50f4e2f543a4854912ca382c51c873d0f8228dc1748aaf0ea9226e44d83f112ca2f542a48def1a2e03740b58aa513a203645188e091c0a02d44f387491c1e28dc448c7a71121383e2d2876c9c1b2414481877e9c170e541fb8d1702ca0372704c7330e7228dc3e18a38913728c470280b50f4e37bc4f38bd50e9215244b287c10f7e28dc51c8a671bd21b643a988eb11d2241448788c3107e226c704865d034e0864020899f01b20bd404582bd154a09544e84e098e421544703c6050f4938163588a3297ab2f545164e0384420d72700c45d0add37fe042835e91230ba444887549bfb110c33b4d1784ee345a6fdc45d0ad537e61748a8097ab2b9c5ea87a49bef1dc45c78a2e97ab25944c18bd49beb149c3974df382c605340c34df1885214142534def862a09bc16b81d9146537b635a87689bd714845174de98e661cdc51889d11bcf071c2424de596b223426f1c4470ced37861b2835d02a22afa6efc2e105d227446eec38f07ed376e36b87069bb31b9c36746f78dae1b3a37ac6f500be1bda438c8f910e1375e32e865f0c6a10f26eac1d905ad374e4f0874913f937463a2874713d1373e0ed82de9b9b017402d86f890b30bb40bf8cb907ae216444d4cbb920e22e42f98781028218b264ac6451929161e05b85870aa50f1e137872f06ba0d8c1e38cba9b971c4c38f87571b932bb45514dc780ba017c1d74be3863e032c5f1810d092e371c3b54be382aa06240b4816717c615b26e3c56f0ae21cb43cd82d89b8b15dc6564dc3855a0aa40ad80ae9b830f0406382d89b7f28141b78a1695ff2bfc6dec02d0cf536ee3d98d669ae70e946b94db984ba0ae261dc51b0b1630ea46ec8dd0e4d36de0de86789b6b00cc0364db38b16146c6584db184ae09544f04daf8e861d045184dad879a185c3d04dab82e215ca6d4c5cf0ba2108c2654da7967e0a226d2c4170995367e6a489911b02263c3d48d9f1a9226446c0898f13121ccc16085570bae1b644c8898f0e8a16043a988eb120a240c3be877312fa368e3d28da18f3a0efc3e24d9f931236046624d9d8db21df26a4cd491315366e0838d9788a6365a6a4cd750aae014448b8955131a19043ce87890d9a16fc6a44d9984ae0a2261fc7bf05c22bcc61f897a969714f45a586609b2f02d42a94d9587920b7a6c9c0b5020a25d26c8c9070f09363e12a8adc9b1b16fc3974c73922e25546394d8b8ef2180a6c4c73b0db210e43be8bb90a79224e47788929b0f2d2c32d4d8584de1cba462c8ef1189360e320898c85830b044c78d819a82155c6a2480591de20126bfc7c10ed535f619a876c9af309546b382e31af121f6477887c85830b044c24d79920e210c15d484990ca21226afc63b0ced352639786cd0d9e131c0d08d5e90c7005c04588629a0725d4541c0cb12f50b064c682c10c82262a43fc6cb06c90b066ba852710fe0b04397489184aa2aba160c5571aea149c2b98a8312f61d1c3da89831122018c4aa8c330b42260434f8cf911d2243c41f897b0a4e15cc05a82530e8e0b0243fca8312f61d1c6ba8d410f6a260c44885750a4e155c48b895500ca014c229898b08d6119422489810d3e143467c88f10e5e235c560887f090610e44c48d7b170e175426586e70cee19f43558c7a970f018c0278af7812204b2541c98b1aea260c44885270aae01940298a830b42032c4c085730d3e11ac5978af70e5e175432084ca965f245c4aa8b2e95ef032c2938b2d0e5e2e1c3198af70c720b6c095898905c20c5c188831b12fa25fc4bc897704ae0da466e4b2d80c6013c137827302592a0e6ba88910e9a149c2ab85ad08ca15cc0688af715061cba448c98b1122155c6ba85270ada03442b5891712aa2cb2448c89113221ea43988d031aea149c2ab897b0e8e35244c5856b08ca26046bc87530b22260a6bcc5270ad611ac4bd88e9121e20fc4c686411af20ba46bd89789af3263405a8d7912f535ee48b895518e61cba6bcc7470576094c5674d77865a0fda6b4c6d91a9b24146b44d499aea149c2ab856c9a2f022c1af48918bae155c6ba85271306163468187b51a9a23b447788b91a9223a4487883f11d6241444887350ad615b405a8d77019603144bd8d1712fe0bbc15d891712aa094c392825504ba15044bc897d012e0e6c39782af0842066400d4d178f7e1e8457983bf1a2d35de3da858d12ea35dc5ce897e9aef05fc318850d19e626026a4c7b50e8e15b42b5897b131611946a480cb130225fc4ba850d02fe18c26a6c58d19f21d6c3a3856d12f635240658d4c9a071a7c68189809aeb013c02985fe9ae70e6c1e74ce38afe338a6b8c10712e935be0eb86889adb1a9c3444d6b8b3a1d6a6b4c9030ef9359e1bf873d0f01340e03a806f0d22340a6b2c8d711a9358e28684829ac309a43974d5f9582088a6aec7350d3e16446adcafb1ab32e1429e4d5784da1cba5a2c639038e1aac33d4897912e2d141454b1380e601c41928b129aab005400c85309aa71aac33b4af385c2318457989789aa3155c3ce4d4f952a1d4a6a6c975060e25fa6a5c77d0f0216c42da84d5027a08c420687e7809a1f9c441c8f9110612ca6a4c7471a8625ea6a3c6a50eb50b5618082d497f7) (ReplayFast.packedGroup 6 0x6a026c8570099001e42b80068fff215c3ff47f990ae1fe240ac85710291f4e46787d28fa3233c3e84889919e22223e7c8e70f9d209647388248feb239c3fa47e591ce1f92442c8fb110920c647c88308e9723e43a547fb91f21fea40fc8ef103d229e48288dc8827241420947f1920a1fc20a5c9050295228e48288a8909f24144274817921e205a3f6c90f0fd9219648788a690172194405488d917e22b2433c8bf114508ce46b82328323235c0c8477791fa1dda418c8f70eed208e47f87768e9723943a5472791c61c9a410c8e10e4d207e46f8726902f236c39344df911a137a209c867082508ce41882328323208c0c847f1904206423f6c81f0321052e40b814a809b1fc402647eb8fd601323e9c7ed0099001e3e980068fa31f4400347cf8f9e001a57ec64915f920fe17a883e99bb1a7466e4d5b8e6a356a5a5c73f1695323e39d8c8e90c714bc4314d138f52344a665c301199533463dc8cd0953f1ce454f4e378e7a23b26efc63b1bbd161e3a48586988f1cfc62344258f7a10925e4c3c917912e5635a8b949b9f09c46e74dc1862e370268dc73d1a352f061348bc098c30b846304b5585d22d52416c59710592fd62bd8bf4978716045e14bdb85de2f6a583c73d160d029601080a48373008c0dc443f804a10fa21ec02508792be63228af8807b007c01e403b803e00ea01fc01f007d028e01080a29c6b1acc67748098f862022719c325090938ae0398e2a9bcf0c846f34b138f862c4a684c5a31a1130960168c2499571abc6554c23805a308a619c0311865144e03a851288ef00d423b446f806a11ba239c03508e511d601a847488e300d4238444d805a1132023c02f008d145603a85148a2301d428840b1805202c2057c029015d02ce01480b2849b01cc126425180e609420c5c0710315010e0178042808b00bc022418780e2061a06ac03101a9035e01880d681b700c406d41e1806607820eec03303b9037601880dc889300b4224424f80e6093a0e9c02b03a50626038818883c700cc0f141df8066077a227c02d089d112e016844a88a300b422841d1805607420e6c02b0399073e01581ce839700ac0e54df380e237ca557c029155d36962718da4876700b41d94e318d6a1db241fc7470b1202dc3ab88e9121e20fc15f4e2f8376070c1124e2d8b1232e2715c235049d38a61378dd49c4f18ec37486789c4b05fc17c83d69c47057c301805f077103661df80d89c4301040864e1f898a172a70ec50f094d386e236868e9c3313143664e0d898a313a568c4c50a05036658c80d8958338343ab48378082043a37fc8ef106d03663cf80d907e22b0206cc0d90dfe2b041b3838f072a0fcc4e88a390e7a2b426f7c4470cfd377e37486cd09c619da568c0d90d2237bc4f3896513061f0451b8a330d3e1a4c6ef8a1d14621e9431c868708ca2b445168a67145e2ef43b88e0d9c1a23aa560c0d90d2225944c189370f8228dc519869f0d26287451887a50c721a1c231845f00da2b0470bc16f06bd37a62908a2c97ab08ec11240d981b21e7a46ac8d711aa322a481c6050f4523b62f988b3870e1e0206ccd25146e036450e8de9065a267c2ce87a71bde279c3a3832113a20b54474890f107e095417088b315ba28b2459c0d9143a37a41968d25146e267c2ce87a71bde279c3a3832113a20b5447688ef117223ac48289030e6e2f523f7c04d11661fba70ac5210a99384e390865a9bd31efc51c8def13ce349451b87471bd2036450e896513061e943028d050bba2b445174e0b8bba28ba2aac2550e9202dc17382bd19be15526fbcb591139036606c879e9a031f8c3e5c7cb000d2f563d387bf0f4a28e46fb86050c1a166c51785dd1a021df206cc0d905c20cbc51b8def13ce1d1c19089d10e6e1e9c3aa88e9121e20fc12a832d133e2b745ea429185220d72436c8e710d937fe0d3828890d723ec4354809872a1e4a3edc7db1011036606c879e955f02140a780b29123010408248358bae1e5a06ccdef13ce2f543a480d911222abc518824b07e2382c3e08a371bd21e9c2a48a670ea623a4487883f11d6241441a8de713a20ba412a83f51bfe2b744cf4dff93ce274412a86b712ca24dc0208105012e0a340d382151c22078c6ff845f0d0d38460ce819b06b9382e395863b0c7e3826112835c955f1e9c6f789e717aa1d242a48e090f8228dc5338aaf0ea537fe5608dff003538162298686955f23ac48289031c121e9c4b289830f7e28e436c87a515a228bc44dc7710bba1df2448c7a71bde279c5ea87490a92226c35b8de713a209544488367072a0fcc51c873d155d2b865bb82bc912337bc4f3889b1bce274412a86b70f4e2f543a48549126a260c49b83f702f21f0451b8a671bd20ba43a988eb11d223cc482890f117e20d441f8809112208640d381c515460a3415e8145016e02e44cf80a5030a1fd403088e7099e1fac02683850f7e28e244dc7a71bde279c5ea87490a9228c47048e0511360d9c1c783f313a20954557c7c1146e299c6ef875311d623a4482890f106a20fc14481a704320af402088c3816e267a44dca311c0a38243d38def13ce2f543a4854907ee05e43e08a3714ce1d4c47988bf1012224410c81a711d6241448188c31c121e9c4b289830f7e28e436c865d0e361df42ee8ae1145d224601b8041133e02dc17a80ec81b3)) (q (ReplayFast.packedGroup 6 0x1e242e54a9b8b3e2a6a75bc3691d6d3df627c85109ef7395c2e94f659eca172a7bcc5ed1e722dd468d4f778cfa3dd647f86d29ee723fc33c4f718a1618a27b7c52f04e61cba7b3c5df1ecd3a2631686290302142c7444f6d86d238927b5c57f0a1a338c0a1862e9ed309c4324872e9ecf044c2da4f6582de174a7b1c84f10b53d863548a889ebf1b9c3cb4f5d8dce19f2793c2571e4d3d6e2938ed498d70dbc6354f5992f2003c009801111b93d5e070862c9c1717b47054f5584ae0d127a9c013001e3d4600888be9e9f01ec0524f4d8022238a7a5c59b05a92d565aa89249e93242c45e862c9e8f1fec05d452580f214942a840018042007c00080ea9e8b032c0854f079b323c1c7a1c1a9156901fe292807f0aa13d0668d884d12013cfe050828e9e7b147c04d85409e771acc2d44f398b1a2f4a79bc5d71e6b0d9c3ca4f338f2a1e4c3798ac49e6318dc31a87ca9e5f167c2b64c1190762fac5a88839179e2b7c04f858f007210e478f8c110c4a1222796c4290cf53cae31d86789e5318e45c6846b15fd30560cd822283d700f40f54c13982a2aa46094f2786d23c02786c5a51e19225e44b8c9a9e4b032c791c5a108ca15ba77ac1db08da3bd2790c1110b9d3c7e21c869d0a7a1c845814f1d8816229a78dc75711d62d0c773853f1db610ec62b4f198a3e026c773442f8a3a10bc29e4f178a7a18cc78ac4290cf934264bd89751a122612789c4390cbd3c462cf8ea29e1f10e429f4f0d8d661d9a785c5a3123530562fd8c149e1324ec48d8ee586623b92783c37103623662782c5a51d453c0e2cf84ae9e03027c7128b7105153bfe324821d0d9d3bf628c85509df7095c1b98ef981420a2a77bc16907f93bd6009800f00653bce31d86eb0cf93bc601c8488907b06d434d883d1b313bbe0da865e9ddb2aa43c94eeb89fe3692774c6a918313b9e62087569dcb168c3b54ea59d4a2552438c2ff04ae21c229ac28d0e4214d43304ee38d421d5263ac1a9036231d2770cb3f05193b7e5a3853e9693027c5a48c4a9dbb1a9c60c4edb8a3a147c3e34ed994261a9c50a4ed78a1a16643144c4b8b1e312a23ec47d08f618a276ac0cb0ad9141e2ed85070c513b4e0d386789da319ec33b824503953b3e06582d890e30dc40d88aa290d321c44344ecd8a1a289a765c50d1d693b26311853c96cb2d944744ec7887e028c3fc886e9d8b10a40d38c189d8718ec37387910f2619dc2778ec182be17fa75fc1dd1d7b00640c98afe9d7715dc2bf8a1c9d7317642a04eb785ee0f5275ac6a70d662892759c7f510213ac631c86769d5f1cac16c4ead8fa21fda755c31f0ed53aa605a82d89d4f045455a4ea586d20ad46954ea38d5a1d9a750ca3d0c0e291a74fc2b913d5261e4c38013001e00444544007887e001c4374e9d910e12ca207c40f0a7a11ec26b8e909d37096474cc7cf102104e603f8139022d3a5e18f87689d2b18dc7424e938f221e541d48aa89d2310fc56b88689d1f09c40ef4e8d8c6e18d429e8c9b0872026c7424e8b83023a263e9881c9d0f0604259888910393a1622b800710ed3a0e2f5843b0a793a064ea860713a539fe5178607145939f629085509cf739ec18282fb135d39ee4da82ff139939e673c82f305fe272273cc9af05d226c24aac36912a939de2ee8a4c9ceb185430b80129ce713ec28084ac9ce3397c210856e9bc308846f04e6f9cde26c418489969cdf0bd417989929cdb05bc0974e6b82d2061a734c4ff1ccf1b5448782229ccb1dcc5024e639ba21d4a730c50109fe109a72fc035006215ba289c4fb0a25397628084769cb71dc45254e598bba292a72bc16f025936f60158dbc9cab143401c84869ca700ac01482ac9ca31924727c26b0e5d3936323872e9a2b05cc06b49718e3a1c7c68a496b92e225aa725c17301b9392632186869c8f1a5c3508a549c8b09ac39781990551390e15582b104d60732023c06f008d390672089b105da264a720c30305d6265a71fc6d914a538f6004800b04f138ee2cd89a49c7327b44ad89c8991f268c05b89ea953f034416c49738ee21dcc4ff49718b02166c4d0496f8bba22a24b6c7731a361df436c89d692d7290c2c189aa92d30dd43b986d912b62f143bf496784f200c401982dc92cb01740964963805600a41584961806a00cc347495f8d9a243c37e495d93e6238c0cd82d691ff065447f495b836a2c1a4acc2ad0556090c0e649578d5a1db24aac25705ee254e0da8288927f0bac1ea4917898e109a489c6b30ed9243e366823b0da924160bf830307b923fe11b81ca91fb2f9c1ea48fb8aee323a47cc7b1153d006e49d801a91ef24dc47b48ef925e23ba473c92711cd23964a988e491c7253c47148e19296238246fc93311bd237649188dc91b7246c46d48d7928e235a467c943119d22fe48f88be915b24ac45648a9927e22a2036c91700d9215e48b8856805f009c0174047804e011a021c02700850116013804480db244c0364013802601b2008c01100d9003e007806c8037259c00d48f792ca006a477c9610035239e4ae801a91cb25cc00d48e392e2006a470c96f0035237e4b1801a91bb256c00d48db92ae006a46bc96d0035233e4b5801a917f256400d48ad92be006a454c9690035215e4aa801a80cf019c00d4035806a006a019c033003500be017801a80d301a400d40318062) (ReplayFast.packedGroup 6 0xb9c04f85ed11ce14fc13788931256241c4b646e384f200b4013800d00160024371859f095620be23288d68dc71cac6de8943126e24cc21c8953107220ec56f8b510dc6337448f904d0eda15d4417504d926e003400580090666236c2c9882e99bb1cac6de8943126e24cc21c8c1f20c11b8e49989530dfe241c41c8adf0e5636f44a18279126e10e43a18253001a002c00e8009013e026c050891b0b461d9c3b687a706620ccc49788bf06fe413460f8eef19ba17d437190758c6a3f7e31b8ab492a71cac6de894304f224dc3a18253001a002c0048fdf013e246c2d1876d06620ccc49788bf06fe254a7efc72b1b7a250c49b84390bda162c29f86d90d2a235444a40eb9fbe03aa822d04511bd309e3a185190afa027c6138cb8a0e706d434b9013175d2b763a48adca0e3043c0858165031141be016802700b241b62558f7d095d41ae2bb817f189a41a6311862ca0cf239c13389229b1710e40da8b4a84f30024005800d1b16239413c805500b235142ff90658c22184c03642cd859a1a3a831cd0b0f0d417e1df87c10f41362e13c805500b2362a827c00d0016002446b50398f5e338c45c88b7113e2d642a6871d0ef909e649d872b005a00340058009005624dc28c85772072239413c904f11de417c4a190490cf5417e0058009001a099c46e826f12561dcc39d85ed0aee146482e869120be22fc8238933087214f444a8adf20c31b64777505f8bda1ae449987af1b11417618c905b8f821da2827c26f1256002c004800d04ce237449b873b0bda1ecc5d489071212224c37f8d650a7a312c48d831f209e250c4aa8439123e237c2d290598d721db282bcf3d036e06bc0509055887610cc55a42798012002c006903911ca09e449787b3127624dc39d85ed0aee1464395805700b2413448389091126359429e904f12861bf421c88df128e238435686cd0d9e1a1c27e806d04461324829c3cb20a3184c3d2504f8e5600b4006805900563e4c33d86b30dae1a446458932a09b1cac016800d001600240158ba9115a09a446e837f207e1e1a13cc7c104f140fe36b86d90cfa250a13cc93b126e0024005800d2072239439d85ed0aee40fc1b3827912460c943b490471266413c8268906a09f17b439d826912561dcc3d78780a09b1464006800b0012224c29e84392097250c824c6a711ad411e006800b0012411635688d6a087205c48042798012002c81f827b04f20d2e1a5879ea07f002c004903f04f241061df879ea07f0c944b14ac98aee146465c8ac9189540e602b80550f7a1e5481c826704de2c841d750398f7a1e541b387910dae24ec49b85770a320154006800b0012249c3a49037125e40f48198269069623743d082e31c9640b481f88db016e32e481c88a4a07f1d0c129872b0052009c006800b0012041c08287650b4a0ccc6de8933117e250c0da8c1f08720a2459f865ea06740dc02a800d0016002471e8293205e40cc46d503d8c0a351281dc16d079d40e6176825310920aea81bc00b00120e941ca8278a0671ef471e892704a60034005800912c61dac1b383a50aea24bc1768d450c0a40d4819801aa06b003400580090e9202dc15d884710ce3bf447b503382fe1814006800b001218342cf88a9126e24cc2ec87bb1f4a3b5a818c1670f4140be3de876b0052009c0048d450b46392c082902d82d20622815c7bb19c540a637586e900c12a7639e8a9ca04f107c27c8476a04b0eac1d68060960b1e4c3c883ab075a2c125c0c7930f2219e40af8b80a0472124393502189e21e4280fc41508ed40761af823906c9406e5ea8362a033071c33c50178e720dfc17b81b520254056397808704ea00d2809c8c50dfe404632e900f8e460a22806c3c906b9402e0e386eb0dd20aa4156815b00c12ace0d78ab2a0131ce41c286e30efd401e31b8259114d401618982d6a0071d0c1ba85e320030a2c5a38540890b0c8c2424fff8c2a1e927fec7c11dc902662cd80990a3e3fee2f68ee69ff305ac06a4ff78c8619144704ff583b20c7410a4ff38ce219cc27a4e678e56399a7f8c69b0ea93fbe0088013006120f617f883c9fdb146c2da4feb91d61d527f4c595013e0b547f3caed05153f962bd8efc9fc71a4c4df4fe181da3f7e40588a49fbb240443285b09fb72d444104c3d85f230f27ecc247075d3f5e246841508953f5620e84fd08dd3f4e5a385429fa310a47e7c0970a852e663788b989f9b18ec373802b005a19f279fc25706e63cfa55dcabb18ad3f2e21d86db1ddd3d8631c8f609f93178429e4fc785fe0bdc50c4fc586d20f527e1c09f0a853f06390854c9f7f3eec7de8c570be21b7c3be4fbd8be60de43c04fbb86ee3ee6370877e9f6f227c4498efd01c2326a7dac4291b893d5e449889f117a326c7ab8efc9f670c0c7d8c17f07b53ebe32086e70d523dce7b986ce9f5b105c271844a9f573d2468d4fa9974a07a27d3c7e50fd53e961ee8fa38fba23027d0c8ff0d9d3c560d38f149f3f146c29e4f9d897e1b3222ac4550a453e6e0be81470c593e660da81e89f2f16944894f958d223b427c9c6790cfa1acc2244bc5978a346a7c8c2fd18793e3e5e2828a8a47148c2a64f8d8bba3e2e68d8d0b0c513c9e17c8f269f13042c086815503113e1e28c854c9f0b1ab454449578b4a255a683c0cb0b46341a7c1c27304e223ba7c0c6cd1eff)))) (q (q (q (ReplayFast.packedGroup 6 0x24006906711ba1cdc3a382550f7e09e4397879f0c660efc1e2892b00da1854308893b11521dd4290872710920ae284cc68d128d425649390950f39420628d9080a12b002c004800d212a23743d387bf0f822394471873d0e8e40fc60e875511d22ab484c509b801a002c0048f7911ed4266006800b00121f044718747212f095415c509584f200a401582ad055e424c1ef87a287131f4c42a8388a12709e4014802b055a0fbc1574c1d8d2200b401586931839424660c8946a11f00a401383310209420604f9002a0ff34741574f398f563ce283ac81711d1419e13c802900560e94157503f84f20b8417489629b7b09e417082e512c7394c49142c3871e0d7213cc2c3001a002c004827911c6258c3db88ef04ce40fa161c00d0016002413c88e312c61edc47787a705861e7a4b1c009001a002c4b188e704ce36f4833903f11dd36f6004800d0016258c47382671b7a40fe840903e9b7b41d46de88f50fba0024006800b12c6239c137892b04ce23747e2892ea06702d406590329b7b0034005800904f2238c4b188e704ce237439b8dbd0eb641fc3a9508d8e6a326a845c60719c5421e1ed814107a9050e84283d7028604fc64d50858292051464d507d8b4215b24b1c96320f940de1a882229c7b041448d4963856640fc006800b001209e447182e120ce0ba44778923206e258a161d03f1c7a40dc1618962a0fb094c006800b001209e44718747156241f281fc00d0016002413c88e3003a239439887a9207e421c456826904de2374493874705d241f447588e911e62d6459c88bd20ea41bc84287870e3a1dc41c3838506fe22a447783bf0f4a1814306893b19723a22844c5050e0d421e3b99085a07e0034005800904f2238c3d487311b7a41d4837877d120e2f943ad87530e8e41fc473502b8c0e40aa840c7bf2101420e1ba8ac0a10338f43cf507f80160024006826711ba09e447182ff123e0c0448d906711de0b843a28947003638f40ec80cb05b936f6006800b001209e4471872b0d221a4c6de507d801a002c004827911c61cac016802b1502250c33d8691126e1cd43aa503f8e5600b4015903ea0ef06dc1bd8aa2a0cf0034005800904f2238c17d82ef20cd41d6006800b001209e4471858d11ed41be006800b00123f4e2f688f68587003400580090f3a1e7c3028175058638f4493832300da236c30a8fd3127519465ac86510ef9418676d88170caa150a328cb43114e194429e4dbd9b7a250a71ec3bf078638f2826c6030b95412e39b869b036a326664c8754a06340b48188188a0673f9449d4fd3801a002c004827911c61d1c12980b705ea0aec42388671fca23da371c7ab11c909e637189231fa6258c1b38269125609e449b800d0016002481988ef074a239439d87730bda1ebc3c0890b117a1f043b5859f1266329467250338dc6248c1338fd312c609a402a805707a240cc1da4fd38dc6248c13c89370e560034005800906560ca419288db117e24bc7e985750b3e1d944998c1f1b7a250c21c87bb0a1a3ecc7789047910221827e9c00d0012002c37189230656236c49b858f064a24bc0bf8fd30ec21a4419488bf05c21eec1ed894710ba2c74356887d128624cc28684391de13f4e49b872b1b7a250c3b387a70dc6248c192892f001a002c0048329117e0cac46d858f20de1a5c4998fb30a1a00e421c885d10fa1222784c1b5003a3f2c83a8b02901f18d431b87c68dc70024005800d0dc623943de880e982306d4608828c99bb015c013802b12a7093c10c480f84f2254c3b3800d0012002c2d188db0ed224dc3958dbd128615d42cf82e1013e1b8c47289330872418466e891f065e24bc0bf874304a614343dd880f0bae1e541b38f0099bb24cc12981b5183e3b824a9c0090016003482580090016003413c854912a63c248268cdc8a3b147c28e8ab29e1718146a14cdda08e24cc13c89370a92254c7848593013e10e434880090016003437188e504a6418466e8ee188721d0c581828d0e423f4a4a9c92f12a609e417082f91e161daa4a9c009001600344a98ee0a0c31d0c12988c911962d445ad828b1e6e14fa827c5a320930ccc3b54ee1925e411c49989370d220024005800d0dc623943a18253117e06d477088cb17de2d6c468828906ce1e4c822c6d719053b8621c827b0e56015c02a800d0016002477786d711c21e4c1d78da786a21b3a371c00d00160024371904520fa4184371893704a6015401480272092250c6d387610bda162c83b809f1236043c08581650f8206226d3c279126e41244a1843920fa418437186910e861524129800d001600243b58da706fe23bc784832f013e164c45f9077036a1dec770865e9b4f24dc82489430872418437186910e86094c006800b00121b6482786af117e06d46d38eeea0931b8c006800b0012412283ed0610dc609e449b8253001a002c00485750b3e168c49988db013e17b483b904aa0f7185c83cc61500d941de3a1800d0016002421c853f11322d6c1468cdd836a3372830d06105c209e4006800b00121dac83b891b1e8a249c1718ffd11dd3d1601480271e8941de006800b00120be43e088eea0c31b8c13c800d001600242d188db209b0bf466ec91f12a71abc46b46e384f224dc3a1827b0e56003400580091b7a250c37182e10eda1da42ba859f0b461e9c49988db0872) (ReplayFast.packedGroup 6 0x236c15783670e261c9c49787bb120a216c5ac902f0f7a23948378780a05f0b544918279005200ac493907f0e8e253c1578367001a002c00482ad065222fc19588db0e4e24bc4a387bb120a24dc85587671d461a448178932a0ff0b544918727125e249c006800b0012426412e88ad218623943d880090016003416a8923124e426412e88ad21862394837907ea18709e4014802b214f0e6c157507fa1321c4438f82d5124609e4014802b214e41fa860c367055d429e85582d512461c9c4978279005200ac48687dd214d42fe3e790b5886614f284cd0ab21321c9c3dd892ea16715f465c50ab85aa248c13c82e11ca5426616a89230e4e24bc13c802900564264421885d214f2e8c15750998572249a818c73b0bc61dc43c0502f8072164c43088bd10ba21f4402817f01de14347788d798a7618c25edc51b0bc6150216acbdb05aa246c13d87270052009c006800b001235e4456902f2062429c1e5806d01ba041c08283330ec61d940ee879d0a024262853c72704f60024006800b1af222b4817903105aa246c0148027214e00245ed8e4b0f49429e08381050ec61e7a851c255214540c613c805700aa06240b38163216a40c2850c37b03620a22839c8e9155a425a817c00d001600244718bdb1276249c12a87490e4e24bc17185810f721cdc85c4d79801a002c0048d7911ed3d0e85d87569b7b037472581710f4135e64938727125e2f6c49d874905aa246c12a82e30052009c006800b00121d0c28c85771e864284817894f066622fc6de88e50f6617b43b98d79216602d48558c5e9b7b0034005800905aa246c5ed8f4321421d0c49d8577205e253c19988bf0e4e09ec02b8055067e0ebc4978369124e0b8c3de87930dae1eec8398dbca05f1c9c4978369124e2f6c49d874905aa246c1718029004e1ee43ab90af11d205e455690a69e872f6c49d85770e861c9c13d805700aa0cfc1d7892f06d20b5448d892704aa0b8c006800b001242fc5e1894f0b4a24cc860884116862d6415a8ef91b320a2c04d90b711ca40bc3de83330f2a22fc2eb8cad086a10ac7a150c197b624ec393892f124e1d241718db8a17f249c393892f17b624ec3a482e3217723a45568db8a16f1ecc2f68d1aa0f3095485c4bdb8e4e24bc49382e304aa0b5448d8937001a002c0048bdb0b46238c3a385750f721d0c85c4bdb8e4e0b5448d8bdb019201540148027020e40b40b387a497b741e45ed50b586be1ef41dc4bdb8e4e24bc3dd8bdb124e42dc85a90bb126d42f67d3803aa1771cdc49382550e4e24bc171858d21732ac43ab50b78e8e42d66a2894e97b71c9c02a81890a920b5448d892704aa24bc171800d0016007400488e50f661cf41bf90b50aea168c2d088e3126624dc3a38bdb0bda23ac4748f1916862d6415a8aad1b761e1c1448ef905761c74117853d017a10d43f487fca16b0b5448d8029004e041c05a8727125e0dfc3d9892704aa0b8c49b85ed056e36ec38990b4856f0954171890710860ada3eac7d51acd42d647e82baa1670dfc49b8743001a0164015885d10b61bfc40f8b59051218cc54e81b50dae3e4c4a150b1844a0d8a7a1c01d03623d0a77cc74306fa3be2857cbbd215b2f841eb50ab82f2041a853d0a7020d317e1718c5ea1530d9c1eb50a7924e1d2412a8727125e0b8c69e50a59a7a041a851c2e30571428601480270012042c087816501b9427e357876c8fb72af444742d5801a002c00487db11c6249c3a3872704aa24bc171859b0f722ac416a4f0186fe1cf404f85ed0b1e0a2c41d86ff16a2241c2a0871d1b751f6e393892f0012002c00687db11ca0dfc39e87b3124e09541718f0111ed1f6e49382550e4e24bc1718055001a002c02c80090fb6006c49b87430f7a1eec78083670f2a17fc84ec60d0f391f6e006800b001223dc49380b70b061d24393892f02fe0954171809f0fb603a284dc7b1212b1b643c34f0f8b263c3a608c09f0e863042770c1b50d3a3b82849c73d1f1e1dfa848c1dd0d1d423e016802b0d22424283dc07b022d3ee61c28fb8a0cb33242a9503f8c6203bc286803e9997027c2ca8737003a332c2a1814909b20e2e1c588558fa6215281ac6ab183136f64a18b1d128d36462fa877c96ef0aec4b7cb7705151c9e493827900ae00a4006800b001200ac84a872711ca36f41df83c5044601b44b78923055a0f7c157496f8012003400586111152185449d85210e9225bc27f892b0ee6097439e837511c239a436886330dae207c6c84e3d8f560ba47bc4dbd8012002c006872711ca4254493827900aa34944718747207e1cc43cf87a72126237460e875511d62d6484d88ad1b7a22a4736896f0ee234741af4dbda12a0024005800d0e4e23944938d2511c61d1c81f879f0f4e424c46e8731183a1d5484d88ad1b7a145c4748b390c0a09e401480270c1a171c49d8e4b06be38b41f983ef1c7936f613c800d0016002483788e101c6250c689877120ca22a2393c7bf0f3e4254004907b1c96249c393903f129e002c006906711ba0b9c48d908f0f7e36f448f8b9705c2009c01581e307d2083a393c927212a41ec0048e4b0f7e0034005903511c61c9c3cf83c500da1844298503580160024006906711ba095483d893b0f7e181402a80590f3e0f140368611206a246c84785ff07c61e5281ac58320691c9e49390950016)) (q (ReplayFast.packedGroup 6 0x394c46e87250a32304400d90d712350156004800b001a00b486a88e50dc6250c72988dd21a222fc3a0908305aa015c4b488ad07762efc12687c100aa1dbc1ff81651cd9016616a8027001a002c004802b218a24cc006800b0012016447b442d885a18d433049478f9e3a72417c01d04b609643e34059a1061b8c4a186990eb623ac5ac8b4317de1ccc0168279005200340058009005610e402c8eef1246419c15388e506ce438a02cc6e3128610e4006800b00121b6436e88e520ce23740da8b030e42150c04d80a11e1100b613c8029005600b44998abb21c900b6497800d0016002486388e32196337445f90830dc6250c349875b11e2359447a87dd11d22ce449b82d504f220bc49d87450a3200b42298553016a251c16c846320c500b6006800b00121b8c4a18693005a009c02c84a90a0a1c1c36b88e10a220b5402b800b09f613dc3d286d10792088a417c00d001600240168027105e12ac2d08fb311b520be006800b001220ba874c5050951418e83182d49577432c006800b0012431c4718937125e420c371894305aa009c01586990eb623ac5f78b43056a2aec862c91f218a0852873c17f01d1432e01582790052432c872c2ad1245438e39f8c470e361dfa78fc2b516861b8c4a1873f003a150c29f87251db6137477c8c5695771b8c4a181b50e7e007421c8b031e3e3bbc39087230c6e18d426e85431df2428455d50cba10600340058009218e238c348875b11e22e94371894321963e6445f50cb801a002c00488d705aa015c013802b2195431e0058009001a394c46e86e3128624dc39f892f21c6246c86b90c70b4a24ec499843921ca23941bf85ed1b8a224c483909aa1cb394c371827900ae015402c87bd21ca0ebc3c987950df217fc4a38acf0b761e72872c7bd1a720b52871c00b0012003472988dd05aa1b8c4a189370e7e24bc841827901be027c0bf90e305b202d407488031686438447287bd21ca1dac3d085610b5143862f690e0a1cb1dac2cf8d150f41438e37189430e7e0b541e48f271255438678090dd8e4a312a86dc6930eb5434e3b988f8a19f420c371894305aa09e43ad869b128e375448f50c98a42181c2a850c780aa00a40139070a1070034005800911ee431c4838be52106253c86d90c921a6433a864c2d50786432286bd0d705a9436e0058009001a0b84863890717ca420c4a78e5321b6237286bc5a31e8943260058009001a0b8472988dd05aa01540148027125e0bdc48f90d700ae009c01590c8a19f433c48f50c7a18e43744a750db91b60bf486d50dd85aa002c006800921ba23bc86fc3c31a4943760058009001a0b8472988dd05ee436e868891ea1b317b465650d785a604140b38188a1ab1f0c3b450cf801a0024005827905c2433a869c2e1001600240068e5311ba0bdc69288ee9ca709e472950d1801a002400588d705aa009c0158ff58d5e3fd2841c2e105aa015c013802b128e420c48f81d9041e43441275083a1a60b54006800b00120c1484150d385aa1b8c4a1894705c209e4006800b0012375416c88bf0d360c2457d891b0e8a032c00d50d185aa09e44a383c31ba9433e16a90cd9baa235a84ac3670dc6250c39f85ed2129431e37189430e7e0b8416a82790052003400580090056251c86690cf1baa22fc17f90c6a19f423c866c2e105aa015c013802b125e0c1448f90cb83b24326127820ea18f248c83382a711ca0d9c1c786d9206a24aa862c1d911ad42ae36b86cca13318443d2508f87860b52841c3c311dd3b760658bbe92c70f243d2494b8af62ef2371c00d001600244b18edd11c6252c3715063879a01b276ec00d0016002476e4963801a00240058963129e3b7646b802d00563b727e6c17f013e03a2736c0f7030d35e65ac885a92c739b48418947005600b460c86a91266003400580091af222fc4b1908f05aa165c3ad88f50fba0f0c1ea892e9cdb39b44a3863904f21cba736c02d0056251c31c867d00ae003400580591cda252c11186fb0daa1e9473485c50991252e7e6894a9cdb39b413c805700160d941129083005a00ac4a386390cfa1b5c60c86a91266003400580091f9a239439887a50c0a41bc8318cfe9cdb251c31c82791cda1cba841c02b001a002c00482d504f200a41b382af11ba23847e688e506fe0dd447788ad0776038c1af8e6d8f4a015400485c71cd940d63b9877ea05f1cdc8414f5d86ce0e546cc892a92c709e417082ff12c535e6006800b0012235c016802b2069307e31d8f5c983b337c2a94c1b8e3e0aea393c42b15690f4e39a8439188e1c842a142d5801a002c00483d311c61c9c49787b7205e15d485582d5124609e4014802b183a0abc3ad83671761249e38f82b887a70034005800905aa248c13c802900560ab419588db065222fc1578367205e15d48558727125e0f4c00d859f126e24cc60f817f0f7600e428683d710ba2184402887d117a03bc6bc848887a71c9c497800d0016002416a892304f200a401582ad0656236c15783672156249c3a480b718360aec421885d02fe0f4a60dc727125e0034005800905aa248c13c802900560ab41578367205e1d948558927005a1c7c388825d115a430c47287b107aa216c5ac877f128e1b6460d507f8e92210c15f502fa0fe1c244938747129e0024006800b05aa248c13c802900560ab419488bf0656) (ReplayFast.packedGroup 6 0x43e618682aaa1ef0dbc4f050f58d561bf2879c3a9155143c618e8768a1df0e6c134835ca1db077c16d50eb802e02ba872c25d127e3d8e7b18344a1c708843694ef5855a0aa40ad8ef4a1af09a415490d1872e0e6403050cf84d618fc15682a90cf219ec0ad84f11deb091c0304ab38d22262c31d86790cf63bd4135826d0d3e2acc2218a24a19b09d413b88e6a1971abc5a050c78efa1e0436f837918ad4316194832b008532fe2be8cbea18718fc33e460f8a5e183c09385cea18314bc29688e6a15313cc0af8060a12b1ce43d78968a11f2aa41d68794a107117c345506f8f7e2dfc8338b618c2e2d825cbc7c1172d419e4bd8011001e004c473506382e6035282bc2b913e940de136864104d6258413382691cce139c20b841d0d1e07745a286fc87a716441e95033804a008c32f50298d121a1c22f81db006922262598889102534560478d14a04f25d40088013001e236a812c17d0bde18b280ac72d05ae0b6c0b880d6a01f12bc81384aaa017022405850098e1a403a7f7c9fd141e1eec75b4fa9893a30927aec775114d3d16028804f07860f241d74f33855a02246e14f1f872a0f0c4bd8db10fad2c168548796905f06dc399882e8a471014291400980122c12787c00920493c2e0048fee973300245cc4f09801240a2776c0091dd93bd6004900a970300245c04ee18012405274ec0091e65304e0048c129d27002477a4e7180123a4a6f0c0091bc1019e00480668063002401849678012259a034c00900d100ce00480329cbf002472f4035801200d24b0c00912c139b60048e709b8700246e14c178012305a5abc00916ad2b160048ac4958f002456340618012018255fc009157d2aa60048aa8958700245614e538dce2632673c6b11315155e39685d30aae17525c3c41d0aae018c032872d0e5611ac30c85d3170e0d6c6734dc98f8a1e7a66ec73320ae4232665c7dd1f652f1627184c8969b08e481b423f847e093a559c0090e5600cc01a8ab2965705440964abb846e088a559c6910d16235a4a7c92b11c1250e0ac8186926f054c097492f85d21d1c12a8dc90ea924ae0048033006a1b8c46b492384d2399a48dc2ab055e0ca40e646e38c821a3a16ac37f0f0d0a9e21d8433156509e60d981ab1569016628c8543036a00a4219828d050e1c8c12d90850cba1f3c11887ea80af0c541dd8e28805306bc12c828c803b02dc074400d970a150a005c09f00b1002600e800d001600243d787bb11ca015c477401d803a00340058009005209e42c688e284f300a400e82d5001a002c004858f0aee246c00d831f21ad00a6006800b001223da013cbc5160d0076004800d00161b8c4a182d5004e007448d831111ba0c6c45f81b5063e238c8418936803b009c16a801d12460c344978029218624ac1539083001a002c004831311c61b8c4a1830f117e1a6c015cbb10eb500a600e892304f200a401590c10012002c00688e52106009c16a801d12460c4c47186e312860c3c45f869b0eb623ac5ac87330db241bc3c3493b8efe1c6c32e49378d361d6c48fcfa911e120be80483851b950076004800d0016007447b417b82d6035a077c697202d007637189430e82009c84182d5001a002c004809f003a23bc18c831511c622fc34d81b50eb623ac5f78b43056a30dc14682870e461c9412b865d0a8208c43bd8cca803b027c3718943210600340058009003a24cc41c82b5174a23ac0bd882f117d01663a0869d08722d3402c401d813e1b8c4a1908301de06d400e8829105f1b8c4a181b5210601b634b81e8803b1b8c4a18741003a2d0c15a828d050e1c941be8543087601b2077c02721060b54006800b0012247c18e88e302f623ac4798beb01dd05ee006800b00120b54013831d11c6420c37190db128503be04f86e312861d0400e8b43056a03bc1468ef9035e05ec21d84390fd21f8c01f8b2a82f72d0c5f786e312861d042a18f1f0e421a4c32d40ef813e1b8c4a1801d0e4a150c21d8439086620bc3f08c57007e05ec077493386f606dc143451d88e215ca26ec1b303d10a9e1b4892304f200a401590c080db10cc4178c56805b034c16f4027805a0b541e1800d0016002401382a709ba238c86788e9167209e416c80b50f4a05cc0368fff0c2224ec45487452191137600582d504f20f0c16b905b0d5a077a153c00d0012002c13c802d05aa0f0c866405785aa01561e18b9a804f00b484186e312860b540148027001a002c004893300aa1a4402b88e30e661d6c47588e916862ce449b843909ba24ec3a28cad0b4e0a9c2f6891b11ca042c785903289bb24cc49b908300aa1a44006800b0012015c471875b11d600b416a894f1e8a2aea153c6e3128610e4841875b11d62d0c5f78733005a0034005801d00120a9c472906711ba027c1e9853f0a8613742f787210a3a2c0a55dc00d0012002c46d82d507860a9c5cd88e4854f2d645a186e3128609e4014800d0016002401585ed212a3c3c153809f11b9253e02b82d504f2253c16c80cb0b59253e847802c80af0154499802d21060034005800911ee1b8c4a1800b0012003472988dd0e8210e486888bf036a015c4a788c911962d445ad853d0bae17b447287c31eba1e524a7c6e3128610e434880591dde028404d86dd1e1101660da8ee10e462c0a02ac05900aa253a02bc6e312861a740058009001a))) (q (q (ReplayFast.packedGroup 6 0x263c5d3897f1ad625dc357912d0dfa151c4c6518f8e7210e42f68d408a8f34ec028806500a61b3c36686890d0e10740eb8c1508de215c26485270256151a896cc51131e1a545d3897f1ad625dc357864d1b3e34ec3de87950ece1e7c3ce86870c0a157c8968984884b1b5c36c8991084a26326b5c7bb060600e40f68ba510be3eca5d3cc51131e34941df8d6b12fa1b645d389909ad731444c78b9712ee348c4bd91830f821a543268d9f00e601c41df897d174e264439c87af0ee635ac8c78979064a10041b3877f120e21f44be8ba70c9a014402986fd0a1a1a542cc8d3b0072121c229868f233b26348cdcc150d9d35ae46a8838974f31444c78d2312f6460c34a864d1b3e018c0328b13172e3d644bb8741007206d45d3918e98a31a543da8c51233625fc61f87bf1ad623a4556879f07860efc4bd897d0e8e36e28cdcc510f6a1a543268d9f02fe0c1c6b588f50fba466c36b8b04a3371ed42868695060e466a628c7b50e9a143434a859918a225fc3e2817f060e35ac47988bd194a18ba628c64d0e9a11e462886c313221b643da850d0d2a166406f919d12f6460c8cc8bd6a33b34ec03181d907862da434791490f4a02342b480d698a3264436c87b50a1a1a54628919b9ad6466647891979aca1c1a78fc64d1b3e018c03287bf0f3e0d043ca8f1f1eb1465636b86d9084a26428c9c01908dd46463d387af0f2226428c7c1b512b636644c883670f7e1e528c6c06300ca099c1378f5912aa25f28c4c3c3185531268c4898f189246244c787b50b36461c47488f516721f748ac845f23162cbc05a82df07863ec44bf518b9a76119422f8985165e1d146989184a31334ec3568688a30f166c3da90daa30b114c23285531309460e17682f105ea25fc4bb8b97131d46063a48747130a33c44c7517f80e601c418a83bb07ed0e2e26d838aa2fb069c5fb46598d3a00e4181817f0a1a18bc45c88bb01ca21f46b281ef1de21964641517b84620f728bcc58d13053f3605a80cb1f9a25d28bbc2f921c145d61339004988b1d543a985750b0231128b9c65d06ce069c1545171832607328b7c6dd18ad45b639f89829fe31ccc7f8516b8e5e45a6297852d10ad459e039806f0432064c10b51658432085c0c981d0a2c7107423851618a561cba8afc6af03c6083a624cc4918a1457636b8ae8a2b7088c36751599a761a3a8abc07300de018c032875317a61a4434c86a505c2262c4c48977186208644bd81c705d23d628aac5191ab5454e39d838322a317dc3c045f58e7617d421a853ca29f01c4037804f021e043404180b29d1f0b6474782dca29b16c43be84b12155452e3538768a2930c546ea4d1980e601bc34886a11a312b8e2978ae2a28f14bc29680af10ae45160e082aea28700e418181ee9a9f1b643498d4ea28310a433b4bb78efa10a45db513f8bc63e7a89ecd3b131a172c2638d7aa2771dcc1b7877ea2731cb42959137815e0aba89ac97505c20c04184897912ee071c6385133898e172a898c2230da92a163558a8485270a7c149867b15fe44be20c872ea25b15d469d806300ca1abc655868712f635cc22985551eb144ae08291298d1e1a1c0ff86c2a24f108c264852f10ad340e04f897498ef0e6c63b4c4585de31141838d031309449634c843915dd448e0658104a2430ab40418dc2a23f146c75c4421884211c288ec42108ed446e0548104a2331b5c5d18796a22f0b7c0ff82d895df1ccc3a98aef0cc144560958362a227224c5f285410e2e2992888c72b062a0b626a0c6d91a82196a7e7c6050c0e3f3a887cd7907ad442e20d844ea0e71ef44c84fcf8b96261a6c1c12b0ba535460f182129a832b7c484877c98a701cc0388c529a77360c4c5465787fe0efc1db429780ca018c2a482b322160a5c4bf83231eb2095439b865712ee0b843a28cb595623b8a14bc65712ee1a842a482b322160a5c170858100550a5e32b89770d421d342a482b32216195c1e883370b020d9c170875b11d623c44748b431aca2ce414b897d04d232d469d89911a82260c39885810a92442c170874500e201bc03180650a3217b47738097020e02d406e85512192023c04586050b9e261a69dcd511a750a5e2a482b322160b843a6865707a20cdc2c0875b11d22ab44788d6511d62d0c1b3874500e201bc12e836f0576264405a8107012e0a5c4c18d3b0a321cd42eb8ee6996b152488582e10e9a0f4419b85810eb623c46b288eb16860d9c1348cb50f8a34ee2c0807500de014c3cb86d71906260425684af08be113c21486390cea35ec4c182af0a2e1cd47e74cb584d2367c31c8d410e5e34ec3c48cb5054619e232bc06500c61524159910b064e3d64196897f0e8a0b843dc86570e6e41cc3aa510d95621d52884c37f0516025c852465780ca018c2a482b322160c9c7ac825505c201c40379109016a041c04b89830e6e15ec4a588eb16860ad46b8828d0852195c0d38c191311442e038806f00c6440a884c74500ea01bc031806505c20c9c7ac87370d3e2604256898308a615ec28c90651295441e039806f03b20c6c10b510580e201bc0318065021a041c193831b012e3d644bd825506fe424a6b8c07100de14642a18097013e35c2881c10f021a020c06e51018cc21c8c14650ff895a407c25750fd88ee108420e86cc9bbb01cc0388ddca1f70eec87c814f1549) (ReplayFast.packedGroup 6 0xffc3b9836707861dfc4bd89070e8e2f7215ed1790f561b644bf82bd12ee0c143ad86f911d61c4c5ac88229063149c59d46f98f5645b436c88eb16b244ec4be88e9155a0af44bb830510461c7c69c82b912f50af63d586d922da02644ba832722f20af4177897b04ce20c44758b5910461c4c38d917d0df120c68b6809912ea1d4c3a2898b130a076406582da857b45e43d5875b0f561b6447588e917de2d6455688230e260af2411d16d18f21df215ec09912ea0c9c3d586d922da01c4037871b0e3a1c7c32e81a70df225ec15e80b5021a04142ba80971ff6260a37ccc7d131502964c887ab0db245b404c897500c624540328f5918c21be44bf837f104625dc41888eb11d22fbc5ac82b5155a24ec54e82d5034e06dc389871f0bda17c42f987d305161fdc0528079057625ec4c5831b18f920c68b687ab104625dc04c89750eb631145e185750e261d1c4c28a832209208e1bf81b5202e241c49d8a9d15be1c4c47887548df301940318f5918c226443d5916d013225d432b832d062e25dc4bd86f90e8e3faa32bc07300e20144027865708011be615a8b5917de1b648b681b512b6232c49d4653931e1be44c088810ca625dc4c1806500c63d643da8c610b1a436c3ccc8f1174a3e62329c881013225d466a832d063625ec4c1916d00ca018c7ac8c610f6a1d1c3aa88eb056a09544bf8d490ef2014402789150b1a3be4411879906ce0ebc497828b067e06dc0d7809b156a0a9c36d865318ae3b6c6ad88a70bb220c2411c25522da1ed43a3875511d60ad477c8b4311d21b5c55a828b06d2208a55ac58d17de1d1c8b68915013614ec48f843b08660a9c4978bf706f63f7a48fcb4317de247a29dc09b22da24542f5853b0cbe196c0db81af0c6a2ad2411cef90b1a45b448a802912660a3478d85eb0bb21fbc62b882320c13356032806311023d6463087b51a9245b46738cd519e934060ea82d699ab02644ba804f229e02cc07a808719aa0b6a67ac09700ca018c7ac897b0e8e09543aa88eb056a3cd41454ce780ca018c4408f5918c21ed404c897500e201bc448810f016a15d42d090db1306261447487451672329477e4af38116173a440c7b51a9245b404c89751a7601c403180650a8e1e544bf8367073622044bb832722f2260c6738af312f6099c3978cf511220ab405a80cb037626148b48745130e1d4c66490c899eb145c039806f00c6019404b82a518fe083c3a981d511d645a45a18eb9130d339e04c897522f20c9c4be87b500e601bc86d88e9155a2ce467a82a519ce086267ac071013225d44c19179064e01bc03180651122043c05a85a1130a1d1477e90c90c0a261c4648c8912f52326133913d055a06ec8b448818f6a0c145d891790eb51be64c787b51a9214342cb87910f2a1b5c1b386f912ee22044bc854712fe0c143838b3d21b522063da916d18c206d486d88eb17de0ad480846f9931e260c02880530c9a35243c886f90dae165c28687b522da34ec21c8cf512f2151c4bf8d0111922b7c44088f109061d6c3a98453131631fc37181f70d0d340604c89751a921e4436b8cf512f20c9c3ca80631e26069c4c5879f18fa35ca67ac4390b2e14343da8c6121b623ac4788bef16862f3c2448439013224546238eef07a618dc31a803b0136340204cc0991315312669d872f1b02312489e8d1f12fd31e62f6898298a30e3c6294c498f6605fc134826712fa25ec3b9836f05da443c3bf4c1b883e11da465c97d114b0d9c62948499a5a1da2341c01519e9151e3df83408233261428c845300c601944c284770a9a107c20e8fce8133037c2a389811306163c08c89791092263c45286b112ee0c248c388e9155a2ce404c8991119611943418c51130a3124392871912f602dc8c248cb9a761a3c4658c1a98a321244c785471302229435889770612461c4748aad08ca1a0c4c28c490e8a31e260dcd3b00ea01bc34784a70b5631444c640999092263c2a38981114a1ac44bb8309230e23ac5ac8b4317de1ed434889830b1e1cfc48a85ed0db2306c3be843b08661c4c38d871d17ee0264773809d04f131464c78f1f18a20cec6b5c1dd002a067467ac1931b8531460ed8267159e30e6295852910ad306e39f85ed0db2247e709853c91971934029844f0766006420c898d19ea0772452c8490a8e260406f864d18a121264c18547130233c44c285190d5a04644bc858f1a761a1c46588a512f6460405b918510ce460c4238849057922963568d3b0d0e117c63986890c9a01440278d2303b640a418981cd12b21da415480891dc21ef41da48498e321ab469d8687130633c44c285190b1e25ec05b9185114a212415f48cb884a260c2a3898119e2261428c811912f21ab42c7873f19562e5c194897b12fe1da48c09183016e1eec3de91851322227445285ed16b2212460d877c8233260c2c78547130234ec48f898f19e21ab44c286870a3204644bb8cab12f646048c180b704aa0af466f91848233263469d85471302247c4c786ad0d0e114c6788985232a260c39f82fd036a1a5c61c8d6b0e461974465811903d135ae28c809f0b1e0a345a488330bda2ce44c8903d0a99247e2a3898101be19343a6830118a21a443588977036a247c8c34c519a7601d403780530d0e2a2422f85ab089e12ba5d3c7bf079d151e3268d9f00a2014c23c869518a2)) (q (ReplayFast.packedGroup 6 0xd2c69d872f0f2a02644ba807100de018c3b581050b46023c06e8f450f3d1be6052809912ea0ccc4244425869602941e98d81013225d41958b731262151c4c186910b4a25fc4c08425055a069c7898bef0ca723446414425814a02644ba89310b4a26042868983087236042a3897f0f7615d45b98691069634ec397851707a645b404b8543232e22521e9c42501490d2e1a5826b07a61be414e865303ba31cc134898d1316300420e8e668df302644ba80a506960cac13683d300e201bc0318105021e14ee2d180dc86970f4c4bd80a51b0245b404c897500c601947ac853b0f7a1e443ca86d706ce0d2c4bf8331072a260c8a7876912fa1694348898108721be442489768df30b940da8eef167e36621a5c53b014a36043de879500a2013c1e8834b075d14ee05289910df21f044bf86d90a751be64c880a5013225d436c853b12fe0cc432b453b80ca018c7ac83d312f6094c8b6864d00a20b8c3d9837f0a7625f413a81d10ca625dc0da828910721bfc56f89070d2e24ea329c0a5013225d4039806f0666457c10c453b86fe1ecc1e9897b05c6094c052916d013225d4039806f2276241c37f8955051225dc0d383330432083c357819d03c50f4e0528d8122da02644ba864d00e601bc0318051009e0194691831f04ce09bc138827312fe3d644be83af03a20f4c168820f12ee463437f89070a761e544c190b7132114ee05287bd21a626421e9c09912ea01c4037804f01660412052c09912ea193469d807100de013c4c783d30e8e1d144bd898b130a032c052872d165e099c1398f2508d602cc89540a5813225d44c783d30e8e25ec8bc80a5198a1e9c03180650a760b84188831b0eb63d643cc89768a7702644ba898f07a61d1c4bd8745130a032c4c5864d1a7601c4037810d05b626342d081d90d861a1c2ad8ace87a721544bd86f9131e33148b680a50ca61efc4bf87a7188a23a459c809912ea34ec038806f00c601944648105021e02d40658575131a2614864898707a61cbc5978b2d098e155a1e9c06300ca02644ba86f900e201bc464810f0aea263c662916d014a194c3df897f0f4e31144748b39020a02d442a897b01962614864898707a63d6417d88f50fba23ac5a18d49122a145c8b485511306063459d80a1013614ec36b86db0dba2c143f5861d217d14ee032806307a63d64050809912ea1be4038806f021e15d442a897b020a032c4c280b5131e33148b680a50ca61efc4bf87a7188a23a459c855311d62d0c5f789150a76247c7468cdd0cb92cee04c897510aa25ec03886f900de232408280cb130a263c662916d014a194c3df897f0f4e31144748b39021e15d405a85170aa2018c032898307a63d6417d88f50fba23c46b288eb1686352464d861d0c36376c58248c9814a194c3df897f131e019403183d31eb20bec42a897b198a45b43d38c4511d60ad469d8097119232cc3974ab58b024322464c25304de330414543d390aa25ec37c898f198a45b405286530f7e25fc3d38c4511d22ce44758b43013225d469d806300a201948bc82670e5e145c1e9878b0736232415680971306150c2a08429087217644c089870a4e261455a919d05b52ad603a806f016a03d4651855291930f4c329885512f634ec133872f0a2e02644ba898f22f21be4662916d014a1efc4bf87a7188a23a459c864d1a9201d4038806f00c6019402982a5020a043c05a80cb130a43242a98551130e114c30291690a5a23242d38193089e12a48ac86bc87a7194c42a897b1a76099c3978517131e45e437c8cc522da02943df897f0f4e31144748b3911d62d0c5f78d4900c601941558797012e1b5c4c1854107a617644c0898b130e45a40ed82db0d1e02d48c54a83832a073242ac0a50ca61efc4bf898f05de1be4662916d0f4e31144748aad11d62fbc42a897d0572428c1298a8312f2069c1cd82a89507194c6a48cc522da1c8c12a865d18ee25e24adc39b0f2d215605286530f7e25fc4c782ef198a45b43d390bb18891be64c78cc522da029432987bf12fe1e9c62288e9155a23ac15a82e10df225f442a8db912f521568b6809912ea018c032831106363d644aa89768df30b844c78cc522da029432987bf12fe1e9c62288f1174a02644ba806300ca1be44bd831106363d647cc89768df30cfc170898f198a45b405286530f7e25fc3d38c4511e235946a4809912ea1be44bc8327073625dc3cb86d70e0e142c42a48cb807a07b242ac0a50ca61efc4bf88f50fba23c45d28779198a1e9c48a83d5210e1374411c85507191be632980a50f7e0954170898f198a45b44bf87a715623112329c0a50f4e263c04c897500c601944c886d90f8a194c7ac86f905c20cb418b897712f61d1c825871b18f2344a37cc0a50f8a264436c87a7131e45b404c897500e601c437c83bf07ee0d9c440882311d62d6463c878691031d1c3a2897b1dba2612411ccc5014a1e9c4c78cf913051be603280630ca63d6405287c513221b643d3898f22da01cc0388051009e25f41db877306ea0fdc3bf83c3120e25ec5f287471bf1194e05287c513221e9c4c7916d013225d48bc83230ca61be44be877318f2353a37cc3bf1bb9194e04c89750e8e1d144bd898501962ffa15ec2210d9d02964c78693131e45b404c897500e601c432989910db21eac0529179057a3144191897d0802) (q (ReplayFast.packedGroup 6 0x25d404b8429167e1cbc03280631eb2260c39d877900a2013c8b4852f170e0d6c69183c90772384416b4b878132262469d807100de018c198831f12fe25ec06e837f04aa041c1448765034e19ea59fc9850132262469d807100de018c0328987219202d4082810706661d947688b3b9aaa1cba597c06500c63d6414789830e7617b469d8a951a62312a54ac54910861bfc167898f00ca018c7ac89830e7601c403789751a12168c12a914f066244244bf4979859e263c03280631eb20a3c4c1873b0bda34ec3b9837504ae1e1448388930dfe210c1458097013e2a545838d3112f12c1e4ba807100de15d42bb81071a7a342254ac71712f2162c2bb8981130a33c44c549798e76095c1ba828b01362c1c0d38efb0bda02644c48d3b122a14f4214867b0d661ad44c08977107317d42158f06859f01940318f5913061cec2f68099131234ec3d5858d059e25f43b98839205e241c38b88930dfe2f9429e8b070eb610a40d386910cf50b3e4c1858d0f5601940318f590e7617b404c89891a760b3c3be890711262f945eb8bd312961d6c4bd8717130a1a44625853d131625d421483c9220e032c6e78ed0859f1eac14789830e7617b404c898900c6019438987711e7226344c388eb16b20b443c3897f06ce0efc1ae822122d2038a147c9830e7617b4029804f0ef2180c69d806300ca1cb4147898f0f56163454a8f59059e25f413a827704de215c4bd874705d22f5c47588e916862d6459c877d11361c744c3853d131a131c2e58429084e18345c38118859f0194031828f131e2a547ac897912ea260c2c687ab04a61cec2f687790132262469d8051009e0cfc3b9837510720edc48388930dfe2f94167902f15461d6c38b81a70d223cb429e42cf80ca018c7ac807300e201bc02782e105d20bec4bd897f04e60fdc05982cf02092a564c1858d0f561cec2f68099131201cc037826904ce25f44bd87730e8e1df44838be517a61d4c17082f30d2233dc4bb4979930616343d5873b0bda2cbc4bc826904ce25f44bd877305ea2a545eb4b2f930616343d582530e7617b4180809f165a25f4137897b0e8e2f5c77388eb0e3a3532596c77306ea424a147c25313061cec2f6806300ca0a3c00a8017010e09dc046826d04e625f47ac897b0ee60dd43c289070dfe2cb44ba809f05ce0a2a596c099131234ec038806f00a2041408383330eca16940e58afe851f02644c48ccd051d0ade3e0879c851f260c2f6873b056e09a44be87730f5e1df448687dd04ce25ec14789770a7625fc2abc32520b514ee1b7893e856f0a3c4c185ed0132262469d806300ca3d6463d82b712ea163c04f853b0cf610a476f8d3b051e31ec04c898912ee0adc4ba898300ca018c7ac853b0cf6094c39d8f9106ea25f413a826f10ae077420a8cbc8a77026466742b780ca018c7ac89830e7617b43bc853b12fe0b4448388930dfe0ada29dc04f016601cc038806f00a20cc4082835b059e09bc1db83f685a31ecc16a42b7809e02cc1478c7b00ca018c7ac897713061cec2f68099131234ec038806f05a20d6c198897f0f660b5415b81070b461d944c28fb50cf50ade4bd80b5056d0d6e02780b300e201bc031853a85a3037c03280631eb21cec2f6877901322624039807100de0144027891505662cbc18f826f1a12100c0828f9712fa0edc28c857719360b3c4c083751e7a02841fb85f51e0e0bdc4bf428f93061cec2f6804f01322624039807100de018c03286b5109224ec7ac80b310ae0d6c596897f065e2e5410c82170f4e069c3be89070dfe0a3c4ba82d10aad0a3e129873b013e33a414782e706ea25ec137897c965b019403188491eb202644c486b504a6260c39d87b306fe2a7448386ff165a0b841998f0112e92cb6129807300e201bc10c8217034e0a3c144809f05c625d44bd82d185a20412582c8490f820cbc32b4557809e2124059807100de018c199853ba29e14ec082435b80ca018c69d87710ee626344c3897d098e155c1ad86d4927702644c4807300de06f40ce8212909302644c486b500e601bc42448c9864e0ab242ac46f0d0d21260e38c6290731cf41ba877e8f33071c212c32105510f4e13b872e869708b40f440ef833a0772052c0e503d9026604c8975014a03bc19584250f7a26444c185ed0f8225fc326805100a61bf43d383d3069645b469d806300ca1e6456f89090efa426c3b88367131a1cbc4c382a90d9e06548b44799814a03bc21287bd13221e9c41c809912ea0cac3b68691130617b43e0897f07a60d2c8b6879911a22d643be909b0e3645ca3ccc0a5084a1ef44c887a7107202644ba832b0eda1a441e98c8b198d03be05284250f7a26444c185ed0f4e20e43e0897f07a645b404c897500c601947ac914f05aa0ccc48380ef12ed10962128991014a3604326805100a61bf48c8883900ca018c3cc8f5907a645b404c89751306453c2f682e106620ccc4bf897706fe0b540da86972026241a41cc3d3014a45b404c89750aea168c2d28983130a26042f685190d2a10e46c4853d0e36361a3ccc42513220f4c052916d013225d45b9893113061a442ba85a50bda260421c891f0df323446454425869634ec39784251966019403184251eb202946c0879506ce0f4c8b6809912ea1be44bb81b50d2e1e641708331202625fc42e87bb07a91e6621280a51b02) (ReplayFast.packedGroup 6 0x262469d805100a619e46388a950f161bea655c0150382370a651cd3b00c60194628862d0bb245ac4c34c7f86fe31f61718cfc98f3025c29f4c4984ea1cba4c6cc45131a312423c80530eba112263bcd3b18db311433c4bc78bae0b045e3898311d62d0c6e24b3d967a1d6a624cc4918c702644c48d3b18a531862ad876698a7311433b4c5180c601943028607130e45a489e4c49813226244c586ab189219c44c68099131234ec028806500a61b3c36688ff032a088c134912701c5313621184c8989302644c48d3b0cfa31164c68a958132262436b86e7152930c613783c905ad30066e5878097bb099c065831105b52e1e06583171d1d2cfe1338dc3224200548764a95851e2642167c3bf0f490a96147899100ca018c7ac88eb1686371421488d3054a25fc167828f132202644c489770d42320c4c08e530132262469d86770caf1aa44c542cf91d62d0c6e2842900ca018c7ac858d189a25d42a4874d013226247298099131234ec33b867d0d6e081c2d3914e854b23ac5a18dc5056a02644c487bf054a25f4167836716362632167c257085202644c48d3b1546069c729867c854b1efc1ca8c52851f260c39d85ed00c6019414782cf0cae0a944c28a95131e1eac59f89070efa226c3c38773130e0d9c4c6897d1a760efc1ae822122d52cfe3a28577013226244498be51b8a1d4c21486a113162d144bb4a95859e21244bb8b3f13021a8c54a4b3f8cae0b3c192809913121acc82d4b2f920e3d5c4854a958f5e260c15289850cae17b454a88b919c62c1630282b6952b1ebc16782a5130a195c19289830aee1464147873b0bda224c2a0809705560d9c3c388d591aa2422152c657059e02644c482a5131e212419289771c6a26043d78a95121235943518c8a854b195c167828f13061cec2f68099131234ec03a806f0f56163454a890711262f943c28b05012e150429f87170852455c3a989810d2212bc33d85a1054a44d2582c2e101322624038806f055a071c4bb830905e625d4891897a952b0a3c4c1873b1a76018c032889b1bea261a3c2c58d0f561d6c5eb8d1912f5195e16789830e7617b404c898900ea01bc4bf87b30cae1e14483889317ca2a544c7858d1e721d6c4a587170d22261429e898b08522d144bb86a518da260254ac785121a1f7448588bd12022194483889312fe1ecc167827b051e260c39d85ed0ef202644c48d3b00c601440278065152a0704582897b06262cbc4c285190aee150404b82ab076a0cfc3979169130e1dc430390250c5a3fb40bf807b01463acc08b4b2f9a762cba582c09913120b3c4c185ed0e760a3c4bf87b30f0a241c449890d0fba2a540e08d3b160a2614597cc390e5d2c1604c8989059e260c2f6873b051e25fc3d98785120e224c44f890d0fba2a540e0806300ca14642bb87490a82025c58282ab065625d405b90c9130e45a46244b058e9202644c481c11a7601c4037806300ca0a7c3979169130e181c8648cb91b252a56424897712fe34ec54a83670e5e2c14156832b120a25d2582c517130602644c4804f012e0a840448541015e162c7cb8980952b34ec02782a9055e0cac05780890e5d1e1632b897f0f660b3c14789830e7617b40278099131234ec03180650efa226c3c387130e3a261c1b38a950f0a263c19591470e5d1e161b387b30e7617b404c89891a76163477380970f0a0aba54ac099131234ec54a465792fe1ecc167828f13061cec2f68099131234ec031806505c2195c44d8787130e0d9c54ac2a90f0b07048b5465785c225fc04c898900e601bc4838be50cae263c1828977038e31fc10c86911889195e48588bd120e224c170897f0132262469d806300ca21244bb830305d625d468485771936025c7cb82ad130207043979169130e181c67242cf80c601947ac82cf0f0a195c3c2806500c63d643bc8d2312f60b9458289768f0b1e14170806500c63d644c1873b0bda01d4038806f131e1eac2c682ff06020ba417d897712ea25ec4bf914f152a2cbc4838893113e2f948ab89810b42261428c908d1b8a025c21481051b2e12a2597c2fb12fe1eac4c1873b0bda346c3c3897d06ce315254ac983131e16343d5873b0bda02644c486910d6e1d4c2d388eb01962d645df8d1b12f925e604c898900e601bc4bc478580ca018c7ac8099131201cc0378785131e0bfc17482fb12ee25ec4bf898b12f31aac618478580ca018c7ac878512ea0be4173897f114b348c4bd478580ca018c7ac88a50caf25fc17b82e312ee25ec655898a859f01940318f5913061cec2f6809913120b3c4c7897912fa195c54a87130e2e1c6462589750f0a241c37f88a512fe0dfc14481a7165e453c18f897b0e9226144c586a719e23ca2597c7170132262469d85750a7a10a4666867a914b0cc48a78c870b4626123c2c9830e7617b4168877d0f0a25fc3d388a4952b0b3c4c7897912fa195c03280631eb2260c39d85ed165e15d42c7857712ea26148a78a950662241c168897e8caf01940318f5913061cec2f687791132224c5ad890705a225fc6918b050f8225ec4bb8c530cae09541b383311f2225d2597c2cf131e01940318f59051e260c39d85ed0ef234ec597890705a225fc3e0872f0cae145c1988c4b12e92cbe4bc897d059e263c03280631eb20a3c4c1873b0bda34ec37f889f165e26146268c9b1b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc44ba8099131226344c089830d661f0c440836707be1e843b386050b3e309c4c2488180a6263c4bf87c31b021e523c2c3950f290d6e3c28099131226344c08053131e1acc4bf888106b643544c8435b80ca018c1608f5912f6095404c8989131a260471a898513061d0c3598d3b00a20a3c65186d7113219e45ad81a7039633a400a835b12e922064bf80531a46263a3c2c053131e25fc1978d23172e1f22029c9830f0a25dc4bf8053132230fc4bf878512ee1ed42c6806500c60b047ac873712f225ec08cc74720f1014e2c68099131226344c086b700ca018c1608f590e6e01cc038806f051e17b436b8a9511d623a45a18b59056a2ab4029811912f609544408975065a08640d3828d012e22443a38d3c9103019403182c11eb202644c4809f19d214fc0d384290cfd1f2604c8989131a260435b807300de085c8b381e28233019403182c11eb21eac68d897d013226244c689810d6e1cdc039806f062a45fc10c8367034e3002029c5ed00ca018c1608f590f562a544758b591a3625f44748b391686014c02787790c06163404c8989131a260435b873700ea01cc03782e105d20c0462a821712f625d41b381d9229e22043c085a10e3a04643e4853c952b163404c8989131a260435b806500c60b047ac807300de2a5417082e919ad2a563d58bd712f625e64bc898a8f0b32f43c288491321245615a8b4300ca018c1608f5921ba33a2424c28f0dae260c2f6858d0f56019403182c11eb2079439b8099131234ec02886790cee31ec0e58429032621244758b431a6214f2424c06500c60b047ac82ff0e6e2ef465989848f0b32f44bf806500c60b047ac82ff188a02644c48d3b0cee260c2c68bc7164d186e15a8b4300ca018c1608f59122a150c29f87250bd617bc63a828c85830b0430d898f109225dc3c2830512fd1e1604c89890f0a070465e8a948f0b2c4c30d898f058221244bb82f312f6099c170898d130202644c488570886318c35481df0f092c4e30d898f058221244bb830912ea0bcc4bd82e100e201bc061911a952b186c4c782c1109225dc179897b04ce0b8404c89891a76014402982a90cf20e9454a86fa90930b04170898d130202644c4807300de071c35b82188c37262c04c8989131a260416082e1109225dc35989570ed225d418187c112fd0b066608099131226344c08d3b0c3625fc1608b130d660c944c189911c6a26146438ca30a32223c59c8c510a9a381404c8989131a2604160861b12fe0c9471a8985162626443598ca3111e2ce464389831982314477e80b51a760a3c36b8679038219dc28c884900ea01bc032901f03be12b42d2897519723242628c099131226344c082c10d6634ec30d897f1626264414786d70cf207041928e35130a360462842c1813226244c689810cae0b0261cc30d0f0b0f0c16b42c1931e0b0430d897f013226244c689811a7601d4039807100de01440298785095e19dc54a86fb074a1efc2d5832308011e1616089850c3625fc6608983178e151c4c88ca3170a1e125e3c9830e6a2f1a160c099131226344c08d3b18e2110c639872f013226242a482c10c3625fc69d805100a630e40e08679152a151c37d4c71931a260469d807500de31c2659c98b131a260469d8b169953025c1554c53931a26048c0898a8c3702644c4898d1302195c6298985131a260469d807500de186c638c4af0952156c22e8d7a8c37186c4bd8c71131e1d1c62989850f7233044c68981013226242148443130631cc39a875711d62d0c6608d3b00c601943978df50a2e316c4c34c53930632f404c89891a76314c638898f0f72186c4bd874719821cd43ab88e9155a23ac5a185191952264404c8989131a260469d806300ca10a42218dc50a8631cc2ec8097130e1cbc8b481c1055e0e6c6dc897c9953186c4bd8c71131e1d1c3dc8cc1013226244c6898117a623ac5a18657194732cc4c14c718c3625ec6608099131226344c08d810d66260c66289850a32328c7cb876912ea31c466381c1132231446548cb299472614195897502fe02644c4898d1302260c3598d81198234ec6638991051e1ecc65986d7168619e445b81c1052a328a663c9830a3236044bd8cc100c61eec3de879506ce35cc3d0860510b133164c68d0e998326344c08099131245e44c789830aee163c4c28975065638d230dc98d130202644c4861b0aea45e44c783131225186e04c8989131a260432b861a997b02644c4898d0cae260230dc2670c3626144c689811a76262c232872f192a30e230dccbd131e260c39a87b9177a23cc45e88e9167223c46b288eb168614643a2854904ce02644c4898d130234ec03a806f198a3304188830f12ea16ac4bb817f095e12b4651842908a6070429e854d0cf2186c36b86a10e0d33064c1898f0e6a1ee45de88eb168633144748b390a321d144c689810132262403a807100de330466381c118a215347f28453016a12a47e88104998f02644c48d3b0cf63f441564cc58132262469d85d71aea3714214872f0cf607048b44cc1931e260c39a87b9177a23cc45e8549131a260404c898900ea01bc4ba85ab195605fc2578ca3178f10a45e34cbd84ce02644c4898d13023604359831313061da471a8f970f4e26144ba817f1956328c45c889320e632ce04c89891a760a3c39d85ed0dae45046e24c718132) (ReplayFast.packedGroup 6 0x1dcc6354c538e72314a628c7af18a1304617e8c10987f146c61f4c0186023002583c74322ed2a7e12a8b06950f1a9c543498b85ce262a386c273153d1806027814f00c117f62fe805d0c01103e386840e8e031c0488c46518e7e1942635c7af1f7d21662c1885898c71d048804c558e723502629c7a91a9d2fde3998bf698a31a548c74c118d3a304213cc02304f1312e3b9902e854f008c1534ac18e622b02622c74320d530fe12b9002984f15f47db4c018e863fa25a4c74316912f6e39a8ee697af1d0c78c491f8e7e247a5e3c59122492ef612b9080969b1d04809483d8e6620f2589c2ff20952b263a18ac8960f0b9c6134abb8f6631aa54ac7431e4d2a1e7b08f2893231eac7bc49718e9225c24b4c74112d1263e39b8dca8a771ec429d42d18e7a0b424c6c74319d1262e3a48d8e93131d1c71e498785f23c024c2c73d1f7124be39b892e85ab1cf416a49838e72426a4c0c2f7214125fe3b98fbc92fb1a5c7e5497b8ee63eea4bcc741200d25de3a18c4a92eb1dd47b34955881a3a124a5c4111d2924ee3948e6c922b15ec84648a58e762f6a42bc735129500a63a0802890931d147f248338e863cf23e4c74112a9195e32490e28c3709bc806456789fa458a1e3c1a116990d6e0ca8aba8673022c7fc42c18c823fda152c04f0022003c00988d6852f36244f2428f809e0044007801311dd05ee35680db980a01ba04cc6af181501d63588c0a80e7022c0bd40718d9a297a037c04f001e004c008896080cb27140ec8a5a80c70c7c18d89bb0e8a2712029cdb5009f26344c080991312195c0274051839619f2027c05300ca018c1608f5900e6013c17d82f9131e22944ba404f809e263c14789910f7a014c1478991009e263c3dd806500c60b047ac898300e622944ba809f1b02036c3b48795063a0d9c4bb8287056a0a5a027c98300a61ee4032806305823d6439b80db00e601c4037858d054a014412987250e32095c3ab897d11d623c447488f3056a2e9459c8beb009e0a1c04b809f12ea0ce44c2807506b6041418d89770d4207a21adcd3b00c6019405a80fd2192261c618872f032645a203ac98d130201d4038806f1b3612b219cc05300ca018c1608f59131a2604038806f1f9a168408340518b1a014c3dc806500c60b047ac873701b601cc4c689811a76013c14482b511d62f0c3ad89850d42262c5438976809f0ce4039805300ca018c1608f5906d225f41378d3b051e2644397836701322624028804f22d235d41e38f5f04490ce6032806305823d64029807306d225f41378367054a065480642a5813231dc4c4429790b6241206dcd3b013220cc4c44073851e2644029806500c60b047ac898d130202644c48d3b12f6314c171825506b6263c39b87b901b615d43ab88eb16860ad44c180730b42261414b84291b8a175c636806500c60b047ac80991312069c33a8c9f15450a5e032806305823d644bd805305c60d6c4c787370f72314c06d85750eae23a44c68981130601cc2d089850a3223d43ee8b3917ca02644c48d3b00ea01bc33b84a90dae114c152854d0c3a0f6a039c05307a20b041ad833912ea01940318f5912f60b8c4c787370f72314c06d85750eae23ac15a82550132262469d807300de027c67481a70cf60864214861b12ed036e029835b131e1ee4032806305823d6439b897b05c6314c4c6898100ea01bc25784ad0852260c2c6875711d62d0c2b38465130a0a5c06d8d708acf0d6c04c8989131a260403a806f095e10a4424897b18a6014c032806305823d64171898f0e6e1ee44c1858d0eae23ac15a8443095a09541e8807300e2013c80f87c90672159c083809701660a3400a81a71aa1159e69d80c50ace215c49d872e9093014c032806305823d644bd82e3131e1cdc3dc8c53130616343ab88eb07a225dc19b861b229e340a1adc97b0132262469d835b1067069c636435b86b6014c04c8989051e26443dd806500c60b047ac898d1302260c3a1825505c634ec03a806f122a217442485d9130e20cc4ba809f02fe33a462f883b12fa2fac07480b7130a167c6fa84af04ee09d42218856906702644c4898d1066260248ac06500c60b047ac898d1302260c3a1825500a60b8c629807100de1bfc421828d19d2025c4ba85a5214921261ad80530f76019403182c11eb226344c089830e86095417188b9109225d404f817f122a2d2431688030a2e146430280e9130a02d47974849813226244c68981051e2644419c5a513161ef458e435b931a26044c1807500de15d42bb84ad19e62612147c05300ca018c1608f590132262469d828f0f661cf41bf86d70cf219dc4c181a7085217b41ad884912f6314c171825518fa20cc41d82b50dfe2ab45a888eb120e3ce43c0898f0e3a151429e8097160d212614786d7130634ec04c89890cf2069c1ad8975114a263c4248977220e262a452c98d130202644c48881863e3e5a1adc05300ca018c1608f5906fe1cf417c809f050e2d1c870405392fe014c4c7806500c60b047ac835b110225d417388a491030d6c1708099131226344c080531f2e263a1adc06500c60b047ac8099131226344c08053131e260c3a186b312fe34ec1ad8319066225ec4ba82550b1e027c4408991051e17b436b86790cee069c2148edf19d12206032806305823d64029898f12fe0d6c18c897b04aa)) (q (ReplayFast.packedGroup 6 0xc143a28a3f0e2e1c240c487b90b1a176408685410b422d0c51288eb1a8d17363a28a3f0622099c76783cd054a185451983c3142a032c5ee913d225a1c5c3848ed50ae615d42d084670ace289401987b903aa064c4e08047060a1a943ad88eb1686451c04b80ad0a8204b42eb85d90b9a29228a3c2b1020a055c0c4513d8622099c3a28015018602a45ff82db05b20f3489e8a3f21da14ac04a914703ea0ab289ec31104ce030c16d82d9079a014c05480150e9a076489e914f0e5245664ac901122af011c2d3810aa29f02a4061826706220b6c0ec801504ce334c4ac5147820a05340c4513d8a563a4c30a8572a25b1d143a6912ca26b17645c4853ca25b0c4413383c918620b6476780c7018628fc6ea81db00a600c4234864312c61e7c724861109fe44b41c7839b0f8944b6188861b181204bc02d80ad044a0ac43668671039944ae50689fb13ce28cc02b89b886c313cc3e1912707fa0fe40ac833100c208ec6f98360a24f09041265125865e0fe41fd824b02b20182891c317177d446e1e2879ea0cb15ec28c90651ea5446605682aaa213076416d51078bc616da882c3a307420182880c5cf0b96048c25f8060a15f1ee4183817f215d43ce39486d5121e3052873c52d0a5e235a871c58d146524c65b989310b4a1afa5b8c3d516e20a22870c31f063a010a86ec74713dd435e18782671de9434e869899b05de265a869c30705ea278a868c9a9060e285a42cca431356293450c89f30c0e1eec42c50cfa02a075401950c586ce0da46048a029d93176421c8ec91a4542fe0ec83c318561cac60550b78472089a715c2e121520b6c66a868f08d2006c06b8463143e1a2434884fd05ae0f0c5078c3113fa1e743d38e2b14861a9c6a28a3d148a1ce463b8c831bca44ea715ca0f05c20bec18289d3137606ec0d28e2b055a03cc10750a98e5609cc138806f0d1e11a400d50a58d5a4352850c7bb1f65426e0de867aa1271ba43538b8d0d12376c0cd86d4a11f06ec154508d8086129a840c7b7141d21464288344a0f31cb40df83ab055d41d6347868920e71aa4237506b91d641864278344a097076c0ea86c0a05f0e4c1c88060a0270dfc1ea50118d52036a806c797200f0e7c1ce8060a0071e543c8839f173137663948dd89ff7139c37e4ff98db2226a7fbc1db0d113fae39487a51fd314043474fe593760c145074c998e6632627efc23107a93f4611683d49f9f1ce439e89d69f9b0d641114b378b5e25cc59b4fcb94a21a6c4e04fbf94ae1a6c4e34fbd8bb22932027c04f21e53eee02790a89f73013c8624ef5809e3bd27dbc04f21ad3ed602790ce8013013c0044f0f809e3c3a5ccc04f17313c260278f089ddb013c7764b81809e2e0274ec04f1d39304e0278c129d27013c7494e71809e39c26f0c04f1bc100460278010801f013c0074013809e004a73ac04f1ce92f8e0278be2982f013c60b4b57809e2d5a562c04f1589010e0278042808b013c0224061809e018255fc04f157d2aa60278aa89587013c5614f9184620e2249bc36306ba05b449b4f798e662a8c1468661028a136c3f54f6788c61a327abc04f00a6003c0098011006a1a3256dc31b15b53d4e2bd8afa9ea30d947a6c151025d3d1618d8ece9e7b18f431f88e29e6b013c7878793048a0aba797c04f00263d32794c7cb0fd209644c04f27809e071c80c867b09e23bd25ecc59117b13c7e17787b10e621d1c85d87549e3714ac06a4f19809e4342785c15f07693c1e123824505613c066bc913a9df702b41918e429df3013c35684a9094a16940214ee7809e1e7c3ce8b7f02ea3d4a770c04f15521b3a76fc56b0ae6168406a4eb3809e0e7c1ce834f00c22b1425f85d09d5b013c0098f509d2b0f341524e8d8f8a1e72742c5270baa20c42e58cf382a633ca736c08301a9385e0ba8e169ca71c6c389870b0f6a32663498c989c7b013c008800f002622b2709c6cd1c261b4271cc6cd0c822922709c6490445381603c82ba9bf3013c2fc85fb1e1e3bb26eec04f211e1e426edc4fd083a13226e5c019098608926dac6af0d112c5e3588b169b3f005c06b4cf382d633ca6ccc1751b31366e35486889b3305b42e74d9782460d8a6c9c1db00d1363e17a89c89b0f3ab40514d819906273a284c3cd1eb110de2848437090535ee02085aa9aeb41ec2db4d73878a3d626b8c51904ba41d26b1cb850eb1033e06780669aa314642bc8d889a9f03040334d4d8102045a6a4c1d704293506121835c9a77272c12e89c89a5b13942654d238aee181c3144d1f8a323466821877c9a1f28040da89b29a1338e44d84d0382e20f3a67ec5d50b96054c0964cf780b6180a67ac6d9140133ce045812c99e327344e48995139633a61768aba99cf1a5421c858b1ac533560278cd499bb05c43d24cd7999e28ca66ac00f1999333e4ec8a15160e269a666c04f1e15331e66285d50b96054c2758602998b13dc270851099830ecc2ea85cb02a613bc3014cbd8b1e05fc83489769967027c17c90e6995f06240c581550082042a651c3c50796286c1b48a08993f0b8c2bb8255016e027c0bf8add100203a24b7c96f15b9324602780110026003c4724c8788ee31ee25584ad09d2113a63bc6d70d9a38fa63ac3c5054931ce020821898e3013c30b8e750022003c833803300620b7a636ce0b195d103e390840e98d7) (ReplayFast.packedGroup 6 0x40fc05f87fb0fc146ee007846123652e263a28a3f08ba351a031c1d900c61ac43a290a917121a228d8c3cd019a0b7a854c6b103b2119434640638e8a018c3d38b190f3e07643a683cd1b2644f434783cd1b2644f48d9872b23612c6658c83c32101018e0ec87450e321c248dd8a1f0b2246fc50790a900c60f3416f816b018e268404f91c280c746ec3a28a1f215246fc507859103b2079438c870923820b7c16b80631342035c04f808b23871a7c3ad88eb056a0a2c1b38369181227f28e0c745237e283c0ec83c913fa0da45c485910d121a4401550a98e8a46fc507859103b21c64384826f13fa0da434f875b11d60ad4145809f13420c6c85483cd018e0b728dfc59103b21d141e18b69229202348af91bd8e2e1c4c344879f0d561efc51e8a450bda36228ddc1d9236a09c40168d92a373027c4fb8c3f143546d68da8273235646de2358034a3571cac8d551b583b21d34016913d236646c434751b3a322185400751b18c861ca40ec915f1cbe0b6c18d85ac805b0f340164bf3813e2fcc1454fc591ea1f747e251af86fe0f5a8d6c31b008e041a54bc28b152e0d1a8d5c1d90d1d46a6576875a950b18e454251a78d561a2a572c46d07822b928d2c8bd0c5d468e1dd835ea34303448af519f88da1b8a8cec4650dc5465e1268400a32b05d4008519181a214ac2b9518f83b61914347518d85a61a3a8c5c3c100a6099c1868cd505b52b96008913c8b9b034c66a40ed81da0f3457285cc904b20943f5517f974a07b269bc3cd15c9173607683cd0b9a1d144d08a3f22ee26ec69b8a4522fe283c840918586123c828c1c1730f4945fe1e68b6f02e6350a69bc0ed079a1d1451f91770b9a099c69b8a0f16de0c34066816505ae457c0ed803122fe0d9c1c787a90e8a26844dd83090e9a1c2438986a112d61d6c4758b590efe2cdc36b8a411476460626386cca2ff0fdc126823d055134de3a280ed079a17344d0874d0e121c4c3d6917f0c0a05bc309896b147605fc2ee862d116e2d645d487811a6e27f28bfc0ed22fb0f343d2517784ce0c3c6ea513d88d611b400780349b27076c3228e1b002103b607685cd0e8a364c51f82a50c2a2ffc50a87b9134e0c1c3a68f2113822d4c0ea913d08c2119c46b852b0b5a15b289ecd470ae614ac46b4d9381da2ffc2e6874522f2364c4d08a0f060e300c89e516d8026003c008801a9b2745b407691770f361a042368d470ae61ca42958d930d1d1a067ab806f0d021ca42b951778f3a03b4133917705b60b845a9874517fe45e42e686151dce0a3c7909026a2f31e9c840879d0c2a1ee4147517796fe014a8b6cb1904ce03b416c830f05c20b7c5ff85cd0e8a45b43d251738c2a014a8b6c0530c2a2684507913d9e4226ea749ce930ae52b2e30a8cd481db03b456580d12279456631e8f26a28f1a844e04f218b361a848a390a081db45642e689a7016a099c1e182cb05a603b2402c5d71e4103b650a87b902fe0c1c2cd80ed05560aa404b80e9100a2fac42e88f321421d6c4e081c714d503b650a830706ce08fc1eb885d100a2f94076875b006e1a443508217138145ae1b78abb10b62d6459b516982ba02ba8b3c217042a458e11e824ea2b32b2c068915922be1a3c2368cd4a2bf19143218030a2b32b2c06882d3227b3ffc666512d9b8602bc743c05b03992cce1848039166538ae11e824c971319045204acb8b9a1d1451f80d7011e099c5678a408b9b099c3a2874d062244b489e85cd1712031c0658ccd1d0e01a40ed86450d120b5c34786910786118c28084fd141e287c7158acb21b60ab40dd86c2a29f1e9c3ce50db83820ab2565c745012e02b40968a2d0b221d1451687170e12436c3dc8a3b0eb6174447585d715953a1e5c480c7227a17346668745225a032c4fe80df0806190c23491591c921a3c04b869105a607644dd8e87141e0c143d28611229d3a1e1e887a50e8a28b43a687170e121c4c302861114ce28ec58c85d90a82223c5a18865116e25d42d886290c5a134474351598b9a190c34781d90b9a190c5c4868f05a61e94188912d0b9a2e2406380cb1c92190c34782d3227a33348ac861109fe13ec1338c07003217f415682ab12b23fcc88251598d221d144dd8643141e1e943a28a2d060a1d3438b870909fe18445338a3b0f7217643ad88eb168614f42148e6121e629025c4c5cd227a0c4413382db05b244240ed83cd0066014c32184691a8e2e243a6915897132ffc3a285cd0622099c16d913d03b600cc16c83cd00a611a46a38a0f221226ec18286430d0e1a4404b8b890a5a453e51d90db8e8a28b43a687170e12299c3dc85d918821d6a5c4c7450b9a0c4413382db227a076c01982d9079a014c2348d47145a02b404b8bff141e44244dd83050c861a1c38b8709229e15d45c49011093a28f421387b721b613044758a3b16863ae25c4c5750e8a28b44dd83050d221d348af87170e12109c21485430f6e2e228a7c5cd04ce0c4488482db05b20f3489e81db0066014c2348d4717fe453c05681890219457e20b84b500c21b0c0e48ef50cf9453e3a2864308d21a1c02384a1084e130c5204d479cea14a42b945cda27a0c441338745147e3b3c5ee80cb07860f34152861514661734294803303aa064c4e082ad012e02b46a3804702022f326a3c745147e149c6a38a48a28f2f843ad4d47942a))) (q (q (ReplayFast.packedGroup 6 0x2c6441a4ee78ad615b423680c919a920d63a3802b0d3e278c3db85970eb623d43ee88f3117a23c45e788eb17de19342868479124a43743a687150e12196c24184890dae1b6436d86dd13e2114c4fa86410d0e1b0c0f28ea707ae18c41b388349d4f05f40bf90bc868f1d1c0158dd120de27d43d489b10d421c5438489ed0db2226c48388c50cba41cc0d981ab1392279c384802b0e8e27b438a8dd120de27d436c87a91136241c462865d034e24045948be50e26177462a89250e32163421d843322261d6c04b82e105620d9c1c789e102260d1a59ec7b70b2e2cf46414e558c821b3a658c6390d561a22089c1131d4d2e8e3db830507a92c6621c89e695970ecc254488d8c2e45ca3a2c617159514de322864311cd03b638b87091961018e347915f106100ae3a2802b1caa2c6403189bb01da274c17f87190e121a8429b87a512c60f0c1e689fd1fde283c1b4885d16e22f940da875b147a29d42dcc639202114de72a8745005642a436b8a410c821b3427f853722d90cf6061833c8a6f39543a2888d147a03b44e98063137606d435082ff0c2628ec0f4802b1caa1d14854888d147a290432086d70d9a12c436e80ed13a6018c4dd81b50c0a1a8458c82ff12721c6438b87150e121c4c4148ba517de0ad445188f10cc20a341448f790b6216e43ad91870a6e05143fa8f4e911b42a436b86050e8a39540158b1901da274c3a687170e2618e45d18a4514821b3425884ff1ec6014c1e6861302e605bc3cf8a3b0f8a17745e485b113fa22344858d1a974700ac31c874500c639544dd86a117461aa434481db1dce40425d1d0a90dae18143a28e5500c626ec3508b1901da274c17f8a1f14ea1d6c47988f5117a1f7467f85d7164e1e5c5d18a0ea15300ac72a874501da274c03189bb0d420bfc58c91350eb623ac5f79073147a18e485488d3231a320450f90110c263554773518d9caa1d1407689d300c626ec35082ff00562c6489a875b11d62fbc8398a3d2152234c8c68c81143d41ce38a870920e5463631c86a90e5e09cc814517984e609c44a751359caa29a2854c74500c639544dd86a1163203b44e982ff0e9a2f94533875aa0e706d432e4f638dae1b645208a3d0c821b8c3668689083a41ca773c02b0d5218e472a806301da1d147738ed11476110c7b780669dcf00ac31c86a91dcd3d160b7826f06ca385c11c82249dcf1d1472a8b1900c626ec07689d305fe1d3438b87091da210a45168a6722693956015806301da1d1c3a28b689a6f271c666ce5513592da60d186170c2a2da43cd8c710e5601ba5b4c1a30c2a185c00781a30c2a185c3cf8ee707920f0c2848c2b05fe38f46c98ccd00de3d5c14791790c7224ec34888cf0aea46a43e441a3834600548c887a5079a44f20d1c7a5079a364c89e81a300d2190c8c680e883473334340402b8346297401580ed13b2018c4e08745147e1ea45b485dd171e29225b4c7190e260f241e18a03142a0dd47b18eb68347068c07689d900c6270417f8d43142a1a843db8b690792280c75b885d17ca438c3ad4b6983461e92015cf4503462da452e8d43142a34dc87180ed13b2018c4e082ff0d4200aa7a2c1a316d229746a18a1501da27641b4896314052da60d18b6903463d1281fc7a914b93d1669b90e301da276403189c105fe1c4c6b3890717ca451c3ad4d378f561ee452e8d431429068e3a281a3147d0ea6593879507522e62405c5d912ed068e30b880a80c7068c0318a3298570f340094b898d62117c55047518d623d9a0d1c06303461d1451641a383b2068c0ec874f8e5602fe1398271236e1a3a031c74501da018c4e989d9017e07640d1c02d2152364c8da40bf81da018c3a289d313b209cc13888dd08d646aa031c0ed0e8a018c170874f0ea20bec18080bf03b2068c50783c3185642fc39586b1237a287a0d1c1d90346266c06582db235611ac7c141a383b230c41e18c2b0e1a09c48d5846b12cd02fe031830105f60b8407687450e2a1c4c51f8a15134e0f0c06591230e1a3d1416e911104e2259c5c480e91a8e105473a8a250306350c0bb8a5d155e31440828a5103ea080433d40638e8a1c640318a3f017e032c06989a71016068c52e898716d3285454bc3c30f49202e30a82a483471d1451f80cb134e027c2ca80b50e321c246a18a150346280c1b4828b10762fac65941a39a86285404f85950e8a28fc38c87170e1209bc3db8cb310062fac5a182b511e625dc2a1828b131a1d6c2eb85d908520d9c0d3869114d6292430d867f1ebe37d40d18bd4817f1d140318a3f0e321c2438980bf144a1644405801704e614ac5f9847116d2185452e879d12c6350c3d38a03142a0da434f875b11d60ad44278a9697e7464430b91b296d3018c3a28a3f017e202c2f687ab002e1c6438984710c2a258c50183751e81202e031880b0e8a34dc51f480b80c61c6438487131016235c13881d516d20b7c16d8a1507920c6c50189a706d22fca405c74500c628fc074c01308ce351a05fc74500c628fc38c87170e122e2405f88d704e207545b4802d05be0b6c50a83c90636280c00889a706d211842ca809f051620c441d8a4916a23ae205fc74500c628fc8dd83cd0e8a018c51f827300ee07943a387171e8a1c344d383150b2a28543dc817f017e175c2ec860f149102fe04f897711322d0c40588b701d2) (ReplayFast.packedGroup 6 0x1054226520794260dfc4eb4e458ec239128fed1fd0e621cf44ee52058abe11ba8feca630e6e277a330c7410cc147ee39986609ef738fc5304da19b423dec8fe863f002204a40ba85d1057a36928fcc3cb00213f0e86987549ef7006400a8fc30e5219a422783b300ba3dec2e54fc39b4247ec24684a1093a10a434891fd0ce61aa435b84470d6647e46d2801102ea00440b681710ae23f0c2e752039cf21d6a7e1c72d0a2e00440b3817123ea0f140f081a5043a01843ce87a70f8a1e5c787815b13b2041c7e187370e8628da7e1ca67234e2d0c8f58a371f8626aa900ca0713f630044cc51ff8e621cec51b51fd9b420ecc8fc51bba376295c39f8a38a3f7006422484e323f300448fbc17502da17428fac3cd002147ce0df8060a3df053c09651d98ebe1e72731c7311cc5474e3ec8a02a16f1a3c0ce872e9b433684035801908521a448e9863f0ce6476425b84fd098a13fc7c98449093a128435486b723c642da8f4c9c11406285475b89d8801b2bec39a800ca16f005453391e90f2e1e447878b270f4e0f3c13890b7034a0b4c16491f123de28dc8f5d1eb239547c6085810d02aa02ca8f7d1eb2396281c50c89ab23db2a544ee51eb91ea1f745018a1513b23db44d351e9a35247940f08a6123d2479e13591e723ba28d428c8a4313d226244e951e9802a0694113805b025a173c28b91e7a31a299c8c3ca350bda461a8f2c3c31d19478e293856aa3c32d5c3cb51dfa20a0c3415451dd93fa14644fd51db893a12342b551d99b4201ac00c80150c224744096805d0892123424d8502a3af00ac52d51d58bda28c28e9cda100d60ecc00a8019089e017409691d18c2217428e7c753239b1cc43998a56a39739ec3ad51c994b62bec51951c78652423a8e2c3290551470e0f081a4a38317b46ad51bf8c8a1cba8dec2a9055e0c9c05751ab8bda14f28c3cd5b14bd368613a8019079218448d58da1230e18fc35986730d4e1ad40f081a508920d6427185d0a30f006430883b3230d46ee39c873b146146d68da85770b06267a8daca2d0b1e26828d9c9ef0e9228fa8d5d1ab096e40328d5c5d1069e1e5a6d0c6111b4146a63d787b514c5469e42088eb1cc627cc4d5898b1485463601589f30e92290a8c3c44f089a13a42468502a2e71b8c152513591ee30048134d979e32365a899c16b01160372889ca5d0bc6292286ec10f1c62011a592c02b0b1a2c9285ec52d226542a60e383210561429e39486390ade15b428084208e8f00ac3d486d917ed00de13490a6805700ac3a380369ef332b429e851b14753746030910522311c9e0dd8d488a6f148430385810a990996132881681db04544aa40379ba203b401b89e681db185430b9066806f374486e80ed08da419c3d283c5006d0d1e397826b04da00d2076cdd121ba00dc83789f501da15ac2b887290e5a14a42958527006227ac29b879d0d1e1e941f383ed03ae064c1df83e5068e2784154858d1ec2272473c8047187e025c08745379ba200dc076856b0a5615c47bc80d481db374401b906f13ea1ea438a87090e2615d407689ed0d261b6439389970a6e20c42b989eb0e5a14ac2f1877d120e23145f291130cba1d6c04f81a705c2370c4e447278b4231444f245379ba2157486e803720de27d407689ed0db21a4c2ba87a90e2e1c2438983390e4e36243be89e5120e2f943ad85371cdd3c8639582ac8e4f175c2f185cf13d503b66e890dd006e41bc4fa874d1e421c9c0764fef8c72075c8d34e378c721a1c34786ab03b91c9e86e86390aea1ea46e887170e121c4c49280fd01ea16844f286870d1e17b434f86ab03ba03bc0c690db139239e43ad88eb16862d6429e85f5106638dc4c287269e43437431c85751ba200dc3a685731a8e14ac47380ed0b422c640238f2120ce3de61e287a49e4337442b9852b1a8e239c396883113d6437401b906f13ea1d345bf8fff0d1e368c1f383e507da064c4f082a9020a272473c8097187d03b67b085ac806f1d1c0158dd121ba03b44f280370a6f1ac44f881ed8c822a2201bc747005643746e880ed13ca119429b81dd0336191401b86d70d9e27c201bc747005626c435089e30f6e43746e880ed13ca279c2c683050eb623c45d284651aca3d844f681ed006e23ac5f787150e121c1c32d85050852129c2d08f21132d14de3a3802b21ba1b8c4f840ed8e8e00ac4f187b71ba2437438b870908f21a7c2cb80ed13da18e429b852b0a4e14a44f388e713d6176458c89b1060a20d43ad86d711d623c45a18ba50a7a10a433e8f63834e07a258cc6390d56183e0de8afe8a6f00ac3a380ed13da165c2868dd121ba183c29b48358d3e0c1459e460f88d6114c31c869f08f2278c3db872f219a2784307875b11d623c447a82b5179e1f742418429106a1aac4d88eb7139209b413591b6906b18e4344867b01de069c0e38c5d1391183e31c89e305f60c144e489b1038e1aac57f45378c721a3c34386ab03ba03bc57840ed80561d1c4f18dd121ba20d417d830521a62c644e489b101da175c4f385d913d6149c30685cf0b9614dc2b980c919aa022c260806303ae239a29bc52708da11ac833860f0a6e393c47340ed80561d1c2cb8f6301da279a7b1c5970e8e00ac286869f0f6e249438a8709112a2d0c56f8bcf116e196c24486310db61b747534f4f83860ac241ac7470056)) (q (ReplayFast.packedGroup 6 0x86c47151df8e5a299c8d984ef0bae10a478c928906c60184301821b210249fc4714ad3877e09441e583c909de358466b8ac5073a2b4c1244cd7866e180c66b81592205398e3068e6299af46a4530924b14ce46cc52f875311d62d0c66b51cb8a3249da71ec02f041d0b2e16592270cd219cc45f84ef0b7a25947c98e3c9e831dcc9398f40a15f4a341e78bf18f822fc27c1ca071a36277271ec8bf059638f44b2c52d12c938f68e582cb244e19a445f8691184a3ea425086a90d6e4a449498e3c9d5b47b447b4e3da3ae299c27785d708523ab47c183c5182e180c0a985d5098a00440078f591e5e38f48338c91131223da7c1d1d714ce10a419b83cf1a06059c0868f83210242bc3879279250228da857d27123ae299c936885d215e27ec4dc8a0d1d6e2742857d1d724e249b442e92672406281c8ef89c49f0746a492590ae9d5b0f341e1872f24ca09c41398f8322da3ab479788f7060a47b2948d291252716fc36652918e5e394413688d6a51b1cbc728826d00cd472e16588bf0a4e398c4b2c017098e2592731cc251f5212348f142cb8596472c731526791d62d0c6568a3ea3d74a3450242cb9cc622fc91386730cd213bc3488c251f523e4c25086a90d6e0b2a89aca390a322912284c26b04da397a165c1750b76175c214860d0f3618448eb8a670e5e094c93385fb182e3a74004902d21020d9c1658273011a021c19b81050a110b2e53391d701660b2c06e833723e214268f58a5e859747d41658509226a3cba933c60d14ce475c8d48a5f24a249743a988eb16862d64933928d147237145225267a35218441358e1f14c1398e45f8e63002e14b4933528f8f022982946cd1b13b54a2e15782a9062202ba944c15d02be0aba943c30f24814a164fe80b71331398e91386730cd222fc3488c251f52128424686a90d6e398a941c7370e6a274292ec9fb23ba356a8efca191d6e277283cc26723bd398e2778f930bae478c8eb8e6320f2305c8eb908114ce10a492e927f14bd4a063a189dca4ff145c6ad8a34982f1efc60b525da4b60f3a83cca670bf62b1427785d708520f341e1818924ba1cb4297908120f202cc0578f0f06220aa283cc2cb20f1420653384290f4e002493d908124fb1eec50c5081a10239ec8f6527b8f7628328f6c7351ac632b283cc51724f228dc50388e3143226ac83c91eca4f3356c4dc899f230a2832731c4ef1f26478c7315275a4ea1ea43d88a18a4ef15ec6ad527594361edc53152638622490292ed25d24ca1cba731d21d09de175c21486032352297c533815d02a6057c8f28a611cc61cc44758b4316b21e0493182af0e5a09ac13692430ba9498e3988a3f195a276c1ba89faa3cf479c0d250af92d6498c5048a451436298c4ef89ad06d242ba931c96b24c627f44fb8999140e272c1bf90aea4c725ac8c6877324e61e0493191a796b2469c4ee527386ea0dbc4e652719cf6390450c526f94022ea4509526d97ca1d5452d526b89de1142912c01300224892934c6330d1e2962933c41712c94996138827300d147368e68a550e72298a931c75311d62d643c08a45143642bc4d6525da4b63694007896592ca175292dc06b02da36942ea51559462455452a5227917e0ecc611801712ca14b42ea91cb82ea45ce30880129b431df4530496582a605b409648bfa39619a445f922712ca45cc36785c506aa038a4b2c8bf0796489c6d090bd15c601a44b252599e320aba8f0c2ef0ea9472e45f9227076645ce36686d10e520d642e94965806a014c8b948bfa44e25943348da108521a4445f81751cd2496435991cb19221e6c3c851cb82ea003c79787a91c3f003c797802b002623dc306801b14ce496a45fd22712ca19a46d084290d2242f492c849d091a1adc22386b324be387c47b8031117e238c2b8802b003649742bd8f5f0f2247841b38f0f0f4e23bc8e5926197c22e8a70fc52f1c3e003a92fc16d00ce14bc2e7525d91ee2394471801b0af61ea492dc5192381496691e86cc92cb36844b29226a2171cdc39989d6959b27b417a89a492cb0ecc8fb89652452172c734910b00be384a4b2c3b312ca2b342e95257801e13fc6c1c52f1b0549562f68a34a497492c51c874313bd492e39e873b13a1491e2b9856b0b460ce291ec4e3082e1122919c56d247a478a913d2331b4219a4927924b244e491a929c9df152a26b2928c7350e6228e248cc26722420b6a000c001123134de69b8a2aa49f14b429788e0a49b145c296852f11de239447b88e30bda1ecc6ad524b80d636948fb52498056297a165c1070596043a923c72f0b9e172c0489242a48b004c47052439b4a105c034524184ce0ab291fcfcf247d343e68789caa47f295c3a089dea47b03442338034a477105423752278c22489a91cc3270555073e0e78248a467368491952378d5e424291ac03121d948ce1d991f72456489a53eca7d13e60b8c50c4a7d94de29f2918ca0d05de279a917cf530b22287a916c267180d48ae30885cb245314b42978068a44f004c912c00f11c12596009800f12ca113a911c73f0e6a2952910c1a7041d47be04291eea43f1eec50d521d9cca298290dc08b01ae47bc08752199c7e1dfa90bc02b19f228e290aca391ea62912909ca270b2228d2908ca0913be286c3e489c6a41f126c2748450a41b3d4c51a520b80ba017c1da5209891a) (ReplayFast.packedGroup 6 0x299c52f8f7b2492473c8aa88eb1b9244dc5f781a70cbd45565338a57147a47548aa5187a56602444ad920904924ac46c1869111ae195c2e09186a567024412492b125661a9c95d8a58a57b297439d8a32a56f0d4c3d291d1256d4aee6c1865711ad4ae64f3873b13e94ace048824912b64acc95886a90892360c339805d226e372295bc613002144de134838f090a44da959c09104924ac46c1895b0c0211242748e5708521a445c7847323ae46a453392b3256b297c950c75311d62d0c95052b394ce2b4c32b88f70036019c28c8e1e8c0319cc13484471e3216f41ae8bd10c02087c10d88e0a56309a427183b31e3219cc1ae8bd10b7a04ac300821f0436490a956d27721d90a864d88eb713c5024604892ad05424abe35386ad08994ab604887bd0f221e4c2778c23158a090c3348f92a55729444e08a150f92276292cc26706264904397819912b13ab648687dd23d10a86124809108524aac611844f089a0ecc904849d0d72170469292a90542280c8dd8a33243e29743b9925d120e224c6e28a3e8543482c02e82a100be3ab43949259055e066448d4ead80be1cbc2978ead039a06543698a58a55702441248d250852092404886b30cd2309491e86731f260174150872f0a4e14bc7568a030a2e4aa490f8ebb2555487e3d7921e9d773aec50f858b14594aae92592ab0a7a28ca955c893120e29743b9925c904b209452252a9946642062f68a5c9d5b01747318d252415398e15782a9065602ba150c72d0ba63d9457b4091854202447568c250d6e1aa42eb84290d22305c73191d721024aa452d52a387564a8a954c5d7147e472c5194ead85423ab404886a918494a963968508a4bb1e0493989cb1b7627da756c0911d5a0a82900c773140547fe93991ff13953ab627785d70ce610a434886031cae398c53391d723523ab45318a371486371444989071f064a24135826d11c53ab60af815d0bae49743a992a511d62d0c5ac8d1b24024a24158826b04da0b84756801aa54f031c66a52a59472472c52252a384ce2db4297928aa543298452090d914694a7e0298cd505b92cd659a8ef0a53b0d9c04b82aea533022c0185297941217b44fd4b9182e605ac2e848bf806200cc5c8449b84ce0c3c15443c79c321b3c0088239044502461508669049202443cb849b078e414494b8151117d4a5e2e785d30c2236921e3c49b054202443cb86690e5e0f1c367449b849214bc24d92970f4a184494c529b947e32e44d351aba356290294cc01111c14a5e150866904921b342e287a490f30d0c5948878a52b267c4dc8905141949e64fe88251a3502461249051012148064e990d913a147fe1bf89f6a3cf0ae44f751db866e041245fcaf70e5d024612488bf0121387e79780111922470447b48bf8a5e10a434887a50c2246a40088e1e81230a84214869101222a9c8d491db0cd22a9c2e780110d9e22fc02d8222a3b700440078e1e9caf47fc9288a62904b17b45164091854220943398669049210a434891a91cae1e943088da50ba6024470f819d034209c48f38a609c3f184470f88e49caf3acc15048258c1a172c8ed923c894348044e541b9904a06e2150c2a10937092482842a19cae0ecc39486cd0936395c1d98c230a5e113c02e812d0ba2181422684a1093a1e5c3c887a70a4e1cb428b87290492184459381891b8e01bc52f9279015e0a8492d9102a52709744f95279a3ae1af4533869114ca23a459c8a410aa202d4083911713de46ae65c89a89caf308c72b83b31ec93f9e39b8fe70ea9395e72b91aaa4ef020c0184e5798460ecc72b85caa49b1ccc51851ab8936308c92686111b4a174c3cb8151117d126e8d5849b0e5249da7d6c2e90602265a72bcc23089e0ecc02e805f0ba6395c00a82230da1126e8d592791f5a1aec246849b15a63304948c61305494a063c387810ee633d2093c12700cd3eb635886411f5a1b3293cd1ab24f21af293fc7a50c823834309806ea4f3190493bc3b30d9946ae21492770a4e145c34891cd2352299c52f9249239e23ac5a18a61235628d28c3cf7b239a10a48d48a6714be49248f691cf11d62fbc53091d50cb61c848c3527798460ecc7eb85caa4e323ac936c84f06850cf616f82d7067a00c292cc5cb24b2174a6d8d1ef055d34ee6d88d3aa4cf1cb416f82d70622345292dccd505b149660b791eea49b0ecc2e551e39356163c51b4a6f94de29f44e44fd78c22184c91248bf801e04b2225cdbf0f010b2e6728a0a84930b2c8f18249117e13bc92c924d117e13bc12482cb1fae112c24d86ad24b524464888068a4b70f2c56982a4a49b22fc2778249249a496633486731f25493645f84ef0492112c913c6ad14b1092612482cb23c714b43ae8fa90836105c296917323c547b651a8a412396297a8f1c5d506ae1cba8efc9ed05d2275a7d4c17524b53ace334872e99af29144ef89f5131626b2569c61115a1170630691e28b7b09a492c4249917e308c61286b70d52128433986691f520b2c27784290d22398c2e083bf04a216f412483c923664a44533833715a616fc32b924c84932b14759821f04912b4e53383cb077e0f242eb86032352048c0ac85d5220613148fc800f1e5e45b447b851924f117061e491b3077e09441e584ef0bae10a45338ad30a2e14bc2e080dd23be0cdc66b91f1158a420493c839d0492)))) (q (q (q (ReplayFast.packedGroup 6 0x4b5a7aac7731ea94c9631d86cf06b619f2906c36f20c31dcc8304d71805628d4520920d140a35c44f85323947215ec52253218022004c467531f99ee403298ed25514c14c5698a8a40a6370f3c3d153198c1a05c40b691db0ba94c5e90e925508954c5650b89a913e205fc00e51dba56e476a81ad2732069363632486cf0d9a06846c65313855e02b419d5311878a184c3d149178a5a245a987ca45104a283c5d489fca4bf184c92f530d879647e4009800f11ed4c2e0628030a61316ac2534fcd8f363f342ea530781360a9a982caa90bf64c0e5618794a603166c67c899ea5ff272c1808998a5fb285497dc2fb13b14be685e805d25aa0eb415482af03fe02ac0a7892b0ba2192436481a4a5ef1e5c91c92f5815a2aa26fccdf91bb94bce57582b0a19f14b429790cea5e30ba463252ef844206926fdc15502ae0aaa284cdfb0a114bb64cc899b175226b2975cc5704cb3b6c13287c6a5d309d41b14ef782ea3bda653c5cb194e1742973c51913cd14d65f782b50a6a229a972c015015d4b8e19081c3041d0f4e32583d2a5c30c54680870d117d4b7e1b482fb07a934061388d00a5bb0a042a152db9416164450652d980d2132a8c0c64723014b5e5018ba91429365e1348d9700c10cf6324833ca49309dc92452d59e1e1e5a48bc647122d4ad606892b5232144065629100a2a30e1c8a84a83846e2a0a969c0d125a3117401a52cfa1ae482c24d52cd860a0c1c4c94aed95da3172965d2cb03922b147af52cb8dce18ec7ce8f0ea5934a0c46d8752a58f0b8495d8e6ea58b26c45d189e2a58718ec2639181217a17540a98f08a583030c018520da41a2902956c2670cfa0ab431e863f25594afe33886e91de94aee05682b0a56f15cc95ac4930ad94ace4e782e913c943064e882e913cd239e8608d5711cd3d561ba8f54a5630bfc1848994a54326cc17989e0a51719bc00d527fa05e468a1c8c39104760d728d1c26f2345493e9278a2aa4af37dc6dd524f8bda28728b9d173245549361ce8ac4a22b09dc88a500d84d204ac8068ae291af18fc31e88d6a49304ac571835f0baa057c27286029ba30c8c6e84f2f801e3cba866c26f219935066a081caa3b7159c2b9451d8026335428e51c38ea61d6c39889c7061226b28e0c3850f01461e8c89050a2e7130403451558982004a67bc05f19ed236e2c688daa0a33fac2b9500d8baa139478c90b09fd718f431f80309faf14b400981290ba93d9650c837f13b9092602391da8037006c12487a49dd7143450e4eb38dfe31fa70fc035006215c2701c7bb142d378611c86d29b631ef43cf4daf9b5e274439f89d68b8f099c945401b9fae1d7400d45bba446493451b4091917a338a00dc01b012213bc2dd844f08923acc35482770b8d360e6c189de9b4f184430980129b0728ac51c89c714ae30444d64b2b8bda279a43fca27138629044ed8a351352146400585790afa267200dc01b10fe105c29685ca94f72cac6d848df85e6279a46dc597143921fe00d84170a5a3d948b945c9849a0ff22e2c9d1036a26e2226c9db146a285c65989a886a729ec148c2ef05e626d200dc2490f4a024400d82911dd63d942e28eeb1b062382148c01b01220a442268ae30b96173c0948353098a004443f86ce889b0a4412480910b92006c2268d8311be21fe32088d6889b0924048801b10fe369c397429180360244124844d2202087c148444d849202445fa844d11b5172632b85c90c0121fe39585c910fd2fd613a8e0291b7236c46b48df8ba60d4c369460184ea180246dc61324ad171e13a88d68b8b1844008444d849249fa19ec2751bc1006e048801b255e11341d9833d0cae439a226c01b0e521acc91e86cd067b006c9578a588037006c1d987290d9a1cb4297801b01220cf447087970766455219ec5c500360ecc2978729012209242e38960805f2fd449a401b8036127429385a6803714bc293851708521a4401786a9067a113447188f711be23940348067003600ac2bc8e1e889b1134017833d0d5248f404884290cae47f4293869114ce46a452f92492541171e82885c71c223fac008433d889a14bc354844900ba02cc35585270e5a145c048824908521a443c887970f4e0e5480688e311ee237401988df0062006c19e802b0af2003419b809f22ae236a806c0910f2e1aa491e91868b8f1cb42e3402f805e149c8eb852f0a2e10a43488a67201a238c472806900ce387e3d58e1ea01b149c226802f23fa403491e809108521a4432b8a6723ae46a495a402f81221e5c1ca87910f4e1134297900d08920174059852723ae145c214869114ce4704471802f11ee23740188067001a027c0c4810711b54706806923d01221e5c8c3c72d22ab09242e3d2b706ca171c3d2500d8122111c80685c581220924348852723ae14bc28b842914ce46a42e288e311ee470447245c58e5a368c2e285c706be4adc1b2513787ba285a300c22106c911360488249089a13bc6118c251e322f440958600889b02441349137093a11343348df522aa1a9c2d35155812209a412492b1226e127422686691bea360c224805d0ce6169c2d486b50eca398c95d82ad0e5e03d49278bab256e470a081c2af02060aa289bc09104924ac46c192b3089a44dc35688d70cae296289bd2b3230e02444ad91a9089e017412492b11b0610a43488b8f24fe) (ReplayFast.packedGroup 6 0x129a97cc7bb14294bae3dd89cc88e71eec54a401b88e6351400d50058fba4a527edc0d121d93aae0568b98994f16947554c0d9fb614f241cd1f7194d11d61228f0708ea0aa2402c93f142911ce501801b08e6276440286b30d6a3ad472289c1147e303451985790a3229741ba82570e76251495487af1a36225c483809b0142224c37f88391b89303617282f713de303450a480594a211cc4ec8a5d14061dcc00d92a90f5e346c48386ff100a1ae45128e45256e28fa402ca5113b227049558969181a0b944f74475810e02ba239ca59003620143598e4508ea11ca402c01b14ba280c3b98a51100a28fc80286b9144a4ade5198a5d25521ebc6a85005900a006c52c92a9146628fc28c8a5d0e7615dc52886d90f5e280c3b9877d120e224c2a08097121a1f744e0900513de14ec15b8a14a00b0c4c1338c0d219e25641558729200a482c4af504785ca0bf44cb48fd91fa428a666c9ad199a411c4824e459c8a006a956c00f119d491e29385cf0b96159c923527989e61bf2727c63f1c9d496e0e48f211e0e19f2857c66b0cce4ab248bc15315ed11d635a831324b511ce00d879d0ec218ec00d86b325161e743d284730ebe4c9423a92bf122e1cb4857525b84ce4a2c31d92bf16da4ab4297852d246b070491a51d984d632aa402c01b100a1ae4722d1d921192016293801b0d7e167c95b856b0a1233cc230845d0f3a1cbc3e08761244219244028e44a44349dc4ac52018f6244ea802c267062647d45d5900524b6064c0638b3ea3b7003c9904c0d8f8230328c0ccad17724b5a410c8671041079e21c82ab0552025c0d381e6a1fb064c019508d8a4e42342b650cf8626394413392590e5e43b43239276a11b15ac2b38cf29ac715ec6b189148037006c3da8a5a9fa31bc42fc87909f3b1eac4fa4f5b85ca2772679c5cb19e6175200dc01b14b5049e85e81270b9d347e050930696ef02e404d8b7698270f147974bb18bda347a5a9c9b9135e26d4659899295a7290456e89a8925705fc4d448ef838e4a1a46ec8f317d6113246bca1705de27c200dc01b14b122b603583ce8037235c00d86bd0dce18ec945867d25963e821d7c24302a2018200dc8d700561a4400d928b0dce18ec35b8ad3182e19f45629181034e071c0de8f5f25920ebc4758151056a173c29788ef115a317446e401b8b76006a35dc9e7139225dc4cb401b91ae006c1e3c7bf1825006e46b86bb0d22006c394872d0a5a14bc3ce87a5041a0f1c5378aa9125606ec97c4a6f9f3a4b521e3c20d0056149c5338a6511d6213c1e38d3b14de2ec45018f5b0dae2aa43c58b5314293d6e3cb836706892ec61068a0317622aa43c58f5a97631e5c1b38a1500562ec453243c7841a1ca41e683c70dae2aa4377878b049e42345018a1525f62d4e09b802b14ca23d43ee88eb16862fbc474851716a61c8c131825713ae2744490865d0cb63a0c7e8843325d542360158a6511d62fbc29785270a5a1c6c5018f5b05c2433c020908d05f62852846c9d711ba19740ea92209eb7285438f802b14ca23ac47a87dd16a7213c4ec802b06d20f5c7f38179012e05840888342878f0f1c3cb420d8e522b142df890e8037235c35d820d003637e47e987a5154e0f340298cd516a5083635d91db04193bfe96f89d8841b00ac3488a65260215d45338f5b2119006e846801b0b9e42f455385cb097e4b54554811d02420044495401b9bf22b142fc87890f1a070c00d8eff240201ac28890fd122e019c13682af055202a41069308a4030f3c3d251db940628544ec91d391ea1f7496f508da56e340c5c74fd3958a1e340e1849a9d1b05fc18383da9c7b0c4406b4805a416132a3ecc25716b2213c8f588050fb1218e04588630baa13942e74d718b56423263ad27913a52b4e0e28ef291af235c52e4ad188c2170246bca5918ea4a7c46b873100561a445688a670ea623ac5698b5925163a343d28731078a4c9490080130022003c36b8fd30ef92b4e31d84c50d9a1b5c4278b590e6248043be85d7252e2cac2e8825d02220d22568c52715a611846638ad091af4a7c63a86c11c7a235c5698d7091af38f4360929f18ea235c6b8c73100561a4446d875311d62d6490e92a92516474c90e87310d2218cc6b848d7a53e4c6471e879d171e0fac1f283e70d221cc401588db0ea6487495488eb16b21b0463a928b11ae474e3be86d70cfa071c8f548d78a4e4874398802b0d22236c3a988eb109e1b0463a872b0c7e19ac46b81e30552083c4ed8d3b008a03148ed85d50222474a98cc06b0f8a4c6a71ecc7525161b042398ad308ea245c746879d0f4a0f141f583e7264a014c008800f0ce238f2569c527263111ce31d84c5267e1b54366822303421ba400c851515a637d42395319971e4cac98c92b70a394cfe262890ea67b3c24992529fa3ca1e924afc4c512bd31d663a879ca22f4a7c0638267222d4cee55f823907694ce65008a131e3e27b299bd33519aa043299ac16702e204326cecd9d24dd4ca619081bb056131d69948c74a667294450192a90db21dcc3be4389828a0e2256ac4bf15a931d663a87a4a6630f14648532f84960fda63acc750f894cae98c8cd4a653296403584c526564cb44af86fd0e524ca2996c05d09e6329a995c4c50d9a1b44394864904464ca667b8aa6a64f0f2c03392498a5e4922840ca332102)) (q (ReplayFast.packedGroup 6 0x3b262bb8ec88cb3166432c496f84aa25ba7edc0151fb519a633490ae9ac71cd46b150b7805642da8c2c7b523092cce3528b329e8b05d47a2436186c2202277dc3a31df543662bb90d8a20f146c8834bd98e6a2f628d8c273236143ee1cc90faa5c719045bf879d2593185c0374f418d7216947a04059975a0162951c5771d1114d63a08534a467016c95150c78ee6431a81cc57f207108be3dd822e96ef1d245bb4bb18e762ec28b5c7b322d53b2628c8ec896d315245b450938c8a424a5f1c5a517c5375e8198dd6a22f1c4498348fd85c623f2732c327222d112e732844a9567071c55946598f76196244bc577112d25be3a1896e9fb709cc7ed50af8c7242ba6b1c02b1ac548560159214a38700ac8e1522f80564b22858c2692161486e0b5921a9f8700ac7e150dda45248ca7f3c02b1fcd42de9178afa9d4f007c753501b8c8a42da599c59d166532660158c98967b1a7c59e468199aa1a02006c02b00191e3e7cb90dc86c31e3c1b04f3580be3cd2638c61518e13bee02d8efa95df00ac5774bf780562fda625c02b18952b060158ac09f9f09a480d4bdb80562f6a5ebc02b17ad25b67e7896c9abb00ac6ae4d5b8056356a61ec7431879454639e91509d071cfc74152c7a58e39e286cc73b21b1472e01591caa3c300ac8f051cf8056473a005c5930015419601590649633006458c51ada35a04223a3c6930e8d441e3b89106886f1a5421b4cb38b1e32ca5ecc02b17b1348e2ec8d229d0b18347424b2d84ae2cb2629c02b18a52f1e0158bc6907b00ac41e4b1380562c4a771c02b1dc530060158c00932300ac4c84d0580563412689c02b1a2533460158cd094cb00ac5324f3f8e863cfa284c72d0a114b4e01592f0a597092c97151878e52461a828c72920a125964b290bca38f09ac8e34537805614da592c735164948b628d880a9b3718e46cd4f5380563d4a87dc26721f53fc60158ff09e9700ac7a54f3980563ce23a5c02b0e9533e60158cf88fbf00ac3ef4b0980562c225e9c02b17a51d6601587588eaf00ac3ab4afb80562bea3aac02b0ea91d4e0158752950300ac5404cab87a232aa53ec27b14f94816186922ca1b714049024d1584d6436a2b2c5651a292f1620b8bc49f77091c7dd4c7384ae1d0c2f687732086346a633c32d18e508be1178c670c421c1a94dc0a10bde2452795c6e71e55225e3a180a10bde225a874c1d522cd3c0e31d86e70cee4d6c33c4ead8c761b9c96586789c1f1ca42968afe9bdf114c8744af78f1637bc78748c3a53627ba431ca2d141a267c9a489e688e71cfc64d43b58b3e15b4969856a811b3514046424f88e6274a109cf6d17ce262a0cbc8c31459023615b8af7076a149c707801b011a0c4c7dc879d0ec615b42b59355211a33cc781850908c2038c6d2408d95ee0ed4046879d0ec64232046c3b50a4e383c00d859f0ece15b42b587a708c2117467988630c761cbc0468e1f032e067433d8679091e1bac127821314ba492c9548ead25ad218e4318da509963fac92d52c39f6a071c95bc1e304292bde95b83b51c1e006c3b685a30ed2149c3e08af70c764d649a792c30e5e30cc1a38830a56f006c82d8a5d076a006c980876ca4b7139c33b5235838e126a7dac1c11f6947a62778676a303346c5dc8cbe92df027c173896e876b0adc1da4f4186661dba655d34505da26521daca5d1c1e006c5018a332552285451f873b0f6615dc28c918125ae10a4483890b121a224c45e87dd1936025c6558a250a1a18c40bf89a71e820cac92d91e904ce48d415590db0e5218ec1da815126ad47a63b991b313de097429d881f138218cc53f4f41942a1ecc50189d904ae3d02655d2a914661cec50a87b325ae24343ee8907108628fc5018e0f003647a465589ef269240544d351e9942a1ecc95b8f97066647a291ac26716da3c9c297852d246a2bfa9afc1c115fd4d7633b935ba47a1b4e1ad86d2a02b0cac7cb4cab8626099c7cb8cab075e40549ab93598c762db29aaccc70e5230b42888fa9915a1e9257bce4f00363ea49ab83af0e5609b457b805d00b6054c37d93550b954d5e2e785d519ee13943018f0b0df60574155872b04da4d5692186769f5301ac3d2816d1f52173c2ea8cf709ca1bec265863d0ced4d4e0b3818aa6a30ccc7cb4abb93ce28344cf82ed15754d3e31d92c325192aee5168a0d13ce267c55d934d97ce4d229a5c3130ed14d2612e82ed15b94d1e22985050949002e17e800aa68b0b8c173899a9c1f0adc7075341946227444b489b89c1f2974707934106260cac90f91bb1406285499989a713de24343ee8ce8a683294400d876d243e4d042d185a5146617b45018a3f144a1dcc6a853419c1e006c3b68575243e46ec51985ed1406285499989a70ee61b641b7817f1216243445e87dd0c6233a428689ef144a099c67783af147e405447d85cf012e33dc78582aa9c1f487c9a08e0ea687261c4cc534185c2280c52889d9256e25a419989c09c1f006c7078cef211a4c062d192b7940628cc50a89d92602269a707c01b140628cc5288a1513b228fc3b98257130e4adc4d38e0f14494cae6288a24a643314498dc7211b110ebe05782ab055a482c1d7501584ce14bc296901521fa370a057c085029e02ba984c3330ed94c1e129872515d60aaa980c257130d11ce4fe8a2d141e11cc4d052fb8eca) (ReplayFast.packedGroup 6 0x4fba9fecc211ef646ec6668787120e21f49f74ccd9436271c6668a2a9c47048c1a78e629afb4fe4008808d0c8a1a1c23680dd0d12075c06d804703363514921879d04ea35f47118123155e4ff40c487630209388e2e88e2306c54ff60918aaf0312041a6bec5a91af94fee8f89186a7f3023416093db27da004a9fbc6390e5211942cf841b0ade1db407c8042a7eb014c346538ba7161da281cc6d920714fce4f490510a994fc62808686a7df4e2451a524da49a0d929f6c4690d0d4fae0eb8db4a7d333dc301822502be44529f3c33112ad4f8e9f185d0a7cb13f48c753e384ea17e456290070437086c1b153e18a5a14bc9ed53df80a61a229eec41d246d493e8dd8ebb14a615042a18439249d4f6e01980350d154e269c48a52a7b3118c77c4a9988d22a629ebcb2b0d754f4e00993d2a7ab48dc34353d380224ef29e8c6430c8a4ef29e7cf13144d4f36035852d22aa172a9e5c9d704aa27b29e4c45f1c91461e50b8e41230d4f1e18e8e28a713339c5135361883a1a1a7acc6af08de2be47ac525ba36e1a1a6d4c63908de36a457f524389fa1a1a813c63916324e649148ae30b9e172c09184c52486417a6d4d0fd0d15138e2e88da909c6496a7acc46f00661a2a648ccab26c125be2ea812b06ae4924397428f87963d64986828f1b2a32448b6896f204d4df603982d892df0dfc4b752e7941e278c4cd90b38a3242ca924c63d0c7e01a2923c23f0431461e43f8a52a13b1ca4367505f8b8219dc2738060a0a34b9c4f44e9d898a2bf22e0c67b048a19da263c25505c64e3a094c3331c61023609485270c1a0234263859f0b8215b42308ae719a92b1e35c93b2898f04a4306808d20be131a28ec3bf0f41131e26381290c1a023428e8ac726fa2962563c1290c1a023457392488a3b18346a244c78252183404685271d3a31248c3909d158e4f14263851c958f04a4306808d1d3a491c67b93bf044a2b1c9c490511c4644529e2c52701c642641ab860aa13b04a4306808d230e149c62486b527664e5c02281e322ce1d8c84e52498a4e14728c3c52718923a7430683c91b0a49248c3863d00694f0e02e805b0df94f062b5856d0192118466a4ac78a4e31243978269039619e49458ac6a77f13cc37d53bd806a00c42b9498d93be27d412a89df13ea26b4173898ca727078c10b50598b3e416298fc0cb063e4e4a840d08114b9312631f8c48a0a318fc31e8129263e00d482853bb93c6282c4cd89b514262734608c2551821397e51c89ad1b06277c52b89c714561c940054e019cbe035470053b593da26949da89d6a7730134437843ea76f4edc50e858f13394ede2c58599133d4e5e293856b0ada159c9cb53b584aa261a9d9c33316c54ec625684ab09d214429d7c32b16c54cce9998a5ca75b28344cf82ed13cd4eae35a832925854e8e9d18a16a7530c7482c53a793821a8c512531f8252149c98f9246a74b0c746f64d2d8baa34b42e753a392563b3431753a18b96140c2fc8514883712ac20d8c7aa73f289c4d4865913854e7617182eb135d07162fd8ac5184a2e640e2867ea737339451253998bf62b145cc81c50cf14e5e19c85d497d3032c5f4445189e211429cac17319a94e4e02982daa72300c401982daa71f3e3c3c04e2f9c5e2a0a1b0d12506c14e363b3938b866216a2094c1290e9a4a448e2c7c1208144de1988f96a19b071c8e24fcd942e24ac89b412982522962130c2610f9d2d7e28c8b5e82533f343a69291219a4e2c9be8129098e0a92094c01123f204a29c5c7bd1bf14e2631f863d11c14e1e02e805b0df54e1631d826903824bba9c1c5190bda34a268ec73b1a394e061959304a64f1ad41948f26a60b09a478c8fb7055607240568060a3b73aec44091b4a19b476c7e6c74d25223a7452c863b219a0f2c1528611267e13143ce86d515fa439c7e650cda13204a415250679102269a6cac0530026335483390cd1b294ab67d18630a5531b549148fcca49b40741124fd186fe24125a3c37f0e8619e433b8429034e43645a38c7c8fc31f8462b803d036207ba74ec7bd1d3a3f4480351dba3b61d3494887bd249a4c1452c464b8c963dba926c791249a1e4a8edc9d914ba1d3494892a914a64df495691db025304a430084c6a55b47e41e5801325594aa66d78a33243e28fc50a92a90aee0dfc36c8787120e224c37f90d9199e326c21c8d1f144a31f42d289ef063e1db434886b9202e2702263c613098e4c9a147c3cb051d4dfe2d293098d724c22263c4c71fad4df63089099098a2bf4914922b0baa33dc93c83590da14dee67b9278a6f3347c1444bb78d6a4062400c5ed16862d645db90d8803b05fc1769349100200729bbc5050c614dd60e48dd0a6e702dc67053718f7a37723b7c5a50edd4dbe19486b90ed14db64d289ed222f32e466f93489a3b2d0c5ac88a71a3a445a9b5cd0b19c94da60bf8f48904309744108cb8a6cf1dcc2f6877ca6cb071c8904c3d942630f44d253638dce3cac9a7c35b0d9d4a469a7861125213cde54f8f3715914d8617c8996a6b70ccc6f650f18d7243c29acc36904ae30f43e48992a6af13b428853558f6628329a7c08d14b542f612581c518cd049e85e88e30a5e049a983c44700c14c063a180a10bde1502978c0a10a8145ae5318f0314a901663a18058a18f25ec8634b778e862dda857c33f22d5))) (q (q (ReplayFast.packedGroup 6 0x1a2091ca5f282618440918a35040e50641e58f5714ce082453980150a5e04ac0ee85d5287a1a32539cafb11e22f3c9e780690c8a1a1c1abc45327dd0826a098611146a0e6c13493cf12c248a403493ed201a04ac2fc81c31f6e50145398327012e0822091c20714be1844a0c83cb146a3d5c09181890b4e299c1ab8047066e440c8c34123824617ec571907f0ba10d5ea098afb11d22ab41e58f57231a0d5c4b092290b9e175c8f6924513da284c85189d692c319146b7435787963d5c9e7812b06ae01a43948d6e840f169ca0c83cb0d221b0c4b08269073628d410383631c5e00dc154809705c20c9c104531588720032104ca67262a42dc52f420784d2048c0958189237a081c10482ab220602ba4b0c6110d861a442d394190796299c51a947b0e521cb4296852f00de03744b081d70d1e114c27e93e302462abc1ac8189034a081c08493ff193f290c50c89f313ba327c4d553ff95f64ffc478547b8c2250643488a35231a0d5c2e785d723da294c922c439144d0d5e1e5812b06ae4914a3cd26b237e01a2935d3cd24d62a62922c3cb23f24912a0cc6110f49391e7238fe31389504ea0c9413145151de514843914a951d63a48bb0a8d7005ca354f7f8b1a27ea6bdc3b3198a2b2c6bd84a48d8b1b147bf54739416339c5095471939e339c4eb546f93f6280467389f8a8331a4ca0c546d85d22762a35c45d1dbd41d61778a1294f30bbc53c4e3d84ce0b5c71e82de959733145654da78a3223ac47a8b430fba3a0c0a188e18fd20dac1ea422f964a23d43ee88f11aca23ac5a18a010d263a0c79887e9045e1b745fb46138c7241d2308c6130c220a946d386130c22003c00888e0a0d7097483554698dce3cac945867ca8cf44ec4fd43b787f20ffc8179105048e055c1db542185f650846b35465920e2f943a9546393f6518655d8a38a8bf2ee486c483d946e28344fd8a3113a226e41b4883ca8bb28f434b89baa8b71d24a2cc843057125a64e98a3d137625a45224fd98f2a3f643c854578c82036aa2acd3b11d623a45ac8aad057627d44e48d1b13c1514e7e58754a8a307647b3544fa87a1752a26ce7b0ead2c4e58989b0a8971b644e35449934a26fc4828a12a88f01ac2628cfca88b29f453889dca1371adc84d4c4b935a312c4cc544394ba27646258a029b1f3eb46c78994803b00744d55441810e253aa1fc26d055550f627e841d1a5950ee0b687a49c43473c3ab8fad286912ee1968e20825b017425d80670259430e0e090c2a873506c39b89d8a86f1cdc14644d989b2135c31454358d26275a35ec6bd008612a2a19c3ef07e6440a779c1c91de550c65c7942f8f3a0f143e2542d8c761702a15c31105b150a68e68a6d1ef6473c4758b59284f1df452e542585d20462a11c04702094c564798beb262950864838be50ead4e460079390a83f0c9c793527d8d3e28927eccdcd1fb145563da927c8c1b18342368fa923224552a0eca5713be2c4c4e3505f878a01ba6d2c6392486369433b938720bd506e8698756a8331a7c511541791d61d5aa0ac7a5079e07647ab84fd0d19504e34a8a54a8231a4c52b540f8c861914033540d80d6500a908c2b516b2112c9088a56a817282c4f2893f136d502627387969533190c54c8012a80f09d44a753ed8b962b8c83f53cf8c864fb283fd2430c8a45ca6bbc1831aed3d5683f890696534f3c480890d16521f74678837f1c4a3d544cc4be793ea29144e38a09135a4d245f38fb29d4b27d49ce8ea4a80b09a42de8397046e0d8aa01c7a502da34b42ea841d1c914f763d2816d1a5a175400c864327b94d369a690a09f1f09541bf8f8e845309c48df41cf8452073a8aad15519f94ff60ec9166a2ab45549f292d89d4b48fc50d89c714ae282475289dea03f407c9d853fb80e60b7a9fcc2f713252bc61388af0898f0dfc26353e9a74e1c1a7c7cf8f05a94b9e12a92e6a79f4c444b68cf4a73f1ce451e538fa69a33a2957cd3b120e243437f87dd255e33c2109ca09143627d44d689df04262912988d03505a2272a973c2bb17ce46ba957c37f0511493e39e938ea25b18443ce50538f824c42707caff1da2072c02f84489b2f44b44ac4d95a5ce2832666c6d70cee3dea1a7c03500661a32160d053011a47141a782b31b2a0b046668e0e9b2b0f2432281db18621a243b0879e858347141a782b327f20b04666c6111b290d3e1a786110022003c6664d7da73e285a666c34f011a184400988e180a600d437188e089f30cac4ab434f811a383c6be86910d5e1a9c356804705820064322827500224abc3ce8e9d1a8a1e943d3875f0ec21cbc8dd8f7b0dea149c06e8ebb069e388c549810d14a63a7427c8a34952737ec0c444f9811a3a7413a86451b86069c0c98195037e1a3c1b18d9708a613e427e836709ea33342eb93cf15261e1a711c04727f50d3e0238123069e062408680af0556461a160c08d0d4e383c1608e0f011a01bc046922900d22a646a28cc09c1f0054297812b15c6003c2ea84c5096e35149f44d7d811a4fe432280110d12490c3d280db032635f4707896e9afb4fe4008808d0c8a1a1c23680db1d76114c3d286890336064c0eb879d0f4e351474e924304ea35f439785171c4617441b185d706ce4ff419582ad012e294c7bd8c21249e28347758a39130650066f28706a49f493c44a93ff979e) (ReplayFast.packedGroup 6 0x38621a4c0f309c6050c533834914da0f1c5018a1514ca23d43ee86110d8a3bfa1a4c61101e6138c0a186c5078e13143ce8a671c1a0d243c489fd141e28f44e991d10d260bec12b8b0906d2044493846c5878e13143d288ad0f3a2594932806b11ce1ca43628aa70baa1b443c691ef06b60aba473c4c500d64cfc36a8f6f158a0d6c53d91d0869303cc0a1861109c60f1c26287a5115a1e744b2926500d600ac53386411c1a4cfc36a8f810dae2aa43c4822306b6305428b852f23a2463c53d8689022247bc0a6845308c61a442d3922f11d623c447488f517de213c5e78b390fba154c05a91ad28de239ca38825706860d241b4871b1426311c50548e7941a27447b6899e828703cc308814311ce080451f48e7828628b439a84e313fa00ac53389e904ba239c60b8a0f05de42e2473c4e3028627a48b6861114ce28f43498a6511d22ab44fe825d00561e941e28a0f0c3b0bbc15c414381e618740a1483f942a280c97e89d915da1d5a30ec6110523080474a87a484031e9432083cd00dd050e27180f30c22439c0a1801b040208be31d9362840327bc07983c7142a299c2718a6d15f623a4556802b05de36e4501414389c603cc320915701e61904873861128320f1c27183cf207645cc25f896514ce050c4f189e113da1a4c57d88f50fba0804344822f14e229e40eb88e6845f4b7c1ed83d5139205fc1b388e7132e09ac117420194ce439c079861109c650641e383cf12ca40ec8b984bf028627b43498afb11ea1f744758b4313c2278c28c820108de0a443588a788403184407983c709c60f3c81d91730766190466289650dc6080407986e309c6278432083c705421b0c07792c5139235c41b3822e8403059c35881ff03ae08042d3933724be239c2eb86ba85231a4c57d873511ea1f7428c88e916722494015845308de3e1c2a986b11362369c8c287fd07b602ec30e807917b5050e32083c70056050c50989f70d262bec4748aad1b7229c486982911e1e4a34396820d25ed050e320873500560bbc42b88e9155a050c344883f214636e415c89cb1332094c787822e82870bbc42b88e9155a00ac6dc82ef10ae23a455686410056050c37190a305720afc4e58253016e3c3c4cc822fa51a14bc10690fd0f2e4bd415741438a320bbc42b88eb1686280434888f50fba00ac4748b390e6a050c5d688f1179e2e94229846f1f0e154c67386b1016e02e44d9822f0fc6232a873c0f3078e138c53390e7146545ce8fb820d0ba9439e32090e722af1b9c992928b26c5439e4f389fb04ba2834177802b0b7642e283fc2ef1b71244674e891089c7138c826c6111b452b5656a86029d3b3a743ce44e38c2203cc271879c9d3b131457e92292099138e2718e9d054a131457e90e7209b48ac8808789043e1b4274ec7a50c820f2c3ce806f098a3a7499f92a881e703cc52f502798ce064c0f140f381e62962806c75717b351b44f740f381e6184494f8a6701e6395c51a900d204e2f6483f915713e218e430882f305ea270c4d486ab168a4134a0f515794ce00ac3ab88e9155a27c46dc8a04a0ff48742f68c5314a5413680c8da50e5a4e1c278904c97b348740158d3b0bda47ac4838be50eae1d4c34891210a32207c3198e790c222f6483f92b2a24327a417489d2a0ff055406d50278c2203cc6d1500d81e629827e9c7eb0f9e02e415d4f43815223ba755c3cd18564e42717c64512b135ee3d283cd12c250549154d6f8f8a327e308879c95e70c3c7e991730376075424d823f042108de11b822494e7071c19382a89223138c79740f381e62962271c3cb0f4903ce3088b9d01e6297a091c267122103ce50b84e301e6048c57985fb1cf5048e27186391ede048c669852d193e48a40338a72993f099c31c81db03820694919822695e703cc271812314ce4a0c3ab88f50fba28144ed85fb1d6e270a2fdc1d9196103ce27186110bf60bec18287a5079a276c4e18c0301e633522fdc4e30c2217ec8be92249223031ca1545fb8b76299c3ab88f50fba23c45d284e30246184450285fb04ce03cc72389c3174646141b389a906223d8c15440f3a25a300c7e980f3279a06ec034922915e517ee2dd8a670eae23d43ee92df13b5083e0ec875081e7099c60181d9250e126c187912101e608fc10744e394be18440918fa90bf629cc4888a7109c60d4a488c911193e09744f84c9f93e2299c51a87350eae23a4556918d057129ce31c806e9223048c50244e38c721aac9cc901909c604745cc45fb94be16ec091918d14ce28144f888d71e85082645388eb0ea50556358940d0e5235bc9f041238c22258c30894190796048c31c806f0b720824539833702aa244464f8a3682ab011c2d39103031217ec0aa8ae301ba455a539c26907363584296922903822bfc01b82a925160cec755867c922346345339283289a23a4556891113e2428c4ed498b8d3e1a844db4911866e011c2d38a0f13c627344c592d3133602d48ab910323e2029c0c442098d56409a091ca5f14a6244413d94190796048c1048e4714ce28d457d88f50fba23c45d288eb168616ec19f87791292290450b89c311ae14640a18ba31d060d2c4114911a8320f2c091820914ce28d47238afb14e223a4556918d13e2425c4ed42098c221ac47ab80db279e118c4b087291af62442103cea7091104ae396827524d6)) (q (ReplayFast.packedGroup 6 0x395c0358527038a20c42b5857507a6006c09385a1067239b461985cf0bae33dc9df8a35055640344758b4316b20ad48f58248824f03f4308801d01e604ac3ce834307a6281400d81c51d0a130425b85270ad615d44188063171e0fac1f3812701f6031407a92d91a2a276c1f681bd04310fb690e8a61274e480c3ec88ea87a700743088527038a15ac2ba8831016a04ac07e921d00c618e471b86871c9e3fbc502869113b6480c47588e90fb22ab496989f4838b0074079846d14b1018e00e80f3025603f42938063098a2a9c67b92791c25018e308801d025603f472b8527038a15ac2ba8a7b01e6007409586110f3a0d0c0e28e85098212dc293856b0aea20c405a8b8f07ca0f9c07e8e5700d6018c2d083391cda30cc2e785d7055600ac71088eb28aa2d647d691eb13bd0d5e51c8c531461018e293856b106216b406293d100c64b6434381d70d85071609580fd243a03cc00e85270c22118427e846d11b6172c2eb94288257413407ec0f3003a149c30880fd0f3a04ac262863b1f0104ae308801d01e603f409589630a4e2bc403581c5181e2fcc25b84c125b10716308801d01e603f40958963182e0d5c00d879d0a4e2bc486e857508c213f42338563024e172c93281c50f123094876867f0622069c941883e86af01ac293846d0c1a12dc607412b81fa305c079801d06864f140954343915a2e3a095c0fd182e03cc00e861100d6149c624812b068620c42b580b50aea0d5ca3585a11dbe49dc19c8ae3158a17e4a0288dd28710d5e00e86110a4e03cc07e8343106231240958357018a01a426093a08687149c27e896f171d04ae2368e3681fb03cc00e86110a4e16ec07e84c50c162a9c74e83c71d0a04442eb8ac50d8a114c230846d0456236c536875311d623c4479884f179e22f4a37812b28e651c412b8369068504ae5068a311dd6287441e8631090e10dc0f28ea681fb16ec079801d0c2201ac293812b14da03f46a183d300361e741f684fd09ee0ecc418856b17e602d406585750b5a1af43a98af311b90fb63258cfc87a718444b180fd81e60074308806b01fa1e745d38b8e81fb04ac079806b003a149c30880fd06ae11841e98ede86af16b49cb40fd81e6007407e85a115a103f6308801d025629b42dd852711b627c43a988f111d22f3c5568357106215ac05a80fd01ea4b4c4ed839b073b09a4155412b81e600747ff846d106204ac5f982d300c504ae00e86110a4e03cc236856b0aea20c405a912d0f7e16ec0358fa90256035419c8e6d28362b8c4798ac50bf22faca02844c8257149c236856b106201ac06285a1025651e2148c3cd171d09264d6898d13be069c04f867f085214fa0a1c59b0b1a267a093c5ad211903ce308801d0a4e049ca1881430c220074293812701e6092400d839d12ca05c46cc88310ada2b14238848b285a184400e8527024e0e741e6824902860f14079896502e220c423882910ada15d42dd941b11ea1f74308801d0a4e049c1ce83c5079a050c0798965049205c441884710522434c50a8fb1134d0e765c7801c8523032483e42498c2200740a180f30a4e049c3d2864125c608044b283c502e2059c6cc88310ada2b142fc87891b1a114c2328575045611246fa928d264a4ef42d6928314e2021c3ab824911e223d40f28bcf0fba0a44a37947325be51c2148c9fb13ce28345188eeb143a274462f9413086e3a9c24341438c220074293812702862e3a106ca0114124a5c62941438a4e05c40b6944f1061049e00793d281e7149c88086ef043e0e7488a8ab901e62fd49de40f3879647e400993bc803b184453380f309c6050c51b9291140e1e94320879d003a01ac2628e0d267e1b5436b932d182a088c0d086890d1e0054348845308c6169c51481271cae298c3e286fd23ca43d42f6877307ce0fb406e80470efa4afc08691a6824f13145038a37078e104c36287891432339c4ee91d110f6095c1b4811124d9007607984e30c22050c948879d0c82299c58487c50c822c2450c820113e61e94797816d02ce25945038a43146e45cc25884bf0826007439f812713b900769468f0f041a29bc5548161012e02b400e412793e6097450c918d1486146453e8369112e0a445bb81268827455c52a412786d20ad4144828b168619044a68e830f92271410881b7035e347c2eb8c57024e1f1c40781d7173e104a148c25d10820ae2108cb43056a4de429e41438c22050c14890990f3a08441e187c48423184407984e302860a4498c879d21320fac1f38989003613145338ab30c764cfc70c86d50dae0d6c60a822304223ed473c94429567299c27181431cae29ec4c4c61101e6138c0a18291263213140358e5714ce1e943208e0d225a4cfc36a86d7265a0f9c1f283ed06b63054111895f00c21a243478d9b196200540d092c70d22114c2d38047288e037495f8757021a145c69d88eb11e223a45a18b59179e2ab469b93d718ea2b7462589948f1b025c44842918c2203cc14880f30f1a18ec3088aed161228fc3088a6701e6138c0a18e5715da1e3431d8b091466006c31d8a5d140627bc3b9898913b2200447587570ea60b841798ab313812c2682f87a495db050c6b7478d89c6050c3c68e5714ce29ee53688e794ca23ac5ac93328f1b050c07986110f4a1904a17806e8693066c0ee414381e6050c1a4863b0dce) (q (ReplayFast.packedGroup 6 0x1bc3d2864112ca1e743e080f30d4e2e346ef8121040240ec681811d0a4e2a6c54383470b9e15b422481a70bae168c33b86d703a6286c4fb89e3139a4d1401341d39a76492c0e781d3042644ec90692af10b632446784213a686272a0e9c9fb275a009c4e841cf9472494c5044121811a118c124411d803a0234037864101e61a9c34486110f3a1f0409382c1039e07740cd81930d9e306436b8429023a28345078a1b13ee436439d8bb926cd047600e80f3011a1a9c0378b8d058218443d28965024211bc3208689039e07740c98c1909161db4170842903361b3c36b80ef159e145c3ce87c1024e047480a946317ce17b4a31873b236a14f44478893155a241c987913b0efa4bb44f0871f15b9047600e80f3011a1a9c0378b8d058218443d28965024211bc3208689039e07740c98c1909161db4170842903361b3c78486d701de2b3c87985bf0a2e1e743e083cf02ce40ec093924b0762058404b81d3023a084c412929724e61dcc59688fb13a1084e2a289fb0ee60a420e9ca4513ea277c3a48ca311f9073e00e808d00de03cc5c682c10c221e944b2812108de1e743e083cf0c821a9c344812726fe075ca31806724be4f846ab85d719ee093c1098c150d9e1b5c0e789f7139a46044cd41cfa8c614641098d3b249604749eb874919560ae44208b59262104764478893155a241c81a81ce81e70074308808d00de1e743e086410f4a049c160811d2076340c07985270b9e15b4128875f0d1103ce00e82c10c22023403787a50f3a1f04093811d079e40ec4b2864101e61ab4344825123ee173c92f84bf0e5a14bc0eb819b03261b3c36b86fd00b6091c73182c11a7646ec04683c71d4a0d1494b8b2b241a21040e943c7943627dc4f18a13136a27341729094868b3a94594895705c20d144839310868b1bfc42181cf03a634221a1d34113f5094667b937b2335047632087a504020f342628e0d265a257a079c12723760074308808d00de1e743e082c10f4a259432081211a060f3c23781670dc61a1c357875f0ec248dc0778047021a00540c994631b8634ec6c193bb0bda2ca2037c611003a023409382c100de1a9c31c8da501e6149c39785cb0baa047448b40f3803a023403786a70c7203cc1288f6f20510a86759890684a30074308812104a10a4651c89fb13ce26e41b7853b1af21e0a128c611003a023403780f304a20474297852d024e1a9c6d286390f4a184c8fb90fd19ee4efc33c42518c721a9c06d40f380de184400e80f30493023431c86a7279e1a240908aff1ede43f2079c01d011a01bc31c86a701e60474296852f1b51047600e808d024e01bc3538da50c7218442e585d519ee4efc08e91e900c10486160912d0f823ea2079c01310a901be00e861100de048429380f282431844090879c82ab1abc64e4121803a023409086ad00de414c0358127058218443d280f302aa0f3439485170e5a14b4297868921fa4c7450b8a350d5a46ec12484f9236a010c6e18be70ec6112c48388930a7a15042148097095e0abc905851084934844420885b039e074c15089c883a74e740e28968839f27846e990a3139507163a48db8825b4a24731412b883a11ba090c01d00de414c035808d0c221e941e6817101e61ca4396852d0a5e3d6423780470d1e1a1c87e875f0ec24cd46e18e2281e71e941e6806b011a4f74a01406f803a0b040468611193e1f0403780f30d0101bea0c8127003a0b0404686110f820f3c03786ad01b63d5c39494511982331c9ec406f803a0b04a0c87c1079e049c046861102421ca428b872d0a5a14bc037806903b64f948c786891b6a114c3af8761008e0b6c0958cf7044e3c2c0d281d31c86025c2eb8ebb237628d42a08895179e4e22095c5d11072053490d4121803a0b04a0c87c1079e049c046861119822a6409585d70b9604849f291f4825728d400e808d024e18446608a99198e3aec16094190f820f3c8dd812b231e048467b8f0b025a49942818069096e170c301815d1236025405a82d301861a34357921110061132096c00f1a5a04b467e41218dea0b042e785cb23de04b403484b7024201840e79259076207120e7c2c1011a1abc6bd41c584a2073a096c00f025a132a095c01d0582049c90e8ebb025602343088cc1153250643e083cf08de513c27e926523de33f42e58cf3002a33dc785891b04920c7c18e81c5134a397c51e918113ad092600e808d05b61a147b741c585c20c7c18e887e825747745008a091b1227e2093c01d0c22351207ec74913c9018e51689fb13ce065c43187491839007600e86110256049c07e80630a4e01ac262860b154e511c0908cf70c064cb4709406380c63cbc095801d0c2250c2095c06301fa281c51b801d0c221de4093812b098a182c36283c71d0a04444ee8a1908a61184236836904ae39148b58a2910f2339a095c12701fa018c00e86111e5e0a444f98a0704ba296c7978a07146e149c3d28641182605c46cc896508262864418856d0bae193439f845308ca15d4946947714522774673836910f62d0c427853d0e3a0d1207ec61101fa368a093c06314bd03f603186111222297a031c61101fa4a7c03140f380d6149c236860d096e3a12031c61101e6007409580fd0a4e018c093860b154e18eca23812115a9049e0318611003a03cc095879d06862e3c1f283e701fa) (ReplayFast.packedGroup 6 0xcb4020864b0d724ea47a0943307ea471c9c9464b87ca006c25d817900820cb408580a9012e475c325848d0a974b0c9248267283d12368eb8a671cae46a453686190a961232325ca671cae1a4435b848d235218642a5d1cf11d623a43098b4316721a045168a2f0a9614da30cca671cae28dc5268a431f7a1a0430390688b8f0f9400d84bb02f20104196810b012e18142e38e730d221adc35886b9003a16ec8d4861523ae299c8e4861391d623cc5a188bd0d0218b47058a388b8f006c25d818300820cb408580a907d20044968801b0976060c00883e900260f94020832d0036042c05488f7127600cc4728b1717ba17b42e386b70d72007446788e31152163427a45c7a58631ea1f4c01d0c310f96020832d0036042c054841b09d2253c25d818307ca116c00943e580820cb400d810b0152106c274894f074a0f9403081c32596092c83c8c670d62078a1f2c441094e143c9ab84eb0f2d03d627985fe80370fa400d80c9018a03d41968cd508c218542e38b7f0a1214a41f2908f0061171e30a856a88370cb40568185106d0fa600d80c9018a03d4196804107d2106c22e84a70b8e143c66a45c781ea0cb42e38837030a18422e3c32d015a03c43ea441ba54a00c40dd8cd508c2129c287910505510fa600d83e90d6e0ecc904920f0192335430a850280370fa407a832d0082006c0618613015a03c420d83a509d2171c93b81c3040a01841fb84412316116c70e441b8c2603c405680970036030c20d83e90d72475c00e86b70d2203d405a832d0082192c1e185051a0222fc73287d50882116c25346138036106c1f486b923ae007435b869101ea02d41968041106e48140bc848d891a28e45338a31146e28bc70584f58ee2314a00dc41b07d21ae48eb801d0d6e1a4407a80b5065a010400d910301ba05e4078826d14ce301c8d4848d145a28dc51790c9092333248e7448d94ce46a42dd848d149a290c7de86071a4e4322246cafb11d623a45ac8b39106212345228a3b0ee21b64636448d95f623cc45e88e9167223ac5a190652192114c5278e0b21b237c431840c19992212200dc3e90d6e44cc20d80f5065a010403580c102e2060c0b98837015a184c2468491223a11dc20e801909ea006c7eb8bc10bf9006e00d85fd074a1efc1fd44f582e21f5402f913309ea151c37a8aa52261184e0b887d5012e1ae48eb86b70d2202d430992770882129c28284eb09da13845c8864b074a1e5a325ca670b7646a4325461382e21f5435c86b70b76475c34880b509d2299c8d48613094e141466284eb1722192e32591cf11d623a45a18b390d0228b48648a2e8d03183434085408c9728dc5268a43219222d4691461389d246a453380190b76475c34880b50766308c5c8861306ce0e3c362874512e61d4c5314613837609ac8de460d8a36146451d44e9837609ac1d291bc87d3106c07a832d00820fa403580c9018e4b0c2748019190d13a61f480f5065a060c41b8041083602b427484ab00d6032406392b7223a0a74807872e87d3106c07a832d0082192c41b861319aa1184739845b0c1a005406181e3042e0fd41f487a28c97106c07a832d008202a405680f10c9649dc27484ab08b63352325c0191f6a0044306846118f513a693b8441220a0184125864a883703d419680410d621c9c2748cd508c6184c25580a924ee110c20d8c0b15120372274c6b1065a010439380f5018205c40c18067106e117c05684ad095613a43ead105265e01821f8c46307c3143c25440f58faa1ac407a832d0fae0ac463383e107e21e7a362d1a91cae1d143628a5714c61a4c8e747d78b4a16843ea80410aea071c3eb8367074a0e3c88286b1104a20e61e291828d8b16ec70586c5120e227c4188c53149a43245214831948e432451e48258b76007466a84630a1e515c254921d085246a452f8a611c161b141ab87d9920e224c7bc47d78faa1ac485f80f5065a010439380f70b421f640f883f7078a1f5a3eccf6719aa0304033915f21051f5607b85a101ea0cb43ea82b10fb20efc5e883f71a2e44cc0b581f11c791f6619685750b4a03d42d080f700821af43ea87d90f7e1e9c53685bb11ce296a301c5d90c0e180a3ecc3fb078a0f0c3ebd43f01b91f5600e8041065a03d435e85a10b4a15d405a8367074a0e3c2dd91d714da46a48e4874591d623a45ac8b390d8a29148648a4e8d8b382c94046bd91de1adc96146819c161764527464b842e0fdc16981e28c270cb40208837095a12ac0c284e90c2344147a780608c1b00c406e81bb03aa0852305c6390d5219da301c57b0e6a23ac47488f316862ce445e8dc50a6e18a42148dee8bab2fdc38d877c8ba30e943e187928b9f48b444c85cb8fba0f6a2e1c6391ad916fe3738f030c761b34367841d0ace48f4355867d032a23fc8db852b068d158e1bf87b10fa913de00e89fe89c7281c59689dc89971b540d08e66898b15ac3a2856e898318ec784867d03921b342728060897f4a6c15344b78c721aac343444d941e15ec506443794121ec44fb441385da26aa1f6c15b26750fae0e4867887a723a455687d6879f23ac42b43c78d5640621a2cd65211109461e487a0849326d4184899a83a716143a941278dbe3642090c2571801047693989ca81e718e41a3401d803a1e9c64f406f8aea3a8c75d401d8c22007404682c1024e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a145f94cc9982a1b52657c32700821adc0e3941f1f6a4b0c60c826d08864f6a56dc0411daa032c56d8169195d331e2cb87529987007466186cf0d9a088c02f8dda9987007437486eb1bb644c2660c5810c59328e35a905a9287250c5be4c9f8d4645fa649c63b0dce2e063c8867709de2e02648c51b1491321e1e6800e987b09ec6d78369051230f49ac85c4987b30f45184c7b947a284c9b68a0098eb22b43cf4c67826a317e0c5816098970c945a74c1d8ada167c2104c1788722672607c6230a812fde18982aa979b160c6944bad9352292c4f88ba78b061484694412d8f7a04b249bc9a71926289211dd12f0ced04b611d82c1025908ee1cd87930f2a13cc5b08269002a08ec77680611f9e021479a423b80b6057448d412d87361e4c3ca84f316c209a449b823b00c204b40ae819512352e8639f850d1d9111ce5178a47147615dc2394b9f8c4633925bbcb7719c92e4673993b0971f2a0c1544b8b8e7e176476b8b778c4636ca5b0c26907361e4c3ca8b1b17321bcc0a99289038242c246ec9f9143e267450e88dd13c9250e3de83250ba20e942a38943074a174419287bd12622cb65cc8b2b8ce24aea4a1c94307f61e840ac8e6a92870f144a18b29a24e1002584cb7316fa269c8508a1495e71f04577cb7f16c2003a576c7af0e723fe2571d1431e2a3bc256ac17f0b3218c2568c3ab0f250e2e38d871f131e19745779437028a08c41c54ab989b214f2559c6e70c763dda553cb431e2e229a345c6ab0c721a2a54dc40709650e7e5cc86f30dce0e7c7044a9995521e5a53dc5d90a362d22403c7b5100d29be46087dd2141004e66f8c64801f0044009800f129d172e2e588f4931b12cc2d9498980b6087c77040c18182215a105c32d07f610041e183c504160374082496f85de2c924b4c2671e4d25963258f9f149d257e82b8a0904ba27d249dc5470ba224ae6e680f4922f076c04149118656099c6838ecf02ce2a4a47bc6af1806468460548e79e022e82472c1c70cea010c25748e389de4a242ff48dd8afa445a467c7ab1a7e33e245fc31d1c6122a65c58754912f3eec0af86470cfa13bc20b8de100c121fe001807b0966441a43cc771109d2156303884f803a27aa424cb8d08d63d8431c86a7150e064c0f98e0e907f13a44d2483d9256285a418ca13134a4da493740698c8a503c0348f56904b29142ee8a3a810725640418d968faf13fc0f847d5965627d23d1c9ad138e286c4fa8a4f145629140bf84e9007202dc7f047459996226237aca3d0e7e28b2362c01d0c1918664f190f713e9183630c860d14590afe6dc9285057d1af66478a3a8c9728ac21c8a568c3318346f54613934233ac50745c786de1e0a0b1c1630311152e22d835e843709d410d44e9816e1d242c190c8896b1edc540449d8db645ba24bc0cb23e1124e0e4806088b709dca034441836a1a5c36c8b4c88373ef451b43f39462176452343e39c16293c2ec8a38869f275c523851b0bb232f2152c497008d085e3578768842b190404c41f182e60fa20f1d0bd260d070e27785fe820718e4605406788be110c254403580c22e646f1401b80360cb401a80a91122019c1f183f30f3d019e1968035015250fa01ac6130206018401a832d00821ac439381e307e2070c22f806683c71ac4220834e8387184c0818061006a0cb402086b10e4e0fc40e1806780ce3d5a0e1c0350d623922081c0350d621b1201ac613006a0cb40208215074a07c424e84930206184403080a903864b2c274849b03c5040e1d2832d0206301c994826d129e092c2729408820703fc1d2832d083602a4274894f01fe0e9400984b50496085c081424b8e561cb42134217874a0cb41028cc283e30854309832d008207c41258061042e02a4274894f08b6110466c84a9083e0a94397441b8f7e0f141fd42a584ce0a7495b4217874a006c1968041180e2244994826d03060a944a741f1842a07c4902841a83e3184c63381c300c206ec1968041042e08541d280a921fa07c4152445b874a13ac276879687c302a44a7421594ba0074020832d042a025c35e80350b4a29b48d4801b0aea1684448817907c2473c47988bd08b5123651c8a45149e17645d9445b9c1618b475084f514910f868d48e57146e29345318a5514861b647de86071e92226a152c4410026116c1f0421580360cb402082a502f20414054848d038e1adc9618fb5042a099c8ac8032891b00d42d085a50aea007472b91a914da12345318a39242a2e14340448d94da46a472b848d239e23ac5a1850f8d0228ca246d1a91cae28dc5268a550db21a041f2cbb9113507c60f8848d03c50a9619680410b8e0a941f280a90a1e1adc2a543e5806a16842d28575065a010435e83e48c27006c19680ad030a22422e3c01b065a010428786b72586099c1e091111e4d143e01a85a10b4a15d41f2448d878235da20dc32d0082409c10b43e5803a395c8d48a6d0c32473c475861316861a0473f403580360cb4020810b0976025c054817903060f942e3841b0022143c01a864b003a1232325c0350836006c25d818300821ac425b801318f512369d886b70d72123201ac01b00820cb408580a90976060c20d8011002600d2287c57108ba387a20dc5c700362f3420d801d0c95106e20d80410d62118c256850f00c21b160e1824b18cd192e00d84bb0306) (ReplayFast.packedGroup 6 0x3c0ba8c1d1a7d398e30a8b7f0ec615b2722c35d06c605b419c800f0c2a2dfc3b1856d0ae21ca427e86d49c7b2a0c15580af06c5388e2958529129d323e2a685530c0e323a70cc315177d38361988b4e9be311949fb868695c71a8c38386d715c52a8655091089113294439f888888eb11d45684deb8e3a1c8428d8a4f1442314452343e587ca0b044ea89d71b5e357c4ef8aed120e243444987dd1b66273c9bf8def20b226543e082e11f6227326afc7bd1c310f9664883e50f7a400a1f2c6b527660b046f5831d065e0ca44ea924b13be26546af858f0b3e37c413b83e5129e14a422e8e019c02185c2b543e58a36426c0de84290cf214f436b83e484ef09dc8b04df18c76276a6f5c6b527660b0482c80451946357c13490cd038e0e5c4a94d5fa76e275492589df1c12146c3b888b9116e224c5ac853d18da276c21486d71abd324616085fd0f7a09425c5cce5139e4dfc676899496ef41640224889944a2ddc52847e789a6101c3f347519112045a165ca0f139a278c564899a84a332946f582c10bfa04b42eb8e0d0ea232448278251063a278c4f589c9132e1eec28d8cbc84a30b042fe8c91209e38346f88def0ea232946f5812d0bae37b46d782cb04a20d3e3dd89e285970d3c5c58a21139e267428d82ca869f26941a78a12971738f47118b8b13a90946128888d1861388e21c8e3d1c462e2c5084e3d96ee268a711c09f02fe41a429f4c918ea238346528deb058217f409685d71c46324435782170ece0ccc2d44e239e8243c44cb89e3139227a43dd8c4499231d447068deb058217f40968a4913b228fc51292f913de1d0c2868ec9274a29423a8ce0d194a37ac16085fd025a175c3a88c911e82413c75d89d91e82413c1998a250e8637b452884391ef22d0c45b8e23149240ac50a4e23941e1eec6724c918ea238346528deb058217f409685d71c4637bc4d389d919224be4165c977168622dc65e82ca9c471d447068ca5058217f409685d713b2269c5648a3e8ea30acc35782170ece0ccc70c85a90ea21e7a710cd55237d308e6e687928ea30f2c00789610ea21e7428084fb279e38dc0fe8c230951387e4ea8a11197a268a70ccb7f1c3238761e5800e9c332dfc70c4e0d994a37ac1608a0d24f6383451986af042e1d9c19985a916fe4c3470ccd070f4138362eb8f4121e237bc4cf91b513ce28b43068d289beb1eec6fa4e09932a4bac4e689cf1beb143456a4df19bde15d482493b69bdf1ae45bd4deb858217f41ca88090f8613cc1df91249bc72b244d14361a05e1f0c1b0439186be0e440a9806081d715f40758efc8a1f224c75d850e9bc30c4c7da81c71b56099c87687cd01ae15745b64db5977222926d5c267062643b40b881df22e9061e6fd81869b5307849774da784424ba2104c02b041136962ee8da39fba226a0a1c14323c5365e00781dd1fd1364635486869a6709140e64d2d8d5634b2646c72d1e65248e3208cc90dc51bf63498a468c231904898452f8c82139c6ed868688a3091437e429d92e61dfa125c8a50bc63232019c3210c2202a4019894f04d6423a019c0330c22107c125829d159d10967758628849700cc20e801912461092019c6110152006c1a0852f1e12114432083211a66365c34781d70066130c12582a89a671904343868f1b220f1400743bd877a0d72308c321068214bc30884e71e0e34ca6cbcd970d0d34ce19093290556190413491308a5f017402d83a3015a42a437e434186420e941a0852f0dda2aa43778185015a3744158932904d209b44a787bf1a6610026ccd41314c9365e0fb868e9b2307ec6bb800e9b1b46dc3478d3f00a5360e234868e9af70814200452f874a00742a384f30bfe05748548dcc86830e9419087bf0a5e09b460382a90156091403084f3068114be3df83a5064214bc15890a905564ca41348341129e13cc308815908023734699c2051a6514be3df9169068114b6297852d129d35c62ec89ea9adf09b492d4d379c7634da6abc5730ada11942d64d3f82ea36aa69bcacd0ead34ce32093611ccd34b631c8f269a2f1f0c5be44e189c21b3268ac01d1475302e5018a1513de4d244d34bf3934226ec50f8a2d001628f2412ca45147620944d089d313761dc46dd8d791fa101a634880690e0b302c61090291512036c1398d15079a033416c8bab06320c7c3cf801d0f4e1ef491f820f106251745a985dd0b061c125a9c9a50d2e264a418ca470d2e26f2382c6070ee2022c48588bd0e0a18a2107ca570d2e271a045caed240e1e02034c6910e56190c03486391a2a345c0458b9703b2083c18e909f27fa0b6c07d80448117345c348864300d218e468a8bf30c8a1904395801d18423d9c231808b07860f2416489570eda1da402185750f4e1e6c3de8acb07c63dec8dd85030a0a20c434b89bb138e26e44de889b1a16348a418ca571d4220c2045c01d0d221e943cf86050f4e1ef43e08d270aea16943b182d923760f8c05a922101164934908880316a61a5c4188a569a4f1db48708e729a2f1a4432180690c723454395800f23620f3406681d90d0a1e7c16c8c210ec643849d84d15a826391c0ec820f2362003a684c6151a0f185c0074cfd8d2628c267bc235049916262c48d3299e70c447674cd98326077266ac01d1421332e1e69451001d2fce322872b199600b489e8bf29997)) (q (ReplayFast.packedGroup 6 0xca43b3859f0aea270450a89371f462c2214ac34705361d9c2cf84211c46199c14a872e8ccf0d1c14d87670b3e057c170867915fe19ec37884151e1e2e343ca85d71a8a181470189ef010e199c42388bd2735199e38887090571108600c863f26bd0a6e14d863f04d607048ec87611e920eb45cc80090cf90a6e14d8761064a057c70180870d664edc353808d0d6a1a9c4d38ecb142a29244e0817f21421764956429b868e388c35386b50d6604b414d863d0cce19ac3348f2124ee1744853875f18ea1084683857285370d1c711872f04da253c3de826d1fae3f4414d91690f293f461588fd1075a2e643c84fd78ce20a643c94fd185623c3c7dd823b888a19f2061c0c31fd608ec4a74c9d8da6490c5e24347868e1ef40af8a40868f327435383471f7b1ef49a543478f7a0d1a7d6c639038e0f1c5cc878b25750d1e64e86390d4e05545c6834719b21a227bbc7bb1a51393e6aa8e4e993b04b47bb87bd1b6232744a18c751a8a3e060ba83e89eef3ddc3de93a49eef3ddc3e189429eef1ef48ed826706260234384815f26961acc3348b6d1e9235541d690ed173202d43c885d7144e292c864889f117240ac50b4f73875a2e6264ec6b519393dbe3348b6c9eb30c948524ec18f223b043c94f5784d609b44a74f498f261e545cc86712511021e0438a329e6b02b418882aa91c7238c3cb44c1803a17fa043c0870e9a16ec9288f350981065e0cb85528983021c941925109822c3c5064531888a253a260c0870f6a1d342dd86391e9226e4350830509821aa450e88db106a1d6c36b88f1174a07a40d3867d247a313c51a44c1810e1d342dd863909821a221a3c01d0c7219e460c86f1173210547878aff068e02ac232853089833d244dc808707a21d342dd863924a24a0c260867918321b5c3788b99106a3c3c50e84430156253c1358fb503b64c4a055c26d01560aba260cf491372021c18286a10f6a1d342dd863925061c4438481a7038207a44138ba5155a23c415c875b13ce299c7118b6c82bf1b9c6ee8b1b0012057c2604f49810e4a0c928874d0b7618e41e38f358dce28d2799c0ab129d1bce37983ea9e2b18e47688769066a3c145c68e0f08d248ea77fcd5518913ace31c8e230a523d849af48d3803a46ec49d8dae810f28dc0438a34853f1f0c5ca408791a6492c8dd863b053e021c0e386b50cf62bfc20a8b8d1465021e75988d32496021c78c91bb0c7628cc3538eff257200745b686870d12376c8794eff91a6492c7598087220a28e44dc8a0d1e3227ec388870905d614eca2c885c853f3acc469924b237618ec04391051e3227ec77f86b306ce405414f8e35145a46d476fc99f141a05fc51c9355252a218400e88bd145e0f8c5d9429f9d66234c92580871e3227ec8dd863b0e160a7c33c86d71dbd3bfe1948bb7038e435c657905928c12aee24982a8810f234c8dd924b010e070455d826d129e09a431d8a33171a10742654abb91a6492c75991bb010e07240308e33157607043858eff13f63b7c15580ab1e2a28cc5c185a9236e2e3278ac8d32376492c0e08f15129d3bfe46991bb2496021c75981c900c2070416085fd17a23bfc4a74f159e2a28ca797ce231ac13c5e66f84e89e2b117c5c64eff91a646ec31d8a330e5e107c5c64abb9d66234c92591bb010e072403081c10c7628e436b8eff0cee3c2c55d82c10bfa2f444a784191ac12f4671980ab023e0aac5e88161064a4d4a55dc1c900c218ec0e086771e1638cc4fd8f150892253c05582ab06260c9455d8a3308ca2e3278ac63b082e1b4a785c26d0d9a105c4a74eff91a63bfc8dd4e3386564462043c8d3237618ec04386d71dfe19e2043c08714652c2e35a92c31c6219ec24f8044810f234c925870b23762c2c4fd8edf055209ac1588087129e1a9c60c841517192c2e46991bb24963acc3888709058238cc9c08fb70b7a0f8c506899f015e0b8418983291b4e279c4dc81dd214221744308843117a0aec6fa80b5032e28cc5858a1c9dff1a9c5194edf86260c9451c8a0d067e1ebc19482911bf3007470548d39d661ef41218a311b5e04b47878ddd13f61e4c77686d711a64a243958ede91a71ef475982431b5e37747878eed02b205743c986ef034e234c1928e430802081464e48d38f7a3acc1218daf1e1e1e4c5188df91bba04b44fd8eed0dde3bfc50e86951dd6057436b8a0d24f63c2c4dc8e430e0e0cac469899f01ca450a785c7bd1d66090c6d78329042e28ca780c15d064a4dbc7214eff9b5e28bc519870f0d5a3c440378f0526962df4516899f13ce283430391169dbf057494482b104ce0c94194832b141a26e44cf86972142217442f88431aca218c6418a331f0a2872121c63b0dce2c6c3c8815f00c2090c44b8f929d673acc5194ab38dda1e4457a84ef15653b3e7d28df49d673acc8dd86a71bbd3ace75987bd15e93ace3768c4e9d4b14049ca4e9d8c763dca499c22121390a1e5fa81510c0100a639f8933051a00a4143825b06fa415274ac6a727162c72742ce23196d39ae2cf8e230ad910c63e584310fd1399613483629cc709748118db89c8b241c5f28754810b09a404286410e5e388c6d38221015e0aac1898e449c7b1ca42948527183b1b3c36a84e70991021613480851c7a0aa2042c269062639145418221055e388c3978647129e49dc042835f1cc6) (ReplayFast.packedGroup 6 0x1ad49d98c230c7628cc046812d18f720f44d48a4b13b6380c2c785d9245a2d0c45b86310f7a37bc7664c238d6a09dc4a781bd15fe30863de8dee982f26a4525922d13b5202e4d38a491016276258bc1d7162d30462358e488b872e342e184650c721ad42358aff03e61ef410b4bf393fe27ec4cc922d13952cae320879f0f3a05d41f48c751cd214048c747c9934a264c4cd87c91329002e528800b14492c9e00780c707823a3a584c7931b8e3b02005c9d91382002c4d34ac59492146c5194967937a146c4dc484d93d214844f5470f93d6291c51089bd13aa268c6088a2e8b772fcc4e94095812a253a298c9d31d02273488b8994819b1e7c0ba879c80630334018441b940a1dd452543f386520aaa1c8d4230b51061e4e786a31b0105960b2818684171ed4105429589e63eec1c8420b935e0c044c982e91cf639e4170801d0786082c0658b691d1d08d622e85a11515082e4de89af0e6e0f0c4dd85810c0e082c395826f04e609c44b389b30eea01544e385dd046a34146298be5136e26fc3a984431f29082e4de89bb0c0e16044d787370786082c11a8b9b138d08d648388b90bba1dc431687811a3605e41b381c31365082e2c0802b113e3aa486441c384de0fdc126823506b902a61428542810f305c4cf40718416395c043873500e216ec387820b0b76395c0e186f10152111c2228c25164d070e1058e57010e1cd43a189dd01520e9403885bb052a1cac0e18f5f28d22b142ff42958416395c04387350e86277405483a500e216ec0e182278dce18ec60f946911c5070e10580870e6a297a054c20b010e1cd42dd8e570e8627740e1826700e2007420d83f3075a2e641cd83ab1e1e02a48aa8a19149a0d9c4d58531138a0c3c64680e314bd02a6133926301523cf433e8679088e11144a7904b052a089c0d245318b1e05fc4828861117a37d43168a290c0a181c2238a430cfa19fc39492b51e790fce04387350e86082c4ee81c304ce2864038849b0552271418889ab2142021c39a820b0b761d0c4ee81c300e2099c15782a90622050c4d58097003a106c50c885d10c2224c45e853f1bea10a45148ee914b5070e10585bb1cae021c39a874313ba00740388b0917320fcc0e188e30e1d070e5cc872b0cfa070c3cb43f38416395c2dd8b09173201c404387350e86277478783f30e5609ac13685310cf90fce0438735041616ec1f980870e6a082c4f98a190e86277472b839b140e3c3c1b385bb00e2007420d8b0917324554385867d0852111c5148b2b1356213487289c4909b021c10587350b161d0c4ee801d083601c4388870b1192025c29f884d111d2cae0bf82ed1d9d2c2610580870e6a16ec72b874313ba01c41d680ab1e7a297c562c3ad0dce3d7c60f928904d63c2a4a9c6071eed234e19392ba8e1f307c52f40718416021c39a8a5f0416395c043873500e21d0c4ee85bb03820724373863b22b501c610585bb010e1cd472b80710dce297a038c20b010e1cd43a189dd0b76072472b83f30e1e256c0a9806109ca01c2387c20b1cae021c39a874313ba16ec1f981c912b62b141cd81c7038230248588cd90d9a13946ed86e314b50fce31c8a5a852b18ec0e0904b28d22f74727420b852a021c39f8a5107e6021c39f82950416288c6d791bb025a00743de870e81eb1e5407a87928e1f1c3c35684f91d463c449a585751d4231ea37ac3ad18450fce043873f052a082c5118daf2376234c3e183a51ce2174477686ef1e01082e14a91bb1b5e021c39f86f514260e9419283f30f4e254c23c88d317e2416c77685a91c6602b40c28efb04da082a37ac7bb07e7021c14a89530dea15e423c8daf23761cfc387870b003a1ef45238ea107e614343148889116e22ec0aa88a31aca30842d884b10e0e1b5c6278a5292a70a54043873f14a60a54043873f23761ef49718a508b0f2dfc6d6800e852b0a54925858712a62ace3de824292a7021c3a1829513b5211e00e8e808b0f021c3a182950b0e492c35a8c9313b5161e14a87bd2495090e5598242833b067471044a38662435214ac0870e760a542c384a309f22972251c58709460a54043873b1ec22972251c295010e1cec4d684a3138e29142be89531436487c0bf801d14de1232251c5870d660a5419481c726fe38c471a91d920b6021c39d8a450aea4dfc4d6936f0f4e0ca438787090e16286c0bf801d091a293c1f188b9116e181c44f88a31a52153486485b12572114c05a84b104ce126c5d5823f0f363aac10c84a30a05161e4238b2b0c72161c0e38b4515fe228620a8e488b0f00742c387a71656021c14a873b14562c2452285790e1e1c2452783e30c0e422c45c889f0a9a114c5c64587810e1cec14a89c7165628ac5848a45108e1c3c9a5876916e64ae45c682e1135a114c2c38039193e2282595c0870e760a5452e4b09852a4af44a98087052a1cec42393af008a19a44e3801d161119a631c8329038e0f1c10c82410cd12c2631c80870e760a544a98a1b1456211c9d789ad0b26487c1f1850d1bea22e445d80e510fa359457149538aae211e14a80870e761a9c52e4347867a388a14dcb2b1e110a561a3829505361ef467d42959f7a0a52335c3030072327a334c1c712a50a561a393af1a2e0a543de87688ccf2e449d8856b0ae201ac78d42958f7a0d1c14d815f052a18e46a286051c06))) (q (q (ReplayFast.packedGroup 6 0xa764728a3e8157007478486e90dce1b5c31d93270e5e145c6f08cdd008602ac78c91c5243e0a7435985151c4611dc8da85fd07c61e745e8894f0832107c80784a90ec614141558097126e23943d1493780e2291451d8a2d1886226a472c60714911e8e8da921f0c5222e444f88c28a2b07849c244778dd23c6470b86b30c761cbc00e8f090dce388c1f485fd0a0213ec5e88eab09510a7605586e91e32471466e8de10c761cbc28b801d0dce0a745fa87a51c4618148da83e313de269c50a8f77147d0d6650f899d14163ddc4f2429d853a1ba405585151e32378431d872f264e007478486e703c20f2c3cd9385001e17f45e8894f083e108c281429d81561b9c3748f19238a487c66e8de10c761cbc993801d1e121e7c3ce81e1079618149c2818b001e388c27f91b5142a01c42fe86d506b2058404b850f117224da055ccdd1bc218ec99380ab0d664afc3b082e1064a007431d8c750dce1b5c90f829d0f3e46543ce40ab99ba378431d9327003a1b9c36b847705c20c94055921f08420a763978e2300e20f8c8da87a312e61df44838843181628fa055c477064a0b8431d932719ba010c6f0872f0a2e007478486e90dce1b5c6fd8e4b115a0a742ba859f1c9e01c4a3183e3015619d460d84a8853b487c02186d711ca12bc214807107c639cc78b85450a7a025c157836714ba0a7448687dd0b1e26644cb899b0a76264a78bc071147228bc4fd899f215e2832739c0711126241c8404e5d92e61df2725c6e91bc211dc1928dfb0c764c9c66e80430e5e1e943cf87631ce6392a055d21f0cf610a42218f79129e224c055890706ce0a7452e4e4b8ec643fc30b801088ef18ec9938cdd0086378439786e91dea1db482d8fb50cea388c2d48dfb0952107c23b8e5d1f5137ee28884fb1f5133766f0863b0e5e4c9c78480ad0656405495f8dfb0eda2d8c1c8808f01ba392c66e4de18c761cbc99386eb0dd20c4c95f8ef51f6a43b40478de1129e4e0421191309e2b025c5af4f0da22628ca785d29722764d9c50649778bda25da781cf4b134d2d9628c857b16ca215a780c3b102c13bee35089b89ab315ec28c8d5910ad14ce39287110b1a1502279c7210e3a1df41fcc5330cb5090627983fb07f2056412080609ddb190448789229dd33fbc71b4341874a0d043c94ecf8a8e13cc3c94ebd8b0200ac7c38dc51982148c0c08ad710313aae221894e828305040a48cc08c5706043154e2b81960c7c0238fdb122247c2200ce2b08013aa61988d7e9a230bac6884ea3875a390a74bc6410f3a2cac0668d9707d213fc57e4e818d4e3a5c6c64dcf8c821b8c36a8687033648da6c6d35b0d4e18e47868b731e2a3af43444d1186fe09546884bb58d5a3c8c54480c5818a457a024c04905111c362358b8c8ad30c7c06585690e5a2ed47114569863e168c76a8a8b08da15a40ba8d8d0e564c7a2b4c70d0ad136362d18a8b08da3b540ba931f04e209cc6c64cd995ca1a1a2b4d1b70ad2373a61dc17527bd21562ec84390d3a30ea3b2c17d0c5d11d69cf8a44847b33644cb89c905f2278a114c85513d10746357831d20b208a40228ff5185e08f40e843ab87561d943af84749adf1cac1358d6e9cb7181432c4e57863a427a569c01d0f0a1ef4569879e842f0ccc10b4ad388361e143de8a590f3a357c1b0812d0e3e1c2c1e483cb001e14045c68a4b13b627c450b8a411c06294c1718ad31e0a289c7668ec914692b4e52089a91e2e2b4a700c62f116a32e23c2ce5b14c10d863de878510120efc27983609bdf162c6c4449781aa388c396831f092e2fa402344978b4614ac18f84969b8f1ef49714db585ee23e41bf8441120d2be67118af90ab6427a307c6b50c1d36b67058db51acd2d2612a8b489b034edc03889770a7a021e04389a49a530d947a6835c9a0f1ca404c43038606266c9fc899486070c0c17e82f913690c0e4e68303135d33ee506899b1416164c35d45279eda3adc4c940d58a4e2bcc06a8ac4993f487c45c89070e1e31864b9925c982f01c49db85410a7a027c2148087267a269208ec3e313aa274470489df023a342c8184ab3935a25dc51c47c9941a25dc4cd470f943626b46fa8a2a839f073c50d46bb941a266c4e691b9142100460088e2281ab03547ff87a50e524b2206ace230e5215649f580d48ab347d4236918e81ab156455985270f7a0f8c3cd87a715e614ac7118517066a2e0c72f86bb23f20f2c23680d50ae11aee387807112e64974483890b11261bfc45e86bb1c1233649db8bf306862ef43e44ab38e521d7c2ad86868ab32bcc7118b7f23ea2acc19a876b0ab21e72495cfd912562c22559ce230d5e318457c45c3982e28d214fc277053e2aca2dfc4ff0d990a7e14f863b025a057c3b0875f0b7e476471180e316da15ac2b7826d20c50a7e13b863b0dce19dc7958f03247a04b47ba42778d6a4ecc13b829f0a52006400b90590b3e117418e8e00853f09dc31e85c3011a0a7c35a93b3008a327c562ca15134e29245198ac5144a202c2ec8c7a993f1ad49d58c23865225a213bc5c314b2308c35a863b1e5607cc87e905904ee3c0a307c63f0c1d308e14f86b518464ecc18e9059008a459a63dc6231be9308e35a93b3053e170c5bb8c23193e02346108f0318f53366655934513992dde35a93b327560ca45bb4c9f8b8628ca611c5c3053e) (ReplayFast.packedGroup 6 0x145c2b192ff1332272c4fd8595013e18bc8a78bda8c5f27ec00e85d913fd158e06980cb0aca1e9471183c31b26269c51989d9142a135e12b83690f6a3002145c55d1c46032c8ec84d70aca034c03885290a561cb44d58a3713ba158c5038143013e0074526828b1432350c1e18a631a0230fc17e89c48ac7007415983c912ba34a2145c2f9013e0074526836904ae0a2c41d8b512459135e48984968243276452d8a33134e28548628121140500462b8856f0c2e185400844cb85da027c7c744ad8382388a24cc51b0bc210d46ad42d58a36178426b8d5a858f1b9c52e424d8dae1b9c00e80ab01620b1c16a824d14921dc452e429d94721dc4517424d94660a741264477949e181c522424d87c601c4a1383e308ee093452e4477921622f430691b307fe22049cd43ff920e224c405424d87ca0f8c126860d00e2476c159890b117a33941ff888114490ffe48388930a7a242c45e84d90c5a150444f8e1f0c26368c86485250a46309c25980bb0ffe222a126c90b117a241c44f83e319ca28949a88d95049a2e2a1f2c32f19450b1e05886b5015600743738a5d058e22fc2cf8af327662b1216ac7a7172a487a163c6e7003a0f8c05886b5276601c405586d715e6487c519824d13aa0f9444d8d7919e10936038824d05aa09ce4838893199d09360388a1108ee0b1a0e5ca11130e268a0c5c6070a1a422c31785dd126d037604b88a4816302ac00e86e70dae0f8c05880dd0316072c3b387a70f8229748ff8783121a1f744f788051381072e0c580dd0dce007405586eb0dae18ec1ff87c11afe0adc579824d04e5062e373801d01561b5c0e5818b15e60ffa23bca110a3628321ffd21f07c6297435989d9142a3b2c1688de527d10b1e44d8bb90f91062e0e580b10156007478481370dce1b5c36291c5243e1acc3488a3f14920f8c50a80710c0e062c0128a5d13b227041ff87711b4606c43f3418b9d760f8c0c541cb81ba02c403880ab003a1b9c36b863b0ece1e9c3e082c708ee072c33d84290932132c50884ad1419132e1f18a5d00e2132c16ac2d511362752265c907112601c451f8dc5146512b650d8a0f28be226a24cc72f1b52388a0e5c01d0dd63c2433a81cb1dfe12642308afd198a129224cc00f23f2209223bc63b058e1cbc05580b101ba1d9c3e087a70dce00741f180710dae4e9c1db801915fe069c23b82a193aa293c4f58a1105420b4223bca1514ba0ffe44d890712121bfc6b283ff18fe11da1ffcc8113c90ede70784191da10b1e05580dd0ece1f043d386e7003a0f8c36b863b0e5a09d422d8ed1082a10a422181871d76062e0388a5d13b228cc50a87d905a9061e73a856a81bb0074055818b01ba168c5798ac481bb062c05880ab003a1bac78486e70dae18ec06e91c5030d03769d383e301ba487c50a8a5d0f0624246b28c83144903762d487c1030a0cc415b824d232e0ffc0ad83c50722003c06e80151cd1062e00e86eb0c761acc2cf818b0f82416c12691c5056e09ce13983df0f3d0a3e3d78a3884e73bdc0078e6909fe3554265872e8317167c36285a50d6615d405886e7003a0f8c03880ab1e121b5c31d921f066a1e8c3b4818b1dfe3b4421484990916110c4a7845b023e09cc1af83671dbe1e9465686051686224c70f88b7120e226c49b848c84e7487c03886d70f360a3c28186c906c60d9c76f8cad111e224c55689070f0e335a0c5c303243e239435d40b18dce00742fe80ab1e1218ec05882c711021acc2cf905d095a3b44221894f04e61cbc8058093011e077c16f91b10792062c78042c781621b9c00e85fd01563c2431d82c70b0e168c24b87c10ec636147ed83b10cdd0b1e05880ab003a1bac37486e70dae16a418f81870f820f0c12683b6830f487c9d3818714290a1e17b8562830f0f8c52e895300e2226c484890d1aca1f744e0818705ee404a058c6e7003a02ac36b88e70162476c143831f110229749d3921f00e20b1c51d8a1f11aa226a163d3a70eda487c1f18071142a0b1c389877d1d965002163c04707c60b1c4a9c9d51442235416a42c780e2226c483889f0a1e432404b80b502150a1e473801d0156010c562801d016212b414382c6895b355457842c78d661bac31d82230daa330c66284ac850f1acc05880ab003a18ec1e48eff1da2407c69387a48163239c055801d1e121ba437382c7092e388c44080b107920a1a058c52b01621cb42fe83b118ce01ac0168c4d21e524de50d817f13590b1e2c388e70dce00742fe80ab1e1218ec6c2872f1ed20ec4139894f058e3b4435987611c5619be0588c67079a034c74742c78cde10543b682c70add239e3e08b1e904b046c300478392e647fc3c147a3904a283a23bc187135d09b6510899d13ca282c2ee81578b06254a055c0ab04d2099c31d81570652071c58593510d6a19ec91e84ca82af02ac1368267003a1b9c36b847706564054023815720b609a41f1921f274e01c452e8e5d16b21be4512429b8f4628320abc8e706563c24056829b02ae1e3c082875f1b79239e1958f09015a168c5b1810f02ae0a6a23bc6e7003a02ac13482670dae11dc579921f142a239628a807114ba239c50147a3947225cc14845159c82266c4da82f113c511de23b87c117e23cec5be4477a36a01c490f9463147e0a744f78477141226649c189f688ef28545f38e4111cd)) (q (ReplayFast.packedGroup 6 0x18cc38d89fb0c5e15f442a87a70f7a28240bf86071002336a42ac4a313c227ec317934b13961eec3038c448af3128c4f08a030d4e41744fc857913fa23e47408a030d4e27e42bc89fd11f21f6e2d487668af3128c4f08a030d4e41744fb801d0c6618bc2b489991bea22e445d88930cd62fcc61189b289972eac4e544a393f601c43178a0309461a9c35786ad140226cc4fc8439099627dc175858b0af21c5439087230fb614f22bcca0309461ab44fc850d0af21abc4d986a7140227ec00e89ff0fb221544fe8cf515f228222bcccf1099727ec50184a30d5a27e43538a01087201c431784cb0af200744ff851b0a7a22545e78a0528de114c7768af3056e1e7c2c9c4ff1f0115e625184cb14061ab44fc89fb0b2615e44cc8ee513f9132e4fd8a030d5a27e43538a0108721a4431787a70f86282461f8c550b164c6a251c4cb094634a45be44a393f6128c4cc8c4313fa4a141598dd30c5e272c1738cbf111e2ab46324d298f82132a66ec59f08ca199c021832f213d310e57984cb99ba310c21b8c3f141227dc251899913f601c43178a03003a27fc28d858f1a52280467a8d89099627e461e89ca9a5333745018639140a2e346b68a870326330a66ec9f7094626643178cdc988727dc25189990c5e310c66eccdd13f9310e5018af98f7a4b8c50244a39406128c4e593af16e613e44fe89f911f31ef43d389fb141200744ff8607183513de31c8800894723e450484a313ee2be43dd84f695f323e450485a3176913de4fd89fd188616944fc8af90a1a28043ec84f6988723e45048bb58f7a1d9a57cc8f914120acc50187bd1b1923e612a82b30ef230fc6948a0119ea35fc4fb82e311f236d448389b310862be46e982b895f30ccc4fb8437140209ec5018af9176a310a6bfcd291afe28026c9c58b264135fe3d783310ef230fc4fd862f14064f9c5b189f91aa227f2694cd291ab30cc482d4d29940618e43bc8c3f04aa09ec4fd80710c5e27dc8ff843705c61e040248907034e224c33d84291a5215d42d18cad13f934a63178779187e27dc0948287136534466fa866b117522d645a84e899e7282461f8db499e31eec4fb40a5814a22e266ec4f702af14840ab4cd78626099c0ed82d7162205c406b4ccf9eae1cba585c5a31615328e5dc8d669837162c2ec8ce5117222dc4498b591146306a597c6070bc61ebc5978aec976715d42d2859f133227f40bf8bb298ff16947064c6d98362822633d25d1cba112c6ce81c70dae18ec35a86789887272c61f8a09153a27e44838893141200744ff85dd0cea27ea29ac1af0a6a25e220dc01d083530fe504801d12e5194e2c5869508721b7448f865283671a5436e81b31e2530f62cf8bdf00861ab423287cd0ccd306e494851b00e217642a087710f02051429e877d09b608c462b880d20f616d2605c51b0ee216d443f811697d31b741bd81b720122aaa5f3c2fb096a2dd447c4be183361b3a56dc31b0b422b6a5e8c25b01360a325c5c04106362e2635893fc8a6b1c7439087250a692da640787e088631d04798865d0cb606bc2184b658d2627b25a8c6430c8a49da23fc523087d11ee23d847f0a792c7e3a48fd287171d041c542118e7e08420f3c73f03cd2c2e2b48e2a823b487c08e48018e762002578c7791e15143e038850e92bb0f4461e48218e9220824a9c0712665253e3bc93168a574e9c29548e58a92230a46ac7411a21012639e8048919f160c70045278f76149a106cf7f041922a693d9294911b1ecc9c148558e7e215241dc74d1b31209639888a8900f17b4467480582de50ea3f3c7312841131e39e84c68fb31cfc76447a385662da23c1c07118d912662c88498830f14a40c3473580562d92364c7351ab1183e00c860e8b8f1dcc2e346758e7e36ca337c597100d049e39d812680df01bc533427184e22fa22e6c2671e690ed671183b48267099c679412f971245e208fc11f129d0496092894e81a303444a740a7814e253a049c093129d0226044894e811f023c4a7407780ee253a00bc017025d005600a81328ac700540974135802a04d206bc01501ad150e010851900e200942a1452b9382269c512914314290756446826703aa014c2e682d889af271c5998a2a80a70f3402941d581a64764133806b03aa11848c885b91b86071c0ef41d581660754068924916d9125e4de85e313710756069804500d6476413380b317fe15b474990ed038e0aa42d68ded0ebe491a069c267016633cc0658bdd079a03a4029888d0ada048474985a301a6077c7a1894e81a7412c7da40b38e521cb42958e230a52034c16d82d903aa43f41e191f5111a02cc6468121008e2444337412188c216842b840b39c461cb406982db03360b64090828b079a14ac1e483c303aa125c059818909ae041408485a1008d135e52f8a35135228144ed84d7142d0a2e784909c82431cb406982d9079a14ac00e83c9026a0b6c711888d23ea0f0c29490fd03b61ca414582a9092e19bc23085710b424554090428b8e5a034c16d8e23111a0b648fa83c9078614ac29490fd03aa076c394836702b60ab41458497146e277450385630cdf412c57f4563943211848aa8571152a16844d544979c6a125a145c0711cf6270450a87b717462f8477140d39c4614ac396801d01a60a2c1e48c3103363d44708428b8516388c06591d90aca) (ReplayFast.packedGroup 6 0x4fc4346864503ba085c2d444f794b202445b8809114b2156c49d86c5003a487c27b40fb9cae02640ec8ab30b521cac07d8ca089ef0f8c75d8ad3144e28d45258a611482362484584f714a52dc66a28db10f7a05d43b4800f059214043464ab39fea0c748b18c2e9277156c04887c1271a416a424c63920311c3e33d81931da1170e2808d448ab729642ad870f0662024418c8cdd0b860cbc192801d276e157c8e28e5f0ecf2d2c018470f8122416c2ad45c3812229642ad86390d12416c19288488ab72964048855f14b21d9c2e1809116c63d84022855b182200741f18dc31276293c50d89ad14721c3c515851b1172344444989c7156619a408e493b94b2024460887670ab6170c8a58dc3003a0f8c3d38b631ec201c4225890b117a285c5138df51351170e56980910ece170c3b4876d0b3e1ef43198a3514a6289c6288a608b871d9c04885c30ed92186343846d0ada1e940b893de8b87296404885a31f0a1d9c0388ad30ed224ec00e87bd1ef60f8c43085c2927729643b380911822333c2adc7290d0e156c3b64861a43e2d0c44988b7120e1df4387455f976a1ef46a280cd16fe157c9fa476781222b4c50b801d0ece0ccc19585a31386276c5da8a611cb20a1a3b3ce03142e2b4c4d4886113b624ec5308d5f0ece3db4018493b9352380c00e8e59127521864d48e03142e0ca44e18fb30ecf26a400e8a4b142e296442d886116b222f43b38a611cb22bb46fa8a531ec2289a3b3ce0314b202443de8d450ece3c4430285752745171e29d8d790b8d2b7672c8d669277276c50b8d6705f224343ee817f235d24ae3038ba6908b09a46e98cb689ef13dc45b4091812229623a0cd091a8902466f58d451a1237ac3de80cd1a8a0fa43538091003a1d04096893b18e91d0604889f10d4e294c3578a410e92270c4ed82e5036a095415c8845174a01b21d5c9d5132a27242748cdf15b902466f587bd1b62351400e83c31a1202446538a4b1482289c52c86a71c06143452987d9146902466f587bd1b620f246a28d09078602449d290f1125502466f58db1079200c46a287bd1a120f0c30283ab0e822dc404889d9144a143450a92f9147e269c293817f0afe4694430409180621a9c76c8a3d1446275c7ec85270f76175c048886096e335143de8d090b522eea3a0c6ad0d6629421d5cdeb1b620f240188d450f7a34241e180cd0c9a35f4356874106262eec37a83ab167e07348b880d716211d064ec83030e82095c4e18a171c0606d41b48b709afb35146d883c30c0a35f2495c7bd003a16a45dd892a9bd7007452c86a7244e2b4c5308a53144e1ebc72c8a351bd637ba712ca110bba286a6f0c7af1bc22bb2710c4ff0da9387e3538eb096032c0425941d18bf60742706c4ff001d380635283090eb137ee23c8591107537963038cd49bc31434a004dd38d4e3aca6e1c45b196d2fde1338bf69b7b166c0158607219203846604db38dba2aaa6d6c5dd238129c639b8a710e9a050ca0d4a7186d223d43ee8a711c4a265a538ca71005642ea028c05f0de201426d4cd090f39366644689dd132a27348c289ae911b0cd44e489cd273a26bc4ec8995139a22344e78039003a275435189d10bb2029470448cf8a1a233a446c6ad0eda1da44e885750b3e274c423888d0f7a277a6c6c63d01a135fe6da89c09a53388c72683e09a1f053c0b54cf38e721b649004cf18a42292a66dc0cd001d319e3978959191a022474390ea988709ac7104c238bc6306e3d88ba88487057c1214bf3949227645198bbd134d2ece823899505e227225becebf0d112d2e5258a351352276c4e182fd17792c8e4d1809f145d2be60478089021522ce88787808bd317a44594aa1a31e034416986430d1d0b3639582cc951f14842ee92570a9923de18d88f6818b23e42b780c50d0d23e63948a8f1c4523de0658aa1221211ac8bc4579981a10e452843c18782003a265d18b026505ae265816b0ac5132e94c816b002d128e1bf9030886f00c43da8a06842b114c29b40319406132c35684a313c201c43178579086e08545048c3f19ea1df448588bd003a27fc018905d0eda2ecc4fb403193f6280c25189e1099621544cc858f0a3616bc21b8a01006218bc49482e106260c6418e89cb1a1e2fcc4fb89b3013e226434b8b5b00522d2a42ac31f12ad10de21b87bd0996128c4f088811332280c3568f11164627f44fb801d10aa27fa2bcca0309961ab425189e10f4e2c8c67844379406132c35684a313c215e43d38b23086d15e650184cb0d5a128c4f0905d13ee00744ff8c3f141222044cc89fb0b1e15e43e689cb0cd7027c6d645799406132c35684a313c241744fb801d13fe30fc504863913f618bc2cf8bb313fa200445b41d191ee0742265c01d13fe27e401884a313c227ec038862f140608545048c3f0f5e306c6288607140227f4353856920ba26644fb8df5116e22ec5ac866b18ce26ca10ac4a313c2280c3de8a0500a74b8c3cf83c3165500c625189e113f618bc501801d13fe15e45008a05006227e433a889511262f3c483946f15da114c5048eed0dc636c46a284ff00a500c62518a030af22804502863313c21ab47c282150d121a1c82e8b2b1366036c0ed845f13ee1ef41e6803119e6132a2bcc633140615e447c8f8513f923e625189e10af222044cc8a030d4e41744fb801d13fe)))) (q (q (q (ReplayFast.packedGroup 6 0x19042e18b97243d036e35786410b862e5c04c868903ae058400e8a8f01b629145278a1b13ea0f8c49540db951e1abc5cb864101321a1c229868903ae05842e1801d12e2036c5088a3b0d7a27ac176938f006212544ea8f5508e912563a4817f1ba511d613493270f061b6452340db951e1abc5cb864101321a1c229868903ae05842e1801d12e2036c426822913c627a42ee817f0b0618b445c88b7113e2d644518c8f0b621c24258889b0dae313a06dca8f0d5e19042e18b9701321a240eb81610d0e114c00e80db141e389430384e90aaa227444f89cd16b222e48658ce315da282c24a8a1281b72a3c17686af172e190404c868708a61a240eb81610b8600744b885dd1256305c67086130c0a1e946fa8a1f01b60f2c0188cc308ea42ba670c5dd12561abc45b88c116b21f746b38ce913a600c419482691e4e2bb451e4c1782fe0bb42ba90cb13a601c41bf88b2951f1abc5cb864101321a1c229868903ae05842e1801d12e2266c4d089a3132e26b43038749182e26548da8a8e982f265c3a489a30a42177430384530d5e432c2ba8c8f113a227c5ac88b915da338c4d2899d092b1254334497192e2268c3b889ac92e325c43b88c1714220bb44f54971948a286c23b89f5016e160c17689708aab181c2aa45c38d0e170c27b45558b06155260bc71f0e3a1c4c3b88a3b0d7a27ac4d1858319c2323a591ca4f143627d44d681571489218632086890d0e00743978e670a5e376c367855f80be30520b0c6410d0e00742af8c111f0a388c684913d25c61e944308ae70f4e40ec0b385a3006211bc94680710bfa0f8c11e81cf0ee6094ca209273023a327c1d88161249e3c5c4498c170a362c8a6f5cd091dcd00fe00f8fa7007d374e17192e697f31adc0e382a90e562fe47ab4295852a1e4a6e1c11f00c130e61338c38993b18e43538678927702b437980348c2324ec32086e70cee3cac0968ead193911be3978e23083e11bc27e890f0c210fae31d83ea9b131cc466b82ff11d61d526bec26721f12cd62ca809f17b516762ce8b351c0135e694c85729a4f464c0ee4cf18f56293266fc5fb149133763cf82b718774fc461d4cd786ea095c8304ccf84f62ecc4d882e71325331e3d58b368813102478e440b881616c47c384d312963a42650ce231e4931a60ef8bdc98cf39143be4c2f8b1a33e44758b431066356c98090548a6709fc2994bbb8e5a45147114bb587a61d5a5d3c3870be61e1a381ce8b0e0618c25c8d1990ea52df633b85c10df52dc634f8cc696d3101c21f4b518db2322a434c09717b510f622b88690879225e18281e884c718dc13188168f231b9c58d8c93183e1e4444b86b718492d2e981879095bb1f4c3f588130f9e101c6ba41eb836a1a8417f81eb16d236ca0f5c7eb0fca07aa559d2a705b11bd637a80f4929f178c51a42a38c760a8c7998f090cf124ee31d8f2b0dce3e82467cdc50aee10a431493471f0d22863598b7a8ecf116c3974685a7923d5a247c09717ed0d163878d6c8523228476842518d4e2df211cc31304ce335c633418b84721b420b6c16d0ac5058e2298c6881230ca4718406980d2156c5204069812229640c58069029a00741288e0b02c64dfc4f883450c0e1a144d1416394b201a45cb8a16829b332c18e812f1ba901a600e825100d2062c2ad8a590122285c8e287c10aae00c40378f05169501a64e18a5903161d9c27c806904a21de4048814d0dae3dec4f889db146a18e45a3414d8ab601a43b38a59031613e42d2825107a202444678a53052218e45c68d9b0e1e44cc557848f020e05340b1429184a22b4c00e8783120e224c70580710f621de40c5855b14b202445298639171a366c387846308be10a46e28291261a3bfc22d924c919f2b4c6da84f913b51d9e034801d04a239644f889a90d0b00740ab8a4a868b1ec45d64069803a09443d883d10ef2062c52c809110aa010c34283c9079a003c2dc84631ece01a47bd82c90ed201c44a78acb0f3624241a285028d0b29640c5809110aa010c128855b0f3e1e9446787290e5618e4322868516a207c492c8d270aea09442ad8073249a1d9a342c72b05be3abc34287631721233e42a86870d12036c75281db17563d1401891b51695094652c809104a22dc4530448d90aa26b42c1847700e228e41f1848d188a22e446089df11261f7464d809717ee0d9c48289c7089f332c8bb4251812229642ad818b14c2233c6a28db10f7a05d43b483e90a024fc47b393cf09f619140ee8b9703fa31d425482512042113a467c18b14b2024431c8b8d08c613da45aceff03b91a367c3889d168632b227bcd45187636c2136ca1f148a28b46c48a3c8317156c520809114b2156c27b8ab3031629820cfca4f113e22e41f1902a8317289c52c893b003a13dc048855b1566487c5d38a170316292c0cf874913e1067e2bf801d15a6181c2ee902b117222dc44f8b59114615442a68add15da16d405a845302221a345c686871c92067c4eb87290e560f8404a418b974e24ec0488a590ab613dc559921f003a233c1368bb51422278c4cd88b503152ed65d3893b003a13dc2ad809114b22acc90f8bb5119f28ac4fa8477135a24dc4674bb5803a292c0488a590ab624ec27b8ab3243e007430385dd1759062e2bf818a974f156c00e8cf114812ace6a28bb51b621ef40ba83e90a02) (ReplayFast.packedGroup 6 0x3d84150846f23520ef2150c2a1187d11be48e84f50036125c252801d002a0e3c1d183a101e21a845c143bd87c6209452e40f186ce0f8c038874d235221e43aa88eb16b232a42378a4f0eea03c423283bc90f301c437e8cfd1f7e331c3eacb751e710ef612e836707c601c40158755104a23ac5278a390a36229c60386330dc6305455f40f18e9a46a40388fcb19d103267ab87d4802b2ff4670801d123a13d424b801b06461ca43968e23055207046848015030621e407840158326065402e8a8d078a03241de801502ed2a36038874d0ac60d8c5468fcb235233a63aa88eb16b2254a670c4f506462ff43968e23055206fc6e84c8f8b4215aa5fec4f51a122dce2d093c095a34464030497387c24c2c08440f18b4214242b880f1055521e6230800e8ca30e948cb8b2915a113d600d8323003a19441d284f48ca3125c252801b0646037c23c8c8f0ca11f561f082aa8ca301c43a68a670eae23cc45e88eb11462d645a1801d07c60f4432887d516e60e3c13483bf06ba33dc1fb81790c591f56038874d14ce1d5c4758b59003a0f8c306827b07a211dc3ea8939145a28ec5ed90310ee21e0c0a281271f211f56038875711d62d645a1801d07c609ec1e88ce917b6025c1ce87810efa049c3ea439d987e0e3c1ce465191d62d645a183e30e9a299c306807100560cfc12e8ce110f211dc72e897312f60de436f8bfd19d22de43284ce98c0e28ba5fec07119d121e619f8ce104ba23cc45e88eb16b20f8c3a68a670c1a01c401588791cba25cc4bd83790dbe2ff4674c939145a1946026886f0ca12ff65a18bfd1d1133864758b5907c601c42378ca908ee21e2654c9730f0121e647988bd11d22ce447588a316860f8c3068071149e291443c8a38991f1d348d44c6d8e9a391c3ac4c0796b24a3a328cb430a7a194420484db087d2dce4ff8c6d13f521e64ba8ebc8fab15ec5bc87d4909f01c44278ee31375213e03888571df61d523ead0851f21129648e87d5123a27d443c84970e623e745b9892508f220941b3884f04a609a47ab89e1080612944f34b7380361a844d8484f864624744fa849713ce16344278f3892cf146c2ec858d17b5247600e801b0d0b0e9419184f58f7e03d43c981851651125e27a8323092e0bcc34289f5180e025c4f3858d00e21a843da8afb11d62d0c00e911f13d51a1624b82f309ea24744f3858d06461eac342884f91d62d0c4278ca911491a1624b82f30d0a279a48ec49705e60e944fa873100360e3c95087731f3a0d9c4f387d50f02241c5f286858d4233e227ac49705e6006c34284f51f391a1624b82f313ce01c400d86851eae100c13492a104a6249423c891d094b1634252851b109d247624b82f313ea006c27a46858d221a144f744a58bda1dcc0158cf91ab623ac5ac865112fe1df43c084db04624ee224bc01b0f6a12947ab840304d226cc48e847900e226e42c6801d137a259c3ba85d909ea271c5b98c8f19f2356c4758b59092e25fc4bd81272771323e7ab872b0d221a146fe8fca96e71b5c44d890717ca33e43488685138113d600e8323074a1efc07a92c7030a1002252c01b1372163400d84a506462dcc60389c7003a006c4df8497937a125c27a4b73812e006c25287b5003a26fc5b98b4311d61a4c5324b73937201c44de89671d71129600d87b516e60c8c15482ab038207241f08dd11382110c31e86a908be30b425281010951305e31e86e9097a1b4a5b9cb731707441400d83a317063c244e14b83888e182c4e04b7380360e944e3838f13661dcc1b389b900e226fc7f18afb11d62d64a25877e951f1efc1a049838d6211942d080c4924722dc314484986562e0c3538b730c72507c3348b451092071c7d68269020248f42788f070e12248c37d48618f6a2dc2138c31b04e1155655f8221267511c62808e7508e1098635a93b316ee0ca40e381d5123100260e380090cfd08e612f826081070c4c39687290472020c87640598a9a2d7c44e85e117de2d0c15a805888eb1764516446f93f6282481889fe869b01c452e8f0d25ad0a864b98775149d04961e5835d06be046c5fa81250c8e067c55486cc852f1a4433b8a6c833f088410f8125023612f40304161852e27d206dc22927e5026604c847501b60ccc35786410d12075c343895708de1cb4430409988ea036c3578333172e190404c868903ae058436285c3003a0f8c038868708a6255c75d834d1bbe4c146ed8c4f0dae1c240d3819f0aaa0a820cfca45143611dc4fa8a2b0e92067c2a647098cf6105457f45558d5e190400e8b9701321a240eb816108ea036c2e183e30666255c75d834d1bbe4c143438ddb189e1b5c2aa86c500e2114c3b8877d120e242c44f88bd01fb181c84580fd0a9915560388a0f13d228ec51689d30ee2226c171825506fe241c0248893034e3cb47bc434d9d761b1400e83e30c821a1c22987090aaa3aec36280710c821a1c229801d092a0d345178a1d1462181c81c434d8d8a3aec24a80710c821a240eb868708a600744b886051d421e941e5800f24864f3c36a845b0ece0d340449239151e32b444a8893179e241ca39947106fe260a547c4390c0e28824b8c54d113a227c5ac88b919c62884426caed14451c2675d83e300e2291423b89f514721d24325868c8aab28ec3b8826c892b1c4c3a489e7052f0a5c4f644758d5e)) (q (ReplayFast.packedGroup 6 0x1e4c07a86ef02b20c5459489eb0662378a237c7931b9a03d21a2c34508dd0b460588a470ef21ebc1688af3147628bc1f1855513aa155c8e282a11aa228843568a488aab1de41f18a2f05a22bcc51d87af0162291c2aa8031054246046a889a3144216947544555a38a0b42297d1c5006112ae27f8eec85a31ebc08089bd14220b444d18fb305a2268c3bc855505421c7438d8a110162291c36c87af0e720e6408089bd10ba216c4628893202e2d6432e89d5034e09a451783e30b1e1e1c94e854085a31de40588a47073228bc1f184ab05a22882255c6d9191610e42c5891f11a10b463bc83e305a2224c25542d1942202c452386d9120e0b4429744ab8ef20f8c2aa82a10e36284452580b1148e1b6439c8399020226f446290170cba27540d3826906563edc15682a900ba025c2554555820226f450880b1148e1b643d78783121a1f747d989a30162291c3d78a2f0ef20f8c6c98a21020226f45088db50a5f27541958957149112ae2398d29076f19242aa4399820202c441843458f860c941d286511bba056407a42478e9a1722083c7bd02a904065248099149502c65ca80b10f822842058cb95020e02c44ea81011442405402186b30f7a091c3b183450852072c1484345972a1e9c3de80b113aa040451090151346041c4de83e3145e163c3a280711ef23d8452442918b8219dc2578291185a1bea148c677095e12ac3748f7c848f02c44ea8101144240544d18a2f0b1e2e543de83e300e21acc52787a719de28ec0e58a4b048e2d0c40086811b8a0a8404b842904d219dc15583991e11091e0808a210162275480a89a3020e26f442d90a0839718e45244107816227540808a21202a1acc5ca87bd149e0f445ef8329038e167c8ec8bf9145e28ec10c8367093e19ec33f863b1e421b5c569809711f5040623c80b113aa2e543de83d107c602444de81011a22268a080ce570162275423c8a4b0c7602ac33b923d1c7102ae195863b01561bac374852f1ada4c1466440918d6a183c19481c70122086402281011092232479082b11eae2edc33d8247088a02ac37d40b1868a2b4c0588099149102c65ca87bd149e0f441a2871f145e072c569863b054209ec4de8ca3020e28844408e9d01623e1445a8d6c820f26f46518b950f7a293c1e883450e3e28bc0e58ad30c760a8413d8479020e168c51d8eff076e383c6c289eb052202c45a34107972a1ef4527873d06fe0d1438e871f145e0f8c4de82f70b16400404b87a70a1a2c1c0bc8479008e328c1e881cb15a618ec389876d063e27ac08380b515c231f40d386790e122e340584ca385ee2e543de8a4f07a20d1438f8a2f03960f8c38e837f0e7a1e9c359875f0ec22884286858b160e05e43c7809720012c1e7d28630868b2e5458389a3068a28ec2d18129137a1ef452783e3050d0d166a08b950f7a293c1bf873d068a27ac65189070dfe31f40d388930e92152412a8a2f0c1a371440f84290c6619ec72bc6a7149135065ca87bd07c5328e5ca87bd149e0dfc39e87a707c61e02583cb950f7a293c1a289eb04aa261c5174345972a1ef452783d10f4e0d1451d88bf134628bc1f18ca3160d22fe44085a3117e2c2a1a2ca2f0a922e543de8a4f0e7a09ec3d385ed0aee359c483890b112622f45838dc50d02268c214809711020c7c510850d0c6205e43c7875f149218e42fd8344847f23fc6a04219838e1ad419482190cd208fc64292b6972b01a4524863b0d4e2c7672b879c8b271e7c2c986cc8e1f1a9c2ab8b1d0c722e545c68d6d21b610543874e5798761e7a726c3c31b6117261b08a4c858709a416143158786090418a85c89c97297c52d87bf1c8b1e743cf83bf1826390627f85011dd938ee6cb8e319aaa3942717c15d075a0aaa466c8a311391fbe643879b0a05062e0c58e128dcb1fbc46686e499b71ef466d4e2b9a660aba0ddc1bb250d380e1938f4e9c030f249fd8c089bfb1ef43b54def8c8201a232cc9ed13c6265c4d882290cb2279241fca47107e27b2298c5311391184630880689bcb1a5c4e04dd3942624ac6e8c01d148d36864d38a4913de17744954d6b81322982249c49320f1352e59c85368da718ec369867c80a31aac0284d378d3e273a5fdc7b519fe165c5fd4ceb934a38ec6754ce993aa43bc4ff4ce18c7a18fc1f0492f83620e144974c3f94be276c17489f0866f38fc3be41fd8212041c0fe8336980f290c303801d14992ff673c89c51eb627ca242c1c109092e3e5c786ce9797093474e4b8391462d6403883e31a9510462088e9895e3274c29089d4951b3b0c35a8242923b3794507487995e21df237ac7b7142d0b5e16d82d7079a035a27ad293140d12963b4876b0b3e1afa1d0ca0713fa1cd44fd4347868e358219ccd09002a0ce423287a50dc607b497186b107ce35aa19ccf61003a00543a681430672191458b846f0f0a0e82237c01d074a1efc37a43a19cde01c463688eb16b21d348d483e31ef6368219cc01d002a1d340a1807108ca388c2b9833916d60e8454791a907c63dec5308e5d120e2f943a986931a6d0e862328e230ae611bc1d0909088df00542328e230ae639b4619846f094a1e941f3879c894b38bc848446f8642003c7ff8bcb16fd0ef635894568743190c32280ce81e343ac93b401589ea129424b801b0e9a247400e801506ce0e3c1d183a101e2) (ReplayFast.packedGroup 6 0xfb61f68a58875f17b45098d9314150a4600e80b1052217844e64291803a02c428d85ed1b020a4444c86d90fba481ca24411d84ce09bc08e8c9f11263602152c5870ec61f04085859f008a1d7c8748e230f4e15d406a801d01621dc428d85ed0e761de415283c9079a36748b3890712160b4c44988bd01d236042a08e09012e0ebc04a42a58b0e1d8c16c85610f490a4600e80b10ee2146c2f68d811126241c3c1410b8b463aa40858b0b04e2388c54584711da9042e18f8b630b463aa4065937f17c6042c152801081ab03547fe88be81ab0a4406a86b31c6a4174189831d05da285a06ac2910ef201a4295826f01c6035418980b28a5714ac31d858715e600741da876101662db41818cfa876b18ec12683b48a5718ec12686b50c1e0ed69ae87728523007405883d10f660a441708e350a56098459f8669076914ae14882e11c6a2372148c52b0522163c4d3452b8f660f4400e80b104c20c4c59f86691c6a0ed60d39031120e03942954291803a02c43b8851b0bda1cec3bc88bb0c1e010c46e86b30b3e0bb41da8729052210a429e8893120e36ec4ed43b5989234241da48dd87a20074562460f879209bc18e90590c1e02cc16c8d8d1b0922ee00e8bf300610746683856903a122d628d89071202242c4498865117a15042da8ced204a01ec05148b3885231e23aec07b0276045a386c9e50cea27b2178c2f1036a2d22297cb2f13ad0fce5fc8b45088e4412176c6b3179509de1ba852e84330264246415797e22bcc2d4415599ae34aa083c5d907a201c402282ed215e02ac3dd810702ae2a5430782770432274a083c2ed00e242bc05587bb152a17840aa8107144905561768071215e02ac2ec8df51172224c33a87bd02aa2942194c12d0b520fcc1948dfc87e7176428a83f31342287c68889ba87e700c412e85d90a36170446e8ce528b622e204ec09d012e17640bf82ed0a361dc444d8ba9206245ec26d803106ce315c13483f3055e203461a81a71aea12c4386873918151c3636b852b108a313c71f45e1932a273c4e889d70bb231ec33a45cf88761784656459994720f8c33a4451a3f21e920f0c8ef21d902ae52e80ab08a2078442a937f14c2123600e86410d121a1c231845f06923072228c0ab03c216642e78c3d148a1f0449b8a1b08a200741f1848c8b9f16643e08937135a286c22885cf13bd12362468b228b3311440f080ab003a3c441f18a3908ee291438689ad0b3227d49a589df188a417450d470d9e0a02aa2ccc45103c20074058892b1592286c2ab89de88a3078422889f520ba487a228c7a70156297478287a701563c44522801d08ee28e41f181e1135a2b244ef8557243d078605586ad14b9069600e8ae704d22a4c22880190c92088457e8c1d0d9e078425c93c323e60692228ce2312e6191c6b043ed803a099c8678451190a0ab41f6815b079230c45d581df02d61802228d0cf0e522a0c36a86cf09ce114228ec19303bd0fb63948267190a0fb415644ab87920cf2055ca5d145612ac0558a570d2a26b42cc850d003a01c41f18a3912ca192c44a8bcf1de21c32255ca2b003a147450d87c1066201c41f18a390b1629748a58a5712ca22545e78ce714c2114c15b879f238a12ac998451d94ba1474386cd6b138d14765158a390b1600741f180710f76143405881e50d4614748158a450ad21c344b2864b112a35945e787070906298436b84530c821b8c387cbe103b91c36515850d0f7600741f18a390b1601c428e86290c0a07943ca8a608a3b28ac35180b10a3622e445d88931aca14f44b2870708521b5c70f40ab9166271c515801d135a02ac50d83e31a2102ae28e89df0156297228ec9ad14ba22cc4e382fd04f61f0400e80b10c721a9c387905d14723a5428e870d1a762bfc0d38a7a81571a9c2ab8a1b1166271c515801d07c634444d6832b0eda01a45c687950156436c3ae8e1e916735ac52e45cf85f2007405885cf1471212600c84691c6d20c61a9884e8a5318f42948d60882f18f420b86768e8b09ac8a24739960a00743a2860500d21ce433f87958c761a9c5c68d6d1bbe376c366890f0daa424c111896303b91ce600e891d0e8a1a6c05887710f5e3a8439c8db50db21a5c4238df90efa24244868d650fba1c1c31083d907b619a417582288e8b1d1433f479382a205aa3b9c63b049a19e224fc49f17ed19a61b3836f17ee00c424fc3c91812343c5d54091838e1abc5a086691832127c04847458132172237dc6af029a03ea34dc5c1137519fe2e08a3e8b9329042e0c607073b0074058439985fe06d45ae8ff0862b0c6c96082da85a3291451e8aed1a29091e3b888b2820302c45268a4f0f5226f434d8a2f00e20f8c2c68cf918a623ac38e8773073a2d0c57540b1949604044de824714220b4452787bd01620c543c9879501ea1bbc0ae839913aa04b45fb8e43006227ac19589a3269a28ec9718a4887330b4452787bd062a1e5407a8153048e28440588a4707321eec08089bd0f261b5c0da82f70aaa0da40188c091b523a5c5244315820226f41238a110f760b4452783990162291c1b383150dae1bb478789d5036a0bdc2aacb4d175d0c561688a4f0f7a3b0457a8e38848f0b4452787bd048e292c73883151f760e9c5ab8af51c250c5652582b70c0a2bcc51d82d1149e1ef473885d7145e02c4080834513aa))) (q (q (ReplayFast.packedGroup 6 0x146c2f6873b0f4e1bec07089071202242c4498865117a16c42588def0f4e035404085690e7217b467283cd190e0f0c18f801d01621dc428d873b02f63aec0238a0b136e15043168629050e025c0bc8505139e04143f782670e5e310c234808e81ab03546848081034603520b2cd0902ca0c4c13381d1175645d40ea891682cb321c09dc55908da388c550857282172b3c3d285591c45038600e80b10ee2112c3ca8d9c81ab020400e80b10ee217b439d80e101aa1ebc818877d06ce1b5c0858c85093e0d6c72a844a82171cec2f6808101c203543d7801d01621dc43be86d720620d9c1398c6115da0c7430d920711fe327206ac08101c21de490f808101c20354326890b117a46d439c801d0162241c449810a81c30c6447385a90d5a416a06ac5ed121622f48da87390c2618a4282862d003a02c428d873b120e224c2a08771120221942da813b0b6214f420384d3085201ec44f88c5010214340b28715037605fc0708a0b01aa153a13bc4531df106ee4d2899d0db21ab40a68b53132609e432e4165803a02c428d88930a7a10a444f8c271f0e267406ac4530d5a053477c40818bda1cec06a8739010215d40b2827721be06ec3d38291120e242c45e862d0c26309c4d34291852202040dd87630f4e035413b90df003a02c43b885ed0e763674818827306ce127a085c10b02390b5e8a0853c84e7007439d903118c20d9c13783c926fa30220ddc0d504ee02042d490df0aea007405887710bda1de416b82e106260c740dd82ed04e6276c6dd8d390d7506ee189827721be06ea16bc0d504ee02042d490df21e21da435981bb04ce2cfc28e8a5905ae020e04190ce84ef02042d2827714490ec62f687af07610ee600e80b10bda1e9c1d8d36b206109de04081650aea035439c801d01621dc428d85ed0ef21ebc67288b9116e224c44f866517063e1c51f41658102007405887710e2a0a4452881650b4a4caa0b2c165010215d406a8739003a02c43b885ed0e76437c50a87b31a1a05fc4d34165876205944ec837f04ee28520b2c367003a099c1898669142a0f0c3e083fb02ca2ffa1d8c0810b4a28941488a510e2a0074058877118a10a46040857501aa1ce400e80b10ee2146c2f687790c9a1ebc08e8367076216a406f829119ca22e445b850f1146025c2da8bf702222764604837500610ec600e80b101aa1ce404085750c9a04743d7851b0bda11e4359829120ba28543348cbd13b104763b8851b0bda1cec3d79031120e2404485889310ca22f429e85b109b233942038b01087d020606a8739003a02c42f688e70f5e0474818890b117a3394040829119da2852148d067144902062f687af003a02c408e9031120e231404087190e2a1dc439d8a510db2103c4ec829107da0122148c40f01aa04740408a5107fe1de447383b10792007405887710e72146c2f687af2062240443285b5022209bc80e83b9026e27644838893052210ec01286d9056606dc68f8c5711f61d2a207c0d50f5e0074058811d2062020452886d9120e231438a87710e760c4c3e686910cba069c920809711f628fa1ffc5ed01aa1ce43d7801d0162047481886d90ee2146c48088650b6a04444838893118a020438a873b181200c44ba811507fe27643e68c850d2234d21ffc5ed0e761b6414882a7004e0fb632e82e10d221db2148d0d9147d047606a88e70e72007405887710bda0d9c08e829123fe481c60481111fda21944808aec852300743348a14823b0d9c47387af0e72007405887710a3617b439d811d116e042c672888f10ca16d40888c09006247fc1b783131226282a08ec3670f5e0074058877116b2228c3be85b10b6a1b5c2588111181247fc22587cd190a19cc369410b86ce1ebc39c801d0162146c2f6873b19ca042c916837f13362204505410b8216163c6768541091e2732085c3ed0aee326c04b8bf7139e22044ca40818ef2035447387af0e72007405887710a3617b439d9031120e24044858893113e219445e85b519ca042c08e881701020ffc148831312263aec2878a0b1a1a025c67681790f1e26721ffc64d0e720074058922d04b20fb42bb854321b2148c26c8006823b042c32680d50f5e00740589031121622f439c85ed19ca241c44f88930e760474148922d054a0fb64d08881143d0a962bb8f87081e348a148c9d3139e1acc467411d803a02c42f680d50e721ebc818890b117a339475a87cc8217007405880d50e72239c08581f70ee2146c2f687af2062240443285b1121622f448388930e7614f426c8407142a22d444187f282170074058877101aa1ce428d85ed11ce1ebc818890110ca16d42d8890b117a241c44f88930e7609ec672829118e6205c01882530792042c08e4291947e15dc7c385431a4601fc4a5840e823b0b6405a811d03ef15dc51f418786fe285208ed031120e227c8648a3e82170c7c0dd40d5823a239c08580d50ef2061c9d481bb06260fb20ddc01d0162146c2f6873b07fe022e3d787710115061e08e88e70f5e042c06a801d01621dc428d85ed276e0ebc14881870bc236045dc84a2830f0c743b6801d0162146c2f6873b0cd240c448388930a82025c94381bb03ee2c448ba80d1190e119c0c34291823a239c3d7810b01aa1afc3e68290823b042c06a801d0162146c2f6873b0ef2167c2c387a70f821d8c08e82a50522) (ReplayFast.packedGroup 6 0x146c2f6832b0b4a3e5c6ce8a3f120e242c2bb8893113e22f408441bb830e007405880870e7203ec0188a25142a0dbc1d8419d8bda22220c3c01d0162021c04887390bda2fc40c385a51112021c03487c1056e093431d8592830f02445f885750aae00740588081010e46cc2d486b3147e04a639d89a7165e294207dd1c5010e285407d87790122471490f82690e72021c040801d016217b451f8a251b42338c1d8832b11720d9c15580970a1d03ee07d8068821343242a0862d016a025c0bc810881f71de404891c5243e09a4040808723661ce400e80b10a3617b439d8e31033a04a48da818701f6150429e809708520aac48d82af1f72017c10f82450da233146ed92fb159503ee040801d0162223c4498b39120e2bb407d419d803a02447188779238a487c1348081010e46cc39c85fd01624054359824d0c76038c6ef818707d61b340308417189a022408f806b18bd061e8da833f0ee2146c2f6873b06ce3c643c084cf120e24044858893113e219445e85410a7a36542d885b50c263e6c29284070ea104a600e80911c6209a404385a506564c244ac809707c2100c0fb8779238a487c19f8081010e46cc39c801d01621dc428d85ed0e7615044478893167221944838cbb0b6216d4168812700fe1d4207ec05b072e05b410d4091810e276407e8091010e020400e80b10ee217b44f7818704aa28544c389a70b4604a414389c0830f2bcc04840fd8122021c07e819d0f4e1f0452881870e32021c00e80b10ee217b450a8d931b6a261c51289c1158e269a0c3c01d0162020404380910a9203f40ce87a70f8229443b885ed13de251450a825515da1b640c382e3098e261c10c89070092028404d88c51086193c0db84310375086600e80b10ee2146c2f6873b0db234620ddc7fd017a0aea0cec09101fa021c00e80b10ee2146c2f68a510f5e2bb46c98907144a224c4058af31e8235fc50a4091810e020400e80b10e7246cc0488a3f13b215dc3d787710a3617b439d810d120e24044858893113e219445e86650a82436441985b10b6a338c2918189103e31cc74d875c831315dc7c3883312960a92086caed14a102460438a3f0c9a0244040808723661ce400e80b10ee2146c2f687790aee03f44a287af021a285489b8a2519ca22e445b889f17063e1a0bdc1270b62101c9dc4161920e32ec4c292a2821b15dc08640fd810e2762048c08713b202448da8081010e1ce400e80b10a3648b44478b39118503ee41f8a3c8123269c043c081003a02c43b885ed0122021c39c91b501aa05ec07e80fb111a0b2c3d993b50cd6265c46a899281f71f0407d8161010e02443ed416181fa05ec06a8091010e46d439c8081003a02c43b8851b0bda1cec3bc86ad0b761ebc0b08495023a2b24297411d8f5e17b44ce8d93134903f6043809101fa155c5f886ad0b5103f60bd80d50122021c8da87390102007405887710a3617b43bc80fd0d5a1ebc32c835904da364c6e989a481fb05ec06a8091010e46d439c8081003a02c43b885ed0e761ebc07e8337120e242c44f88bd023903f632080fc82f7035404380810d4e18e407e411d9b2a2eb4309410d86fe0472043c08701ab0264034408b8d5e167c23288f90989021e579806901aa02040488043021a37bc00e80b102f61d8435387af0a2a4edc3b8851b0bda1cec1d7808b120e243444987dd0a7a0f6c0bf808682f702040bd410d8d5a167c2328666812303ec04840fd803a1a240ee80ef167502463d780910102007405887710a3617b43bc80fd0f82062435386af0ec21d7c03483af008e19043d2808b0c0a241c480890b1126219445e870d0b62339425889b7189e31dc2e393c3006240b419e810d1d4a48da0c4c091010201a404c86410f4a1a1c34493f11a12349a07ec0910f3d03ee04080fa8123020404880fb8d5a086403440e1833a0772048c0e10f821e9c040801d01621dc428d85ed0ef203ec0c493b312c2026439c8ebb03761a1c2298273012209e4400889d116e03f213cc7390f82283c50f89d306fe0ee2139cebb0ef20584136874912e106ee75d87710a3617b439d87790c66190c31c8077066e38fc0b0826d120e242c6d2874928ea224c45e897104be19946728954831303ec040806902f7007432086870d12077407791bf1aaa066c2368e3c81f703843e087a70102007405887710bda1de435386af0ec21d7c1d78047266a01a4320808b120e243444987dd0e1a03ec018836f0a76502c33a89be81f7007400780fb27860624881810d1bd6388c0b583b71b4d03ee3208c4f0d9e130c1108af90ecd022e3b885ed0e7640c43be8d9d01160d9c36b8269171d03863ce81750102003c28084ff1b9e01a206ad2e300d1020604080e101aa0f243cd805300d103563cf87c1010203542b4885502f61abc07d417b810203542b488551d761e7c07087a70e720c7c00e80b10ee2146c2f6873b008e05ec1378c3115660b640ed850109fe4b045c68e490c8631dc3af8783120e242c44988bd0a8218b404b8179021d05ee06a808110aa03843cf87c10f4e15a439c831f003a02c43b885ed0e7601a40bd877d1b3a318436b86a71c9e099c0618baa82f7011c75d87a70a36241c480890b1126219445e85410b6218b404b84b102f2043c7768ea5072103863ce87a50786258c04080d50ad21ce400e80b10ee2)) (q (ReplayFast.packedGroup 6 0x84a165c3a10c0e27fa109d155231a34ec2508a7110b106961e283cb0d8a007411e8f17034a073e04080aa834b08f48da86bb07c634ec93a81cf042606943f3853085231aa431c83bd19621a1c1e581d71985080e1fd820307f90116190804484f31d3453583411c8d09de0de86ab1a9109ce02c89f30e62278c3d6941a84e31cc42ee8d0484d723ac5ac889a84c3190458e405980b227ba0d9cc7519b5016602c89e7010209cc4fa4059845209ac00e805913c6279c13089b10366265c6b8826d94de33b202cc059078a3492135c059069e1e9c88d405980b21e9c1a787af13ea003c1b0879d09fe140477689f080b309ac4f3808113ea41bc4f3808113ea09ac0d9805913923d642d48c4a80b327a44f38081045206cc4cb858f13ea00746b889eb00e209844d89047197e225444c8b4315be2d6c45b8ce51a46279428286ad00b218444f64059813e146c34b81b518c630dc02c842904ed09ae136826b13ea09840d982710cb209ce6e389f084e31ab4a2b806884db1a9c130826b0c2227d2135c08113cd098606a89ee8367249403889e7010227d4130826b13da09b43b587690aea16942d1869113ca08a4828843913de085c4d88271069e0074342836113d635c47bc89c913c2223c44a81b51b161dd44328adf085a18dc2da81b312fa044a138c9e70a1a27a43ec839c84db279c04087bd13e909ae4f3808113ea1ef4130914b13dd09864f3808113ea0ccc3de826113da090e121806884c3279c04089f50f7a007419889e3066626c41a7832b13920b840da869704c227841b485550dae2c22130c9e7010227d400e89eb06620d3c13089e50a1a1f646af89e884c3279c04089f50f7a3c144f7425184ce2b3a126c6411ac1013e5ab83a7009e12e47094249838e2e6478788d2848f0b84869896904374b341244219803a26f20fbccd705d20f3a0ddc9d1026628b200fc01f004607ba0d2c9f31356281c51b8a4d13ba0b9c5de4045838e25a4793867b1eae110c20a80451c924b0a0cecce11e4105ee4d380cf144904ae4078660825304745288a15003a292451981290bb2020433f8a5d11121ef47a08ca71382379449889ef236627641718255036a0ae45f681e8825328cc040874114b9047600e8a33010229743de8a8d00d103ee3038cc0819f2b6c1388e22813b276c04f89a88123490c09540879766333c4d740858c720942040c0fb0122021c00e80b10ee217b43d780cf010209840428d9314a1021651187af0ee217b46c98a24810303ec0348af3019e027430287af0122021c040801d01621dc439d877902f60ebc35f93af0a2a04740bf90af006202141b3812882f72bcc126863b02f60ed40ce8e230e5e3d5c0d285730ad6168c3af8c331a7e1e820d2c567082a1b4a0cec63b003207041358e511f260174905913906560aa20bdc63b02130af479740cf81f60244043859f17e2285404880fb0b3e02743028509010e033c35980690c761dcc256872e819f007405880cf012203ec2cf809d17be021c0408a510e7617b43d787710f0224246b281090c4204a44f782eb138104a63d785ed0e76091a084c7af0db2379438340cf8122027430280fb0b3e14245ef801d01621ebc043851b06ce033c57686d91bca241c484890d112635943ee81090c3e1c1a084c6d90f5e17b439d8541012e0aac38382e10c420f6a067c081010e024407d809d06de00c43028a510b3e2f7c80a85290d66010c3338461001e11440678e6a81cf12cc6ba409d8f5e007405887710a3617b439d81290b1e027423c810919da05fc45c88b71a1a224c5ac88a307060e04332853d15da05ea04ec0e7238a021c04e8a14830f02bc6d3409d8252163c06f809101ce47143d7808701020074058851b0bda1cec67688b9116e230444980e516b2228c3ee86650a8214f404e89ee8253021c4d3809101ce03ec0438081003a02c43bc85a30252061c984832b0b4647140d2855a830f1ebc0ce4129812203ec9d7832b0b46039c13491c5010e020400e80b116ee40549c08529008e017483883e103820aa41b383b11d69042607391c5010e2852073c7af01f6024413d8087003a02c43b885ed0e7600c408485750b16163c5f881290db21b8436f89a7275e039c6118d9d202a282a073c51b120e2404449886501ce16c42da8975022a1f4c3f587f710da028c5b4854482530244084857517e2163c01887af010217b409493b7132e266c5ef85c7132504a600e80b10ee21e0c4848d650f5e04242c580fb01224ebc3488129030e1c1a094c0910656021c0948a24830f042431387af003a02c428d873b0ee2369428580310bda1e0c48088650b6a04544ba8907118a02442ba8bf12066061c62b8c35101e2a6c62a4187803a02c43b88783121a1f743d7808706ee0f6450a41299f2e2942084c0fb15e61ebc048827b010e007405887710a3617b439d81090c52142c09489071202224c432853d0b62101c259888b0bda1dc439d87f9116a2852094c7af010e00743bc834c82131dc428d873b117222dc4498b59114614f43be844b1b3a16c421486d709621b4a07dc7af0e760074058873901f600c42f68187021246d40948a0f0c26342c6114129821246d40dd801d0162020404380fb236604a452c86b3049a18ec9a78772821306ec0c3873b003a02c43b88081010e024439c80fb2366) (q (ReplayFast.packedGroup 6 0x2924060942513d502fe32081d91c360f0405f9148863b1efc82043198f7e0ea20afc15f149105c632486470d9613fc27e8d791cc9057e0af83e3145e293c1a780b1149a040413c817117a623cc45e88e916722ab44f5833906321e94302831d19ca0054510433982be0f8c5178a4f069e02c4526810104f205c45e988f3117a23a455689eb06722884672860506321e921cbcd090f4909e60608a4882bf0e941488a4b069e02c452685470f7e01c451780f50bae057c58682790ea6057452386d711d6481448f8439144229243df864106722a3c3ce80cd1c750d3e05887b514990c563988c67158217cc1168b1e82e302c452685970b3605c2162c0b1149a1cc40808754842724cc71141c397ea18040b7815182a2158a0d4c33d149503060d483e30162293416289ff07920c5406089d50426342453481a9149e33c40808bd311e622f44758b5916861cc451d8605198233fc0bc8a4b144219040e189a3197e28ba0e1c26f22920c5c6e081c3066616e41b384ff18ee1e1a18ac0b103520b144ff83c91b910b160d48a4f016229341098d0914d233c40808bd311d6335c4ea80c116b20eba11fcfe903e1030605881a9149e33c408082131a1228ec3028a4d078603045b741a9872e084c1a781a9047e27fc13782df1d4a1b8c8c7868f249a190c94c423f83520d3c0588a4d0f72084c684827313aa099c93383a6835302c452681d9137a0e840d48311230a268a0d4c3a1058a07644de81db069e02c452687b9062a084c6848a6914761814015893d13aa1cdc5e1827311d623c447489ff16862e9459c823f145e183435081e9035206d40d88a470c720e7c33e867908521aa46e2800d144217ac22a8ab687430d3c0588a4d0f720c541098d09147618141da89d504e627fc13783a0876b0d3c0588a4d0f720c541098d091476181413383a185b2030605a80c1145d0d3e10983c90f36014c5254315842602c452682e1076a26f40ec8c3113fe015450887b904e60c1c1a789d51346321c13385010742463c18a43b581622934182839780aa2842109c0b1149a084c0ec89bd072e04041828a4f1a8628421cbc21303b226f44b189ff016229341da8d4314221edc13986a113aa099c1cb88f111ea2e943ee87a503d20b240d38c6f17450ed60588a4d149e0ed44758f39145d0ed64b189ff16b22a5c1d7c0b1149e33c4526873114220f8c5d443a7959e292a109c96313fe02c452687b5074e28446a18c39149e47f44ea810119ae23ac1098754874f258c4ff80b1149a1ed413989d50f4a321c52586410f3a1b8c94f868908c613f462786d50dce1e2c1ad849b0d850e863218d8318550e5e0588a4d07232c9451743778cfa10a40064361829e00da140c00d050247ea1acc311178202bc01b434f81622934177830505f627ac4de917713a90d360da806c86831e4c1b24333862e09bc559419f843e067c00784b91b96370a18fc4ed09c10c7651d89eb0162293401589a30d7a348471643198162293401583bf1b7227fa11ac3bb04690b2e19083f2846b2dbc87d816b154907f628b82350c19069638486868203069417080b1149a1de40fe89bd060a28441658101148d0b2e0588a4d03fa26f41828a1119e206941658367071e0c6451787310b1a17b418f4319937a02c43508a4c859706940588a4d03fa26f417989eb04ce0c145088309134633c417087310ef20a4415582a90b9a025c67081c1092628bc0648445063228ec3408b8505950c6663480cb099604cc5728e231cc215ca0fec0b119e206941708a4d0e621de451783e30b1a07f452381c7063a27ac17782f5063228444d18a211bce067419988eb16862d646548e5d06ce1b5c85488b30cf90cce058886114990c7e6548b7515f50c760fe8cdf148d07f60588a4d0c9a1bf40fe43198162293417782f51422006c4d141fd81622934517877907c633c40d282e10db2163457d88eb16b22d0c5f78731100e17542798367034e4bca0d2c1a513a9074e34f81d2834b02c4526830113460ba44f582ff137a0bec50882e1145e07f476e89ff19ae23ac0588a4d19e233e434881a483fb28bc0588a4d147615ec17489eb05fe26f439887af063223ac0fe875286330b840588a4d05f6284417f89bd05d227ac66b89ff077638a4524427d8056224c40f827d12290bb635b81c7033a25a465742cb816229344de8a2f0d423d4a15fca690eb1097e12f82b8852302c4526858d145d09d63c9835c842702c452686a1042626f2139c0b1149a474c1b482570162293417d87370eae1d547718a490d3e26f45108a2f0af6300451d89831345084e0588a4d03fb337c37e41f38fa220720d2c8f7149105c651080151345059e4c68776814f0cb4053810481e709d49774063852218e43548c3b003a2a2465886870b721b140eb846308be05c40b383c50796106c079872d01121e7403181a526a201040f9406388a601c4354863914fe071c80c8caf1e4e4c9c21482af02860b848c6878b00c60f8c29e888f16862ab4475895f057e09ca079c6a90c721a1c22f80f319621aa431c86870b7205c40b383c51512118c14883cb08360694020935108be075c35486390e5e51040f9c10503fa07cc2458c18834b0f2c1e2868708a61b1400e823d034a13dc4b5915500c6093c1658531042628444f1891d13361764564421386d2) (ReplayFast.packedGroup 6 0x7446f841fd8f7a34e20f0c7370ead072e17183da833300c4503415f834e307a099c2fb20ed02c61b3900707ba133c0be8c56809709e451789eb00961c7c0588a4d0056057c508896f11d22ab430e410184ce0b6c34190ec8167192415e40518622099c78785cd1575012e13c813313d602cc527810101622934398805113aa012c523815f14221ee4015893d145e0f8c2c68f3911d623a45a18b59155a454c60d87810efa27fc1b3838104d2066404b82ab055e071c19d80df1a6214f426d87eb0fea028c0e1c07d1c09066652780b1149a04042c6815f14221ee46988bda8267012c0e58a46818318fc31c8ce125820c440f040b38096291c0e5805113aa012c523819913fe04cc1b380b1149a057c50887b90166268c183817f215a02c4526815f07222842059c05113aa012c523819913fe04cc0e18f0f0de206a41b380b1149a057c5088a2f016627ac835896e816703041888b6d0166355404783e103c1070e78786f106ce02c4526815f14221ee431e84450cfa19dc0e38691137a0c1403892610ea906a63958f57053208ea099c1330e56099c7ab89eb0352057c50889a302fe02c4526859b13d60bbc3dc80710b96506a0d4c1a9137a071c4698b990f2e19f422284c0835302c4526807102be284417787b9005642ec7714133816229340af8a110352268c53989bd060a0e440588a4d0352268c53989bd0d42057c5088305005623a455681331476070c6dc89ea8387057c50880b1149a29cc4de83050622173451782ab1732025c3cb85d71ac504ce0d489a314e626f40e18a2103fa2922090c133190e032c30a812083fb18e465b86a912762eea0e1c54911ea1f7447988bd11e22f3c4758b4301622934350815f14220c143dc893d0b2e20d428686d70f2e175c318862900e228bc0be8609115e22c44708875085e10d422c8482835306a44de81c7044e292a0d4c15f142202c48c28a4c833309e402889d50096291c058815f073628bc1348a11149a27ac53b896f11e22e940cc89a314e626f43508f63073609a415780ad19c22e64471867c833302c4526815f0096291c02889d5073628bc50889eb04d229dc3dc896f11ea1f747d8404b945e02c4526815f14221ee402589a30fbe23d43ee8e8c801b1c8432a800c82eb09a418883c90b9a30240b582d88097012c51780b1149a05d40af8a110f7219342c68a6511ea1f7413987b905de0f520bac0b1149a193437e404b816229340af8a1100960bbc139404b80a205d452789d506ce02c45268a2f0c9a057c508893d164a23ac5f7804b0bae17bc2f587970dae1bf40d48a2103860dac0cc92f51495070e0588a4d0c9a293c02883670bae1bf43cb86d7145e17ac2f7815f14222c944758bef11d21ccc015893d1046315c0e182630c6e0fe20e1c15f142202c45268b2511d22ab44758bef0e6600ac49e81c30cb610cc13241c38162293401587231492030474f41a9988e3c4c41a8637045a06e2025c15f142228bc0588a4d164a23ac5a18bef00a205d406f858d127a070c0d4804b1d0610ec390851f0a7e028c3f987f51db6214c0c6838d03fa288436d8c4683fb183428b81fc838723cc45e88eb168602c45268a2f0b1a1ccc326815f14221ee40a290250a8214fc23986050a2e10e45b98a208353057c5088a2f0162293459288e9155a23ac028817501be1634399802b127a06a421c8a210386208c3f58c570fea08ac0518079191209ce13c89ea845728840af8a11145e02c45268b2511d62d0c2c687330c9a24f42a084730a2e3b6c0c681fd83fa4c2c7918a4883fb168428b815f142228bc0588a4d164a23a4556802b03fa11744f5856f016a32220e1c15f142228bc0588a4d164a23ac5a1805102ea293c1b3858d0e661ee41b5822d0462066404b85410e4232620ccc9d513fe09a4115864d006e48e45419171039a33a40cc91f91492118c34741a996862fbc29e853f0e42147c05187f70fa608b4118866282eb382c08080b11a262932028ca4900a202c4526815f14220bec06089eb04aa0f4c25a405182ea293c0288a470dce292a028c27b02be28440588a4d0f7209cc4ff8175149e29240608a47149618e462786cf044238dc27e8ddb178a01446ef41758ef202c4526815f14221ee451783e30b1a1f9a0afc15f13aa0ce452780b119e22934080817505222f4c4758cd7059e27fa0baca4b149206a40af89d50672293c0588cf1149a04040e1861714d22f4c4758cd713fe28ec060817502de18143008e3708a61cd451741a9948e0ce452780b119e20d3c16288eb02be275418a81b503ca335c4ff88e91672070c3028a4d0056185c51d8a6903521d1c2298fc0862b057c4ea8339149e02c4678834f058a23ac66b89ff11e622f44748b39155a23c46b28b5917de291c0e18605020229245268737005624f44de805713d6095430b8a3b14d220bc36c8ba7062a1c6c729865b035e13642918b1e862b1b6412a873718a62b042f685f106ce1fac70b886d08b62d442018dd7035e0c521a7c0b10dfa29320e1cd0901620ce45278cf102022924526815f13aa29a41f48bd30182140447588f119ae35944ff83bf0386291c37e81a914960ef45a88a20838714045248e370386292a0d4ca49077e03040d481dd0dc6292a19cc0b1149a1ed45ce83391a1228ea19cc0b1149a057c4ea87370b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37b206ac08301aa275c041806913a6022c02480e51a7600741d5935b020f041c4e8411d809200c43ba8100811b039402c80831956020c045937f139e143403489d325d60074046804a81ab020c03489d325d60394024808b1a76007402583ab26fe273c286808d8fb22742045c04901ca022c09680aa8117007408e804a80d3022c0418069011a2b1497c812880d3035400e804b00d24b8c3de80ab023b020408e8a0c8117022c506808101561ef47888a148117022c00e804b0b3e0394041811d01561ef4788876b066a1eec094411d809200c43ba8083010217744e882871371022e0458c2103f903960728081015604743de858681cb047404180490062274493d8a0d1466095c1b4856903a208ac4cf93b706064a544dc8a1d1dd6217442f80e50dfe21f46b2895d0c722b8a08ec11d02ca04a40a64165823a4be20a6c11d25f2047450a91b5023a0234306804b02ca01c40248031029a2684516847505f208da0a6c11d0b8228cc0b2811d011a012c30685d9197a269a08ec1b3145a17040a6927b1dd63aec0b28049023a014c51a41b381020af4055414d873a16bc356814d05820f8a0a6c855236a16bc3568165009200c40d9927b141a39fc4cf836902fe18b4460814d200906ce42a831f01561ef442a86ad02ca43c40d9423784ae2684507809f06d240020d9d1b5063e02ac2d7860d036609cc50b41b3809200c404183030366217429341b386d2095c03888930dfe14f44ae8ec505110596041804913a2020405587bd046e020c4ec411d809200c400e804b0f7a3e34055410781021ef40554101803a012a041c16514b205945198165011a041c18a808302021ef49b792f9011a040402587bd194a176450a89c104da269a083c165142a1eec0b28315011a012c0418059134e06cc080832900b201240188107023906ce0b28a32820302ac19c80812759020e0418313009200c40b2808d00961dd40388315020206cc14f87a70f7a02ac0408d9d141a267c50e8eeb121622f456a429f8ed6161c2d441b38bae4dc41f141018106099c1898165062a18ec8ec9327020236ac0fe829f01c6367c0474083862605940468315065606cc1a380830f7a43c2041c08d1c62020a1a3c0490d6608ba0d9c31502ca0234189832b20b206ca195c071009200c405583e301024d54506836f175224343ee831f20b222a218fc07101024d540248031141a2ea448588bd133e05fc8da87390c590c560b292f902ca04a214dc05b015a3a8a0b2c2bd062a02ac0408a2d06560c7c3578047053624440b2429b863e1abc353921f01560204024801d0096177451886d905350c7e0558081009200c49d7834700e228344cf93ad063d0d1e9d78164867302ac04080491e2d0cae27c8c3d0156020418a8a2c863f0074857804a862b0124018854900e2007402582bd01560f8c0408a0d24f60dbc60d89071216243442188bd0fba422c50e84f911521bec43142c184e601a215ec0690f7a0af20d1cd0903450af602481ba846f01a40ddd2e3165506ce18987bd0ed64d2c25281010aba3dba08eca2525f2270450a80490062047435f8a510366217442d86ff16b24aac67993af0156269c72d8d44836701240188eb71f6627649d789a6825b1ef40d940fd865e2d3a04cc195046d01ee6bd8400809301a48e2812d01560204160807b009228cc320824d068e388c0598afd01fa21147fd4049825a02ac040807b26aa2834160804b0ee20f8c0dd805913a209541bf82e3009228cc0d380990b8a2a1c518407b825a02ac0409355141a24d4160804b0ee20f8c03881bb00b20cfc3068739145a1d2415e89d104aa359c1bf82e3098e241c4808049103e21940c785b50b6201ec208875c857b0b04306804b025a0f8c055877101024d5403882bd06ce1e0448588bd03760204506873900b24d545168bcd133e422c50e84f914650af609680ab01020b043068a0d07c61ce40dd805926aa28b45e6899f065638c4134804b0ee238cc15582a9012e0f843238d61083e108c15e8907120221942da811106c60d7c10f8e1d00c20c7c36693d50dd2140c699850f0f364dba15ec12d015602049aa82c1009601c4855889a825b1d0409685d705790b162ec8a0c825b0c5481e82c5101204b416081bb00b21ef419c8c4f15ea3b0218ac2c5101206ec3d38b4b19223a5c97c42c5858a06ec5618aa9023e1ef45a58c91062a1cbc71191c51d2e4be43de8b4b192204b41628ac31552047c2eb81bb062a1cbc71191c51d2e35143028059067328cc51f89d902522b244d3431595521ef41628ac3023e1e7c6a283551c42387208fc72b023d0b160598ac31552369c0a982bd8f7a2d2a14cca13147a40ac511429183360d0470840f38c9203ca13ccb59047701c444d41fd8156020451941bb83fa02ac04082c100961dc411d91c507920f8c5069355052224343ee82790a920a644e881bb0cd222a214cc08126aa28344dc8db506fe28c445f929484f30b040fe80ab07c602048e28a0d26aa0a4413c8a3285230204025877100e2359c3c0866913a109e60fe80ab0e72020451682c10c1a471450683e300961dc411d89011216243443288bd0fba16d48158111143a302442a8367115109ce32085c284cb28f45168475143e2e7c33a411f8c8e1b1c08f8362847707f4055808107924f1c519422b8d5a) (ReplayFast.packedGroup 6 0x74150804b0ee2258c4fa8a63077e286c177808714ae1c7c389879d1562002c3d3804b0ee22a045314087803a01ec31d86cd0542021c1e5800f09fa012c3b880ab12c600fc71b8a5c81570074150807b0c76342436684ff07d20f2c043c0830156342404340ab803a0b3c1504087801600740258771148a298c150807b0c761b3c01f86cd033e2dac4ef808513ea0ba41df870b09fe29a41f48bc501161d5c4748b3909d226b404383510cfa19dc47f82051aed021e31d8e1706ce2ba44c74085877e0acc13789631a722f2463887d680f7002c00e804b0ee2298c150807b1e120b1c0428393059e1814043826f0bf608d470b89c713be16e435082ff015628aa043c00b003a012c3b8807b058e0a8404282cf23523c2401f870b010d02ae1f18bfa810f002c4fa8a631a1238dc5228a6908a6140429b83e910ce046c4798b6b0eae0ba44ef4085803a012c3b8807b058e0a840438084811b2b9c89e8e36810f002c0408a630d3e1a8451589c700c6020a042c01d05420204005804b0ee2298c93a89f50092286a040c3c9010501ee00586d7003a012c3b88a630542504403d83c912c634e43d3808300160074150804b0ee2298c38d8713046a507470c8d09016a29a4248805880f7002c00e804b0ee2298ca088a570dae0a8438e871b13ea0204042800f00f6022c04382e105d20bd44ef89ad04d2125c1c7829d2646079c515408780160074025877114c61c2c04382be8117002c8d4408780161c6c38588eb17de196c00e804b0ee2298c55588f3117a23a459c8aad168629144a882a10e3e1c4c167847714d205bc29b90c90a4613645b580b913be12fc0d781b7087a3dac58f4085803a0a84573800e81030074025877113ea02041cb86d700f6002c00e804b0ee229140358a63282200fc1508a692352473c47888e91aca2ce429b845314ba190416786871b2e1ac46408a2a80f7002c00e804b0ee227d4531941100f5020e0058dc88103002c00e804b0ee2298ca0882a1077e01ee50d9275009101660058a63148a29a486440498e3e1c4c38582ef1562478201fc01d05422bf419e83bf007e369c90f804b0ee202cc2738f1913be0d9c50d84ab13ea1c4c47e403f801600740258771054212ac4fa8a63067a0efc50d82ef15fa00641108649183a13f4059871f0e261c2c90f803f058e3ba465a89c6807f00749e1816c8063190452e401394be002e009800b00620e9468b87c3003a01640248325068a03d40c2807b11a500c602c803f015602043d78a310db2022c516801d00960f8c13c803080b3012400980590f8202ac040801300160c948a58a3280b3004c00583251a2e0e9459685d08093002c01f847902ae004a005c00b007e11e40098b970106016402480ab010227444dc82e5010a02da037cfe9001d0126009800b173a01a40418b97003a36c41e280e1001e1404371801300162e743e08069172e00fc23c8db1078a003c2808083003a0384042860d00de012469d8059009601c408e9269146a17645208749181a10e452940699a122e72005c01d001628ca018c8b72115002e009800b15e6020405580131c9a46ca005c069007e1434009800b056e2bcc30289d90026020405580fd007e11e42d480df0f86012c024803104ae021c59880d5011a2c8402c40d5807e176444e8b430cea2942046ca3f007e162c02585d90a36004c1e880490062294422a8efd0cea18dc05c888f16861f4443288b7103a25d43154087807e162c02585d900e2146c08e8578801701a402580130a3600fc23c86bf1ab2002a034c0810156004c3e183e5048500fe01f8a1d010202ac009804900d20f140078087173a39045134087807e2892034c03f143a02046d880aa807f00fc0418058807f023400987c100d21ae4356803f128607f201fc08b011a01a435686b900261f0404380b718fe00fc4ec86c5025228cc024803104ba007402580e501aa2682072c2b3236603940754129960a004a075ca3d08ea0bc2072d373216500fe024803113761a6c4c989af007e26e2043c2b3010e169441540b780920394055406980261f0405b8b7b00d10396040828f068501a60098b0500d102de00983310edd01a636280130aae1f0400e80690156435405b846f07be36c205bc0130d8a155c03480ab21aa0cbc05b87c104e639c451985d701aa28f44d082f11375035600987c11e6e269a05bc6c50026155c3e08071023a012401889d3108e27446ac8577132a20843198cdd13b1023600987c1226e1acc450905d0aae1b1402c806901560d1c2e489db1482004c2ab86c520ba016403480ab146a1f0479b89a880d346d4024803101021ce4516899f13a201a465c408b95e6004a041d0df002501a666b889c807f02dc3a48a9f1592027c2f5837106e600fc0754013811a01a4507808b1336160c0728059016e020c11e8749139a007402580132191022e045808d01aa282c7a087bd039e283206ac01d011a022c06a87bd042e285206ac069011a283c2bf850d123a020c4e68049006202ac90f8e251f150236034808d0252037c06a80ab010228b2094c08d010601a4024824e811b039402c808d05c60124018812910860712094c083009200c4072808d06d234ec08e885081ab01a406a89a0820f1cf459b40d580d2022c3de8217147d0236045808301aa0b8404689d7020e)) (q (ReplayFast.packedGroup 6 0x34ec23a89db077e1efc0278b1a88eb04043ba87bf11d22ce447588a300e2066c015892113ae276c7388b7f0bae06cc4e986c5108e16d42d88d051c2a205c08a894a88e7066c0388756868f09ec180834719ae26b2238c51b208640c2175ca7903f60bac10b446f8c8a3fda218c69926290a9630382a4885f15f4218442d853e10ba195c32b08590536392814c88271ebc20943e58e7a0f921abc03106ad0836018820c816f02cc05b40c18c7a03021d3c7bf074d11a62d785fe88cf16bc2b141358b5e04d200bc5af002d11762d785fc88b716bc6aa44598b5e133222ac5af099104c62d781308097174c02544518bf2012a227c52d00951136038875288971cf43bc803111d910f63bc80310f0110d63bc80311a250fbe5df91a307de4102070c72301c10a962ec82a48043008456e401f803e1f82218c73b165d0846108841e885f4edc9d1442d853e3f320a6c71f0299107e3a19000882f33ac0b2441380e221e2208c69d1b15103e3b88da288031dc46d24029804a00a21ffc7af1b390fee1a1895287f316bc2cc43f384de38021f6c73118cd0fae3d885c687cb1dc46d643e389ae079a17dc2fb17d10f7e18b8b2687bb18ec661435786ae067a106c20d03310f6699c816482eb1ebc22540cf819e06ca072c59101c9007600e81748217342408543cf8e7e173a1e3c021156d0f0634f8bfa87731cc466343b78d4a167218ac7af06290ed6781816a83c71adc0f141b9804a4152011c02303710ebe3d687e6800f009400343aba42a079a1cfd21703cd047630a811c81833d5c0604063873e018a199c3c106650ea6358844e874f0e9476742419f7609021d0c74317a10e7e3588cca873b1adc85e40678d52019a18dc5d90ce90b7618d82dc85db0c9c176439396aa08121c8c6eb07d50e363228b1686e72d940fd436999fa067a1b2c639078d0d8ea1a819a86bb44840e24355889a07fa1a8cf7f03310d3ea0881e6868f4bfc0cc4345a646079a1a1d03f02d50d0646b801286774acc0e7402f805e081219cd1df02c90cd6860819e86634a840cc432fa426004a195d0d100250ca641682048417082c10b432596f20812166ce7b06060b8416682fb06021cdc4cd8a1503b20a7c1928a0b16e223a459c82dd141e0074025853708a61b8c50b42dd81960b72192c04117110b3616689cf1cf60c0c17089d9025e1ac46658dd4859b0ca44e983251cf60c0c166910b0bf64bf2194c9cd060e265473d830305c2032c97e82dd83b21d3c88442cd8b2e152442389d9059a23a443042cd8a9239ec015830305c22ce4194854d0aa2114c05a82dd059a4422194c01d15e10c9673d830303b24bf218fc63d0c7e034218ac5ed1b250c4e46d883a8017002c61f430380165112178c00b17f90b960058c0685c7002c72542df80163912160c00b09e90afe0058d56852f002c14b41438016050a15ec00b09c50ade00594768543002ca09429f8016455214ec00b1c8d0a46005929e851f002c609428980163d92143c00b14f909d600591ec84e7002c911426d80163e0a127c00b2319090e00591d680cb002c032423d801644a211bc00b1f8d08d60058c288457002c2d3421f80160cea10bc00b13890816005894c83ff002c50c41fd801616aa0fdc00b13e5079e0058a6283a3002c3e241cf801628a20e2c00b148506ce0058a66835f002c2d6419f801628da0cdc00b13b905ce00589aa82db002c360416b8016296a0b2c00b14a9055e00586c282a3002c536414d9a9a16da096c5dd13bd04a625985b6823f002c93a8a5d0bba4b5a067c00b0286033c46d411d88c2323a048c0910d0d03f62908d1881eb0d8c08885b709622bf408f86d481d736a42c940e58d3210e46ad40e18c6a18dc58f40ab8016434c4f984131431021e005801d0096290c2908c070062298c73b85b0810300fc3d38d38807f2984005826f003a0f2401f80ab052230c417080871ef6473401880130102002c00e804b2312391c2ee8c66807f002c04391cd007e09bc1e482df0116004c16c82e103b2391c3aa88eb16b23dec00e804b1136298201fc26f07920b7c00e803f04de0f2407582de815749340558274807f066c01f880506c9021e1e4826f010e0b7c0728e110c3630245ea809901c2077c31c872f0cfa106404940e1810e0f2407040eb81c2077a072c08704de0f2416c8d3907de020a070ce190105035e005801d12d6004c5e988eb16b239643c04087879209bc00e808706820d72043c087079209bc00e80aa81ab18f420c867c81574934112805b02d5021e4b1826f003a0f241488c3102e6342406b8317010501ee00e804b006228e41f18fec807f0d740a88364806300c400e87848063002c055801d054201ec01886470d9e342436684ff07d205a41e5821f097a018420e804b0ee200fc2c98a5d0d0e1b8c0438e1707261f12043c26f06a207740ff81fb07ee020a018c01d00961dc403d8031189e2972018c01d054201ec055803108b6035402587711a1229140438a57007e1b2c27f83e903e20f2c3cf80e111d623a45a18b3914ba002c531804b0a6e114c34386e301ca27d45e487c481cb012c15981dd0d62166451540e1801602ac00e87a700961dc45318d0914d2021c38594110ea503561b286d107963832018c01d00961dc403d803f054200c405bc6cf033e1b32055c7a50016) (ReplayFast.packedGroup 6 0x2c3414f40a5814a000c07583970d8a45dc0808a350bb228d4534829d089a23cc45e88e9167223ac4518b4300e200ac15982750a82290401581418c0e36f473e85372116348c091c52304e102960018267072e45dc03f86d70202334c28b807108b606cc3cf87a70f7e0294028831102460b6454992c101861e942dc842301aa1a443028513008e08ac7f9810f0bae025c0a0844d11d623cc5a188bd0a8210920a0c1b300e207140cf81cf181e422a052c07f00061b5c3cf87bf0f4e099c1cb8cd30366040422d80710a2e029430584470852106496a8f0f0112175c15582e1028207fc0b981c5033e0b9465681758c4633b20a0c1b300e21d5c4758b430a7a28344cf8a2d0c0e3342052c07f00061b5c3cf87bf0f4e099c1cb8cd30366040422d80710c7245dc07581410d221e94302856505b20b84052875711e622f421640a5842e05cc0cf81cf007217640528ed68297123c4d0414184ce19dc20c8c25011e1e5c14982d880ff03ac001807f0f3e020436b81010786321c1e68b7f0f3a140490f8f7b06ca18e42dc8fe90282011c11582c905a63e2203fc07f078607420a0c14319a61a3c34381d905921a440388c8d034e05040098753025b23ac5ac894f02e901fe075839700fe18e47bd407f800603ac09681db0dae099c0808f7b19a61e940e8807f08ba2ffc04781f10aca4f3c06a84fb1fe64dd20a0c3e3135904b6133872f24ce1e92075c0030dae313c32080b11a720f2405b8bc100fd02c632086cf189e099c080805300fe1cbc08584230162321c10084550abe499a058c6410d9e313c25c93e504464b5402d84c080ff07441488bff1a121f5a03ec60506c5000e4ec804f139a066c015892102021ee4166807d01d6273c038812d13ae0f0434886b10eaa26bc47588f111d223cc47a8bef16b235945d28b39117a1f7457689df08ee124c4e98a690a42432429b845313b6190437184dd00da06ac03f8003080618d429188a70cb61dd436b89cb016e1c3c159917907920d7c1b380b1120a3d1a03fc5370f7201fc3b2870715ae127203fc537005643243dc850b08ae21cc3e587e900f201fc0be85df0282052a24bc34903ba1b3c36a80190dda13fc22a449393b203ac4e783c100e2013c0cd82cd139a1ee4348875511d22ab4358807d005611943d189c91b321684248cd3d002111de4ec80eb139e0f04038804f03360b344e687b90d221d544748aad0d6201f40158605108e11943d189c91b32168469e85708783276c4ec80eb139e013c0cd82cd139a040432081ed09261a1c4e988e908a6352a138c52108ae21cc43b88850ffe02ec03f85b309a212ca0cac465192a3282096c9d901d6273c038804f03360b344e687b9005604044e884770a36259c2ec8b2511d623a44798b43167222f429e812d1ec2274c2928523092d04b607589cf13b23d8442340eb93b6066c2cb804f059a27343dc892102021a7c286875b11d623cc47a8b43117a1f7407581d10ef22cf47ef89d10bb20c6c24c863102fa1b9207ac5970f721a7c3ad83c10bae23d43ee88f11aca1c0464140eb8336165c02789cd0f720b3434f875b11e235944ec86410f3a4114075407d809e066c080807d13be074407a89cf194a09c207ac04f03360b34080807d025a277c21a89d703a22764354826113b501f63928711009e066c16689cd0f722764080849311d623a44798b431146276c59c88bd032a275c24889d112ce16342ec853d086601f424b872504a61c7c0808acf0216388c69d80b304422b0c07a8aa8892f17640cd858d0f72259c4e988470e6a36f4812849588ae028c3fc8876892306544eb804f139a066c166849311d62d0c080831b13a106564ec804f139a066c166849311d6276c32088f3117a2d0c12987b90202038c3738dd90d9a12444e7850d13a2348c91e89d30cfa065474244918e4a1c44248449383362c944e844918c1611dc4e8842918b5123e0158ab488e7176407243638bc6146c5ac88a3229908ee2928ec6809f11dc0cd8071009e21844e787b5047600ac08084730ea60b846c782f113b21a441b1804104ee260c31c89d3108e27442ec848b13b60ef40c18d4f0d0e22442298f14891718e44248067185a14421f8c3f1001d11de23b819a809f066c02784778b1a2742027c04f13be066c3da88eb16b20404038889b0dbe00c40968781046223cc45e83d11242122c38184770c0a013c4ef807111d62d640cd87b512fe0b3c4e5448b809e277c018807111d62d640cd87b5020204b43c08b430476272417a848b028a22944e8448b8202013c096819b0f6a277c4758b5900e2226c36f80310f0223a4556823b13920f4401589211b723e4223bc8f3117a0404027812d03361ed44ef88eb16b201c444d86df00621e0411888e9155a2f9411d89c907a200ac4908cbb0c5a3e4474582f51b710e566a7800e8477066c3da823b072a0d8c4eb847719f2274223bc10111d6013c5ac8aed13bd08ee0cd87b500e20f44490810113a629a4423852108ee23ac4748be5009e2d644518b390062277c09685b10a6e32ec11d8781081a13547c884b3186a31aa23bc19b0f6a01c43a986910d4227641b18103135d0e561ca89cf1ec227621cac19b078601c40808861009e277c7038270809f1efc590804f17350a561298d3b072a0a5223ac5250815013e1df8d731396))) (q (q (ReplayFast.packedGroup 6 0xb660f08d370eb50a0e14e83a902a109de05a848e8467115436a422d8202116427f8fa883c7181c07a41bd84ce042c052418b9a12351c68187a482c30bac1a981fe81ef0954a1b40a781fe079a025c0b71549002e07b804b05e2002c0f1823305c20c0c178804b001603dc045810103ce0cd42f1924b0062066c10280df07a2071412782e50366024445282830f0234345ac8179113a09da048cb43112622dc0b0400b8466002a033c6391aa5002e005830301ee019c3d3818a80cf03dc0f38303014e0efc03383390db204041cb829280cf03dc0b58303014e0efc07b806705e218e43558013189e1e946848090814f03dc0f3924b037a05941168303020e0b64370819b0202073c102804b01be0f440538334820f079c0cd819906ea041c08042d985b203dc08081cf0096037c18183d1066a146c2ee850d120e1bfc449819b0332335c45b82050b163cfc2fa82e79d1618c216cc2f10d5618e40338ed2845b03dc0b541bd81ee066c0cc81e70db2073c34a8cd70df103ce0de81d701e5019e033804a8047196c32f8637045a008a07ec1c5049e03f2025c04b1b1e0b640cd40a997de2d0c0548f128527079c0e7808b05ca3aec286828f8bba09e44914233860603dc171406780ce08cc15080f7039e0ce418182e303ce040436b8de0846708cc00542778a4217642bb8efd0a8202d43c6423381ee0c0c11987bf031508ce07b82e106060bc4033810108f2012c0cd8255040a0ce436b803103ce022c57685dd120e24044858893113e219445e82770466168419a81c5049e021c1728189176109de0cd825503ce04040c58aed120201041fa81e310ca00c40808daf038a093c04385210962205c319890f02d61ac48b24233808212ec0f188392205078e4c1816a83170b7c0b540f781ee012a07fc51b19f216342ec8c4080cf012c03380f785d2000a033c30305c61b5c04580f71a120c0c033828f0f4903de0f380710202226c48588bd120e227c44985dd0062012c0cd82550c9a071412785211a320a9419a40678dae012c181800305d20b8c025800305d2079c1738205060601c408083d10116019c0e7819f014f14342ee889b121622f448388931212162c28d9301114a17d43188285050608cc74540678096000c174806b0b7205aa025c1fb00960cec4e4873710c223cc45e88eb16b214343da85970602249418183d10202019c01889f50bba112c4c2889b0c621b7c745406783f6012c19d89c90e6e218447988bd00ce0c0c18c87bf0bae329467f406783f6012c19d833913921cdc080886111d62d0c18d89e6809707ec6c782f10096019c534404b83f6363c08080a713ea17740188303009606140c182f10082314c19c839d0d6e078c03083f113dd029e18181fb1b1e012c0bc87b505e2029c1b989e7020207ec181858d0bb233e447988bd0c5a18145ce40a78f7e06140808041073a1adc18c81e31732018401a829309d612bc18e87290e5618f407f80f70f3a062c04a404b83f61ed408089c90e6e0bc4181804b012e029c19a851b0b1a17642a08b4311d633e4348837313de0e7418c863902ba00d2053c10103f61ed402582f1008204044fa85dd0062025c0fd87b513921cdc1788335155e146c2c6854118a6224c19c89070d6e346c3c089ef13c20d9c031848b0a95012e17882e1106e15d42d0833506ba08a42ec804a80cf260c4f7404b83f6363c015833500e20bc41708519014e012c348844d11d623a44798b43167222f42a08efd1f0e330404b80b508fa05e4448833a809707ec02580a7085207ec6c7802b066a01c417882e11a0a0cec02084a908a63e1c5af889f10ce025c45c88f3198211340bc837313de2244231827700ce0e52053c1fb1b1e00ac19a807105e2472c656868d0d22223c5a18453167222dc77e8629016a1414240833b008212a40fd8d8f05e2010418182e106e6029c13b89ee8097141419a80710f6a012c19d81d311e622f41e0404b866a14143da8581079a22e45f2844d0d260ce40258bd8879b0cd41e0cd230201012e3da8cc50a0a0bc46c78041059a0b8413b804b014e0f02025c5810a9200ac05a913300060ba41148efd113e22e46918629089e175c02540a78082110c05381e287831adc31c860b180a4d5a1afc27b05fe082a17ec1c50602268216dc0190c8611ac711842685b30b9c0b942d383fe0a7c67642bf85560abc0e3821e814f061405342938c7e36da0bac1750a7909d61cd827385560aa4057821c837f054c23381bf08a20182115c01708ce0f8210ec0991cc900a632682730bde0284014854484030e6c8778bc1015e0aac157830f150507d60b982bf016a32ca0d5c2fd02e5062e0b78130820b0c4413388eb11d22d0c59c8c9b0aa2025c05a926305b604140fa851c81d701fc52c40a59a12099c3d28963190e0294394909d1c461b341ad821d0972018494492d4814b1e94643896304ce3da4397864701a215cc2b6846109fa06bc0c58e1318d20f84701407f814a04ec00180eb00fe004c1e683c30dae040450b81ab14820d942dc86071386289c18280f483570f2450283c3142e2524009813b14d20a7c0808a530e661a4c36e86db14821d4c290860711d623c447488a3174a2ce44ba848f0fd202d43f18c0313860c148c280f5119504ee6438d0902750296075801300fe1b5c00180a50f4e) (ReplayFast.packedGroup 6 0x41628d8b430a8214f40158db9005627f4303908b0a460a62052c29f02020e6c13480a514ee025c4b340a58c720e6c134872f006e1d1410e809901260294877405f8c720e6c1348b610e5e017c7428bbb0f12057486184ef098103ae08085d9146902964248e1c80bf18e41cd826912b61cbc7428b990de22eec0e083c11f6e02b41c6821e805b017c0758267005a02940858a50814b017c075829f005a28c424f88f3117a04042ec851b142600ac0388a3d011e181c07d8105082d00b6075820104ce017c14f810100e2044c094851b093e23ac5a18541012e05e42c3810b014a1e2c3c486ef15520aac15785cd061e45c4699802d026a317a0bcc07102520404089805f01d60a7c24f88eb11e622f447482b3011e146c5a1853d0866150459c88a301ca00ac51f86070a6e123c6918dbd04e104160bc8104811f080404781ba8253044c075820104ce017c14f810106d227ec22688eb11d223cc45188bd02522ce43ba8935005601c43628a2d04c6181c29b88c70c5216c408a850b081a251a089c1010bb2044a047c20104ce040432082510162116c3c586ef1552088c36a8423011e3ccc6018e2a8227017c07585d71bba099c0898129821628ca089c0eb0402017c14f8369089a23a459c8a2d1466040424780b50a6e114c1338251066a02c47768c03084634cc044878b055d03ae14f802b01d6044c5098a3113da280423582ef2175044e075805f053e00ac13d810100e208ec10a851b01ca044c4f189f714161a4c3ba825d089a356c07f820911d623c4474865511462e9459c8a15025207b4358816103d226d2094c92d0a36247423a8a0e82270a7c080851b01ca00ac038846b11d623c447488f31686228c5d28b39117a0f3458a853d0a8210cc094837313ca27843ba8263047227bc08089e10eea19042328eed18b212c40b089b10b6e13740894239805608a44f48cd1204a14946c34129853e11ac47588e9155a0bbc08080710056249c11e851b168614f42198541162a0f3445188a704ba08e440888870eba04a214cc4e90a6e123c18180b90929085614f8215141908ee075829f02020b142ec821586d2279c4fd844d02e323a455683e281d7017c14f827b020201c40758a13146227b423588eb11d223cc5a18b39117a04740c98a50823b176428d853d14260bbc4b3802b053228f423c860709d20c0c291849b047503ae02f811d01d6064c50a40eb80e203ac08e805f053e040434980ff012e0d0401b851b01ca282c0e68a14823b03ac02f829f0202146c1a080e5073609a40928071042a064c0a8800f089a23ac47488f317de2d0c55688bd0a82025c01b81a713de09a404b82ab05c200ac6848a2508c20d8436b82131ac204740b889a70a0605fc9bb421581d6017c14f81010a360d040728269073601c423588eb11d223cc5f78b43167222f42a08097006e0aac0d382e1042a27bc28d853d08662c5459c8aad0836146c0728a3f0dba181c29b8ad708b9106e0a8802b06c3197411ec723057108560808641039a287c10a823c839b0e6c13481250202190456783bd1312116c0e6434181d6176408040eb8736017c1348125053e279c075834100be28cc0c9c39b04d204940078acf03262aa4109434186d2113447988bd11d22ce40808a2d0c0e14dc2128453146606860808acf077a1b8c22d81dc81d7017c14f8369089a23a459c85d703421b1407541a18bae0e6c02f8a9904d204940078a33032709a41cd8acf233e388c0c983611b4d03ae4ad86ef07362a641348101145a181c65c899f25ee02b401b81cd1466006422d81a080bf03ac02f432b88a63852075ca5304f603ac14f810100e228d424f88eb11e223d45f78ba50fba285c34980ff012e0cac0d384a1112e270a195c26724c60abc1b3832a8403099c1cd83c9003a08020dfc7b91419017e529829f020201c4349844d11ea1f74252841b073609a450b8a35068203fc04b8037034e087472986d712b6054c260805f037e48e441e83da837f073454181bf079643ba252c29f0d2611344748aad005612944f883411b7112960388101053e1a4c22688eb168628d458a83cd0a3623a455688a3005627c41a08a0501fe17641cd80971ab600dc219821d022216dc259888704720ae2250c6931e2629641d48a26893f20ec1418afa893b0f5c177845887af16344f3436d82fa0db41eb42398e4a42d411c449b8bd62ae2249cb33014512062c68a34855b3d5c1f082ac88fb11948c78ca088ef1b9c36786cd11fe48f460f439387262482235ccf912de0dca192c3251271119e348870488bb409462b85eb1ee111662c68a0c88a32e6437883ad0b9a09244d8444b8a361794978415b85c2002c793816080131adc47781c7246a056c57b8b990011040e3548639020639ec10d86f300a2017401a442d9716213a213c69103da0542143c1ff05f20a1c11b81731716085a036c9b90b8a01b2201c635078d0fd65f78b43114e4b7458143f19eae430c74243e3805641fa1e6c51b08763f221e0ce8516321d140e080ad043e0aa21cecbc7144d0e5697280af1f9d0d7627e8e368677019c7d043398bb63dc20d0cacf0c8204040d0901b1dc21b5402e84fd08a90cd632281010a6e114c64b41d78dc6075c0ab868683c7078c08042f780060b8400582f700ca30c2181c17d0bbe03ea175c6391b09)) (q (ReplayFast.packedGroup 6 0x1d5c47988bd11d22ce447588a3168600ac00c8051001a0b1448e8a0f063606242d8405191e622f44748b3911d62d0c1528a3c801b1c8c3ab88eb056a2d0c01583cd026625e431a83c7051a193c006403b859a0a7c1c98a0d13ce28c41b4804900060954038875711d22ab4475802b114e00ec6dc89fa8077040400180710eae23a455688f3117a23ac15a82550266014451688f1174a2b9c03b8eeb007605f42ef863080ef0ef4036403b80e21d5c4748aad11d60ad447a87dd11e22f3c7758a1d00761b6c59e403b84aa04cc0158c570fd63ec440787e5038609541cc80f70076195424440518c0e0c0c19c80e0803b007452c402d853e1d5a00ec48100120b340018101003a28d428d85d91292285c37a8a5301ca2f6c5eb8b250d26289c04e80a1013e23ac4788d5b13062fbc5d2843b03d6270a00ec009059a000c08080710d8a28d4016829f003a0062016c5d91292285c37a8a53148203945ed86c917ae181c050843b08660a9c39a898f06f62b6200eca41059a00ac14f8757072623ac47488f317de2d0c15a8aad167222f422582a5079a27c450b82fb01c10066015875711d623a44798b431146229c59c88bd04aa03fc4f44011836e0dec63e40098012067c00c80110366162c0e78f6102d500460048019002205ac0d181b2802300240b580090032067c016858b039e06cc0a18575032619042328983233a3bb40088349198a0ecc77084a701f20a6a00cc009003a0144004816b003200b437380a480330074004801900a3068c0b54019801205ac0048101033e0a7c00e81ff005a064c320805100be055c232919d1dda0d24770805d072e22b40ee801908a9017e3208d6f0d0e1a24397846d069238f2028c64103ca00dc2328c58806f04042ec8165039e0adc150831b0a1a194c44a8b4311262f3c45b8ce7091218c42298ea71dda1b6c25884de806b09a410f8272803b00240b5827b003a01fc004819f038a04042ec803700ee085c14f851b03fe00d40e786a300bd00d631c8071033e0b9403b86a90de600d402e805102e607f40218175085241b203bc0eb02d500de004816b001200740478012803b002401b801c80bf23648454037805a1b9c052816a803b00240b5800903fe017c10b802d02c20594080819f038a093c2ec82e5053e07ec28d820500e200740cc82c10eea516c42e88ab117224fc1b688c70b62348c1b5811509a2315c4078e62803b00240b2801d039e04040cf85d90a3607ec0e281ff053e0b945e68173073609a412681cd024a116c01b81a108be0f8202fc00902d600240e28101033e176428d81fb03fe0a7c1728bcd02e6059400e81cf00820c9c3588727005a19041de868918b201ac22f82ad251a07341ad90f30d9e139c22a402d8012004a00ec0090202067c0e2829f17410026004801d005a050c09088da805b06cc004401d8012236c0d9802d0012438c00e829f00120f5c22c81b311b601c40c9842706a205c48f0402d9ec2438a00ec48100130404016805f04ce002437380e3037a116c03b807903be0074117816d012a19cc2238f0f044d025631d8ef322b500761cd801d07e501e647781c701aa022203bc1bd04ce02c46278963073613fc70b83e8801301e414f8077001228ca03bc02d00be040c03b8267020201c44758b43146a146c2ec85410a7a025c21480db1c462db431e831f012a201409883ad02a60abc3368796822f0c3c0e381d517ba2462081c0790206045c14f800980be099c01680710eae2bec17086911f6a002410d90ed00a21bc40614009801249f208bc29f00e2040402f82b300f21b14081810991e622f44748b3911d6228c5a180ff147d040e519807980be0acc016810100e2068c362807901d60a7c084875715f6040c4c54109853e23ac47488f3167222f4084411381fe283a084cb43020b228c52080ff8bb214f42a0802b0c0e14dc2478d231b7a148c23d827081eb1764015814113f903ae133830f1a5901e602f8267034600b40388a0d037e28b403c875705c20c1469689b880f304044748b390a6e114c54289b9141a0c1422981010c0e18e407a8d91143901de133839b0792007430d827501320d6202fc02d020201c402f86e70c760a7c075851b00ee042411786910bb203fc6ad80970852036c3698e2301c63d5c20e818a80ef0404075851b005a017c37380a5053e19340388077045e1a4422688eb11d223cc4518b39117a176407f8d5b08521b4c60f84b1038e05b451f84790a6e123c691860701f6101403c82d50b6216cc09f843f0eea045c40a886e80ef0404075851b005a017c37380a5053e18ec13d8071067e0e6c134895b1312049453b82270bae003c3ab81c117b61b3426184b911d601dc04b84b100c2228c15f813701be028c3f9880d020a042e08b85b2820b181c51f40eb805a017c3738a33014b18ec62783650d9e0d243718d9b083a48f41f88fd480bf29640528a3501d600b402f8b4311d60a7c01680710eae506c0b083650de2092202fc05f0202146c038853d0a8210a404b80db1d0a3d5c16d822d0de213940d4879681b71d147b990c2814b296450b802d146a0a7c05280eb020201c406d88eb0eae506c4b78831060a11441b240db8a3600ac13d80711686228c29e8429168a20c40b088e911e62ab459c88bd020a08a406d89e919a2339431481231cf9) (ReplayFast.packedGroup 6 0x40432080cd092e01ba020c04100db015400440418082019e005807102a21ed43aa88eb11d22ce447988bd128a2d0c3da800b001201c400187bf020200ac1e88aef14d21b1418e8d3b1466019c51e8a01054a3d72033cb430bb20f3410887b50bb248b4980806701f628fa033ce8b06e2280a020c00b0012000c0808069173a1b14302806700da1ac4020407980ee28f2020ca690f6a07844f887b514d223a459c8a35148246ac020860280db002c53487b504ca289c3da81e111e622f42868d231469019e0048b9d0f7e0984320831d019a1ac4007850103ae39a2024c323030a02b4087403d8d421d4c4788ba50a1a00e41db8429172245745b3403b80120d9c5ab8aa3088e057a01bc99f06022742014c6b103d9007600483230ca1006635089b2801b146c6f44009801a00240d980370025003600481b3090200748714009801a002400c803b02d5002600c80490012002c00681fb0052210401e404984860074127403d8012425c0014037803a05aa014c00d003204040cf851b0bb201c45a1853d085200a40b540198026003600c800d142900b63e58036801b002400182cd00e20a7c3ab88eb056a00345a18101005a146c2ec853d0852012460f81a718ba18ec373803d056600640848a0300a3084c6c240498032296201ec07100120b3414f803d00321d5c4748aad0056479a01ec0710012000c166829f0eae23d43ee8019020228cc4b3827f07a900b65198019805a00ec0d182b300e2040400482cd053e1d5c4758b430032146c47988bd11d22ce4082403b801a002437380290bf6313c7d7923c806f1ff405e8c64805b01c4080800900060b3414f875711d62d0c00c851b0bb214f42148029023227c2014c00d0c720024373833b183d006600c8a35003b003431c80090dce313c7b0923d00ce11da00cc009141a01c4166829f0eae23a459c800d0c7200ac08086c5145a181c0f1854d143a114c6c8400d8012003400c819f0366050c001807102d6162c0e781010a3605940ff820503460a1c4c181fb042e0a7412a81b51a5e06d45f78b43056a25f40148981051a0e8462b853902550066006816b001a067c14f81ff0012000c00c82f7001608dc17c820b02e62e2c01b80128033003400480030202067c2ec829f02ca07fc0388019100620a4420885b10f6227445b88d1003a068c0e282e52116311401681cf02e62e2c14e402d8bb20a7c0ff81c505ca422c62281cf02e62e2c7cc8216803b04040cf85d9053e05940ff8071003a1a44150829d0d2a004411a898311f205cc0fa860505a5004628d85d903f609540168205038a093c17290b31a4643242a681730a0a142c05c8453008212a42148dc5111e22644328b5b00221fac62b80e110ea203460684570eea1034085402d81420df420f401d83f604040cf85d90a36059400e90970e2a00b428586db0e0d00b60e5817f02e600b40e78983069a085a016c439082214343298206803b07ec12a824f0571006608085d90a3605940ff820516860ad422583cd245a0c6c419853d02e6073c153843300320acc5c58217053a3ca43f187fd10e6068c01e81c505ca07bc4138b390176115c2a7401982ca0a9c15a81fb04aa00440dc86370fe100360048071059a006400681b3019e1e8c7e5829f0eaa23c45d2858d00da28c2006c00d14a200740388009059a003400c800302020a7c01688eb16860f342258b150a3623c45d28bef05661764916831b17ae07ac4e0817b0211007e408888701cd0076519800d80320acc00482cd00060404038801f003a0034509829f164a259c47588e911e6027c5a188a3167222f44d280ff147a0b743d1400d803a00640048779003e0acc1668003020201c414f875711d623a44798b4311462ce445e803b001a0b143e4831b141611f4089400d8c82119c0018101059a0a7c3ab88eb1686112c1e68b1511e622f44748b3911460ad45f782b305f6315c3e9880d186a00343ba85d912ce14f43ae843302ce18144b187a5027603d2006c75711d62d0c2258bef005600344bc820904b606e4140403b80e20a7c00f8a1702021d5c4758b4308960f3458a88f3117a23a459c88a3056a2fbc159869305f6315c2ec922d12ce2f5c29e8c2f1a3e03fc407818d073a290465089a8803b006400e8a30803f068c362401d80120b340df80710eae23a459c88f1174a040451a801d0dc6114c29b81a3145900760ec806c803300243bc801d00320f5c2c6800304aa236c22c81b30aea0a7c166802b00e20da48f088e9155a28cc232849080330a7c166800302020e4c00c8a5100e20a7c5198a150a360544028804913dd006603882cd053e1d5c474802b0202006428d89e70e4a2af200cc071059a0a7c3ab88eb056a2d0c5f783930006040401d844b00321dd42ec8bd70a7a007c50982a70d260e2a00fc0710202000c00f89ed00561d5c4748aad124d01de2ec853d0056181c29b908b0a46126c748401f80e21d5c4758b430bb214f45eb89670e3e1c6c22582b5079a10cc1538133078e01c43ab87ed11d1006603882cd053e1d5c4758b43089623c45d283930056006403b82c5142648b418d87c917ae14f41e689790d26282c21987c71306007c4da40778eae23a45568393005601449e582b913d901463ab88eb056a2fbc0158979001a229c12a83730bb20bec617401980e2)))) (q (q (q (ReplayFast.packedGroup 6 0x21a01fc009007d0206004808081af00c406b407b801201ea041c009010501660048058837700241fc41b980124f0a0dbc00905a106d60188336835300c413141a180620fb20c9c031081100860188020831b00c4205418b8062104a0c2c00916f905fe018831482fb00c4412417b801244d20bcc0090c31049e018812682eb00241ab417180620eba0b4c0090419059e018924e82bf00241a7415d801233320acc009270d054e0188d1c828f00241a2414180120d0a09fc03107fd04ee0188bb0826f00241fd413580120a42099c009075504c601891508257002496741298012470a092c009073d048e00491ba823300247bd411580624862089c0092415043e004924a81170024045410b8012083a084c0311ae904160049036820700244af40ff8062314a07cc031130903de0188ac081eb00c454e40e780122542070c0310b69036e01885b0819f00244fa40cd8012079a05ec009143502ee00489de817300240e840b1801226b2054c009147102860048a2a813b002452240958012295a047c0310ef901f6018877e80eb00244e340698012282201bc009077a0f2c041402f9a120b3a00fc0310dbe179c1f64011803e05ac0048031003e05940f386d9033e066c10291bb011617b418a877d039e241c48088c51126227c432801100160a1c080851b245a05cc01d8217053a06d48398eef08fa197417281b3038a20cc2054011801200c48dd801f02ca079c36c808b033e17b43be890b117a241c44f884311260c540e7819b020248b40b9802f03fe36d410b86b113062e2c0d98010805f0024018801f033e46ec0b281e70db2022c2f6877d120e224c0cd8101245a05cc48588bd1202219444f8315039e08141e8806903f60954017829d13060b940e2824f010e062407e402f806200240f381fb04aa016c0b986d90bda1df448588bd120e0c540e78205006e00bc10b898305ca4a8c0e240698062002400f819f237605940f386d9011617b43be890703360c540e780690076085c14e8037005d00ee35890be805f1bfc46281b5005e00ea036c0090062079c08085e300ea068c0e78d51038901a600481e70db2066c1c380a108820af402b8216807706d477783a1037100de1c281b71699007e00f8a33003e2944004801f02a2022c01b81010bc600ec4758cf880770024018808b237635a201bc00914ba007e01880090116007c4e88a3114720da45f3803b001600dc1af82ff05d20b7489581b319ae23ac8e7403b8012007c51c8a311bf210d200fc0090062022c8dd801f14ae47544eb858d075e284c01d800b06be0c0402b89a5041a0b7466b896d147a23ac483851904fa0254189403b801200c452b91d50b1a0ebc509808b23763ce44c888eb041a2d6419b86411ba201f4167401f8012022c047801f00760b34005835f00ae07641068cd711d60c4c09791888077007c0368100803f0024018808f011600ac8dd834f073e23ac00f82cd00160d7c18082e9135a01a416e8257007644d445380958c6601d200fc00901160d3c1cf88eb12a2023c8dd8101006200ac29a88a3056a2d0c5f7858d0a3617644b3844b079a2f5c6ad8c2f1a3e10cc6d990090f9e0dc400f408f801200c44ef85ed0b1a314a037c00914c100ee0048031054242dc4758a75005646ec515864b226a02a4218803b12f21b6c36e840280db178c21a40698012282402b89f480cf00c4125405b80620e1c2fb80a1249d01560188387104a051c7f340418012297201dc3f500630024018402f8c6e197200ec1c50a42067c0d98eb880130024171803b001200bc1d383a50a8e1efc080846900b605740ac9197240a00741708055008227c44d487b5109e23a459c84e914810106017803b00121efc2a383a7020211a40ac801d00aa1b140a183a500b6465c170815d240a01c458786e700de31b44748b39028628fc30388e48077002401783a70a8e04042348009005e151c3df8b0f064209041e2800f077e0e94717815d0e5642a49948dcd1cd21e72017c06d00060024038802f008201a41af805514d2019c47988bd11d22ce455688eb056a2d0c18c85d70c9a04041e8809d007628cc2258833245a27c4058808e8077000c034835f008200bc00487bf1636324c01d816c811f1ed42c6851b0a7a00ac682849b011d01a60178009063201b404e80550d8a29a400580410bae193403880030202019c47588e911e62d0c15a8aad167222f403480950163181c520409d80121efc69d83bf052902563da86290a16341401583d1146648b4225853d106627c4047c62d03020aec40c881b0ff621ac23f80bc80d3002c004807100061efc58d831d0f220d9c69d8dfe80ab01a4004404180121efc5908009005e01a45ce86390082023c1e28054811f04040078d970a02116c80d405597360022020c00b00122e74302802f00d21b1453486390632175c03887bf020200ac3558c3b27e2003c0b4804104823eec1fe820303f219ec345842908a60154033c7b50ead015647588e916862ce429e8e151459010600487bf170100be004805500ce000c020835f053a0024038810107a201a45ce8a690c0a31b447588e911e62d0c59c88bd00de023c4f88a410b1200bc2908a352602176429087b500ee1b74744408f86be29a463687b5011e1c8c9e582551625023e1af83d313e101be0048b9d0f7e) (ReplayFast.packedGroup 6 0x313c04180b306ba387201fc005125a00fc166829f00aa043c3aa88eb16b203e450681270fa6204c026888b19ae228c5a1802b00760b1428d8057141e24540f086c880af068c003403f800a001c008825513c600fc027c6a10bf626d201fc00504ae096c12c8725125a0b3414f810f0eaa23ac5a18b59114603e4506812702621fac3e987cf102600ec1629031029a09fc20385448077001466a400782d6010400389d9020228cc2f1858d02e1009e05c8da8801f00140414007942a0016013800b001e066c02b80110c72013c00385fb000a00ea003c2e5019a04042ee808b039e3aec004850d0dae004c7c58c4f033202dc042400580ae0044013800b01161aa4002806b007d001608783d1001e066c04580110c9a040402b804f01be11e400287190e2a06cc0cf8027038a148417280cd0bba06640838f8b120e2424480850b1126219486c88a51066036c20382850322001a002c1b3033e0b940e280cd0bba08140488004809f009c0d1800a807706ac10b4005833e071429080cd000a335c639889d116e0a92016c3c32291009e007801300ae004431c8101001e03342ee808b021e00b40cf8027059e18140df88b719ca073c3548f6127e2093c0f883e902de0fba013c00f019a022c01687190336067c02d871700ae004408085dd040a0f440878199020e335c1ba80270076241c45b804f0136224c03b81cf1ec2366c12782e5036606c403240778bba14342c585f50c6214f47458181085606b40f9402d80ae004431c8101001e03342ee808b021e067c01682cf0c0a06fc44e88b719ca073c3548f610d0e07140d9832a805b0404007819f0a36015c008864d019a1774045819b040a043c0cc810719ae0dd463980270076241c420889d116e013c0c7809b11260a940e28f610346073c0fd858b0a7a10ac0164057801e05aa002c1b305ca07140cf851b019a177410290d9003a4c04419800504f2103c44e88b709a60624203813b04b2001a002c6df0dc20134437843f000a148c4668020809f027c2f6843d02ce241c392889312ed00ee12b837502cd00be08791b50eae07ac475837503a203a44cc400f8056043c045802f017600ec00580cf04aa003c53490b8801f00bc05d803b019e0954007800b002200ac0878f6101422ac4430403b805e02ec045803b01623d2c4758b43020248b4054403b801e00bc05d80e7011600ac1e8810f01be00ec050859710c223ac47488f3056a2ce445e81010786068c04e8607219219bc2838f6b016a3a2c89180691726075a01dc02f0176003c027803b06bd013e007802f0116043c008864d027217ec534809d109e02a40bd88eb11d223cc5a18b39117a01dc080402f8116003c02781cb00ae002c09793b7037a022c02b800b0396003c027812f276e0b644758cd7020200bc0f1412f80160044080808b021e050c3ab88eb11d223cc5a18b591146335c59c88bd1ec2065202bc1cb009e022c00781d3025e07741af805702ed077653481ee825f0f0c027800f03ba04bc1af41dd83a629a402781010116043c0ee41d38346003a0e5c04f0116074c0fa800b039629a40de41cb83ea074c06f808b11b6002c16c88eb16b2013c07c8101021e072c47988bd19ae0e4c1e885dd11361b7c6848e8b0c62143416789f883eb003c02783c3034607d41af81d922922e4c395823f026907d600781a314d2074c02781ef811606f6080810f037a0b620e9c04f0202022c007810f03a6002c0088f6114d207760de875683a7013c080808b001e043c01d835f002204e44278a69037b23ac47488f316862d644518cd7167222f40ca406b866601aca2b4195839617741f2889b087a1b7c548804d18ae222c40681ef01f628b20bbc301021e06f417e899d11d6074a09cc6a9032903a628d81dc801f003c074804e81f700ac0e690c9027203ea074c1010116269c1da88eb168648b4519400f80820f4406f800f01d2013c08082f10116043c2ee894513de270412a8ee30d42362402a88f3003e24bc50188bd005e28fc74580fa81d3003c07483c3062e0204618833d03bd03a6007804f06be0f0c08083170116043c0748a690eae23ac4748cd7167227f413b8e8e81d30f0c5c3400f808203a419f804f0202003c005808b021e17740bb83930eae23ac5ac81cb11360f9421e86df009a1f4c445881301b207be3ab88eb11462d0c015851b12ce14cc29e81e18212064c25941778b1a0362074c00f009e002c045810f21c607843ab400f865a022c0878101009e0f0c68080e902ee020413791231b824b0400786470f4a130c30286cd0dae004406c86c50dd249fc08882c70bc6023c480886501c105de0208a69011605dc2ee864d00561b145198a0319ae346c639889d116e241c44982a5147d05de045815114ca23ac5ac8cd715da2802074c3c301964b840748d09030620140bb41aba56206ac0cd41eb821e505c0f3cb59206207420f1c4370c5e27ec4cc851b166907864758cd7140507762f18b3483a307444e841d790e201d20d8c0cd0bba066c102810f033209b466b8027177a3eac48388b703623a2c449849a83a302a466b89fa825f04bc8a4403180622a9a048c0310121073601888c681fb00c407e400980120a4a053c009014d041e0048106839700c42f441c3806211c20dfc03106c506f60048346823f002408f40878012)) (q (ReplayFast.packedGroup 6 0x27c513803d1385027e4a48ecd05cd01e6052800280c71b5c04f4049800615d402481428047007c0808023054238fc04585dd034100be46d803880471cc401187af003e0a843aa88eb16b2023408040238046007c15087310f5e1d5447988bd11d22ce44758b591686040453a800d109a17740ba80e500f1008e00f82a10e6200043d7875511d62d6408086410046055c017868901d2226a017c0030c8211bc66c8b6f18220342011c001003e0a8439887af0eaa23a455688eb16b22fbc080802b03ca02fc01185dd1b7200ba011ccf5000a023c03e8149054227e44fd8a01024e10e4011402f886a27b200fc731000200bc3d7801f0202021403180b7025a213a05bc0030002007c0428101005e1ebc39880eb06ca2d1417686d70886050c07b8f5717a60d9c4758a17057e2d0c5ac9201012e22944fd40858006040435486390722377c6cd8687182a118c22f823280c700047b0801f805e1ebc39880010202007c14e83690186178c0428b75027d007e03180bb1c7e040401787af003e06840bc85e3016e0b12061c9830286030a05dc101005e1cc4000809b00c602144758b59027e178c162836913ce02de78f89fa80c7000c01781010f5e1cc41418062813702e497140858f5e1cc45e9875506aa0da425a857b147900be3d480030136000435482cb005e00540a1848d02021cc40158bd311d623a45a18b5916723d84042894f011d0216080800d028618e40ae8a4113e210a406b86870ef6114c29e8196805f001403f802f0f5e0404398808481371ea40018001013600540a1810101762f4c4748b39016e00e205dc003002a050c0808465018602ec08086410dc600e4074c3490ded030e08086b103da02ee71f8038816f1b644d28a3d09d227b204dc005020201fc04d8143011600e204dc10100ae022c5348038810b09ac4274055858a178ca3340398e6209ac5e9402f80060c340ea8c38803f1cc43aa8b7502290006020805500061cc4045800124fa1d544758b590202226c36b802f035e4edc47988bd11e22f3c5a180b707a217741dc82310122007c042816d013628942108ed70a1a422c3028a3f1c4615ac22985670906121c21480390da6270a042c08b0e62000493e875511d62d645a1802f276e02dc4748b3900d60212000c0b70e6200bc045810102862f4c47588e911e62d6459c8beb113600045ac8b4308f219341e88731020200ac2ee83b9046202444bf806b0dbe1fac4368b4313de28cc12e851b0a7a064c21f406b800604041868c3917fe075405a806a816f022c0a887310eaa23ac5ac810d020102ce5ac8136805f010402a873101be022c08083d1005e49f43aa88eb11e223cc5a18b59179e22f446d889b003e1b8404d8090813f146c16b409b8e6217744bf8a25065214341734091925227ec093800680ef000c398808b0202226c36b83231f6a099c0618bfe805f000c017808b020200545ff8011016a29a45e988eb11d22d0c5ac8b3900d7000c01583b921920d9c51680dd1af900be017808b0e62514c4758b5902020234035806580061cc40458101002a30e444d86d71c7e0f7c0ef81350c9216fa017c0030e62022c080832700ca49f43aa88eb16862d6403b808d038e067446d818b0dae19f4214804f227e00ba046c5dd027d01de001808b0e62019493e875511d62d64193810100ee071c0ce889b0dae19f404283c317fe41e4680844525810216001802b02021cc4045927d0eaa23ac5ac88e9155a0ee41b387992152094c04b89670572279a03bc065020201ae045873124fa1d544758b590219019600187310116040400d82ed02a2018e0b4875511d62d6409f85e3005d016e0dd80a080af048400140558e62040451987d5023d013e3178f9f13f500be50685dd18350046001831101a5003e1928934801717dc1bc843c800f001481883891149001613d8003800600140cd800f046e085c005800703fe0be40b982dd050e033408085fb02ca1b64004400f800a0a7c00180cd051204040cf9031121622f4483889f11260044326819b001e07ec12a810f005e071412782a5038500be00180050172067c0668101005e004414480071ec22dfc0e78e1d12060ec2007c00f005f000c0668005051207fc0cd829f02aa0662001c003000a0b34017829f009e01540678255028e043c5da4055805e02a400282cd053e013c04e80bd00aa003c03440559f8a215a027c02f0022001c027869f1ec20282027c02f00ae033c12a8005059a00ac14f810f221900fe556803b8056040a017c005059a0044003829f021e00ec01f802f0d421a7c02788eb0eae213c53a80630105013e080837f000e001414f8b5903ce128c51a89b9006e2872017c03b005e0dfc00282cd0022001c14f810f0eaa05f44758b5901ea1b5c08085e303ce015451a403f807600fc027869f143a04042f188db02e1013e003802f00760dfc00282cd00220a7c087875502fa23ac5ac80f50dae04042f181e7146a02cc046403f800e3d84008402f805e003e1e4800e805f015c080803b06fe00141668007053e07ac0f3802f14ea23ac216403b800a0b34003829f007e1a8434f89b51416283402789e3007603a44cd8983141e07dc4fb8037142d013e0028011000e013c01fc005000e0b34008829f021e1d544758b5919ae27dc01f803b058a023c36b8a1700ab) (ReplayFast.packedGroup 6 0x2c008c00306460e3c0808b6b077e0b0c5418cf705620fdc05681830455002e001800100360364005809501420344080400b8006000406c801b07a204042f182a100020cfc04588db0626016407f88eb0dbe1b844a0800796862d640034001800600040058011043602ac00c80eb007d006600f8001001600440918045053e1a4c36c81430031007e008800b000202f418380b08033002c08094650079004600280030016040400082e10022007c1a9803b04ce030439880550bc600b4034829f005e1a4400c91470d4201fc4da803d06de241c0338893012e0aac089898b010a3e7c2148184805f000c000801f00160a7c170801106a600b40348101007601542f18267004600c41b381c903822b440648c171b7d00b60698002803f000c008800b0202000417081c705da067414f801f012202a405088ef0256146c2c8869f012e0dda00fc00300160a7c00882ed038e0004016801f005e00c434f89e505de282a018c0030202178c00082e1004611341b388eb05622d0c06e402f803e002c000859125b60bbc4f2402d8006002c14f801100020b840e3819d05da0404133923501d6045c0958367022649f4534867d004611242f180d501c628d200fc00b24620002008c00300160404000812300220d4c01d829f00aa178c09f890717ca127c6fd806900ae4b6c18289b680230004005801101220a7c06283d90db2000400580910202005624e80588023048c0058101053e004418988eb16862d64046805a8023000c005829f0246040402b83a914d20a0c22688eb16b20234020400b8006001400082e1003e002c73780110202027c2ee87ab18721cc401580c303aa050c0068015113a219c5a18b5902a623cc29e889b0c6604a421486d700fe0a5a00ac0030002007c0058e6f17fe02d4080848f02960c244dd40118002007c0058031013e04042ee80b28017000c00f81010002002c00a80b717fe004405a809d091e219c479807501161a8409240158006000400f802d0176005405f85910202178c28d83310e62037c1e887ab131621846ae850d00b2008c24c88f3004a1b841bc88bd05cd00b6002800b003e04040088a69011600b44c58059089a01fc475816d16b201da016c003001603041338dc12022007c8a3808b00160044534844d11d623a45a18b59167201aa011c731089a2dd421e400b8006007c08080010246002c08580b717fe02d40658147013a123c43388f301161d4a005c00301be0f4401180150015008e00180050202177406f801f07a22ffc0658a69053a022c005817500b2127c03f88eb16b2019200fc001005a013c011801f005d008e000804f005a2b3408080a50046178c059c14301fd013e001810100020b8400d80b3038e067406b804f0142000c05485910a36022c2ec8d5b08522d14020404f800602cc00082e1038e067402780d78006071c00d8691034a49f2027c0030202177400d88db011602cc00082e1038e067406f807107a2016422686d70dbe1b8447588f30cfa2d0c5ac88bd0852013c21e836706f242a404b88a5126a3bac17340b38006006c08080b3012a02a405080d18a36022c23940b38006006c06f83d100170a8403881010116236c0b485dd062601640ba80ff11d623cc36f86e11282288c5ac88bd0a1a002c173405980e209ac226402d80060004170826717fe01649b2800304ce00b40a0800300b203448da8267005a054453280b311d503461e1839680b3000c002800117fe02d4133802d056607941e881010056037c00d80cb0616212c93e808b14d201c422688eb11d22d0c5ac8b39001e280c02c85dd113625ec21e86df06f21fa202ac055141903161b9869320e9030e4dc8309133d02fe4db82f313c902ee46f89b8803f18e400f407d8e621d4c5ba807c816f01d417980ce814b033c17a80b080b7016c04a409f80ea0c240584091817a0bbc06740699fca15ec1aa8055860a26e2022c9a5060e284a01fc9a7060e285201dc0bd060a01d2018c9bf06122692017c9a705ea27ba011c9e705ea267a000c08b0001007e00186ab0089000600f8001005600bc018809d007602842c2869f0eb623a45568103000a000c05085850d3e1d6c4748b3901d601fc0118075106a02f201dc01f005e0004042806e8063007c01880a10d3e00042cb875b11d22ab40d1803a806300047b0802f803e025454088e900d20004017801f007d00be0028095024600ac03f802f01421a643aa88e91672068c04e8585004602f4018883500e900c600181010a42076460180b50aa6114c371806e805f0014001807f012a048c08080e7005611e41d4807502163fc447588f111d223d44518d6516721f740d1809d0a4206a401180bd0e0e0f6c29086070a6e189407080ed01b5008e001810104ee2ffa00fc7af000a00bc011801f0e620004080809111d62d6401e86d700fe01e4018403d80aa023a018c003000a04044518b5916861cc401586d700fe1b7c50289f1065e0d9412e894f087a08c41bc8a271292270c51a90c70fd6146c4528031186a1fd401e4091800618e43aa87570d22262c2ba93b714ea03140e387088067000c78483a30c721aac0198044807b21fc0d38492805f001400183d10002008c31c801f0e62022c46d8bd311d623cc5a18b59117a04042ee802f087a1b5c03f823106ca02441bc80790dbe))) (q (q (ReplayFast.packedGroup 6 0x50c31c8023003e086c14f875711d62d0c5ac800f0bc6018c047401f800e002c4c58019000a010c0068691000200f4018801f196e032424580af01ae024a007c00b001e001a011c00b1df6001a00cc00b053a001a005c00d000a000401e800b005e030402e8cb709e2106405180230165002e0808007000a0a840a183690bc600ac016829f0032002a016c001000a00c401680c9077e02bc6f980dd016e4cbc112402b801a000401e8037077a00c470b82ce804b028c22180238046056407c4023800200bc00680c100ba13c4059803d01ca001c34880f301a1006600380050d260112006c041000e451c080800d000a000401e8067005e0a7c51990e30a36178c0118019120e020481880ab06ce2f6c04b803e80471cc4002889317ca2294a0d8097017d00660038691000a000431d8e2701d221a4059400d82a2001a005c1230031001e005806f000a001c012814300e2002c0588023017a0c1c3ac88e91672000401e8cb70a2e0404015800d0106027422d83c9019e058c71b4023801602a40038001007a009465b8101000a00c40648111015e022c09280d30bb223ac04e88a30399002e0038001007a009465b800502860404398800b0102008c055875911d62d64025845b053e00e41b380f7006a02bc03580c08097008c000800b010200940038005007a3a14056821f071a2c62005c007000200f40128cb702020014006845b0016020c1e48e1d00f221243748089014603da012c041000204040038005007a1cc4011802501020a7c7e188eb16862d6401c836701ee025c0a188a5146900e6398894f087900960118731000204040038005007a18ec14f80251f8623ac5a1803901ee025c0578da7007646d44528a328077388c065403980460a7c3988005004a3f0c4758b5902020d9c8188a32804b030c011c001000a00f401880c9077e0374057803f0132002e08080070c7600041df80050286002c36b804a803f0004018800500ae023406c80ad01e22efa00ac065089e076c05d400d8002001401e8e85196e003407980ad0442087c018828b1b4e053c06b400d800a000401e800d01c61ba471180a3015a02ec1648bf4801b18ec02840078116001c05480050162165453288eb0002228c00680c9059e0444302807a801b001400380b10152165453288f3117a23a459c81010246009c05385d91b7a0272005c08b00b1001e002814302021ebc00385dd02e9001e28d85e30246000419f8a65000e008c6ad88eb07060e040128b4316b2228c452808f09b601343e9888b10262a6c084400794ca23ac5ac81230bc6023c28d85e300020cfc53280231ab623ac118802509b6001a002c001007a0014005815f001a1a8400f8074801700140058001007a03540488015007200ec4788ba50082007c03a806f00f23c2437481e900aa069c059403982020054002800b01aa024405e829f000200f403880a90eaa23c447a8ba50fba017c00f80751ec2028424c8ba3069600e202fc005008100ee002800b053e04ca00ac00501aa002c048829f024602543aa88eb11e223d45a18ba50fba005403a805f013a04040548147079e137401cc00b000a02f4073829f00020cfc5d1908701490056005829f000a035404881230eaa23ac5a180950002040402080a900de00dc18d80a0801f1a8410c400d82a249f40759146800b1cc4005829f000200f403e80d50202001431c805f14d2003400a80390d22056a006c10100be003453480050bba035403e873100160a7c36b80c106a620c44758b4316b2228c007843d0dbe1b8401d80791469001608080d50e62002c14f805f14d2001400a80c50071001603e800b01720464002869104c1001608085dd00be29a40ba80d50e62002c14f8cf911d623a447980ff16862ce445e800513d9007e00f80e480fb1cc4005829f00be29a406a81010bba003403e8353106200e44758b4316b2228c007843d0dbe1b84519803b80160a7c06f8bdb028a01343f5888b0fea21fc01d407d80fa040402f8a6900160a7c0a88a65128a23ac47488f316b2228c59c88bd0169035600580c3817234e400040b58e62002c14f8001067e17740db889b039a03ec21e86070a4204f4409823101b613543e9407d80160a7c000803d003e03d401780eb01aa0d9c07680b511b649f403e80230dae19f491e844524aa195c061405f8016009a002c0050239000e02f8002806b00d400140f9872a000a025c04b000503de15f800280ff001403f40f594e6000a076c19d000503ae176800281d3091c00140e59a5a000a070c48500050376161800281b335f400140d78e8a000a06ad3050005034e5dd800281a30a8c00140cb9ac2000a064cb6b0005030e1f0800281830d94001401b8036000a05fc8ef000502ee9c28002816f4ca400140b59192000a059c5bd000502b68ec8002814b001441140a39e32000a04fc1050005023687d800280ef3bd4001406b9f9e000a034d0190005019e6f3800280cb334c001405d968a000a02dcb6f0005015e186800280ab02b4001404f8552000a01fc2af000500f61348002807700140514031871e000a017c1c7000500b61908002803f0c9c0014015853e226c4838be5002a1d5200ccbd316ea06d2005c003000209a41c7832300164c142428a73055601741f0810116d60efc00b82c3030633dc1fb400b8002) (ReplayFast.packedGroup 4 0xcfc008829d001607ec00c81ff004e058438381c505ca00740d9824f07aa142c86c8f9b0a4a097c1c0802080330034003803d0022190401883bf059e385c5fa8d96801700340008101034634e40e280b9039a04440644007800e001400081cf02ca05fc0cf4007800200140038479033204040b286d90246004410b8aed0bba241c4808893113e21940cf851b003207ec1f581ff0036071412782e5001600740d990d90a4a063200dc005001a00040b286d9020217740cc8011042e2bb44808865003207ec1f581ff05be067c28d81230f5e1904232919d1dda0d2425886cf080206e4273860500c22afc3d2824507ce03bc0274019800200340d1813500a6021c3cd80b90962016c7528eec8023003400886ab018201746ef84b712c200cc20a83dd006e1122008c005000205940cf801102fe073a008c00d0d62098405c800d000200143d7864100da00a412781c50202006c2178172801b00040b5400b800207ec0e2816502020024006800b003605ca007c63b00620efc5fa803a801b001400081c502ca1b6409181fb0202022c2ee800b01fa05cc00882c0801700145768df709d1001e0008204800b0334000c001000a001c348800d0016057c350869f0c7201d40508069005e017427880250165002e00680070d220014398800b0032)) (q (ReplayFast.packedGroup 3 0x1e4784803d196e04040088641001e0324167845b0236365a004c0030792020c0068009000600c4003801505d6015c04683bb23462efc5fa8093002e031c0394009801a000c018803d000e3a1465b80d301c2061a001c001001a002c0808007010a0024006809b001a00040058007010a040400180088017003400386d700fe01e2001c005000200340038085039e143416f8011008e04043d781a30006002c36b86e91e121bac3388049003218143d283e7013e01da00cc28f0009002e0068079000f000400281650db21ebc0918101000e067c2f1808f121a1f7448588bd120221944848d65120e227c42188930a36) (q (ReplayFast.packedGroup 1 0xe002800d00021ebc0088217000e000c0808071033e178c00480790dae023c4848d65001607fc04183cb0b72073c3518c828017003400380030012) (ReplayFast.packedGroup 0 0x180010025))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h55 h56 h106 h112 h122 h123 h125 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u8 := (R u23 (R u7 Z286 7) 23)
  have u3 := (R u23 (R u7 Z293 7) 23)
  have u15 := (R u23 (R u7 Z295 7) 23)
  have u39 := (R u23 (R u7 Z297 7) 23)
  have u87 := (R u23 Z1110 23)
  have u24 := (R u55 (R u23 (R u7 Z1120 7) 23) 55)
  have u21 := (R u55 (R u23 (R u7 Z1126 7) 23) 55)
  have u19 := (R u55 (R u23 (R u7 Z1129 7) 23) 55)
  have u31 := (R u55 (R u23 (R u7 Z1130 7) 23) 55)
  have u119 := (R u55 Z2806 55)
  have u53 := (R u56 (R u55 (R u23 Z2810 23) 55) 56)
  have u51 := (R u56 (R u55 (R u23 Z2813 23) 55) 56)
  have u63 := (R u56 (R u55 (R u23 Z2815 23) 55) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z987,Z4083,Z987,Z987⟩,Z1639,(R (R Z2378 u106 106) u112 112)⟩,⟨⟨(R u1 Z385 1),Z3658,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1277,Z1805,Z2623⟩,⟨⟨Z568,Z3873,Z568,Z568⟩,Z1391,(R u71 Z2002 71),(R u56 (R u55 Z2861 55) 56)⟩,⟨⟨(R (R Z760 u8 8) u15 15),Z3992,(R (R Z760 u8 8) u15 15),(R (R Z760 u8 8) u15 15)⟩,Z1496,(R u48 Z2229 48),Z3181⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3479,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1048,Z4104,Z1048,Z1048⟩,(R u65 Z1682 65),(R u48 Z2444 48)⟩,⟨⟨Z440,Z3721,Z440,Z440⟩,Z1307,Z1841,(R u56 Z2665 56)⟩,⟨⟨Z613,Z3907,Z613,Z613⟩,Z1412,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z835 65),Z4022,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1518,Z2258,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨Z187,Z3574,Z187,Z187⟩,⟨(R u70 Z1099 70),(R Z4127 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1720,(R u121 Z2525 121)⟩,⟨⟨Z501,Z3764,Z501,Z501⟩,(R (R Z1348 u19 19) u31 31),Z1889,(R Z2698 u120 120)⟩,⟨⟨(R u6 Z647 6),Z3925,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1438,Z2140,(R u57 Z2955 57)⟩,⟨⟨Z880,(R Z4042 u51 51),Z880,Z880⟩,Z1566,Z2309,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3618,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u57 Z1232 57),(R Z4160 u53 53),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1777,Z2565⟩,⟨⟨Z528,Z3840,Z528,Z528⟩,Z1375,(R u70 Z1935 70),(R u56 Z2768 56)⟩,⟨⟨Z682,Z3954,Z682,Z682⟩,(R Z1478 u125 125),Z2203,Z3096⟩,⟨⟨(R Z949 u87 87),Z4063,(R Z949 u87 87),(R Z949 u87 87)⟩,Z1615,Z2334,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z4088,Z993,Z993⟩,(R u1 Z1649 1),(R (R (R Z2408 u15 15) u39 39) u63 63)⟩,⟨⟨(R u65 Z403 65),Z3666,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1291,Z1825,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z576,Z3877,Z576,Z576⟩,Z1395,(R u56 Z2023 56),(R u57 Z2914 57)⟩,⟨⟨(R Z789 u112 112),Z4002,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1502,Z2233,Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3509,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1056 u69 69) u87 87),Z4110,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,Z1693,(R u48 Z2456 48)⟩,⟨⟨Z450,Z3735,Z450,Z450⟩,(R Z1317 u122 122),Z1848,Z2676⟩,⟨⟨Z622,Z3911,Z622,Z622⟩,Z1416,(R u121 Z2104 121),(R u121 Z2942 121)⟩,⟨⟨Z847,(R Z4027 u53 53),Z847,Z847⟩,Z1523,(R (R Z2271 u106 106) u112 112),(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3579,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1105,(R Z4134 u51 51),Z1105,Z1105⟩,(R Z1741 u106 106),(R u121 Z2532 121)⟩,⟨⟨Z507,Z3782,Z507,Z507⟩,Z1353,(R Z1900 u69 69),Z2736⟩,⟨⟨(R u6 Z653 6),(R Z3929 u53 53),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1454 u21 21) u31 31),Z2170,(R u57 Z3015 57)⟩,⟨⟨Z889,Z4048,Z889,Z889⟩,(R u127 Z1573 127),Z2317,Z3318⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3632,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1249 121),Z1784,Z2570⟩,⟨⟨Z550,Z3858,Z550,Z550⟩,Z1379,(R u70 Z1944 70),Z2785⟩,⟨⟨(R u71 Z721 71),Z3962,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,Z2214,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z973 u19 19) u24 24),Z4067,(R (R Z973 u19 19) u24 24),(R (R Z973 u19 19) u24 24)⟩,Z1621,Z2339,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z4093,Z999,Z999⟩,(R u1 Z1659 1),(R u127 Z2422 127)⟩,⟨⟨(R u65 Z411 65),Z3708,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1295,Z1831,Z2647⟩,⟨⟨Z580,Z3896,Z580,Z580⟩,Z1404,(R (R Z2061 u112 112) u120 120),(R u57 Z2918 57)⟩,⟨⟨(R (R Z814 u19 19) u21 21),Z4012,(R (R Z814 u19 19) u21 21),(R (R Z814 u19 19) u21 21)⟩,Z1509,Z2237,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3531,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1077 6),(R Z4116 u106 106),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1699,(R u48 Z2461 48)⟩,⟨⟨(R Z471 u106 106),Z3753,(R Z471 u106 106),(R Z471 u106 106)⟩,(R Z1321 u122 122),Z1852,Z2683⟩,⟨⟨(R Z630 u69 69),Z3915,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1420,(R Z2112 u106 106),(R u57 Z2947 57)⟩,⟨⟨Z856,Z4033,Z856,Z856⟩,Z1529,Z2297,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3593,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1214 u87 87) u120 120),(R Z4147 u51 51),(R (R Z1214 u87 87) u120 120),(R (R Z1214 u87 87) u120 120)⟩,(R Z1745 u106 106),Z2547⟩,⟨⟨Z516,Z3827,Z516,Z516⟩,Z1362,(R u6 Z1909 6),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3935,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1459,Z2193,Z3062⟩,⟨⟨Z896,(R Z4052 u106 106),Z896,Z896⟩,Z1587,(R Z2326 u125 125),Z3323⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3642,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1257 121),Z1795,Z2580⟩,⟨⟨Z554,Z3862,Z554,Z554⟩,Z1383,(R u70 Z1950 70),Z2796⟩,⟨⟨(R u71 Z729 71),Z3974,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R Z2221 u123 123),(R u57 Z3111 57)⟩,⟨⟨Z978,(R Z4072 u53 53),Z978,Z978⟩,Z1628,(R u48 Z2343 48),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,Z4099,Z1003,Z1003⟩,(R u65 Z1675 65),(R Z2430 u112 112)⟩,⟨⟨Z425,Z3715,Z425,Z425⟩,Z1300,Z1836,Z2661⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z3903,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1408,(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z828 65),Z4018,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,(R u48 Z2241 48),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z161,Z3568,Z161,Z161⟩,⟨(R u70 Z1091 70),(R Z4121 u106 106),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,(R u121 Z2516 121)⟩,⟨⟨Z490,Z3760,Z490,Z490⟩,(R (R Z1344 u19 19) u31 31),Z1881,Z2693⟩,⟨⟨(R u6 Z635 6),Z3919,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1424,Z2132,(R u57 Z2951 57)⟩,⟨⟨Z866,(R Z4037 u106 106),Z866,Z866⟩,Z1533,Z2302,(R u48 Z3283 48)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3614,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u57 Z1225 57),(R (R Z4153 u51 51) u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R (R Z1772 u3 3) u39 39) u51 51),Z2560⟩,⟨⟨Z524,Z3831,Z524,Z524⟩,(R Z1371 u123 123),(R u6 Z1923 6),(R u56 Z2764 56)⟩,⟨⟨(R u70 Z674 70),Z3946,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2197,Z3076⟩,⟨⟨Z933,(R Z4057 u51 51),Z933,Z933⟩,(R (R Z1611 u24 24) u31 31),(R u48 Z2330 48),Z3335⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3652,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1263,Z1799,(R Z2589 u122 122)⟩,⟨⟨Z561,Z3866,Z561,Z561⟩,Z1387,(R u71 Z1991 71),(R Z2802 u120 120)⟩,⟨⟨Z739,Z3984,Z739,Z739⟩,Z1491,Z2225,Z3158⟩,⟨⟨Z982,Z4078,Z982,Z982⟩,Z1635,Z2363,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3433,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z988,(R Z4084 u51 51),Z988,Z988⟩,Z1640,(R (R Z2381 u106 106) u112 112)⟩,⟨⟨(R u65 Z396 65),Z3661,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1281,Z1820,Z2630⟩,⟨⟨Z569,Z3874,Z569,Z569⟩,Z1392,(R Z2005 u119 119),(R u56 (R u55 Z2862 55) 56)⟩,⟨⟨Z771,(R Z3994 u106 106),Z771,Z771⟩,Z1497,(R u48 Z2230 48),Z3182⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3483,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z1051 u69 69) u87 87),Z4106,(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,(R u65 Z1684 65),(R u48 Z2449 48)⟩,⟨⟨Z442,Z3722,Z442,Z442⟩,Z1309,Z1843,(R u56 Z2666 56)⟩,⟨⟨Z616,Z3908,Z616,Z616⟩,Z1413,(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z837 65),Z4023,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1519,Z2259,(R u127 (R (R Z3262 u119 119) u123 123) 127)⟩⟩,⟨⟨⟨Z188,Z3575,Z188,Z188⟩,⟨(R u70 Z1100 70),Z4129,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,(R u121 Z2528 121)⟩,⟨⟨Z503,Z3776,Z503,Z503⟩,Z1349,Z1890,(R Z2699 u120 120)⟩,⟨⟨(R u6 Z648 6),Z3926,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1449 u21 21) u31 31),Z2141,(R u57 Z2956 57)⟩,⟨⟨Z882,(R Z4043 u53 53),Z882,Z882⟩,(R u127 Z1567 127),Z2311,Z3303⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3619,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u57 Z1234 57),Z4165,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1778,Z2566⟩,⟨⟨Z533,Z3841,Z533,Z533⟩,Z1376,(R u70 Z1938 70),Z2771⟩,⟨⟨(R u71 Z714 71),Z3956,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),Z2205,Z3097⟩,⟨⟨(R Z950 u87 87),Z4064,(R Z950 u87 87),(R Z950 u87 87)⟩,Z1616,Z2335,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z996,Z4090,Z996,Z996⟩,(R u1 Z1650 1),Z2419⟩,⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1292,Z1827,(R Z2644 u123 123)⟩,⟨⟨Z577,Z3878,Z577,Z577⟩,Z1396,(R u56 (R u48 Z2025 48) 56),(R u57 Z2915 57)⟩,⟨⟨(R Z790 u112 112),(R Z4004 u51 51),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1505,(R u48 Z2234 48),Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3510,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1057,Z4111,Z1057,Z1057⟩,Z1695,(R u48 Z2457 48)⟩,⟨⟨Z453,Z3737,Z453,Z453⟩,(R Z1318 u122 122),Z1849,Z2677⟩,⟨⟨Z625,Z3912,Z625,Z625⟩,Z1417,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z849,Z4029,Z849,Z849⟩,Z1525,(R (R Z2272 u106 106) u112 112),(R u48 Z3276 48)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3582,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1200,(R Z4135 u53 53),Z1200,Z1200⟩,Z1742,Z2537⟩,⟨⟨Z510,Z3783,Z510,Z510⟩,Z1354,(R Z1901 u69 69),Z2745⟩,⟨⟨Z656,(R Z3930 u53 53),Z656,Z656⟩,Z1455,Z2188,(R (R Z3024 u51 51) u63 63)⟩,⟨⟨Z892,Z4049,Z892,Z892⟩,(R u127 Z1576 127),(R Z2323 u125 125),Z3319⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3633,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1251 121),Z1786,Z2571⟩,⟨⟨Z551,Z3859,Z551,Z551⟩,Z1380,(R u70 Z1946 70),Z2786⟩,⟨⟨(R u71 Z723 71),Z3966,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1483,(R Z2217 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z975 u19 19),Z4068,(R Z975 u19 19),(R Z975 u19 19)⟩,Z1622,(R u48 Z2340 48),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z4095,Z1000,Z1000⟩,Z1661,(R u127 Z2424 127)⟩,⟨⟨(R u65 Z412 65),Z3710,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1296,Z1833,(R u56 Z2658 56)⟩,⟨⟨Z590,Z3898,Z590,Z590⟩,Z1405,(R (R Z2062 u112 112) u120 120),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z821 65),Z4015,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,Z2238,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1079 u21 21) u24 24),(R (R Z4117 u51 51) u106 106),(R (R Z1079 u21 21) u24 24),(R (R Z1079 u21 21) u24 24)⟩,Z1701,Z2488⟩,⟨⟨(R Z472 u106 106),Z3756,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1322,(R (R (R Z1875 u5 5) u39 39) u53 53),Z2687⟩,⟨⟨(R Z631 u69 69),Z3916,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1421,Z2122,(R u57 Z2948 57)⟩,⟨⟨Z858,Z4034,Z858,Z858⟩,Z1530,Z2298,(R u48 Z3280 48)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3601,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1216,(R Z4148 u53 53),Z1216,Z1216⟩,Z1746,Z2548⟩,⟨⟨Z519,Z3828,Z519,Z519⟩,Z1365,(R u6 Z1912 6),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3936,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,Z2194,Z3073⟩,⟨⟨Z897,Z4053,Z897,Z897⟩,(R (R Z1608 u24 24) u31 31),(R Z2327 u125 125),Z3327⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3644,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1258 121),Z1796,Z2583⟩,⟨⟨Z555,Z3863,Z555,Z555⟩,Z1384,(R u70 Z1951 70),Z2797⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R Z2222 u123 123),(R u57 Z3112 57)⟩,⟨⟨Z979,Z4074,Z979,Z979⟩,Z1629,(R u48 Z2345 48),Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3470,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,Z4100,Z1035,Z1035⟩,(R u65 Z1676 65),(R u48 Z2437 48)⟩,⟨⟨Z431,Z3716,Z431,Z431⟩,Z1301,Z1837,Z2662⟩,⟨⟨Z609,Z3904,Z609,Z609⟩,Z1409,(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z830 65),Z4019,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R u48 Z2242 48),(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z3569,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R u70 Z1093 70),Z4123,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R u121 Z2519 121)⟩,⟨⟨(R (R Z495 u3 3) u15 15),Z3761,(R (R Z495 u3 3) u15 15),(R (R Z495 u3 3) u15 15)⟩,(R Z1345 u31 31),Z1883,(R Z2694 u120 120)⟩,⟨⟨(R u6 Z638 6),Z3920,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1426,Z2135,(R u57 Z2952 57)⟩,⟨⟨Z873,Z4038,Z873,Z873⟩,Z1561,Z2303,(R u56 (R u48 Z3284 48) 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3615,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u57 Z1226 57),(R Z4155 u51 51),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1773,Z2562⟩,⟨⟨Z525,Z3833,Z525,Z525⟩,(R Z1372 u123 123),(R u6 Z1924 6),(R u56 Z2765 56)⟩,⟨⟨(R u70 Z676 70),Z3948,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1471,Z2198,Z3077⟩,⟨⟨Z939,(R Z4058 u53 53),Z939,Z939⟩,(R (R Z1612 u24 24) u31 31),(R u48 Z2331 48),Z3337⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3653,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,Z1800,(R Z2591 u122 122)⟩,⟨⟨Z562,Z3868,Z562,Z562⟩,Z1388,(R u71 Z1993 71),(R Z2803 u120 120)⟩,⟨⟨Z751,Z3986,Z751,Z751⟩,Z1492,Z2226,Z3178⟩,⟨⟨Z984,(R Z4079 u106 106),Z984,Z984⟩,Z1636,Z2365,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3434,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z990,(R Z4085 u53 53),Z990,Z990⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨(R u65 Z399 65),Z3663,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1283,Z1821,Z2636⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,Z1393,Z2011,(R u56 (R u55 Z2865 55) 56)⟩,⟨⟨Z777,Z3996,Z777,Z777⟩,Z1499,Z2231,Z3183⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3491,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1053 u69 69) u87 87),(R Z4107 u51 51),(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,(R u65 Z1685 65),(R u48 Z2450 48)⟩,⟨⟨Z443,Z3724,Z443,Z443⟩,Z1312,Z1846,Z2667⟩,⟨⟨Z618,Z3909,Z618,Z618⟩,Z1414,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z840,Z4025,Z840,Z840⟩,Z1520,Z2269,(R u127 (R (R (R Z3263 u119 119) u123 123) u125 125) 127)⟩⟩,⟨⟨⟨Z189,Z3577,Z189,Z189⟩,⟨(R u70 Z1102 70),Z4130,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,(R u121 Z2529 121)⟩,⟨⟨Z504,Z3778,Z504,Z504⟩,Z1350,Z1892,Z2732⟩,⟨⟨(R u6 Z650 6),(R Z3927 u51 51),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1450 u21 21) u31 31),Z2142,(R u57 Z3002 57)⟩,⟨⟨Z884,Z4045,Z884,Z884⟩,(R u127 Z1570 127),Z2313,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1235 57),Z1780,Z2567⟩,⟨⟨Z534,Z3850,Z534,Z534⟩,Z1377,(R u70 Z1940 70),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z717 71),(R Z3958 u106 106),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),Z2209,Z3098⟩,⟨⟨Z951,Z4065,Z951,Z951⟩,Z1617,Z2336,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,(R Z4091 u106 106),Z997,Z997⟩,(R u1 Z1653 1),(R u127 Z2420 127)⟩,⟨⟨(R u65 Z408 65),Z3674,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1293,Z1828,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z578,Z3879,Z578,Z578⟩,Z1402,(R u56 (R u48 Z2028 48) 56),(R u57 Z2916 57)⟩,⟨⟨Z792,(R Z4006 u53 53),Z792,Z792⟩,Z1506,(R u48 Z2235 48),Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3512,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1074 6),(R Z4113 u106 106),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,(R u48 Z2458 48)⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,(R Z1319 u122 122),Z1850,Z2681⟩,⟨⟨(R Z627 u69 69),Z3913,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1418,(R u121 Z2107 121),(R u121 Z2944 121)⟩,⟨⟨Z850,Z4030,Z850,Z850⟩,Z1526,(R (R Z2275 u106 106) u112 112),Z3277⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u8 8),Z3589,(R (R u6 (R Z264 u5 5) 6) u8 8),(R (R u6 (R Z264 u5 5) 6) u8 8)⟩,⟨(R (R Z1212 u87 87) u120 120),Z4137,(R (R Z1212 u87 87) u120 120),(R (R Z1212 u87 87) u120 120)⟩,(R Z1743 u106 106),Z2541⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,Z1359,(R Z1902 u69 69),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3933,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,Z2191,Z3052⟩,⟨⟨Z894,Z4050,Z894,Z894⟩,(R u127 Z1579 127),Z2324,Z3320⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u87 87),Z3635,(R (R u71 (R Z314 u69 69) 71) u87 87),(R (R u71 (R Z314 u69 69) 71) u87 87)⟩,(R u121 Z1252 121),Z1789,Z2574⟩,⟨⟨Z552,Z3860,Z552,Z552⟩,Z1381,(R u70 Z1947 70),Z2787⟩,⟨⟨(R u71 Z726 71),(R Z3968 u51 51),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,(R Z2219 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z976 u19 19) u24 24),Z4070,(R (R Z976 u19 19) u24 24),(R (R Z976 u19 19) u24 24)⟩,Z1623,(R u48 Z2341 48),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R Z4096 u51 51),Z1001,Z1001⟩,(R u65 Z1670 65),(R u127 Z2425 127)⟩,⟨⟨Z417,Z3712,Z417,Z417⟩,Z1297,Z1834,(R u56 Z2659 56)⟩,⟨⟨Z599,Z3900,Z599,Z599⟩,Z1406,(R (R Z2063 u112 112) u120 120),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z824 65),Z4016,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,Z2239,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1086 70),(R (R Z4118 u53 53) u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,(R u57 Z2496 57)⟩,⟨⟨Z474,Z3758,Z474,Z474⟩,Z1332,Z1879,Z2688⟩,⟨⟨(R Z632 u69 69),(R Z3917 u106 106),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1422,Z2126,(R u57 Z2949 57)⟩,⟨⟨Z860,Z4035,Z860,Z860⟩,Z1531,Z2299,(R u56 (R u48 Z3281 48) 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3602,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u57 Z1220 57),Z4150,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1748,Z2551⟩,⟨⟨Z521,Z3829,Z521,Z521⟩,Z1369,(R u6 Z1915 6),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,Z2195,Z3074⟩,⟨⟨Z926,Z4054,Z926,Z926⟩,(R (R Z1609 u24 24) u31 31),(R Z2328 u125 125),Z3331⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3645,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1260 121),Z1797,Z2586⟩,⟨⟨Z557,Z3864,Z557,Z557⟩,Z1385,Z1952,(R Z2800 u120 120)⟩,⟨⟨(R u71 Z732 71),Z3980,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2223,(R u57 Z3124 57)⟩,⟨⟨Z980,Z4075,Z980,Z980⟩,Z1633,Z2346,Z3415⟩⟩⟩,⟨⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨Z1037,(R Z4102 u106 106),Z1037,Z1037⟩,(R u65 Z1679 65),(R u48 Z2439 48)⟩,⟨⟨Z434,Z3718,Z434,Z434⟩,Z1303,Z1839,Z2663⟩,⟨⟨Z610,Z3905,Z610,Z610⟩,Z1410,(R u57 Z2072 57),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z832 65),Z4020,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2243,(R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3570,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u70 Z1095 70),Z4125,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,(R u121 Z2522 121)⟩,⟨⟨(R (R Z496 u3 3) u15 15),Z3762,(R (R Z496 u3 3) u15 15),(R (R Z496 u3 3) u15 15)⟩,(R Z1346 u19 19),Z1884,(R Z2695 u120 120)⟩,⟨⟨(R u6 Z641 6),Z3921,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1427,Z2138,(R u57 Z2953 57)⟩,⟨⟨Z875,Z4039,Z875,Z875⟩,Z1563,Z2304,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3616,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u57 Z1229 57),(R Z4156 u51 51),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1774,Z2563⟩,⟨⟨Z526,Z3835,Z526,Z526⟩,(R Z1373 u123 123),(R u6 Z1925 6),(R u56 Z2766 56)⟩,⟨⟨(R u70 Z677 70),Z3950,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2200,Z3078⟩,⟨⟨(R Z945 u87 87),Z4060,(R Z945 u87 87),(R Z945 u87 87)⟩,(R Z1613 u24 24),(R u48 Z2332 48),Z3339⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3654,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1272,Z1801,(R Z2592 u122 122)⟩,⟨⟨Z563,Z3870,Z563,Z563⟩,Z1389,(R u71 Z1997 71),(R Z2805 u120 120)⟩,⟨⟨(R u48 Z755 48),Z3988,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1493,Z2227,Z3179⟩,⟨⟨Z985,Z4080,Z985,Z985⟩,Z1637,(R (R Z2376 u106 106) u112 112),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3436,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z992,Z4087,Z992,Z992⟩,(R u1 Z1647 1),(R u48 Z2383 48)⟩,⟨⟨(R u65 Z402 65),Z3665,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1290,Z1824,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z575,Z3876,Z575,Z575⟩,Z1394,(R u48 Z2022 48),(R u56 (R Z2885 u24 24) 56)⟩,⟨⟨(R Z787 u112 112),Z3998,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1500,Z2232,Z3184⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3508,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1054 u69 69) u87 87),(R Z4108 u53 53),(R (R Z1054 u69 69) u87 87),(R (R Z1054 u69 69) u87 87)⟩,Z1687,(R u48 Z2453 48)⟩,⟨⟨Z448,Z3733,Z448,Z448⟩,Z1316,Z1847,Z2675⟩,⟨⟨Z619,Z3910,Z619,Z619⟩,Z1415,(R u121 Z2102 121),(R u57 Z2929 57)⟩,⟨⟨Z845,(R Z4026 u51 51),Z845,Z845⟩,Z1522,(R (R Z2270 u106 106) u112 112),Z3264⟩⟩,⟨⟨⟨Z190,Z3578,Z190,Z190⟩,⟨(R u70 Z1103 70),Z4133,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,(R u121 Z2531 121)⟩,⟨⟨Z506,Z3780,Z506,Z506⟩,Z1351,Z1895,Z2733⟩,⟨⟨(R u6 Z651 6),(R Z3928 u51 51),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u31 31),Z2143,(R u57 Z3003 57)⟩,⟨⟨Z886,Z4046,Z886,Z886⟩,Z1572,Z2315,Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3623,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1246 121),Z1783,Z2568⟩,⟨⟨Z537,Z3854,Z537,Z537⟩,Z1378,(R u70 Z1941 70),Z2784⟩,⟨⟨(R u71 Z720 71),Z3960,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2211,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z972 u19 19) u24 24),(R Z4066 u106 106),(R (R Z972 u19 19) u24 24),(R (R Z972 u19 19) u24 24)⟩,Z1620,Z2337,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z4092,Z998,Z998⟩,(R u1 Z1656 1),Z2421⟩,⟨⟨(R u65 Z409 65),Z3707,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1294,Z1829,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,Z1403,Z2038,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z802 1),Z4010,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,(R u48 Z2236 48),Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3515,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1076 6),(R Z4114 u106 106),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1698,(R u48 Z2460 48)⟩,⟨⟨(R Z469 u106 106),Z3752,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1320 u122 122),Z1851,Z2682⟩,⟨⟨(R Z628 u69 69),Z3914,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1419,(R u121 Z2109 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z854,Z4032,Z854,Z854⟩,Z1528,Z2276,(R u56 (R u48 Z3278 48) 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3591,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1213 u87 87) u120 120),Z4138,(R (R Z1213 u87 87) u120 120),(R (R Z1213 u87 87) u120 120)⟩,(R Z1744 u106 106),Z2545⟩,⟨⟨Z513,Z3823,Z513,Z513⟩,Z1360,Z1905,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3934,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,Z2192,Z3059⟩,⟨⟨Z895,Z4051,Z895,Z895⟩,(R Z1581 u87 87),(R Z2325 u125 125),Z3321⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3641,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1255 121),Z1794,Z2579⟩,⟨⟨Z553,Z3861,Z553,Z553⟩,Z1382,(R u70 Z1949 70),Z2788⟩,⟨⟨(R u71 Z727 71),(R Z3970 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,(R Z2220 u123 123),(R Z3104 u122 122)⟩,⟨⟨(R Z977 u24 24),(R Z4071 u51 51),(R Z977 u24 24),(R Z977 u24 24)⟩,Z1626,(R u48 Z2342 48),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,(R Z4097 u53 53),Z1002,Z1002⟩,(R u65 Z1673 65),(R u127 Z2427 127)⟩,⟨⟨Z421,Z3713,Z421,Z421⟩,Z1298,Z1835,(R u56 Z2660 56)⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z3902,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1407,Z2064,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z826 65),Z4017,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,(R u48 Z2240 48),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨(R u70 Z1089 70),(R Z4120 u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R u57 Z2497 57)⟩,⟨⟨Z484,Z3759,Z484,Z484⟩,(R (R Z1343 u19 19) u31 31),Z1880,Z2689⟩,⟨⟨Z633,(R Z3918 u106 106),Z633,Z633⟩,Z1423,Z2128,(R u57 Z2950 57)⟩,⟨⟨Z863,Z4036,Z863,Z863⟩,Z1532,Z2301,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3613,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u57 Z1223 57),Z4151,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R (R Z1769 u3 3) u39 39) u51 51),Z2557⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,(R Z1370 u123 123),(R u6 Z1918 6),Z2753⟩,⟨⟨(R u70 Z673 70),Z3944,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,Z2196,Z3075⟩,⟨⟨Z928,Z4056,Z928,Z928⟩,(R Z1610 u31 31),Z2329,Z3333⟩⟩,⟨⟨⟨Z368,Z3651,Z368,Z368⟩,(R u121 Z1261 121),Z1798,(R Z2588 u122 122)⟩,⟨⟨Z560,Z3865,Z560,Z560⟩,Z1386,(R u71 Z1988 71),(R Z2801 u120 120)⟩,⟨⟨Z735,Z3982,Z735,Z735⟩,Z1490,(R u48 Z2224 48),(R (R Z3129 u53 53) u63 63)⟩,⟨⟨Z981,Z4077,Z981,Z981⟩,Z1634,Z2348,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3477,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1039,Z4103,Z1039,Z1039⟩,(R u65 Z1681 65),(R u48 Z2440 48)⟩,⟨⟨Z437,Z3719,Z437,Z437⟩,Z1306,Z1840,(R u56 Z2664 56)⟩,⟨⟨Z612,Z3906,Z612,Z612⟩,Z1411,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z834 65),(R Z4021 u106 106),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2257,(R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z3572,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u70 Z1097 70),(R Z4126 u51 51),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,(R u121 Z2523 121)⟩,⟨⟨(R (R Z500 u3 3) u15 15),Z3763,(R (R Z500 u3 3) u15 15),(R (R Z500 u3 3) u15 15)⟩,(R (R Z1347 u19 19) u31 31),Z1886,(R Z2696 u120 120)⟩,⟨⟨(R u6 Z644 6),Z3922,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,Z2139,(R u57 Z2954 57)⟩,⟨⟨Z876,Z4041,Z876,Z876⟩,(R u127 Z1564 127),Z2307,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3617,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u57 Z1231 57),(R Z4159 u53 53),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1775,Z2564⟩,⟨⟨Z527,Z3837,Z527,Z527⟩,(R Z1374 u123 123),Z1926,(R u56 Z2767 56)⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),Z2201,Z3095⟩,⟨⟨(R Z947 u87 87),Z4061,(R Z947 u87 87),(R Z947 u87 87)⟩,Z1614,(R u48 Z2333 48),Z3341⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3656,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1275,Z1804,(R Z2593 u122 122)⟩,⟨⟨Z566,Z3871,Z566,Z566⟩,Z1390,(R u71 Z1999 71),(R u56 (R u55 Z2860 55) 56)⟩,⟨⟨(R u48 Z758 48),Z3990,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1494,(R u48 Z2228 48),Z3180⟩,⟨⟨Z986,Z4081,Z986,Z986⟩,Z1638,(R (R Z2377 u106 106) u112 112),Z3430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
