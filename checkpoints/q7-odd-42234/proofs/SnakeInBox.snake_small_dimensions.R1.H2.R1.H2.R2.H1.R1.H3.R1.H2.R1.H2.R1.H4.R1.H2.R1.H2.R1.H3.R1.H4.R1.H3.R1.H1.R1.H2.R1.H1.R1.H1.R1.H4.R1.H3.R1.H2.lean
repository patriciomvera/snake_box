import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057856689) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 3457381) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221977629) (lf 16644784218) (lf 35738221977629) (lf 35738221977629)) (lf 14430036119)) (node (node (lf 1302673) (lf 1056833) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 12885426181) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96718788228421268019740704) (lf 8657821789)) (node (node (lf 47832447049751) (lf 3522847) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446959) (lf 12215001142) (lf 62126769446959) (lf 62126769446959)) (lf 98530627489893313900199942) (lf 127558852591782)) (node (node (lf 10805813397) (lf 3522881) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 131953475846196) (lf 105015642742935) (lf 105015642742935)) (lf 6375989323) (lf 139104127639757))) (node (node (node (lf 873787397950718084) (lf 811091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 3342701) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 2064632) (lf 139100905971885) (lf 139100905971885)) (lf 12765570287955625001034)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 16107044869) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595480224) (lf 7181475939)) (node (node (lf 18143619768341) (lf 3408169) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 15436226662) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 57729259970569) (lf 136904835916005)) (node (node (lf 6375858207) (lf 3424585) (lf 6375858207) (lf 6375858207)) (node (lf 35737953443865) (lf 12482838586) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 62129856929895))) (node (node (node (lf 1237127) (lf 17249018041) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 3277173) (lf 100616656707747) (lf 100616656707747)) (lf 4362592303) (lf 139103053766869)) (node (node (lf 84672462880915) (lf 3260685) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 12214919222) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 107598382910851810972958756)) (node (node (lf 6789122479188201341064) (lf 3309873) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 117657945423896) (lf 33538661720085) (lf 33538661720085)) (lf 129206509461699) (lf 61030211084331)) (node (node (lf 35736342732825) (lf 3375445) (lf 35736342732825) (lf 35736342732825)) (node (lf 101716973658265) (lf 128655746220096) (lf 101716973658265) (lf 101716973658265)) (lf 5704933443) (lf 110620845065368920025317422))) (node (node (node (lf 1286289) (lf 141304224653533) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 1105925) (lf 26940786663433) (lf 26940786663433)) (lf 864796144299327662) (lf 6376054815)) (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 15436144742) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 954875284410613892) (lf 65427989127207)) (node (node (lf 981871590655615122) (lf 3391803) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 125355600674856) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 62129722712165)) (node (node (lf 2886000675) (lf 3490139) (lf 2886000675) (lf 2886000675)) (node (lf 34638576115739) (lf 126458065109076) (lf 34638576115739) (lf 34638576115739)) (lf 102762974726246480931749908) (lf 62129856716849)))) (node (node (node (node (lf 548883) (lf 9445818464107210014896) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 3408231) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187765) (lf 131956697071716) (lf 106115557187765) (lf 106115557187765)) (lf 16711868569)) (node (node (lf 1433735) (lf 141304224686273) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 14227767301) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421857) (lf 8657821729)) (node (node (lf 100615582834835) (lf 3391779) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446953) (lf 12886089792) (lf 62126769446953) (lf 62126769446953)) (lf 127007486173379) (lf 62129454243941)) (node (node (lf 14832345237) (lf 3178821) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552431766) (lf 105565330604086) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449862223) (lf 132507057823917))) (node (node (node (lf 303109) (lf 7852564565) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 3408241) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401697948) (lf 14967070875)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 2064389) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 6913024067)) (node (node (lf 18143619751945) (lf 3522857) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 16107315312) (lf 3557187603) (lf 3557187603)) (lf 12101532530700077023240) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3162443) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974313) (lf 125356808634426) (lf 101717107974313) (lf 101717107974313)) (lf 7583965263) (lf 7584211047))) (node (node (node (lf 40134926082057) (lf 2072795) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 3449251) (lf 127005875314855) (lf 127005875314855)) (lf 4228341815) (lf 1135028616763703500)) (node (node (lf 46732801122323) (lf 3211535) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 12886007872) (lf 15906349229) (lf 15906349229)) (lf 55530505150531) (lf 130307766132933)) (node (node (lf 50031738724379) (lf 3473717) (lf 50031738724379) (lf 50031738724379)) (node (lf 93091568025198314593337364) (lf 128653061865496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1679437) (lf 61030076801067)) (node (node (lf 87045020344130017658339344) (lf 3490133) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184553) (lf 14227767368) (lf 136902151184553) (lf 136902151184553)) (lf 5839151123) (lf 132507192058031))) (node (node (node (lf 1417349) (lf 7986864223) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582308) (lf 1089553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1581121) (lf 6376087639)) (node (node (lf 7822122132367603810436) (lf 3326231) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 16107233392) (lf 16040468655) (lf 16040468655)) (lf 1026937276964839556) (lf 108203214782563847118798918)) (node (node (lf 1946378261) (lf 3522875) (lf 1946378261) (lf 1946378261)) (node (lf 34638307680279) (lf 16644374568) (lf 34638307680279) (lf 34638307680279)) (lf 14832771277) (lf 59930565189677)) (node (node (lf 6644129827) (lf 3318163) (lf 6644129827) (lf 6644129827)) (node (lf 11584834534455804051482) (lf 16913170516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14295802005) (lf 111225898279995991999184944)))) (node (node (node (node (lf 1335429) (lf 9445818463007429755056) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3539303) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399665325) (lf 131956831289446) (lf 103916399665325) (lf 103916399665325)) (lf 16644751512)) (node (node (lf 1695919) (lf 141303889133760) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 14630469637) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744825) (lf 8657707041)) (node (node (lf 118208171532435) (lf 3178789) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 14228267092) (lf 106114751783081) (lf 106114751783081)) (lf 1035941177349128326) (lf 62129454243881)) (node (node (lf 2214846487) (lf 3342661) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813353) (lf 119858981978166) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 139104127590573))) (node (node (node (lf 1351813) (lf 974951) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 3506545) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 6241869901)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 1187975) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 106993846205060452603936802)) (node (node (lf 10330428900450345598984) (lf 3260715) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 2064529) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 136905372803241)) (node (node (lf 12819095703) (lf 3293515) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 16644522042) (lf 106115288719513) (lf 106115288719513)) (lf 7583965257) (lf 7584210991))) (node (node (node (lf 237585) (lf 1794235) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 3359103) (lf 127005875364007) (lf 127005875364007)) (lf 4228309023) (lf 1135028616360984732)) (node (node (lf 46732801187861) (lf 3326223) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 14228185172) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 129757943210180)) (node (node (lf 10404224882845128286226) (lf 3408183) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 98967321215016) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 13355938164705535475754)) (node (node (lf 106113677893785) (lf 3424599) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150418326558640242840) (lf 15435874376) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 51132995624981) (lf 1080995317913796782))) (node (node (node (lf 1679533) (lf 1720445434319454270) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 11274616837) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356162593) (lf 6376054863)) (node (node (lf 17044108140563) (lf 3473689) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819226791) (lf 2064519) (lf 12819226791) (lf 12819226791)) (lf 56629748359235) (lf 108203214782563847118569510)) (node (node (lf 6241394717) (lf 3162431) (lf 6241394717) (lf 6241394717)) (node (lf 65424633159703) (lf 105565196386356) (lf 65424633159703) (lf 65424633159703)) (lf 15906611405) (lf 13429734148748914294828)) (node (node (lf 11476983971) (lf 3473761) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844155546) (lf 128657222615126) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232641372183) (lf 111225898279994892218925104)))) (node (node (node (node (lf 1597575) (lf 958515) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 3441003) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138589) (lf 16644915306) (lf 106115557138589) (lf 106115557138589)) (lf 51133398212635)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 15435874309) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 12987084340327048937504)) (node (node (lf 7895918115861830975622) (lf 3227943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 14630920282) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 57731139051561)) (node (node (lf 4228112411) (lf 3260743) (lf 4228112411) (lf 4228112411)) (node (lf 31339772715033) (lf 131953610063926) (lf 31339772715033) (lf 31339772715033)) (lf 16040714443) (lf 9298240007368015970476))) (node (node (node (lf 188423) (lf 7986798647) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 3424627) (lf 56628540203047) (lf 56628540203047)) (lf 4362592315) (lf 6241820749)) (node (node (lf 82814444134824463330082835) (lf 3227913) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318390292645) (lf 11275395112) (lf 97318390292645) (lf 97318390292645)) (lf 13356277955) (lf 59930162274341)) (node (node (lf 10805780631) (lf 3457327) (lf 10805780631) (lf 10805780631)) (node (lf 31339638579221) (lf 102264782405656) (lf 31339638579221) (lf 31339638579221)) (lf 113813212455107) (lf 1117024664621465768)) (node (node (lf 1318945) (lf 3490127) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 117660629778496) (lf 136901614297241) (lf 136901614297241)) (lf 131955422773392) (lf 7449960527))) (node (node (node (lf 368645) (lf 17249050813) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 3473791) (lf 1384489) (lf 1384489)) (lf 106115691372719) (lf 778331)) (node (node (lf 99516071190675) (lf 3195157) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 14630838362) (lf 7449468971) (lf 7449468971)) (lf 117111747289283) (lf 1062977070777794724)) (node (node (lf 120407060603027) (lf 3522871) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442524836) (lf 11274879016) (lf 103366442524836) (lf 103366442524836)) (lf 6241755205) (lf 16040960235)) (node (node (lf 1335331) (lf 3359067) (lf 1335331) (lf 1335331)) (node (lf 34638710399003) (lf 2064456) (lf 34638710399003) (lf 34638710399003)) (lf 12544308438262509879364) (lf 1974385))) (node (node (node (lf 647185) (lf 1720439936224313406) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 12214255621) (lf 101716705222821) (lf 101716705222821)) (lf 96716463925156082222497824) (lf 122610177982670)) (node (node (lf 47830836387863) (lf 3195163) (lf 47830836387863) (lf 47830836387863)) (node (lf 26941189365801) (lf 11275477032) (lf 26941189365801) (lf 26941189365801)) (lf 47834057990211) (lf 128108608413863)) (node (node (lf 85837127663781805736280084) (lf 3408193) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 93696104730989123407757334) (lf 119858847760436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5436465223) (lf 132507057873069)) (node (node (lf 29139809902627) (lf 3195235) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026781) (lf 125358956118106) (lf 35738222026781) (lf 35738222026781)) (lf 12618104422856248573974) (lf 132507192074417))))) (node (node (node (node (node (lf 286725) (lf 141303419314385) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 3506533) (lf 55528894308389) (lf 55528894308389)) (node (lf 11658630518499585654812) (lf 16913219674) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 122060220711062)) (node (node (lf 1433745) (lf 8657969217) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 12885991488) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96718788228420168508112928) (lf 6376103969)) (node (node (lf 84022336846697872777953286) (lf 3178785) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416605737) (lf 12482723857) (lf 35737416605737) (lf 35737416605737)) (lf 98531217785703672605851654) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 3547567) (lf 12684894365) (lf 12684894365)) (node (lf 104465954168998) (lf 16644472884) (lf 104465954168998) (lf 104465954168998)) (lf 7449731147) (lf 139104127639725))) (node (node (node (lf 1089541) (lf 811059) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 3285391) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100905971869) (lf 12765570287955625000986)) (node (node (lf 1450129) (lf 3293443) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 16107217008) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933327044768) (lf 6778806339)) (node (node (lf 13745439023113) (lf 3424553) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 15704342545) (lf 3691421747) (lf 3691421747)) (lf 12101532530700077023300) (lf 128108608659625)) (node (node (lf 86441664369572614550798358) (lf 3457353) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11511025036863824265240) (lf 116560715481146) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1712209) (lf 7584211051))) (node (node (node (lf 1368199) (lf 16712016057) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 3309941) (lf 127004935774371) (lf 127004935774371)) (lf 4362592287) (lf 121510733455517)) (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 12482723847) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 107598678058756990325784612)) (node (node (lf 1269787) (lf 3375413) (lf 1269787) (lf 1269787)) (node (lf 64324987297813) (lf 119856968712216) (lf 64324987297813) (lf 64324987297813)) (lf 981897982156300482) (lf 59930565173323)) (node (node (lf 2214830105) (lf 3391829) (lf 2214830105) (lf 2214830105)) (node (lf 136901614280873) (lf 131954281152576) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 132507192090855))) (node (node (node (lf 1417361) (lf 141304224653501) (lf 1417361) (lf 1417361)) (node (lf 57727649128487) (lf 1089543) (lf 57727649128487) (lf 57727649128487)) (lf 864796144299327646) (lf 778319)) (node (node (lf 117110136316053) (lf 3211543) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 15704342535) (lf 11879702699) (lf 11879702699)) (lf 1026932878448541828) (lf 61029808365639)) (node (node (lf 981886983952629915) (lf 3440955) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1499191) (lf 126455112319016) (lf 1499191) (lf 1499191)) (lf 14832738507) (lf 62129722712141)) (node (node (lf 3422871587) (lf 3539291) (lf 3422871587) (lf 3422871587)) (node (lf 34638576050203) (lf 128657088397396) (lf 34638576050203) (lf 34638576050203)) (lf 12544308438262509764628) (lf 62129722499121)))) (node (node (node (node (lf 548899) (lf 8892402629997261095088) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 3424615) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187757) (lf 16644866148) (lf 106115557187757) (lf 106115557187757)) (lf 16711852185)) (node (node (lf 1695879) (lf 141303956250817) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 14228168788) (lf 1400875) (lf 1400875)) (lf 141300197744829) (lf 8657805393)) (node (node (lf 100615985504407) (lf 3424547) (lf 100615985504407) (lf 100615985504407)) (node (lf 91880723694654925561987088) (lf 589841) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127008023044291) (lf 57731273498697)) (node (node (lf 14832607389) (lf 3195205) (lf 14832607389) (lf 14832607389)) (node (lf 104465886920854) (lf 12214403126) (lf 104465886920854) (lf 104465886920854)) (lf 100949364644900102929465414) (lf 139104396091597))) (node (node (node (lf 565253) (lf 7852564533) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 3441009) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401632412) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 2064517) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 6913024035)) (node (node (lf 10330320810210796666888) (lf 3162411) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959873587) (lf 2031633) (lf 3959873587) (lf 3959873587)) (lf 12101532530700077006856) (lf 136905372803301)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974297) (lf 126456320278586) (lf 101717107974297) (lf 101717107974297)) (lf 5436448841) (lf 62129856897103))) (node (node (node (lf 79790579942186610048679940) (lf 2072763) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 3187075) (lf 100617059360931) (lf 100617059360931)) (lf 4228341807) (lf 995415378645057692)) (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 589831) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042021443) (lf 130307766132901)) (node (node (lf 50029859659795) (lf 3506485) (lf 50029859659795) (lf 50029859659795)) (node (lf 93091568007182266614972436) (lf 131951596797976) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 5436448843) (lf 61030076604459)) (node (node (lf 88521357631641) (lf 3539285) (lf 88521357631641) (lf 88521357631641)) (node (lf 136902151184537) (lf 14362001480) (lf 136902151184537) (lf 136902151184537)) (lf 6107586627) (lf 131407411994831))) (node (node (node (lf 1679493) (lf 7986733119) (lf 1679493) (lf 1679493)) (node (lf 89464347790445215167578120) (lf 1187973) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356260913) (lf 52232909938719)) (node (node (lf 7822230220957683957892) (lf 3375385) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 2031623) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 108203214782563847118798886)) (node (node (lf 6241361947) (lf 3178813) (lf 6241361947) (lf 6241361947)) (node (lf 30239992635415) (lf 16912810024) (lf 30239992635415) (lf 30239992635415)) (lf 15906513101) (lf 62129722662989)) (node (node (lf 87650737709102135901454371) (lf 3375457) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834534455803985946) (lf 119861129461846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 121510330671253) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1597573) (lf 974965) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 3178857) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665309) (lf 16644882534) (lf 103916399665309) (lf 103916399665309)) (lf 16644735128)) (node (node (lf 927837191354318982) (lf 3162371) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58826892337187) (lf 14630821978) (lf 58826892337187) (lf 58826892337187)) (lf 141300197744817) (lf 1585337443887579216)) (node (node (lf 118209782145171) (lf 3227941) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 14362001425) (lf 132504104607919) (lf 132504104607919)) (lf 1035945575395639430) (lf 57731273269289)) (node (node (lf 4228128799) (lf 3162439) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813337) (lf 125356540198966) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 9298240007368016167116))) (node (node (node (lf 1613957) (lf 974935) (lf 1613957) (lf 1613957)) (node (lf 30239724199971) (lf 3539313) (lf 30239724199971) (lf 30239724199971)) (lf 35738356244535) (lf 6241869853)) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 10200743943) (lf 7315234853) (lf 7315234853)) (lf 6644359235) (lf 1876069)) (node (node (lf 10330428900450345582600) (lf 3309867) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 92369177608216) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 1117024664621465828)) (node (node (lf 14966579351) (lf 3342667) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184567) (lf 16912957498) (lf 136902151184567) (lf 136902151184567)) (lf 101553901283135817486237712) (lf 7449960551))) (node (node (node (lf 368657) (lf 138554170359994) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 3383707) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96111964126363120197550110) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 3358995) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 14362001415) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 129757943210148)) (node (node (lf 10404368998033204142098) (lf 3424567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 100066832859176) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 13355938164705535279146)) (node (node (lf 725166411895472272) (lf 3473751) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 9150449853405433495704) (lf 15704342600) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 46734814781461) (lf 1080995317913600174))) (node (node (node (lf 918828892453732484) (lf 1720445434319323198) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 11275378728) (lf 97318121824421) (lf 97318121824421)) (lf 35738221944865) (lf 6376054815)) (node (node (lf 30238247673875) (lf 3490073) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 10200743953) (lf 16040452263) (lf 16040452263)) (lf 47834058006599) (lf 108203214782563297027211302)) (node (node (lf 4093878293) (lf 3277119) (lf 4093878293) (lf 4093878293)) (node (lf 93696104730989123407855654) (lf 12080185396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8707854109071898132676) (lf 132507057873125)) (node (node (lf 93469629776035) (lf 3490145) (lf 93469629776035) (lf 93469629776035)) (node (lf 1548349) (lf 131955757547606) (lf 1548349) (lf 1548349)) (lf 12618104422856248672326) (lf 132507192107241)))) (node (node (node (node (lf 1335443) (lf 974947) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 3457387) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472885) (lf 16913350762) (lf 139101174472885) (lf 139101174472885)) (lf 52232909905995)) (node (node (lf 401425) (lf 3227907) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 15436128358) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 1585337443887480864)) (node (node (lf 7896026205551489900678) (lf 3260711) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607913) (lf 15301640209) (lf 132504104607913) (lf 132504104607913)) (lf 57729796874311) (lf 62129453998121)) (node (node (lf 6375596059) (lf 3342663) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542185) (lf 16644489270) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 9298226494919463764140))) (node (node (node (lf 319495) (lf 7986667575) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 3473779) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356211759) (lf 6241820701)) (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 12080021511) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 64328208785445)) (node (node (lf 10805780629) (lf 3522863) (lf 10805780629) (lf 10805780629)) (node (lf 33538661834789) (lf 105563317338136) (lf 33538661834789) (lf 33538661834789)) (lf 120410416455883) (lf 1925227)) (node (node (lf 35736342749209) (lf 3178833) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288703145) (lf 119859653066816) (lf 106115288703145) (lf 106115288703145)) (lf 131955422757008) (lf 7449960495))) (node (node (node (lf 630789) (lf 16980484317) (lf 630789) (lf 630789)) (node (lf 26940786663461) (lf 3506559) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372703) (lf 6376087583)) (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 15301640199) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 1892455)) (node (node (lf 102815008776339) (lf 3178809) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524820) (lf 116559507521576) (lf 103366442524820) (lf 103366442524820)) (lf 7315497029) (lf 15906726091)) (node (node (lf 2617548835) (lf 3391835) (lf 2617548835) (lf 2617548835)) (node (lf 33539064487963) (lf 117661971955796) (lf 33539064487963) (lf 33539064487963)) (lf 12544200348022960848916) (lf 70926084202605))) (node (node (node (lf 647199) (lf 2105473) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 12214902838) (lf 128104984289445) (lf 128104984289445)) (lf 96718788228421268288241712) (lf 122610177982622)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695688749) (lf 12080021521) (lf 62125695688749) (lf 62125695688749)) (lf 56630151012419) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3440961) (lf 10805813403) (lf 10805813403)) (node (lf 93696104730988573316399126) (lf 125356405981236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6376005711) (lf 139104127639781)) (node (node (lf 55528088969251) (lf 3375461) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504365) (lf 126458467762266) (lf 33539064504365) (lf 33539064504365)) (lf 103367511432038389123694614) (lf 141303419363505))))) (node (node (node (node (node (lf 548869) (lf 132506789224625) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 3539301) (lf 55528894341157) (lf 55528894341157)) (node (lf 11658617006051033448476) (lf 126459138850916) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 16711868629)) (node (node (lf 1695889) (lf 141304224751857) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 589829) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421881) (lf 8657821777)) (node (node (lf 84023517438318590189256710) (lf 3211553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 12483436602) (lf 62125695672361) (lf 62125695672361)) (lf 98531217821735768159698950) (lf 130857387475110)) (node (node (lf 14832378013) (lf 3424579) (lf 14832378013) (lf 14832378013)) (node (lf 104465954168982) (lf 16912908340) (lf 104465954168982) (lf 104465954168982)) (lf 6375989319) (lf 139104396091621))) (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3309935) (lf 1368103) (lf 1368103)) (lf 7084401006900703232156) (lf 12765570287955624935450)) (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 2031621) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602263833815416992) (lf 6778806307)) (node (node (lf 18143619768329) (lf 3457321) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 15704662122) (lf 3959857203) (lf 3959857203)) (lf 12101424440460528091144) (lf 136905372803303)) (node (node (lf 10805829787) (lf 3490121) (lf 10805829787) (lf 10805829787)) (node (lf 11511056563710617518104) (lf 117660227125306) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 5436465225) (lf 62129856929871))) (node (node (node (lf 1630343) (lf 140754200363192) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 3342709) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 12483354682) (lf 12684992677) (lf 12684992677)) (lf 55530236715075) (lf 107598678076771388835266596)) (node (node (lf 50029859676187) (lf 3391797) (lf 50029859676187) (lf 50029859676187)) (node (lf 93089501971846011145191444) (lf 125354526933016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1053955576194228418) (lf 59930564976683)) (node (node (lf 4362346525) (lf 3424597) (lf 4362346525) (lf 4362346525)) (node (lf 136901614280857) (lf 16644571200) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 132507192090799))) (node (node (node (lf 1679505) (lf 1153060608667254972) (lf 1679505) (lf 1679505)) (node (lf 57728185999399) (lf 139269) (lf 57728185999399) (lf 57728185999399)) (lf 864796144299262110) (lf 778271)) (node (node (lf 117110136348821) (lf 3227927) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 15704580202) (lf 11879702695) (lf 11879702695)) (lf 1026937276495052932) (lf 56631493189671)) (node (node (lf 1286173) (lf 3473723) (lf 1286173) (lf 1286173)) (node (lf 34638441930775) (lf 128654135607336) (lf 34638441930775) (lf 34638441930775)) (lf 15906480331) (lf 62129722712109)) (node (node (lf 6644097059) (lf 3277149) (lf 6644097059) (lf 6644097059)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (lf 14832804037) (lf 62129454063665)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107209818288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3457383) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187741) (lf 16913301604) (lf 106115557187741) (lf 106115557187741)) (lf 16644751572)) (node (node (lf 1433759) (lf 141304157634752) (lf 1433759) (lf 1433759)) (node (lf 32438747504683) (lf 14362001413) (lf 32438747504683) (lf 32438747504683)) (lf 106115691389105) (lf 6241787937)) (node (node (lf 118209782161559) (lf 3457315) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494582086001678942224) (lf 1187912) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127008023109831) (lf 57731273498665)) (node (node (lf 1302559) (lf 3227973) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 139104396091565))) (node (node (node (lf 1122437) (lf 7852433461) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 3457393) (lf 30239724216359) (lf 30239724216359)) (lf 9298010295745849426076) (lf 1810525)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 1187847) (lf 3288703013) (lf 3288703013)) (lf 5570601027) (lf 7181459523)) (node (node (lf 10330428900450345598996) (lf 3195179) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3691405347) (lf 2031761) (lf 3691405347) (lf 3691405347)) (lf 1663051) (lf 132506789388457)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 128655343566906) (lf 136901614297269) (lf 136901614297269)) (lf 62127843418185) (lf 62129856897071))) (node (node (node (lf 684626317392527492) (lf 1925339) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338427555) (lf 3219847) (lf 127005338427555) (lf 127005338427555)) (lf 4228341791) (lf 1135028616763703452)) (node (node (lf 46731190542357) (lf 3260687) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 1105992) (lf 1433647) (lf 1433647)) (lf 46734412161093) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 3522869) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025196665124454420) (lf 16644243480) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 5167996997) (lf 58830516477995)) (node (node (lf 106113677910173) (lf 3359063) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614182553) (lf 14630469704) (lf 136901614182553) (lf 136901614182553)) (lf 6107586579) (lf 131407411994799))) (node (node (node (lf 1417373) (lf 7449862207) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 10200743941) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260897) (lf 6376087631)) (node (node (lf 7822230220957885309060) (lf 3408153) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 2031751) (lf 12819226795) (lf 12819226795)) (lf 43435608825923) (lf 108202919607636519910162470)) (node (node (lf 2214830101) (lf 3277117) (lf 2214830101) (lf 2214830101)) (node (lf 34638307581975) (lf 100067638165556) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 62129722662957)) (node (node (lf 11208532131) (lf 3408225) (lf 11208532131) (lf 11208532131)) (node (lf 11584825526706189451290) (lf 125358687682646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 120960574849172) (lf 111225898279995991998988336)))) (node (node (node (node (lf 1204359) (lf 958563) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 3359083) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021045) (lf 16913317990) (lf 139100906021045) (lf 139100906021045)) (lf 1794139)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 15301640197) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 1585318752055590944)) (node (node (lf 118209782210711) (lf 3309861) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 14362484822) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453701) (lf 62129454227529)) (node (node (lf 6375612447) (lf 3211591) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558569) (lf 126456051843126) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 9298240007368016167084))) (node (node (node (lf 1105927) (lf 974903) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 3359091) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244527) (lf 51133398294605)) (node (node (lf 5570224147) (lf 3178761) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 10201653272) (lf 7315365933) (lf 7315365933)) (lf 6644392003) (lf 57731139018789)) (node (node (lf 88520954929301) (lf 3457325) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 98966247473176) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 1080992019110461608)) (node (node (lf 14966841503) (lf 3440975) (lf 14966841503) (lf 14966841503)) (node (lf 101717107875993) (lf 12885491776) (lf 101717107875993) (lf 101717107875993)) (lf 132505178595533) (lf 61030076833871))) (node (node (node (lf 630801) (lf 17249050861) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 3408255) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405495) (lf 6376087639)) (node (node (lf 83418980732527781374738436) (lf 3490067) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 14362402902) (lf 7449485359) (lf 7449485359)) (lf 97926681079912863791333380) (lf 127558718357668)) (node (node (lf 87421711769747) (lf 3473719) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973625493) (lf 102265856147496) (lf 101716973625493) (lf 101716973625493)) (lf 6241787981) (lf 13355929156955920744490)) (node (node (lf 864779649745649808) (lf 3490135) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1531963) (lf 16107044936) (lf 1531963) (lf 1531963)) (lf 64327672045589) (lf 1080995317645164718))) (node (node (node (lf 253969) (lf 1720445433782452286) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 12080021509) (lf 101716168335525) (lf 101716168335525)) (lf 70922862567457) (lf 122610245099727)) (node (node (lf 47830433718291) (lf 3522841) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 10201735192) (lf 16040583343) (lf 16040583343)) (lf 56630151028807) (lf 131407277777095)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1695823) (lf 139104396091627)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 16644751446) (lf 35738222026805) (lf 35738222026805)) (lf 12618104422856248672278) (lf 141303419363565)))) (node (node (node (node (lf 1597587) (lf 974931) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 3506539) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472877) (lf 16644964464) (lf 139101174472877) (lf 139101174472877)) (lf 52232909905947)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 15704342533) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545776) (lf 1585337443753263136)) (node (node (lf 7896026205551422750854) (lf 3309863) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7084346957107568115856) (lf 15302008932) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120453641) (lf 13282128667113555558440)) (node (node (lf 4228112407) (lf 3375433) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542169) (lf 16912924726) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 9298240007367613317292))) (node (node (node (lf 581639) (lf 17249018089) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 3506547) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356211743) (lf 12839352759550854397980)) (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 12080701492) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 107598678076773038304280644)) (node (node (lf 10268876937) (lf 3178801) (lf 10268876937) (lf 10268876937)) (node (lf 33538930286629) (lf 10201137176) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 61030211084387)) (node (node (lf 2214846489) (lf 3211601) (lf 2214846489) (lf 2214846489)) (node (lf 106115288703129) (lf 125357211287616) (lf 106115288703129) (lf 106115288703129)) (lf 5839167571) (lf 7449927759))) (node (node (node (lf 630829) (lf 16980484285) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 3539327) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309487) (lf 6376054863)) (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 15301927012) (lf 7449468967) (lf 7449468967)) (lf 125908377182403) (lf 61029942616163)) (node (node (lf 120407194820755) (lf 3277113) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167217803412) (lf 117659019165736) (lf 101167217803412) (lf 101167217803412)) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 2885984291) (lf 3440987) (lf 2885984291) (lf 2885984291)) (node (lf 33539064422427) (lf 119860995244116) (lf 33539064422427) (lf 33539064422427)) (lf 12544308438262509879316) (lf 62129856946257))) (node (node (node (lf 647215) (lf 1056881) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 12482723845) (lf 128105521160357) (lf 128105521160357)) (lf 96718788228421268288241696) (lf 122609909481630)) (node (node (lf 47830836371475) (lf 3277083) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416622121) (lf 12080783412) (lf 35737416622121) (lf 35737416622121)) (lf 56630687883331) (lf 130857454854342)) (node (node (lf 10537361557) (lf 3473729) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091735) (lf 126455917625396) (lf 105015777091735) (lf 105015777091735)) (lf 7449747535) (lf 130307900350669)) (node (node (lf 55528894275619) (lf 3391845) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504349) (lf 128657491050586) (lf 33539064504349) (lf 33539064504349)) (lf 14967038151) (lf 141303419347177))))) (node (node (node (node (node (lf 286739) (lf 9445818464107210014928) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 3359079) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11658630518499183001628) (lf 128658162139236) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 14430150809)) (node (node (lf 1302663) (lf 141304224751809) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 1089608) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421873) (lf 6376005665)) (node (node (lf 84023517546408279781031942) (lf 3277089) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446957) (lf 12885426193) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 1908841)) (node (node (lf 12684861589) (lf 3457347) (lf 12684861589) (lf 12684861589)) (node (lf 101167352037526) (lf 102266795671606) (lf 101167352037526) (lf 101167352037526)) (lf 7449731143) (lf 132507057823949))) (node (node (node (lf 172037) (lf 13651122103079349665842) (lf 172037) (lf 172037)) (node (lf 25841275035683) (lf 3375473) (lf 25841275035683) (lf 25841275035683)) (lf 9298023808194401697964) (lf 12765570287405265141786)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 2031749) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 7181492323)) (node (node (lf 31338296188951) (lf 3506473) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187619) (lf 16107044881) (lf 3557187619) (lf 3557187619)) (lf 12101532526851584983048) (lf 132506789404841)) (node (node (lf 10805829783) (lf 3539273) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719541) (lf 119859250413626) (lf 106115288719541) (lf 106115288719541)) (lf 62127843434569) (lf 62129856929839))) (node (node (node (lf 1122313) (lf 2072811) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 3252619) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148511) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 3162383) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 12885426183) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 107598678076773038304034852)) (node (node (lf 50029725442067) (lf 3424565) (lf 50029725442067) (lf 50029725442067)) (node (lf 93091568025198314593337380) (lf 126454038577176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1053962173398221003) (lf 61030076801099)) (node (node (lf 4362346521) (lf 3473749) (lf 4362346521) (lf 4362346521)) (node (lf 106115288604825) (lf 16913006656) (lf 106115288604825) (lf 106115288604825)) (lf 5839151171) (lf 132507192058063))) (node (node (node (lf 1286277) (lf 8658018415) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 1187845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 860289795624386718) (lf 52232909938767)) (node (node (lf 6641530511650192507012) (lf 3277079) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 16107044871) (lf 12819243183) (lf 12819243183)) (lf 8412670172895966150788) (lf 61029808136231)) (node (node (lf 2214830107) (lf 3506491) (lf 2214830107) (lf 2214830107)) (node (lf 31339772698647) (lf 131952670539816) (lf 31339772698647) (lf 31339772698647)) (lf 14027432133) (lf 59930565189709)) (node (node (lf 3422904355) (lf 3342685) (lf 3422904355) (lf 3422904355)) (node (lf 11584834534455804051498) (lf 16644735060) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14832803989) (lf 111225898279995991999184976)))) (node (node (node (node (lf 1204357) (lf 9445818464106941382832) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3506535) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472891) (lf 128658296356966) (lf 139101174472891) (lf 139101174472891)) (lf 14363033752)) (node (node (lf 1695903) (lf 141304157569216) (lf 1695903) (lf 1695903)) (node (lf 58827026571307) (lf 14362386518) (lf 58827026571307) (lf 58827026571307)) (lf 106115691389089) (lf 8657805345)) (node (node (lf 100615985488019) (lf 3522851) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494649641645491191824) (lf 14227767313) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 963883583311200390) (lf 62129454243913)) (node (node (lf 2214846491) (lf 3260741) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558581) (lf 117659958689846) (lf 35737953558581) (lf 35737953558581)) (lf 14027448519) (lf 139104127590605))) (node (node (node (lf 1220741) (lf 1675403389523623988) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 3482023) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808193998979228) (lf 6241869909)) (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 1105937) (lf 4094042157) (lf 4094042157)) (lf 6644342851) (lf 7181459491)) (node (node (lf 10330428896601853558792) (lf 3244331) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3691405331) (lf 2064401) (lf 3691405331) (lf 3691405331)) (lf 58829979623499) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3260747) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719529) (lf 131953878499386) (lf 106115288719529) (lf 106115288719529)) (lf 7583965261) (lf 7584211023))) (node (node (node (lf 756683911430455428) (lf 1925307) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875298467) (lf 3416479) (lf 127005875298467) (lf 127005875298467)) (lf 4228309039) (lf 1135028616763637916)) (node (node (lf 46732801155093) (lf 3293455) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 14227767303) (lf 3288719403) (lf 3288719403)) (lf 55530505183301) (lf 130307497435301)) (node (node (lf 50031738707987) (lf 3359031) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568025198314593222676) (lf 16912678936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241755211) (lf 13355938164705535475786)) (node (node (lf 106113677910169) (lf 3408215) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084382990303170461848) (lf 15301640264) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1744981) (lf 1080995317913796814))) (node (node (node (lf 1679517) (lf 1720445434319454302) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 10201636888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356228129) (lf 6376087583)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 2064391) (lf 16040452267) (lf 16040452267)) (lf 47833655337027) (lf 108203214755541699262988326)) (node (node (lf 4093911069) (lf 3309885) (lf 4093911069) (lf 4093911069)) (node (lf 65425170161687) (lf 102266661453876) (lf 65425170161687) (lf 65425170161687)) (lf 15906480325) (lf 13429734148749316948012)) (node (node (lf 11476967587) (lf 3440993) (lf 11476967587) (lf 11476967587)) (node (lf 11584834533905444192282) (lf 126458199326806) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1761367) (lf 111225898279995991730552880)))) (node (node (node (node (lf 1335431) (lf 958547) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 3391851) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138605) (lf 131957099724906) (lf 106115557138605) (lf 106115557138605)) (lf 51133398278171)) (node (node (lf 139273) (lf 3195139) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 15301910628) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 1585337443887579168)) (node (node (lf 6715326495144419672198) (lf 3211559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 14630469649) (lf 132503030833321) (lf 132503030833321)) (lf 57729259987013) (lf 62129454227497)) (node (node (lf 2080595991) (lf 3227975) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558553) (lf 128655075131446) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 8855504637150434525356))) (node (node (node (lf 73735) (lf 7986798679) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 3391859) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 51133398294557)) (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 11274616839) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97322144410151951708749891) (lf 64328745918501)) (node (node (lf 10268893333) (lf 3522861) (lf 10268893333) (lf 10268893333)) (node (lf 31339638579237) (lf 100065759117336) (lf 31339638579237) (lf 31339638579237)) (lf 12175328513094859710530) (lf 1117020816129425576)) (node (node (lf 8191210140627843104918) (lf 3457359) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297257) (lf 116561118134336) (lf 136901614297257) (lf 136901614297257)) (lf 114912791199888) (lf 61030076833839))) (node (node (node (lf 237573) (lf 17249050845) (lf 237573) (lf 237573)) (node (lf 8486322024707295297670) (lf 3441023) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405471) (lf 6376087631)) (node (node (lf 83418980840616371454885892) (lf 3178773) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 14630469639) (lf 3154468903) (lf 3154468903)) (lf 97926681115943859833552900) (lf 129757741613220)) (node (node (lf 102814874558611) (lf 3506487) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 105564391079976) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 13355938164155175485482)) (node (node (lf 864779649611399312) (lf 3539287) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 34638710399019) (lf 2031688) (lf 34638710399019) (lf 34638710399019)) (lf 64327135043605) (lf 1076488969238724782))) (node (node (node (lf 385041) (lf 14093888997944969642046) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 12080685108) (lf 128104447402149) (lf 128104447402149)) (lf 35737953509409) (lf 122610245099679)) (node (node (lf 30238650343447) (lf 3162395) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 11274616849) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 6241624093) (lf 3375425) (lf 6241624093) (lf 6241624093)) (node (lf 93696104703966975552176150) (lf 117659824472116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5436465227) (lf 132507057873101)) (node (node (lf 24741763391523) (lf 3539297) (lf 24741763391523) (lf 24741763391523)) (node (lf 35738222026797) (lf 16913186902) (lf 35738222026797) (lf 35738222026797)) (lf 12618104419007622332438) (lf 132507192107185)))) (node (node (node (node (lf 1597603) (lf 974899) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 3539307) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472861) (lf 16913399920) (lf 139101174472861) (lf 139101174472861)) (lf 50033349713947)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 15704563818) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545760) (lf 6913040483)) (node (node (lf 1253401) (lf 3375401) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 15435874321) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 57729796874309) (lf 132506789404901)) (node (node (lf 6375596055) (lf 3408201) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 105565599039546) (lf 31339638497305) (lf 31339638497305)) (lf 16040845519) (lf 1957999))) (node (node (node (lf 1122439) (lf 141303956185273) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 3539315) (lf 96218610196643) (lf 96218610196643)) (lf 4362592311) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 12214255623) (lf 11879686309) (lf 11879686309)) (lf 111063963566275) (lf 107598678076773038304280612)) (node (node (lf 12416393365) (lf 3211569) (lf 12416393365) (lf 12416393365)) (node (lf 33538930286613) (lf 116558433779736) (lf 33538930286613) (lf 33538930286613)) (lf 120410416439491) (lf 61030211084363)) (node (node (lf 4362346527) (lf 3342673) (lf 4362346527) (lf 4362346527)) (node (lf 136902151184565) (lf 126456722931776) (lf 136902151184565) (lf 136902151184565)) (lf 6107603027) (lf 7449927727))) (node (node (node (lf 9887797121271134814212) (lf 16980353213) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727112241189) (lf 57349) (lf 57727112241189) (lf 57727112241189)) (lf 105015911309471) (lf 778327)) (node (node (lf 117110136283283) (lf 3326229) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 15435874311) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 61029942616103)) (node (node (lf 837756402579759250) (lf 3359035) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 119858042454056) (lf 103366241058964) (lf 103366241058964)) (lf 14027432139) (lf 1941613)) (node (node (lf 6644080675) (lf 3473755) (lf 6644080675) (lf 6644080675)) (node (lf 34638576115755) (lf 125358553464916) (lf 34638576115755) (lf 34638576115755)) (lf 12544308434414017740820) (lf 62129856913457))) (node (node (node (lf 9961593105864873607174) (lf 8657969217) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 12483338298) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96718788228421268288176160) (lf 6376104017)) (node (node (lf 47832446984211) (lf 3522845) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 12214255633) (lf 62125695688745) (lf 62125695688745)) (lf 56630687948871) (lf 130857454854310)) (node (node (lf 12684861595) (lf 3506497) (lf 12684861595) (lf 12684861595)) (node (lf 101717107859607) (lf 128654940913716) (lf 101717107859607) (lf 101717107859607)) (lf 5302214727) (lf 130307900350637)) (node (node (lf 29140078370853) (lf 3424613) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977645) (lf 131956025983066) (lf 35738221977645) (lf 35738221977645)) (lf 14967038103) (lf 132507057856721))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a041fa891899330ecc649c8451237221c554491987ce10c41c5436b948e246203ec34f0e0e098c1128127032e03bc02b8a650002297c5468aa506d629e40838c7f11c623944738a751132227445088f91196246c0a88325190e250c459895f00fa01fc16d83e707ea2aa454089a5910e18761d9884480fb000c52f807d047a11d63898a8486d708945528707024e00a4013836b06e20db41188a99150a1c6c55086ff0f3e323452888b31286071c540888b08e73264422434f84c60894093819701de015c5328029004e00940008a5f0c3a03ec53c8aa518fe29d42398271123e248445988a914a225146448a7d02a2269447c8387071615d444c83b308622324540807f05ba0d14419847510e10d161a28819069d322663f8a750052009c192834507ea2a041d9838688e7089453c8c9305a231fc53a80570052009c001800114be11cc409881f106e0d2c11e8943122e22cc44c895f11f2054464183e688e7089453c8c9305a231fc53a805714ca000452f847300fe232444c88f902a20c946418c8907ce327e459895e88e715d44d2847314f9269664d838a88e715d464e8a8108e611c463f8a75064a322452989a4993b299c53083b30712116c22c80929937299c530845f08ba024a30ec263044a049c0cb80ef00ae00a401280030002297c546861d14f2041c47188e511ce226444e88a111f2232c48d8151154a31fc53a8c87128a22a4490827105a2326c418823c990f0c940148027190d326e1128c7f14ea0c945328a5f05a201fc6418c8911662694649c43108e20e241d98a8099070bdc0dc83f308e62a0455483b3110e12924d2c2f70372257c52883e707e611cc54083b3134a129263bc527132f0b5c493461d84c6049c0cb836b06e20db4118822d19062a9454282f7151a06e402b8a65005600a40138025000a000452f8c7700fe23244658899113a23e44cb815102a61414293899d133e22cc454895f14a225144e183e707e611cc540861d19260efc439887b094931de17b81b90052009c63b899d133e22cc454895f14a2251464d83e7068a29f453a81c71502269420483bf0949326e17b81b90052009c1f98473150226942528c99877e324e53a8c87869632064168c758c0a2a224d2c87b11162a84370c7af10e1199e29382d7915e2692131c225024e065c0778029004e0b5c63a83e307ca0f741318667046229e464086df0dc22a9463f8a75068a250c4598a511919320653c819718ea0f741f2812701de3202333c263032e0b5c63a83dd07ca0f8c112812701de015c5328029004e000c0008a5f1532324c53c823d122e246448d8899113a228447c88cb11ce054c03f81070cce17146408707154a31fc53a8345128622cc4e68833190d325e43c8c9593a2292452b4c818052009c0128271124222a44a28c8099272a6411281270052009c07d837119061c1c5528a850e362a8437f879f191a29444598943068a29d40e38a8119230efc647c88b10893236438868910f1320e532802b005200940028a5f04e2249c45789a5150a31dc293807f0a0a31e646587a5948e265a131c19705ae31d41ee83e5044a049c077802b0052009c01282630f4a29e46418a8d18f22a9463f8a75068a2514454899f19172a1427b8526991300a4013894319030d146408a7498f329e416b822514ca00a4013800314be08f463c8918990f17cc642c4eb0e01320e53c82d7044a03bc5328029004e000452f85ef020e239463cc89d119601fc5528c7f14ea0d144a288a9133e31dc54247a580ae065c00082d718ea0f941ee87a502a6098c09380fb06e208c463c8aa498fb16fc2ef4c79951a0bdc63a83dd07ca0f8c0dc8a65005600a40138025000a297c5428c7d00fe232c44e89970a0a149c4ce899f116622a4528894513860d1453a81c715020efc63c861d8056009c341861d0c0a176c5444c7d85ee06e4014802718ee26744cf88b3115229444a2834514ea071c54083bf0cae31e663e887298ef00ac0128c769263106c25247a584c60b5c11280ef00b229940018a5f11ee23e447e889511322284464893100fe0a7463c8a750f4a29e4640caa518ff0eb41c347a5927a098c5428aa5038e0bdc0dc805914ca00ac0128a81061e0efc2d4852b133a22cc52887a518fb21ec2528c7b88362aa23d2c05914ca0c3c3d28c2e98f3049c0158029004e00941a289451152267c5428c778a4e15e42954c7580b2015c001800102a20a6c47e8c73944624c2638ca53140d31be41484d10d8531b634f86be98d716fc4134c698646294452b88b31156250c4bb8953069211f40908374859f0b3c14d4c679352292c4c44c658daa1b4c2b7878900e5318e36a86d30ade138262dc59d18b5318635087610ea1317e12187290e0131765298a1498b70bd40494c598d421d5a62bca0718ab294c48f4c53820203fc6264c5192aa313e5178a0c989b08dc11c8c2998520032625c0c30bb931264568a00988f03ec1ba4c4584620dca621c9cd188322cc4e04c3f8dae1b44397821a987b232461dc05f117b226445e4c398f421baa61bc893001930d6006805f1126292c45d4c339496224a618ca53129d1e0e50386e88f031e0c3c08072985f20d42248870985b20dc3744c2b8a7e12fa614c07f112e29344644c27919201fa612c2490e01308e07280e300e62bd458083971611) (ReplayFast.packedGroup 6 0x33de1d9802b0052009c0128887108a1c1c13b8a75064a33dc1a5882b152a1cbc3958a8514e22a842d8826d132e14aa67bc707005200944a18945116622a4528892110e609b443e8a710e622a8213bc3b3110e21145338023083631fc1ac84a503da09dc15f831f0e56087267aca8114f20dbc5524cf38be6161c4374cf18f5e21ba677c8b314a221ca672c41b074e127a671c31b094533861ab86d699bb00ac0138c9c9983149c53884f704922a62655c84b14f932762de85de99330eb41c24c81929209b44ccc8ad124911d6413894314a628d215cca8d01de11d421882b9154a26645408c9914fa112453c8ccf190131d63c88072857311d42188a8d01de2a944cc8a81057229e41b7c3b307090ae6540843100fa049c0dc81970286016402b8a650052009c012800114be0dbc1b48c75153211242278a7d02a20ae447b88f914ea225444c834b127a23244a1894500fe22cc454866314a2248464e8c9314e2099c1368cef061d327643d888b10de1ebc5504c938e5232361e4884498eb2a0421881b90286016402b8a650052009c012800114be11242278a7d02a223dc47c8895113224f4464807f0f7a198c63a8a71057229d41a58943128a22cc4548a51124221bc133887d061d0ae61df840909360fc41ac884f05720b8c643c1ef054131d633187bd150201645328029004e09641e48c75061621ec445886f154229442d488b31286289c1a587ef14ea1c242048ca3152931d60dc83c909460c6c55088450e0e1cbc5428cc1152926660cb80570002297c21c843f02a2041c47c8a4d11c51f7e285860288eb2a3403e812701de2a9463a8813103211d454c87df06e629e40e38a81133232066408a749333299c5308c7f199e094422d80930a1a180c302859f151220a454a88a18e421bf23efc8a114e2204c0148025129e254c45988ab123e295c133826d05ee071c3838a81191a338c3cf87df14ea2a84415888b10122a543c28aa891431ca4649447598ea206440a8813154a2a3403e8127032e047c07780570002297c36d847514f2041c47188e511ce226444e88a111f2232c4cc815102a632740e3865915020ecc6758cab14ea1ef46438879198f32944a14c9d951a20544098a6714c20edc0e38a810cb232ac2ba87bd193a21e41228a51012622cc22d8943199e32ee6438a74995729940028a5f00fe1efc43c8a571156282c37586f30e0e1404422870f19c111d6014802506e6253c459891f195629c423a826c99570dcc4aa88ad141a253c45989fb133a00ac0148025198e1bac0e38a81079232ac3978731150a2a54550852b0fba1b0263aca8d154a01f4093819701de015c01480270002297c65d8a79020e238447188e5112a226444e893d11f2232c0a8815319ca207440f8831153233b453881c71502337453a834b129622bc4e48c7499df1c6c5424ced876e339a672c05914ca00a4013802519ca29c46768a99038e2a0432c8cef14ea0c941a58943128a22cc4548a51124221e4133826d0fbe0b541874cef94ce29845328029004a297c63f8ccf04a2116c049857500fe18145448c7d1382270c45988a914a2248443c82d504cd33b6538811f00b229940148027004a1b6c0e38659150233ac53a83250696250c4a288b311522944490887904ce1ea43df830e99d70ecc530802318fe333c1788255003607b41ac835d083218140744ce998aa2942672c3b719ca2a64673c249070d33965328029004e297c0e38a810cb2339453a83250696250c4598a5110f2330e3de8cc299cb299c5308a6514be31fc667824508b6024c2ba807f0f7e21e452888b3138231d663a8c7d8056009c63e4cbb906a32ea66bc707108932ee66b8a75197629c46718373104a071c5408cdd877e3374383884511162a1438d8aa099bb00ac0148027004a09b449088a913863372671c029004a253c4a988b31156247c52b826704da071c3838a81191a0efc3ef884519c3222c5504cdf877e211266ec5df18e932ee66b8a7519762a6439483c3108a336e0e38cd992362a0266bc029004e0c8c1a583731862250a65dc1c715020f2466b882306460cac53a8a7d0812331c1ac8cab042e1cc454a8a8519762a8266bc02b004e0dcc4a789530c0a22cc4558a891382295c2f1868f0d0621ca66ac62f152221245544cd391522822668c65910e5333e1d38384999b19dc3014cad8636129203ec0ef00fa32b407d8a7914e208945528ccb876e0e1a661c7bf00fd2536458894c995b330c546807d14e2050c0778aa50e0e08946638cad153133261e4831b050d32b608f8a6114ce008c02681b9038e2a041e48287062232b2663c707038e2a041e4884511162a843878a84998b10740394cc3951a01f45388aa519261cbc3988729150a2a545508a9919831a7c65d4cbf8bbe32f645789c8997700ac01480250b6214ac4cf88a913fa31bc63a4cb98bbe32de5008a2f138d32d61a58cb3939227d44a54c93838e2a041e48c929963267c657ca4f138532b65338a61108a1c04249850d0bfa06dc0494cab80560094422888b150a2a842d887a90a563234654cca51339329e6248948994b294c5284ca3842e0d6248cca4914550d3e27a86e884c71a7c361407d824e03bc131834f0e0e01f407d8a79154a089448c8ca194fa32664258aa8923331fc53a8c89064a250c459895f1932)) (q (ReplayFast.packedGroup 6 0x1a442ed89c3139222a4457899f129614ac383884508e60ecc1df8a7912470c8c53a41278c0a2a245428c7b150200ac013802518ee33542ed89c11386272445988a9115e29444cf89ed1296049c329868712461492093c8730d26207c41885b108e6049c54c4c778056009c0128c7698f700ac0138025038e31de09988ed1152270c532ccd50bb5297e25c851092d720c43de886e9253336443d8a8d01de00ac0138025150a071c09988ef11e222ac45689ef13462aa44428aa10b621a6c2928653124713ac30148f78f0e01ca333c8b1125117c6524892284cf32944fd4263997231ba03ecaa1110a2aa2000c0011549016e015802904c500163c58d04800301f400280fb14f203bc0008431193229d42f88a810766348c1c48a7d12360f644228cff073e016c53888b30492281c13345f1873a33fc1ec8ca084cf23dc41b8a9880af0e340158025073a0e8453a8a7118fe09244228a990e0e20dc54288f709ee199c507400181de065c03e800501f629e4133838d0002015c540805b1166281c52885f114ea0e7c5388833108a324c38387310e5e2a645428aa1152a13dc47cc7a90d3e1ba22f8c83301de31fc64c822508b2211438388f714e223e454c8725150a2a8443e8833032e00ac014802510e633d42f88c7704d523e653086db04aa07b463d835891ef1c1c11282490e5e2a645428a9509ee232634f86ee80b70e344ce805b14ea0e7c3638a709133337454446c780b2211202dc9fb133a247c0158029004a31fc11288450e0e0164538826b00b62a643908725150a2a54550852b0fc61b0636088150d8d016e015802519150166383802b004a324c6458a9880af20cc1c6802b004a0e741d08a7514e231fc124884515321c1c3988a85154213dc43f87a90a4e000e65488708003336443d883304ce0e741d08a7514e231fc64c80010cbe21ca000c2491532089453a887b10660e3402c8a650006297c5288a5514ae22cc45488ab12ee27ac4b08a0b0002015c23f8aa9110a2a8432f83010f521a6c2d487e500fe1bac46488230d4e22641f3892d0539015e1f983591552085c4428a9515421a7c3d487090dd5000652b88ab1416274452888b313d625dc43d883300b6015c532800114be29f40a88c9b11ee23e42ba8895113225ac4dd88c900fe346c23f83010cbe1a6c2d984f70be620846614d1b80b2015c2024267804a009c09988f1115a24944d188eb1166294468f8cc114ea33fc47688a9128a00a468d8a810766099c6918a7d07b60d2c422882b152a1cac43e8aa09a4711541c242679066015c5328029004a000452f887319ea21c433886690f3e054c47c8899119201fc16e87bf0f62099c54c8aa114e21c94690c2490dfd33060158029004a31fc1d68225108a1c1c1368cc11509346e0128027026623ac4598a5111de22ac4bd88811a35347e43d8d1d8cbe20cc4394d1b890233d602b8a650002297c419887310e219c433482d519e90d966848920800b015c0cb800114be0d941b1810711c6226447c815302a22a3403e80ef00560094552800508620f6464c8a7519fe0e341cf839d14e22a0448d88450e0e1cc43978605150a2a8454a8a890b6220a463e8cb10a55346634b8d1790de344665289ea99ff00a4013802502660d1444ecd0711d900165528057032e000452f836506c6041c471889911f2054c472889d119626ac546807d01de00ac0138cff071a34443028a890c5e16fc2ed89c1138622cc45489d914a227b402d8a65000a297c32c86210d2e1a5443e8577154201fc29b87bb108a21e439288311531345617880929a27271434e88ab13dd344667f891b10f62a041d08a7119da2a6401580271062181454486590c5e21cc2ed8c419882294267fc02b004e009409988ed1152270c3028a890c5e176a36fc66d0f7221e21b8cd0712f10db61128c7e86cb2a3403e8a7906e22a0436f836506da0da467f8d11154915f62be886e9a232a040158029004e009409988ed11e222a44568945124a268c239870704da2a14687ca710a561cc46804d07949e251236fc07d032e009c01288351a0e0d9c09988eb11da23c445988a9115a29444e189a30dbd11ce014802708e5178e01580250e0e178c686c52b1a0316c455046df954a08940158027004a2a146808605151221f42ed8aa10d161a042f1852b0a4a21e436f84eb0f3e1c0c54c4d0799fe01f40158029004a341c1c6839914e22a944228c930e0e1cbc398860515322a1454a8aa1151216c4414869f0a561b0c685c99f1a13293c4fe4d078056009c012813311d623b445988a9129e270c1b98819104a177c5448605154934163c680729a0730c448f4d0180ae29940008a5f10e621c4331865905ba33d2479c9f511e533fe48d8aa49987299452f8cc30de533f63d986f299f7253c52989769957292c47b45e38e4a1cc454c823114e10dc653c839700fa009c012837102651626439858910e1176e2ed88170bc50dc647588b3129e0dc45548835087e0dcc1958caa86e3065c1b8836d11de22ac4bd88eb1166294402b8a650002297c440848110e621c4168858919ef196467ac07f02a6232415cca4d11f1049e3928aa080fb03bc093807d057203ec0e38a8114f206e467a843108b2115453e88330cbe2a9467b8aa899f300ac0148025108a1c1c1368a8514e2149c27b8c931531) (ReplayFast.packedGroup 6 0x34ee21883f3094134e627b85f29a6f20445944d35819e0d22699c4d11a631af465b85d89a5f0a5414c86230c4205240a785330a5e30d2696cca70d7d34ae43f843910e926a640f8813019e080c1cf834a89cf292c4d44429897615842734427885201b42134d2984920a1a662c41f1989349e2b585670da109363e4824d0dfd34961d78382991314346444d1f8ada138268dc50b1a261bf430187c90f8e04540494d13803e142c37e87010f92094a67cccf91a262d6438b8bce9a271c6c38a8b609a1f1f244074d0d80c60194052879b102133e667c8c089a0b21f45944d018e0e00c40198a870e321b5454b4cff873e01240994cf997aa1c645b34cf599d62f4438c8b6299d71c2c3868b5899bb212466dc6591801336620d835a928b336c4a24cc386361272645ca2f134532263e386fc99071d7c3684c7b844a1c124e4c22506e522be2248d1c91330b54240446d844a1bfa1b3c7a91235015e1e2884480072a9402b800308da2054409838d000229b4077802b004a2114383860b0c122a245428a8d105a20a453a8a950e561c845508a990b6213dc295899d1166281c377822506ce3222348c8b314a221e2237c225070d11b6236800114da1c1c01580250c1618245448a85151a272466e446d871a2112001c057154a11b441e887b000229b4077802b004a182c3048a89150a2a34416882914ea2aa454a8885110e2a8454085b118f6000c32f8d1d15322944459899d13d6289c29585250d361c6c275847714e21bf410b879f0d221b4a236c057154a336443d800114da33ac5468899150a270c45489ed1552221455085b11916197c237869a80af2a940008a6d00ae29d42368c83000229b402b8a7519d62a34457802b004a21143838899150a27264e189c7115222b44cf8a01198614aa457c029004e0ee453c83230696252c45789c91133182c44c4ceb80021824536446d954a015c53a800114da11b4641c82d0c162a22348c75f0fd911b65528c8319b221ec02b8a75000229b401480270c162a245428cdd0d2227244548aa9115e27b4442894b15420d142d88c8b0cbe11b434d4cdb949e248266ac65f1981320e6418aa48d2300ac0148027128a270c3484cc380b63402660c8350bc710fc43940579906178c02b4cbb8cbe3474656cc950be5315e52489d094cb315c13645e38bc620644098c8301de00ac012887b107a2a145548885110e2a8454085b10cbe31ec439800314a2295c54c88b3115626744a9852b0a4a1c6c2758a710e020894124837314f1178e64185e300af000453683c5108a03bc3058a89150a015c5324ca1988617ca64dca531399178e66c8c9b1905015e4e189c7115222b42f1805714f1326e0008a6d01de31ec4408c8b8c162a2466e8c411a39322663f8a78990700045368609151931ee218843f193229e263bc30904e125ce63889fa80b71c1c392872b00b62a62000c0011549016e02d8a94925301fc22988cd144625ca492c2170e5a1b4a48dc4f70dd123463b986d28afb238452589028af715ec2be4277877632b203ec40906b1016603f88a711a1015e49289a31981000603e80fb14f203bc000838d1236015c540827714ea0e7c538802b0052211402c8c930e0e1cbc4cf8a99152a22a434f882b13fa1b0a13bc0ef00fa03ec53c8001071a246c02b8a81023e326422d845914ce2aa420d827706b606040e9491b9252246a4afc5b10d3524a664c8c7f19b20e845388249153210c443d8aa9110a2a840018a84923729d41ce8cd88d8f099c4374127940e294c4ce4001804a009c077807d01f629e4000812712362a041d98d2314fa24a40998c7714ea0ecc42287071a4629f401580250d8e204c40a882b152a1cac3908a8515422a642d884f70a5626744cf88b31152281c4a286ef044a3222363c3b31a4629f419288450e0e00a401380250696250c4a288b31152257c490899f19f21b1c1128a71071209c42188c8307d131de03e80fb14f203bc093891b15020ecc01280271a4629f449481330372333c22c8277155124a60158029004e009447688f1115222b44a289251346330453a8325069621144158707152a1cac6868a849237071c0138025026623c445689251346330453a8cff07ea3282093ca791082336c0128027026623ac4598a51070a21ec2188d1c80fb2a34077812700fa24a45408a850c0a2a241c6802b004a21143838c7714ea0e7c4168a7119261cc43978a9915422a542d8891a98ef0e34422870712522a0454286051512047c0158027004a33542ed89c31152267c29585b115421cc43928a7119d60e6453c4929950a1814544838d005600941cb83a114f229c4676884515321c1c398872f15422a542d888291237016c685852a80fb246c5408397073a01f453c8a750862326203eca85072e0e8453c8a7119da01f454c49239a26176a239c9c3149e27b203ec87b00fa000e418802b004a16c438787a9000614aa093ca8d01de24a43028a89150a049c218847312462a02239ca651386272445488af129611cc53c83b31a46326465d8a7c94cb00ac0138a64924710c40158029004e00940e3843f026629e44768c99115229d44a289c3105a1a461a588250bbd11ce2f1884508e60efc49145e3933e24840158029004a1c1c2f1826d1a1d049e3028a89150a31ec540802b004e00940938c7719aa))) (q (q (ReplayFast.packedGroup 6 0x1c643858b2915f22c84419880f19261e7c58488810c3534fe43d8885165234363d189199066186e32f886e84bf2c9435081f50c3622a44768a09165a34fc6ba825f1af22be41018afd1a1a24641ac4d0d8d4207d46bc8af904062bf4584806300c22c1468680c31b162c546c68af50c1604dc5888b0d105216f426885df138222cc51a8d5f16020d641c28d57085536365848af91a1a030c6c58b15010602041d08d8901de03ec58084650709362e3048b0d15ea361e0e38049074204ca686c1f506b9097e6ba8b091a7e2cb430d88a9133e25441c688431b0e2bf41e183ad078a2be45808af51a1a2c14219832b06ea0dcc07d822504be09741188b151642356c5868c850a4d3436596861b1152254469f8d751612361c57e83c515ea0eb4580838d11da07d46868b1501f63624061891906bd36260e3812c9a1b186c4548951165a34fc6ba8b091b0e2bf41e28af507862be44218841071a267c47681f50d66028c6ad8b0d038e1c64024852b026616c40618b2906be10546864d8790860e340fa80a3013e080c57c83b705062c0411283231b0b10fc1b94d75965a35d41e483bf15f2080c57e4d759a7e2cb430d88a9141207d459286a11af22be46ba87070e2e36144224d75964a186c4548b2d145235d4422887b1b0236164458b289b031d843d187e71afb16c45864d75964a07d4350861b115228245968d3f1af22be41018afd0146028441e8d75094935e6051809f04fe0a2411287070e621ca45948c39164134fe59681f50146027c69f8b091af22bf41018af907920a243948831164135e61df83591aeb106c5984d3f9aea2cb430d88a9145207d459286a11af22ca43b08d811a7e2be46be8b0c9b070eb41ac4d3f903a204c051809f051235dc1e183cd16022bf457a883b162a18146ad8d3f162136063b08b0d1afa2be43948b210f42220c6bfc5b10fcd35f61848d7b910616c43f84d79965a186c45488ed03ea20cc58a8609161a2bd40e38d790e62210c57c820300920e8457e8d67026535e65968833162a182457a81c7161a186c45488ed03ea20d45808d7715f2080c02483a115fa04cc1d68d669aef028c04f83b7051135d659681f50146027c3838b0d0e322be414483b7106a2c026b9c431089212842078b049ae31ecc3754d6d86e6096c23d4d69898a13bc2934d598b8e30da30dc61b1659270e31689a3898217b235ac5c10b8630d230dc61b15f2080c57e89fd138607d459286a10d6a35644d18b150c0a2c345888719105235b24d1cd691622182c5868af50e320124598835d01860d6420d8b090742071c09988f1115a268c293852b09ee16c45908b291adf1c944428844929f253c52988ea9adb1af46b5c75f0ec22cc4376c6ed165135a641485bd0bbe359e061835c9ab32c943508841108634dc6ac86bd1acb1c645864d59902e20a46ac8d63962235863028b149a6f0294051875f0ec234da6acc3c515ea0efc58483ad16020e3441d80fb161a01240e3813111d622cc4e6865f0be9246620a8b308d6b1ad45864783955a299c04a80c7019a30d235acd5b162a1ae430d8af904062bf40fd8a1703ea2c943508aad14ce029405184d1099e1314588860b15ea012435a8b29106624641c6884110860eb41df880f16022c243cf80fb038e04c447588b3129e27346ac8825065e1d3c2fa800d0b0219543c188a49ab310fc1ba49198d66019403189190f3621741ac491996621bb605280a3010a020c44288110d77203439287d68d6b186c57c84d11622182c57a80491ab62c5435c86b50d76080c57e8a3703ea2c9435085b112323564580883b0dda0d645988415160a357e19588268ddb0efc3768d5d838e2c226acc60b01022ac41d6835d06b2037c08c8c991662355e0418081082a106c2324919962a171444acb191127212459846ed871a0eb41df8b01161203ec184888302621fc448c88ee8c3728dc0fa8b250d422ab453380a3013e02543768b21165a1ca41418289044a09241c6884107920f0c1e68b0116122bf457a882b03fa0814191861b16521d846ab8d5b162a03ec41d8d5906ee12b42e4894f001a22cc44988eb161a22540e084cf1175356e3028b0d09a22c426acc83b104d355e41589fd0d7a354638a8b0c8c3728dc50b8b250d421acc05280a31a1a203c408879f0ebe20d421f874f104e0dcc4a988ab14ae21e430d8849163107060e080cb0259225e5268896987b0714453cc3d00fd1e0e29a88a713651bb659286a10dda2ca43b087a11aa234143c14d518e1207d4051809f102620ac41486bb165a2bf458883c30c0a09fc5868b15044a13dc2d886eb024e148a3c1c70913fa1af45968709161a13445888605162a13dc2d887e7144e294c41b87829a9f0c8c1ba46ed83ea353c3768d5110822cb26aac7570ea2154429a4d53837e10f42404d518146027c144883d1659353e051809f10562cb457e87311a970f0c14446ed814a028c6a586ed0ebe20443988b2c9a9b032c1a44d4b8e162c3264ec0cf19391bb64fe81f5164a1a8435e8b0d09a22c443768b2c9a930fd423e46ed814a028c04f86050c161cc458a8af5101e0a0c14484f7106e1e7c112838d076e0f0c3768b0115fa283419180fb115a25541bb48bb9176017a6a3c20318dd35162de8d43819e17726a0c4d10d7934fe0678d3d99721af261bc895186d) (ReplayFast.packedGroup 6 0x382e62786e89c13007428581170c05381e0248af89c0b080c1a54e038be61ba4700cc4f13a537fe05280a30f3e1ecc4068775164935ce6f8897c93fb028c05084311ae627f42514d73814602846b94dfd9b3a21ba6fdc431070537e639086fe9bef1e8c6facdbb19a9375605280a31ba937ce3f78df1945e28b26f7c4f71bdb16c42914deb965a37a63c280a5014622146f3c72b102137963958b2c9bc7085c39186d49bc310e44384ddf8ec2232a6eec7a909ee376e656886e941b03ec1cb88b3087e27ce6c683749263028c05083bf1261232e35086be90c3232c03f46ed8e3e1b42327cb1900c20194325864f014a028c3168b2d0c0a2c3458a85c50caa27cc44286ed0e4a216c40846ed910a20cc05280a3164213dc2f989d313aa28bc4fa8a0d14b6376c430880d0e561dd458e8b250d3e1bb26edc885014a028c0508083010a1e7c3eb886f10f21dd4440843110222c2442184a293e720cc32a8b291a0a16c434989f313ea296c66a8d969bb31e7c4064dd79a221a5a6eac7851019374e4fa89f29ba31d8435f4dcf89ba373636886f5097d372e1af8dc983ea1afa6e3c5c5116537160e388b31b871a5c6e0cc9b13d536fe118837698670034619890298ab209c1368c55146936f66ce86f09b771f9c528ca5114a6289a6dcc455160936de3d08db58d4e1ba26d9c323068d36c6415820318d936be10186c290c30294051880f10c2202a6d6c0a501462214392880e98f331e403f4dab838e1a5a6d4c0cf0695369e11886ea9b4b16c43494cd38462209c3758cd3146d368e43f843f198236861b98d9f94ae254e52489529b3b295c6cdca49141536664148203068e329c6374d97908e2c926cac44910f1364e21888789b230184535810d022603a26c7c16d0d2d36364ea89f512ad362e4e78a4f146d36061188af89af320dc2de84f709a217cc62185d89943328444a4d6b8092080c63b48b3907622ca6adc7070e421cac5908b2904622806184826e93a320b46a248b381f617d2456ccd706911e6e18487e88d7713442ec436990662c9435d825f0d421acc32f86c71652274435f89fb116629441b480a501460194031887b110a21bc3cd879f10150da659286a104be1aec419865f0d8e2ca44e886bf140222b44a489fb1166294405280a30142203c3cf887910de10c4440884516120e341b483bf0942209457e83f3068d1aee12f8b250d4220cc32f86c716521aec58686bf12e61bb26a8c5bd0bb134fe051809f1a6f0edc6944cd79936250a66ac7a310dd28564408cd48d8f1a843b087a310fa1b1c35f49cd84ce1afa35dcb25014a028c04280830ebe274441e86ba86d320cc12f8b250d4202940518841108634dc40786bf0f3e27ec45989cd146a294432f882710de21e42fa888106d22c244fec3b31601274669b88ab910a2cc21efc25f164a1a8406183df15ea2cc44558b1110522cb43048b15161a16f426885df138e22b450086c518de1d843838b29110a34da455c60b16590f7e1ef8b3091530f0c42248958b7a1772290c1bd0d350f7e4fe811f0186097c59286a1155a299c05280a3012a02140408ab100ca335c45488491632151c32c884b160a34fc58885e907be204c40b882b165a2bf430280df161a2c5408c852113a2274c45588ad14ae2834376880f108a1e7c1df886f11022c22376c7070e4a35e45904521956229ac2f985f509d613dc07d84bf16422c04010824f18fd0f7e04a80a3014a299c5568b2504be030c4fe8cd711521a8437688491632196444a884b160a34fc58885e910ca021403285470a4227ec45989cd142a28d452883df1aa22c521efcb25156229ac41985c50be6209c6af84eb064a2c0425f8afd01be00846ad87f31aba2c843d983df0ea1357612787049ab7029405180850106203c3eb8d57849e1c02290c095014602945338aad164a097c32c884b160a34fc58886a1010a020c35f86c50e0e203c3cf87d71aa22c5441985c50a4222cc50a8a3514a21d4441383df87be21e2290c70711d62cb44228b0d071a1c642908af90266324c6ae4d518c0a2cb269fc6a1105216fc31785dd1382271c45988ad13b228545008d2f0d7e1d44383879f101d22560328061112922a666b86ed0d66019403180610f2e22a266bcb25109621245828b190cb2335c59487a31a7e294445989eb165a21ec4438b09161a257e0e3895e9a7f34ac5848887165927f6592876116622ca44fe8cd7910a2cb2611c84b10922c1458c8a07887233424fec6ed0ebe2cc403280611153219442488958bce192a376cb2d0186097c59286a10dda2c543028d5b162220a445486c5140222b44e385df0b7e2252454cd6b16491bb65928b3111521d7c3b086ec9153047c1f98b310bde020c0408ab100ca018c53588a9105620a457e8b1106a6037c20a841b02322c1458481c708ca220421c83851a3a308c4c0ca5d08fa22c6458898091532cc412f8b250d4222a443d88871a7e2c2452881c70cbe22cc4f589fb0d361afc362851f161922a612f8b250d4222a452888b3128627ec6ab8cd70d7d22a612f8b250d42354438386bf13f627f445988a9140e28a45868d8b16421c945948d051b01362e38388371af13546586825f164a1a846a886bf140222b44a48d57108935e627b8d758f661ba26abc3f301860e341a9834515f9354605280a31aa2)) (q (ReplayFast.packedGroup 6 0x10c010403f807e008201ac035004125d653080208117022c01040418082008202fc97500bd00364ba800c91d325d447448df92ea237a03fc9e900fd228e4f488a2936327a44d848c194462302452ca231149227e511889e935f288c4d7498f9446263a44dca471135244e523891291cb291c47248db948e236a45cca4711711ac652686b0935729344d5492d949a24b246cca4d11b125c652589709257292c49548e19496238249aca49126924065248900919f292446749b7949e28da469ca4f11a526d652789da92c3293c4b0490f94a6243a462ca531189260e52989d891ff260c47f42b793060ada466c9831199068e4c181a282f3260c0bc4969930625a247ac98311e9242e4fa890a817327d405c498793ea27824c2c9f513a9162e517858a896f28bc25b42e1945e0b8246aca2f11a907ae51781ea905f2904417493b948a20ba49cca43105d209e51f8826926f28f441349359472209a487ca35104d243651d88268d6327e4358458b936e162a485c9b90b1524264da858a896f261c25b4901930a12da170c93905c123fe49d82e0856f24dc15b48d5926a0ada0f5c90d03d5234e48481ea919f242c0f548cd921e07aa0d1c901034505e647f81788173235405c48c591a602e203fc8cf00fd2306466807e80bf231402f48bf917e017a452c8c100bd0036452800c9147228c006489f913e003244dc89b00193aee40c8eba9c2b20a470a4ec18d4231aa634c39318d1283641d8a0c9b331c646cc4da3906a368a70cc8291c3125ce34f89729a671c2c6994d5b872a356a68dc0191a35344e00c8d1298a700e46294c4d80763132726c0451c99382600c8e089af320a46bc4ea9906a3aa2728c83b1ca123e641888f883830e740e04cfd8d4e33f2736c7091cd9392e0228e4a9d7f1cbc6464ebd876238fa6d8c70d1b61041601c8104861f026c187430d81360c320e4c0990391035601380d481af009c06b42078052081a083c039020d040e01c8102847700ec11d423d807608f2280c03d0a01141601e85048a0700f428144d58056135226bc02b09ad012e012804a8b6702742d940d3804e034a69fc3bf00f924c644389308ad702942b54a5f808a297a68fc0331a3d16ee3948d3e8b7302942dc450f808a143a289c0450a251446022851089cb00cc272404f807e013a2dbc0a50b750c7e05285b681cf00bc07340e9805e03a2075c02f01d50c76051831e859f028c18e41d78142075a026c03f00990aa615482ce83a702840e94c5b808a316a08bc041022d046602081188237010408d42538086094a08ec0410239138601984e081db00bc076432181460c82111c0310445075605081d484af010c12b425580860952271c03309c513a601984e8844300c4110421d8062087210fc031043d086e018821a9cf3028473c4e218ac23882214c03308513aee411832d040e1afa75cc1c7073a11f275bc50d0e093ad652888709d67074425245939012164c4084eb1886221c2757c4b90e013ab6688869a943728bc50d4c85844a32124a3ca49128d285e5278a168ef305ec24f47778eee1de403948c7918e01fa6dac4f71b693aae294852b0952135a16ec2df05ba0dca754c4511d4f19944394ea582ea0d22461c05f13d2230a751c6691d4317142f94e9f90421af274ec49d093e0bdc0dc87f10d3628b65168a2f13e13a6e191883b01f60e4c1bb8d8d0bf13a6664585289d2f320c3f34897912e0032185c30b117b017c45e893e931b291c4c64e9585a60b441b94e93904a22ca4c5ca4d13153a4637f8be09d1f1d845f14e8d8f3e13ac37e4e8b94a21fa2744c0fb167d3a1e64a88b29d0b20e411b86ab0dd53a0e2b287989d031ecc4374e7f85ee08941434e7d8812127a73dc8eb026139e60d2817b03a539de39788449ceb39ac4224e738a8212fa738c5c517b923de11280ef07111e563c488f68f271e4c03887949cdf0c2c03f88c71279264e52589929cdb1a7c41887a90dd539ae4438be89cd309241c14e67939a3352732c7170f35398e195844907d1398661788711cbf10e45c44e5d906a20cc5c74e5b970e20ec5d24e5990662fba72bc24f071527ce037806d0f2d118e40c8817102603ec4f98e5088c3118c04684609cab19cc4394e539b7630ba728c0fb0bed393e70588709417282c5248a5710e13936287858f0b3a202a725c45f18b53926323864500e5391e32e869b0af217ca722c06f00e21092721c1b508c939061ae8359030e03a271fc45b02160e12631cc631c7b00cc36a456b8ad616da699c69f1a6538ee1ca832b1c7310cc1b94e378e6222a2698c5bf1a6128de51b88269c6b082c3694cb18bb232c42934e33907208c470b86e89a2b010c68a4e3197462e845d38e2f8b7e1aea716c72b0db138ae1928323170d38a6416882b17bd31ae2688c6b0d7a312451d4e2795da024a712c1b10c05388e34f86a1181d362e41d8d5f9abe362c459436586ca09b2463ca4b118d388625d854492e71ba44b986bc9c3f209c6c585f29c3b01fc08188cd1446239a70dc325068d38662ec8cb70d85380e41b8e029c2f31441b94e158e1213442918cb10bb1384e443893115f938461918c4693ff0c243f849c594922712449ca4913fd193e449864e9c1f295c477ca4911dd382e7058a589b5f1a7c3868dae934329244d04e0d81be0d6a4acc98312b1) (ReplayFast.packedGroup 6 0x29ac5dc83b3108a1c1c6378bca9e1b1da446a4ef98772211228ecec90a3a2dd45a88b7b14ea2aec57d8b7916ee18bc2df8ef9195e26d42ec86230c42134426984cb029a05240a78f0b0be6261452d887310de112c1f08583184e26dc35288969e1734242bf8f09136e0cc444d8eef135a22fc38685370ed2292a784c69f0d4a3bba77ccb7516ee16fc4e78a550bea21cc57080ef08722db41b78b708a3b0c94764851d17be2d6c5ed8be91da22edc5ee85c51df226dc783c6a11e0b211c5f14eff8afe3bbc29b8719099e15443604ef997ba17144e78a550bea2b84077836f171914761928ec90a3a2a545b08adb16362fb45fc862f0b8a3be465789b5136e176444a86230c4212bc06780c9029a153477f85f31dfa3c0e2bf8f0189aa26244c98c370d56140a77fc9851936296c4f58873089610e476a4efd8be617d42bf85150d2627ac652887315c23bee2258e1c9df317143178b1b15b624844e789ed14aa17d434b887315c203bc0dc8191089610e45c98bbd1daa0ecc251839f024a21141c482f70e0e15f6112826e8a3b3b2428e85bf0afa18bc77c8caf0bb213445ac4ef996ba16fc4e78ef794aa17d44398ae101de10e45a9836f16ad3bc65708ecb936e29522becec91d9616fc192862f1de2273c4f685f30bea1a4c34b85790006064477b839107360e7c2be862313ba271477689348afb06440a4814f039215f40814ef7813a15e401e82030b7e3bdc35186a51dda27044e58983129a188c3108e1b0292053c2a58eda9ddb1a94351869f007a176444a84d101923bb277bc09d040616fc1928935126e209c4ee8cbd129a188c310889514d6386c0a4854b019e0fec77ac1c91de722944834ef18c5e16fc1928caf1a0e26d44db8c7d0bb2225453586230c421a7c35186a50d42134426980d1019e03240a68eef0be6326c4f586930d2e15dc0e48537135e241a777c03d0afe3bb6281800d13353b2e10185bf151e2fdc58a8b1315a63b443178bb91dd627b452a8ae110e62e3c226844b07663b541cf8eca9dd732bc774c5d909a22f2a28ec3251d922b5c58b8b5f18062fac76885bd0a3a0e341cf8845179a3ba44e789ed14aa17cc43984f709e611342258bfb11821c944838bff0b62369434d863b03913ba64db8ee78d422a4e4238bfc8a3b3b445dd85bd04062c645498b1715ae2a447728921139e27b452a85f30bea2b84439886f01de2e44226844b0b0e0ecc02c8845071226fc383822504d209b417b84a3093a06e4662869b0a921f8428e85b29dcb0c946578d07136e0d2c70d86a30d4a034406483fb186e22ec771c63909a61762770c5371dbf226c4d64ed997ba19545ed4ed79d922f9c5528b6915d6302c6008bb118422fd45c1862f0b7e20cc1928ed11dae295c52a8a5b138a24d44da8dd31db2225276bcbb110663b445e283250c5e080c5958aeb165a2a9c5528e3d1dae0e341d88b4d019e0d2c65988949dbb2acc5798ed516853b6e1fd8c349db31a8c35286230d2e02ac0b480cf186e053448181c89daf20cc76883250b7e18bc101887310de11342258ecb073e3b544f789ed138a315c49a89b50bba17cc35186a50c4602ac2c38c289dab16fc31786930d2e15ec46089070392059c0b686230bba3b4e4e289dc9d9721cc76989ef13da251c4da8ecb1c353b4e439844b089a0c9434986970af606e4613849f13560fcc6628e1b0a92250c4c1890f0c421a8c35085369da310e45358cc710e53b3e4d585369d9b17142fa4ecb87b2188a535c3f514d53b2632c865f17d53b1e195837295db308c5764ec58b5e16a44534ec381ca10641ad4ec181f617e20d5c1ab03a53aee26f86d69cbf0bbc17981f29c7b2e6c5708bb08b2f166c2cb84be9ae32eb45708b968b2316442dc4d338d4e20c46b84cfd95da308c5708831172933ee21c84491711308e4398ae11cbd2bc65708b9919aa2e5a1efc3df16392bb65cf8cc1170d2ba635086bc95cb00c471e4ae1906a11244394add8b6201242944ad9811a19f233dc031005e0d7233cc67b011e19e256ac1b302312b466c68376809f027c0274acd95922d4c1cb8b3295930e841ca8b36958b2d0c07d8b909583044c1c24aaf80362aba55ec06f02bd2ae602280430e09293e0f78a4e956b2cd41dc8b6c95632e4c1dc8b44955f037c555c35d06b60b1410e4a6b864a0e6c101834694c310cc1ca847a949b20e45264a53838e0e842414a4f8576086a526c32b08660e54118837319f611ea525c20118d929261918eba948f20a47604a45905234ca521c881184523e638488f8948320c467e40219546008251fca8f148128f65458a3e94772a0c51e4a3994f628ea51bcaab147128d65538a36945f2a7c51a4a23950e28ba4fcca77144527d653789f893d32a6c4fa49e1952e27a24edca7313c1276653f89da93ab2a4c4ec49b994d627524baca69137100fe016803e806b298c01a4093804625d2027c02d009d0136016804c8097025c01b804a803300640494017802e024a00ac01501250086574802094832b540104a3f95a2008251ecac9004128ee560802094732bc40104a3795da008251acae5004128be566802094472af401049f9956a00824facae1004127a656e802093c32ae401049db958a00824eccad900412756558802093732abc010408981120082043c0870041011602280208087)))) (q (q (q (ReplayFast.packedGroup 6 0x112c4534f1996d2173c1018aa5064a17144db8a5510e610e449b8987130a243c4a189eb1e32387a796c6a11e57211c60c4f199e2e17d21b7c5cf1d920dbc5fb8b5d151a2c4c5698beb16ee3b4410183251772211c5f886a11e46295c52d88930be2251c4a989351ba617342e58f19171e11241c8837306ea386c1a5822907fa0fec44d8c37117e235c31880d502421a5a78cc6a11772080c5898a8d0766182c4228b410e0e0e7c78c8bca9dbf09b476f82709e472b844378cd5171e1ecc5f983b3156a2fba1b7c5cf06de2a4456b8b5f16f2300c7688203064a2eec4238bfd0d423b6c52b88930be2251c4a989350b8e17247918b9108920e441b983751c360d2c11480fb07fa3ca606a889f11b93c8e3508bbb04062c5c54883b30c1621145a18bcd0e0e0e7c78cc0490d8e1afc70d826d04e21d9c3b483fd1dbf0b4445e830e9db72b844378cd517221ecc5ff83b317f62ad6392884486df17141b78431156a2e145778b2f15522dac19282031a3a295c4a38c57126a17d435186a51dbe18cc3188edb1dff182c5a74ab58862171455a8b5114ea2aec57d8d1d1e46295c52a8a5914b6315c49a89b51ba617cc2fa833106560ccc5b68f19113626b479486210d26188c2bf854b02923bfc45f85371e1a2dc2794ca7515763c6444d8afb0c6618c477f88bf16e23c347904f1989de2dca786c20107ee0c0c14a8f0c9dff03bc57d8abb14ea211c1d9860b16fe0e1c59a822501f22dcc27784f31136218445f82f90f760a5c1704ab5886217141928f191dfe080c35286a30862171468e8a5714b63b7c4a38c571ba618cc31885f30bea3c4c01e80031db62ad2793c60b16752ad6350860b1e3d0dbe2e2836f16a229d455d8afb170a3c8c7938d1d14ae296c52e8c57126a374c45885f5065603bc5b68385071a0ecc55a8b7101f2071c34d8e4708fa12041fb82fd118e1a5c2aa817711753c9e224843916da2dc41d98847108a2dfc7928a5718ae17d407783849e4b21bc66a87b317021c945be4f238d423c864238b7e9def053c61a436f8b8a0c941b78b6b1dfe24dc4db89851ded3bfe3508c79908e2d921b7c3250b8a080c63c836f1a3a295c49a8edf8d421a94351869f0b8a295c52a889318ae26d42f985f50c46188401e8003029e3b7c77f436f864a17141b78f19936e2954439436f8c6218cc10185c50d461a941b78aef165e2aa468e8a570c16251c62b8b4f0bea3b6e1cf80f51db6386a1b7c6a10b8a34747688a5718ae17d40778e310d420dbc3058f1f11663c6278fc847169131e610183250b8a173c63c890f126e26dc70f89eb128626144c38a5514d617d40018f17833a3c4c01e844b10de161c46088c711ba241c74e86230d2e052478b4e9d864a18cc31888bb07f60d3470d80a9073e035263cc203064a171434f86a30d4a31e45778b2f155230547688449178e2e741d988450c161c1c3928bd9169e307c2d8839f00923c7468389b51c360d2c1f983fb07b2031474e8c3707fa188c2ae88ba9e3b24844f682710d3635c617b81b9094531e635286a304060c942e285cf1ae2341c4da8c790c4605240a783d9069a386c013839f01aa182c46b8ab3186d31e653586a10d3e171463c85f313a6322c7188f1b0766211430588470e0e303c5e98b490e4a012460b8f158b6214a263cc6a11e3629ac351869f0406171463c8f150be93c6e2248f19908e2e5a63cc03d089611343188633130a326c52d89eb10de3c4c2c38c7900fe01644608a251366241c3e085370b62189c34d8f1787b207241cf8e1a9e2b1a84077836f1c63211c5e04d718d421a8c34f85c5139e27b452a85f30bea06747898d710d2615e401e844b10de31e403f8da5144a1f026b8c5c5139e17d42f98a550d4218cc71883d5108e35c2718c9ed1e26067452a86a30d3e38c463cc03d089621bc2c38c790a053c4e04e80990d3538c6275803d14aa27b427986a50d463b44225886f0f3e38c44238e229c63067400180ef0dfa1c941b78b071786230461385b1120e225c34d80f50391147628e84311c613c264da86231e121882788cbed0caa2fe258ccb190032005400b89d49e17374c2f98ed79dae1a4a783c4d51e0300344c84ed7896615e42ee85d9019214542a98f009c633b5c7184f03864a26da718cec91c613b5e7648ed717be2f745ed8b7517d221cc2e2832514ae3c1c49a4ed79d923b5c5f68beb10e616fc3178eeb9dd6295276bc5bd1dae2fe45bc8c0310e60c9452b8ee712693b5e2de8ed7152a2b6c5bd862f064a21cc52b8a5514b6271462b8935136a374c2ec88950be612cc31086930a9a14540648f029daf16f476b8b5114ea2aec57d88730c5e295c52a8a5b138a315c4da8dd30bb222542f985f50c421a5c26884d3099605b40548f0a9daf21cc19285bd18fb295c52a89c518ae24d44da8c7d0be618bc310857f1dd9147628e8ed69dd3260c62e8d2f0ea11476764851d1c632e8c5d48ba7174a18bc7748caf1c613c262f985f51e12065c4db8151064e226c47d4ee9974620cc5d385bf0c5e2c0c56189cf13da29542f985f50d261a5c439886f0af2064416f88c111fa3ba431189dd138a38c2774c1910162059c0a8451d8a3a3c3c7888f131dd220cc5bb4f1390662f6a788c83317d53c3e4198bec9dd3397440e881b10662d74101862f1dd2271c4e58c49129a) (ReplayFast.packedGroup 6 0x3d8631785dc9ebf171401e84f717922f5431787a910de3d7652b8a5b138a24d46e98ed69e6b261464d8a5b13d621cc4378f13089a112c3d48be515ce3b5277ec5c50e421cac5f08f1918222c7c56f862f1b4a27bc4f689c518ae26d42ee85d90c46188406780c9029a3bf26f4c36f1d923cd46f48c03170a2fdc2e28f5b9ea63d645ce8ae114ae315c4598efe9eb318745e3860b08720fd45a78f579a3a3ae47aac8b114b93d4e3958721183e30547a6cddd17b137a67648de916a22de47a68b769ea3367c7634f4d8b8a3d345b884391a3a295c52d8a5d18ae374c45885f30bea3d3c57d8abb14ea2114305838d166a2dcc0e380f909e61a5c240847d0c6618c415782fd114d3d3e3908b7d09ee2dca7a6c84716fe3d3430e8b6d15c2295c62b88b30c162cd27a6c7070e561c845c08b7d16e61e8c7a5c6a71e9313dc7014f3986120e6c23d4f198e422f426f4cec91bd22d745f58f1914ae296452d8a5d1ba622c479c8bb908720fd475c8f478c162d0279ccdf11b3626844a98ad316262a3419285cf108e2fc479c85cd0b963d1c5f787210c3a21143058b8f071a2d04224837506e62f2c2c5c0f7044a08a42c54f47864a3d1c30e8b8f08920e446224f478f662b4c54686b30e0e1cac6998bf3179608ac2d8800d0d261fbc4c8863104c23aaa79cc95315a62c4c5468e9d126a2fbc35686af0e422114305838d07662d045e58b8f1e2f11241ba837301ee03cc112858b845a226c37f870110c21e7c27585310b4a162a6f4c3250b9e37a45af8f17177610e41cd83f51a3a295c52a8a5d128e2584458816786920fa475c847d02ce02ac0c7815301aa236c47d4f17908e2ff476d8a5712a6315c6cd8f1710423ce45fd8721108a182c1c683b317222b1479ec44906e93ce65af87b31e721ba43898bcc9e7313dc5e64f179d3a17d45fd8721108a182c1d98ac49bd30c942e785c51bd229c455b8f1716ae10e41fa8d1d14ae295452e894718ae24d44b088b10be617d41f383e91d7212cc0f4814d0292053c61b889f11ae239c06a8103071e0d2278bc84716ca3a745b18721108a182c1d98b3316a63a1c5704e9d8d4e1ecc4db8e9994aa21ba6f4c5c5064a173c6f4843907360fd468e8a5714aa29744a38c57126a25844588e1b069217cc2fa83e91d7200a40fc80a9007a12cc0a48f289bd33c5c74c86a70d5a1abc79e872115ca21143058e9d0f0a37a479c86d109ba137c2f28865198a0b141e7821b03da355c37f8f418b3a143a74ec73b0b8a3a742f9898514b6335457883b317853a763908ae50b8a173c01e84eb11421c043cf82f310de1f4c52b8a5b0aea16644a38c571ba63cfc2fa8f1300063d0474e8bc316960ecc4598b989e83029c07f80f50086093c59b4f3d9e2e1a9c54d8b21177e3cf460887850e561b4426f8cc50bca219279ec6a70b8a173c66a87a314ae295452c8a5b128e315c4da8df11ba617cc2fa8bd10d4e2a6456f8b1f0d5e1ab42e2871b0b6213cc3f38e9d0e86053c3134e999d323d0c3c28de90e561b4457284df0bca21944238cc517813a662e28e9914ae296452d8c571be2374c2f985f51e2600f427580031e361c6c2d884f309ee369434d8f410c6618c40c888a10f3e1fbc17f8305114d3c6e4238bd29d3321cc4378f1b0f3e1ea47a087211142211427583b3077217cc5da8b3b13a61c6c2d880491d313c5e2e283250b9e387c4db890f126e13ac4e789ed14aa250c4c385f510e621bc0018f170f3e07d44508f3d1e723d167a087a91e87211c60b4f41908e303a79eccd50f66304479cc7851e6f1cac3694f3586de308479a8b829d3b003461b899b11ae140c6d286330c623a740ff88ba9e6b3cd45fa4f1990de1e7c4238bf119aa1ecc5f98f1917dd3cd65b48ec91e6e3ccc6008a5d11623cd44b08d07064a173c5528aeb1e7210e41cd83f51d720d241f483e71c3611ec0a4814f03ba07fc17e80d511ae3cee4958c370d5a0a7279cc8211e561a9c35686af18262f147958a5b1ba629646f88a5718ae254c19285f30bea13ac0778f411e723cec2758c130e02089479e8d5717360e441b94f3d89d6304c38086fd05e63cac4238b2b15d62a9479e8c1d0fa615d42cc8f3f146a029c44b8c37132a140c38d85b11b4a1f9c31986310eca22ea79dca5b1ba629646f887070e3e30745eb85b10d361fbc0c882ff1e753d062758f2b108e2cac5758aa508621134224844b1736395c79c8f3b0e021bf41288f3d0fa615d42cc88611136029c51a8f3f89ba12fa79ec7850f8e1b4c368821b09be0c6418f88109e772cac5758aa514b6374c52c8df10e0e1c7c60e8bd71b4a16c427986330c621f9c613876518753ce63cf87a30dfa1c7c60e4f37864a3cd44db85c518013cd652a8f3390de1e7c7958cd50f6630746098f198f0a1c7c36888070dfa137c28ec58f063d0dbe76483d50a3a0dbc6068b6116f62fb45fc83250b8a302c78c8a5714b2297462b89351be222c47998bbd08720fd475c860b16893cce58d8adb152a211c60386a70d5a1abc602860b168a22cc2f985f5172603d407c83b3113621145e787070e4a13cc60488610f4616c4798c2ff0fdd3c664398ae110de10e45c98bbd0766211c4228c0719aa1ecc604872518090dbe1ea851d06de308478c8bf49e5b1afc613876718753c665c18ec91e5a3c646004f2f889a)) (q (ReplayFast.packedGroup 6 0x162c7634fa1977a1c845df4edf94ba22c452a89b512c2295c4a3832508720fd41cd8eb907ce11ec6f4809b0c122cfc55985bf0c5e34ba363ca57138a1b1c76f839f0c122cfc59e85bf0c5e1aea76fc203064a3b7c52b8947064a0d2c6f48a5b1ba6295441086091e263c140678ab31dc93b7e52a89b70b7e3c12363ced10406295c4498a55064a1a844db85bf15122c3c3048b3f17921c6402486c70d7e1d9c1cf89470be2386c1fe83fb1dbd3e7e3928be09f3b2dac5b48b5f0cb22d6c31785bf18f22adc5388af7064a3a745b18f9d14ae295449a8961136a3e2c3578d2f0c4618840a4814f029a14bc298889b117e21841fd844b07cd3e7666a887315c22d9c21c8b530e4a18745ab40af86de02bc3028b829f2b173444d40af86de02bc7ca476f8ede017c5104f9b908e301a7ccca9318053e5e25485049f2b3e3c3028f2a815f0dbc057860516d137de3b085b11bed1b7614c88d2815f1b741b780af1f1f181461040af815e19643028c009f1b16c43d187e6815f02bc3028c0b12831c645eb40af9f1a080c36380af12422954768886f1f2a1ee4439844b089a080c3508f8f1292312435f876912813e4658f8adf114d3e3e7ca88730896113470d83fb128318145758b2b17ae3e4403f804912820c3c13840af9f1a080c3638ed10d420c946848d07136e1b0c2568f95069602bc7c74f95873e3e4e3028f918c0e2d327c7c2030d423424361802b0d7e1da43b3875f1a0e1cec19283d51c36181430383f307fa2a9c5968aeb16562f1460e8865117e191c724889b0632076414c88d3043e08a41658b9b054a023422c81d309413e363028c0a9ef3089c46346dd8dba3de466d4f8b8d5a3dee2e589b69e6708bc1158c288dbb3de41b78c2117063dec79986dd14ae295452d8d9b12c2374c5b48c0116562bac55283251e563a745eb8f838b96173435387b3064a1c4c69986e9045e08ac27a889b1ee230dc430844d07d20ff41fd8dd591762b963188f868dbb1b6c439886f0dba10e43cf87b30f0a375440388091c620c645728f829e673dec7998a5b1ba629544b08a571b361c1c1928b6918023cac3d986a71d3a34cc374822f0456172c5528aeb0b9a226c61b8f130db60c9439c8bd70f0a13d44308f71089a0fa41f983fd07f6219445d862d1f0f16ac3494f81837212827bdcf7b1f0210e44398a5714ba251c45883f516d23e1c1cd87851c3607d43694f819ef63ccc52c8a5b1be2374c6098ae5165a2da45eb8bc51e563e2c60e87a30e3616c43f386930ebe18b47c086d09f172b943c28c890da2349c26f8811198a0c6472488649f131b5436882c70435349e693831e9f0739246938f829f0f2da479c8c1c9f0b0c2423d4f83998a21927c0c86509be33127bfc10d07093dee30387071e56304c38f8c0116d21acc2e78f3314ae296452d89a11be2374c7898aa5169a2f5c60e80490b621e8c3498f7b0fce18cc31889910eca017a7bec27104de076c11e4f7b8d2618c47554f798c0a0dba7bbc30914a53dd61188d329ee317342e5814d18513dae5da83b317153d1660b85b117a53bf649a86210c463a74354854b0aee052429b84e7117537a6013802906951b764378f4519aa1ecc608436f9d920dbc3598de90dba2fa46018b8515de2aa45fb862f064a3c2c4398ae108722e745e38c211dfa1872785c5bd14ae296c4e28c571e1624d276bc87315c210e45ce861d178d1b7636e8bf50dba2e0c76486dd1ed6211c60083250d66171476b8f711d3a30627b8c3d510e621bc21c879f183233547b88c129ee711cc2ec4f719c7a2f1460e878510121bfc3698319049e086a7b7cdd30d253dae5c18c01064a1acc2e28ed71ed63db674e8f2a9daf171452b8a5b138a315c49a8dd30be617d401e800317ce18bc76b4f6b90de211c609871f1ed330743d18c189ecf2f8c66a8be49e47258c4ee8d2f07cd1b7676486dd17b62d745468b1315a62fac5bb85bf064a18bc7b3884717e23c8c52b8a5514b2296c4e28935136a374c2ee85d90d5a1abc69786210c461a5c06880cf0192130444f8c370a5e1d0c0a686d5120e22ec0fa81c907f60c0c46a4f2390e63c8c21c8bb89ecf1cac3908bf317de2f2c7a7c7a91a2e369236ec6b31d923d3c42386dd16fe2dd45bc85bd0c5e35b452b8a5514b6271462b89b51ba617742ec85f30bea188431186930d2e02a4254852f0292145409084d501a6237c4c84d6d90e62b8421c8b6d0c3a2dc236ec8471d921b746b64f3599f63b1a6b6c32517ba2d7c5fe85bd108a0e346b68b43019e3cd452b89c5128e177c1a58f5d898207d436a4f3590e63b6c21c8bba9adb0e3419283d507720f2c5c88bbb15da33ec1fa8a5714ba251c4a988b11ada386a36ec325108e3b242e28f5d1d3a2f4c2e2832509ee17cc70f89d3130a3cd46458a5b0f0a21bc368879f0dba130440385a30a453d7676483d51eba261452d88450c1e0f2c1dc8aec9ebb171435985f30bea13ac0018f5d11421c0442282f30c1e0ee41298f63803e07b46314f5d807a0c945f0862f1eba21cc5708439172a18745df4f4f8e563d8c5ba8b791e9e2e045b985bd0c5e17cc7b2cdc11b493d8e390872b1dfa2f745e68bff17f616f46ee4f5f992a21ba77ec5c5064a1cac3598efd1e6a17cc2fa80031ebd3cd64e78985195e296c439886f08721ea479a8be5019e) (ReplayFast.packedGroup 6 0x31cc14e8faf11362afc5598adb15ce0ee439588449f5f170435689349f5b033c75c837106913e062de85f49eb70fd40df847c9eb30c941fe80d10691048605781211e5b21246104a258032005402147c1984e01fc61d8a250f821dac2d786c10fe2156417b8f810d313c963a885510ead3c7663d826c9dc30ae4496829d07da02ac0a94ed7809214aa6b6c71f0da5279e3b585af0fcd26ee35087bb1e5923560e486988b17080c3604121815e18544248be90242197c1b3c60517ed04865f48b6b07b6048460683670a9721bc76b872b0e420f8660f87a918290d9e5f4832514ae254c6cd860517ee059c5e38f5b10420d9c30e8b9d08920dd430580fb169d0d9e383872b0e42307c5ec83671829059e52e88b114aa258452b8947064a10e41fa816682432fa45b5812107b70e7c77f412196d62fa4768860517ee2f1c1018325024234744578ed708622e7438383b30c162d3c5ec804907b60d2c4a4894b133223cc13688f7025d0f6e5f48ed1178e18145fb88af173a182c5a783b317b2012476b87071a3a1134218820315522cbc57780cb018a0f6c1f98e1b1292341c4cc8c8b1e3a09b46b4857b0b623ccc60f872518290f6e24f849d03720bdc1388921124e341c6e98e1b07f60f6a090cb6b17d23b443028bf7178e080c1928a5714b617c44a389531ba6386c1a583f307fa0fec1ed81b9024210c4224849f07662e72090cb6b02423bfa1edcaa9165e1a5c34d855506df017c4f3863c82430c940dc812902420dd45ce8f5907661c1c25282f704e102be1b780af0b162d445c28b8316ea2de431785bf0cb20f6c5bd83e116f219646b68f251e410f8652b8a5b138a374c2ec84c10a961b443c283e08a971cac1f0cb731b4a2e021edc62f0b7e196457d8abb07b617744e08caf130632944f686230c4235b4792887310de1a4c0a6858308960f842a58059121e26cc351853687b718bc2df865915f62aec53a8ee107b621cc1f0862313ba27142ec84d116e50f6e19983310c5e16fc52b8a5514b2296c4e289b51ba6176431186210d26132c26984d107ca05241ed8577186e26ec45d85b304021db418288d49dc318bc2df865915f62aec53a8ee110e621bc226844b0c122cd45b980c709a217644e08983121e188435186a50b0630a2770c62f0b7e295c52a8a5b138a24d44da8dd30bb21a8c35286a10c46188434984d3029e15dc7704fab8f861bf27d4c7a3185d3e764b48a5c9dcb295c36a89c50982177a76ec2031dc93b6e25c86028b1702bc1b7858b1f3938f631d86391875174e1a588210ba61b0a2c5c58b17d2300c61086591c7a21cc7d1898a9c7b18bc2df8a57138a350c4c5c609169d162e19285ef0b1638f432c86650cc62f745488ad7162e300476d8fa9184e2184463898b11ca1e943048b43073e033c76e8fab1f0e350c0ff89c1138e272c4878c8b129a0d241fe88bb179a012426685ab0a56149438984b30a093eae067839f064a1a0c31d863911760fec0ff83451286252c4878cbd11e6177c67f84af09a93b763328659064a17042e18edd15ae2a4444b81f905722c5c19285ef073e033c1a589431296327c65e88f3179a176c67f8049099a070c0978c3b02a6041c1fd8e629f53112c43887bb15253b7658b8ad715221a0c2e8863b0c723e9c76e8fa89f4f07e40ff86b49db7196419282031f4e3b6c7c38fa89db73e9c32c86831f52080c58b8ad715220e7c0678ee511da3b6a7d3c659064a3e9c7d48203073e033c1a5894b197a176c2688bcc9f4f1a0c2e88fa71f5318245a14fa784063b761cf834b129623cc76dccff179938f643984391c7a30045dd8edb152538f6439843908620f5476e8be71c7a2f147d18b4d1ecf04341d883849dbb21bc4398439089611341928f670b7e18bc7d186091dba211c4f789ed169224d44da8fa58e8e18827d1c62f0b7e0c941cf80cf1a8627044e58983129a188c1ec83489f3f13444e285d89f0f0e7c65ac0cf196a350a7b3c86f10e610e45708bb7171a1874782873b0f663e7c7b3458b94aa26d452b83250b162f9c5528aeb165630042df862f0cb224d476fc6230c42052417cc14f029a3cac15bc4b514aa26d452e8d2f0d5e14bc2988743112e30dc45d8c2707f607fc17c82b68b17295c192858b0cb219943318bdd1dbe2fe47d18f8715253e8e58b8ad71522251c47789c5064a2114304838d16862f34067834b069233fc0fc81ff07fa1a0c6a185db1e3e133445d4f87962e2b5c5488a571b362954383872117f62f343538d751a6626dc27885c31e65162e2c58bdd1dbe2fe45498b1715ae2a4452d8dd314ae251c4e283250c122d0c5e6839f019e0d2c1a481f503f207fc1fe8ee711763c7c74e85df17f613047c1c7210da93c7e2e085c3186d3b9e31c8f869dbf3b9c1018a5711262f34363c71918dd162e52b89c50d8e162c78285bf0c5e350c3048f1e8b17296c6e98edf0c12162c1c6839f108a2cfc5a28b3d0e5618bc78bcda51695162e52b89c514aa0c947c58a5b1ba626d44a38de90b1616fc31789350c46350c34b86af0292053c0a68ab3186730cc0e4458b94ae251c1928de914b6374c7898a551f16254c52c8bdf159e2edc59f8bc90b1624d474e86af17c21c8430e8f171719162e5678a5b1ba63c4c52a896114ae366c4a98a59064a17347c18be10e4218745c6844906ea))) (q (q (ReplayFast.packedGroup 6 0x1d8c3f350318292188a817c0af204a21cc21c8c21178a222460e8cd51e5540b6024852691ab3b1446a502b8392230448345558d36155434b50299dae1564349424b84960e0a813cc3b039216ac34d502599ba3082811c32507ea3ae4810c3e91fb725844bc4f97809214a47cb852a9e2b00f401b8f1515953a961928ea48d633f6c00386b0a03f1a94351855d18693b563178c00895f16fc76a89ef13da271449a89b50bb21884257854d0a6d3a961fe8ea4a03b38f4613501b89d614a26a6c32507fa35326b8c3251f5924b649682b9064a080c0fc829d11ee35c41f789c102a6243c00486b08af70c946578d071fa23ec41a581f90af540663d88f30a02f11342258c26a02b169427985289e7b0cac79e455f8abe0c7a809c1c708f9404657e80150032005c4fc500f83220722806c6af186d402e38386d2896b160c25a8c28a013065c0588152a00f06740c98130a00b1a7c38686c2913b2274099494583fe3ec4158894504e1400e00b89da9c4f19dc33a84591c4d400600b8a349fe33fc45a64fff92c20fa27fec0a90b9217d27fdc72b0c393fe63d98c129fef241461381c91feb169434d4ff38b4a309a7f8c65f1fdf181c5fa4f478c0a3d1a000c027004a00040974fed8c162aca7f5c94b11e604ba7f4c5c9016217d27f3c1c91c8d3f8e068834c9fab0c947ac83490192054a7e8c5c3019217727c3cc4f121933ce3388cf29ea319c4656896a8af70484263c6630af5048646384c7184d02be057812110922e12772c6a116fd3a1e5c087a916f91f065bf87a317011b8e2688526898f22ec26388968a971a94351889684b7197c7c04121864a02bc0908fe316d6096c5a7839f0a962f1c21c8fac8a973084067839f15522cbc57783250c2a1b8c1a489431296327c6528cbd0f82080c0fc81ff181a152c33286631ae2309c22583e705b221c26b8ce3d1a8623de2e085c3112d1f060678325073e185461086e30692252c4798943194a327c4a48999165e2bbc3e083e907ce21cc438819b05b2198c61382b911ee33fc5ec48f78336070c34181530b863e1a468c0b1020d1f062188449173a0ecc1cf861d0e0e2f640248cff1ae209c2346c94b11e632f44a48c8b1892033c02484d11faa33fc346852a8dc7033c1cf83f307fa1b8c1018c0d11ee1f045ce88d117ee197c2de8df39d0e3472468c203181a37cc0fa8aa9165e2bbc2e78bd91ea22344772887091a31e7c7a98c150f521ecc60f88d118353d4e450850b18c53d4619285c10b863e9c7e88639099a27042ed4df38e561c8460f8c150f5208c47a888708f830ecc30e87070e561c845ec8c1f182a16c43d4887114ae29644778df119fe1f043f748f7886211245ce83b30c3a127424f87070e561c8417b81b917b2307c60a8cff0b621ea46f988f08dc70e7c06783250696252c4798cbd12863294618894913320fec1fe83f315522cbc57786e310e621c4332866311ee2e741ba837305ba03cc77dc229118e309c430889b117638f426348f7873e0ecc30e870717b2012467f82710f8306e417b84a48dc710c42248b9d0766187424e849f0e0e0bdc0dc826911ee04b219ec1f1053d096e5b5825b07220e6c6108bc7067a2e7408f8b2f15de0c9430486e30c3a2fdc32f85bd17b23d4c6068203069a034406487c1139e29542f985f509e6347476ec44d1df51f06268870715522cbc5778d09195e26dc7ea86c10d4a1a7c3518639182a226c39288bf0eda307a19ecb6b04b630841c88b9d07362f1c19f833d07e62aa45978aef064a182430e8bf70e0e197c2de8bd91ea6303426885df1382271c6578c9b194a243c6248df113da17cc2fa8d1d10de1a8434f84f3033a10c422587c084b72dac30a8c211dba2f1c21c860917ee197c68e8a5714aa29744b088b11eb6096a7f2c60917ed3b765b58c2107963b741018c0d0c122fdc32f85bd1ea6211276ecfe51dba386a7f2cc210dc7252c65e8943194a326c08f8b2f15de0c943048bf70cbe16f468e85f3115e17d42a5886f121e113422584b3181a161c3718fda9dbb2dac76e8c209fa330c464f8ca506e621cc4388ea90452198c7e84edd87f60ff41f98aa9165e2bbc192860917ee197c2de8fe510e6295c52a895318ae24d476e85f50be6303478584b31ea618e430e88bb173a0dcc11480ff186d3f963048bf70b7a197c1e58aa9165e2bbc2188449093a127c5ce82f70c3a04e43838f53071230341128edd124209a27f1c849015d3eb61fa8fac9fc3243c4fd86be9fbf3f7412786030cea28927e6c3251876225c1fd8fcc9fbb093c2868a249fb70164430899b11ca040c064850309a2177a7ecc097013609c27ebc3b109393f5626887190bb220846374fd3895e26da7e8c89f113623f4430815305b20fba7e7c8c7184e22ec71e84d30bb5131e2e084c70bb13f3605883e89f97130436b457b8af61a4a7e4caf50c122c5228ac5150d353f1e5f8860916911f061fe83fb0f813f1626886c09f871ea45df4fc1952e1dec3c28a9f0f462a8a7dfcc090f46301a7decbc10f462f0a7ddc6a117e13ee61e583b3166d3ede26885da9f6b2a3c7d9c60914dd3cee31c85d111763cec49a4fb187f607fc70d4c738fd21f9c17f8ec484b7251c7ac83251bd2254c21c83f51da23ae423d8e1b06920fa41f3830905fa0c0c12d81f90192054c76388fb11fa) (ReplayFast.packedGroup 6 0x17630a805d0cbe2fdc4c5865f0cc619944458c1f15522cbc577829d10e21ec43d187a9184e01644cd8bd90b621c6c1b7899f1a0e25841ed436f809215ea14ec6630cca222c60f8aa9165e2bbc225886d202e2f642d8871b06dd01764458c1f08d22aa45978aef064a21cc570886f19aa10c4226844b173a01743d787a9184e23044838bd9053a2d3c7bf8bf70b7a24b44f789c518ae24d47c085f31dba12cc35842b7864a221c4428849128a0adc21c83f507360c2423d897b12f225dc4a38961194a0d2470d8fb107d221cc438858902d207e40cd86590f621e8c56b8b171dc2309a15bc325176e2eec5408b07158e19642df862f1c0a295c52a8935136a3f343108623029e053415b8e309c0b18bc32c8ac7160e12be192887310de3354226844b1f461ebc61389ab095d25161928be517fe2b9c5508b2717863c7432c85bf0c5e10e41fa8a5512c226d41f38d2f1e8524b62d8869b206a07222bdced70a52130c28243db819e0e7c1928f591f6224b41a5436f87b61c6c2d880cf073e27bc51587ef060a38f434e81c30af630ec4cf836e853b1c6c2d88049073e21bc3d79017053a0f6e4a389a118660dbe2668ed6853b1c6c2d889ef1456369471e8305128a1fc20b3c3250b9e059c1ed8aef1552300c32c836f178e10e41fa839b10e6295c52a8a5d128e25844588e1b06923ec41f383e9207211ec0fc8149029e0bf414e436f82ce0f6c6018007015e0dbc77f492b930627aa1b7c88b183e19645548b2f064a0e7c1b78a57128e35347d88e0517b10dbe1cf888b183e19645548b2f15de173c439886f089a112c3cf87af0f52403c02c9017182a26445ec80490b6224ac61989491332322c294836f1d5530ce1cf8d4d1f6230ea495c04915ca27bc4d08ed70a52133c27588a118190f6e2e78007015e221c4428c3307b6295c52a8a5d128e22c44958f27204710e479cc3f51e713c9e4438f26925725841928bff15ce2a845e1843907ea0e6c23e847b0692386c1f483e71f62071417e80ab03f20a7606a88d7125630dc7c5829c87b7001c1ed843910e6181476443db815e001c44388851e3a0f6c5dd4f1d97fe281c5e14ea5887221ca619c0af000e22144438c3314ba22c481c8bbb0cb22f0c583839f14ae251c7d88d4d064a37a45da8e058e36381266dc69b15ca31ce0de88a698670e7c442888718660c9443988710b1219643328ad7162e2eec5ff83f52072408c3d8897b1182251c47e8d4d069203140a94c33910a221c21c8bbb17860f6e32c8cda86df13ac1018f1c82cf001c2e780af0c2a0f6c4248c3314ae296452d8167128e37c46e98bc711163bfc30a839f1a9a3ec46398c1f15522cbc2e7900f0c0a2fdc5ec865f0b620dbc6d24e278b623b5a639c8d5183d30ce68e836691ab1e8c17c436f86de1f9a1edc00711aa21241ed49b38cbe3f9246ac0af000e26cc52d8dd314b237c452a896114ae26844a38439089221245e3888b00ba307c80788d50cbe30ca46ac439178e2cbc5778fb1064a37a4225844d086218542e78e27204a3a9446a83fd069205b434c85b117b123567d883251bd23b1446a8c730fde1a6448282f7037230ec24d876307e60d2470d81f91dc13a967d883251bd23a941b78c72a04b2cbc5778439089611343d79017118e240c5ec9035204d389e5978aef1f620c946f4844b089a173c6a68ec51c4e31cc1b78692a01f307c76fc71b17b1389e5978aef0896113476287af202e30ec5ec871b2051336e66a8e30936710e44d9865f186618145dc4c33910e0d9a4d9c9b310922f1a4d9c88b110e307c66a82f9909a306a02ec3b3110e2e72006c7730da1001e81780af000e2da461082f9071a0e441cd839f17362f144448cdd183a2f9c5958aeb154a2da452c8df114aa26d41928cdb18261c443d48849180216fc31789b71d3a18843118c330d561aa40a7805d060a00343f789b30b5214da66dcbe716562bac5528b6914aa26d41928cdb180216fc3178edf136d336e5a68bc50c1a2cb48078e271efd0be6003902f17ce2cac5758aa518422da452a89b514ae251c1928f591e5a336c60085bf0c5e26dc31082f90c45403e08683b1165a2a9c7bf86031d7a0e1c22c8fdc9edb1d7c36b4efd8bb6177c31c8fa6800f40948178f2d1842300481e800718260c945a68c211eda17147f74c3394b6374c52a89b514ae26dc7e686231dfa1aac354814f029a30cc34c400796d2295c4a380af000e22245e283f507363b4470d8c0b03ea3f9e38f87850da5001e81e8b4d16d202bc4488c1d1fde11a40038c009f9b18cc8184d8f98321a84605400794aa0c942e289b70db62cac5758aa514b6374c4b08a5718ae17d42f984b31b1e0e445eb85b115ca40d4279869b03220724481890511c2231c081844b000e3f326c7ca5718ae17142f985f514b6374c4a38fb11b1e3bcc3188c3b120a26547f385030b62403c34d4fe794b6374c52b8c5700f63f9a779c6970d2606440e485af1de540f652e88b1015e40e45e28889183a2da452b8947073e3ec46a68c0116562a94192903b17ae38161cf85cf14b6374c52b89a1128e01242d88ae51dae1a4c45f84c10c5a26342f68eab0186381281dc71b17ad40e621c903787ea3ae20b3c39b02cd40d62d88da502e21a6a1b7c55d06dd363e52d8dd314ae251c19283fd1d4a363c1a450338b5a)) (q (ReplayFast.packedGroup 6 0xe4c8788a3f05ba12d63028a3c85bb0e4c32c8449065620d45348a63004620b431785bf1a8632d44e08ca51862260c487887906ea18840ef82dd01ee03cc25a406b801e00440098a3721ea1964443806b006229bc7da83cb0c162a1c545862f108a3f0485d84af152d43d60078011002643ce8558a369f8316f432f90bb1f8143c653f84490656197c856448586ba12141af50ef895614d2568c22515a143b64ac8376a1d704042fa4ddf8e2e377a874c02f0062439e20d835e99a71e843538cd2a1cb0ba418e4f5b886e3d6a871c44d1d4d05ce32a8da482e312040b7847a82db05cc23e817102da22520b9c17702e622526edc6711bb5438632a90a6a1bf091422c8388a1bb00b4018831b0511244678f8911040d436e16b897ea1b31bf486bc7010f92094a86ac69f046220e4763895112aa34244cc8c8b189e1af4137852b0dd61d7c17b85a31bb1434e4428a36a1930124268897b134214aa7d1c20314d2298c0118fa3219231ba868c6a30d4a30da346c2030d1a0d2a867c069005a00c4866c28505120b9419050cb873e3ed2824c4d1105a31bc1a58821209136be0098011001e1c9439889e91b5e276a864c6a30d4a30d27f5cfeb0695431e1848a60a18b13dc3538c2c915b20b42de80cf115a22ca861c83b188d43062de8f651a7142fe0e38d45217b11cc34b50bb905216f40098011001e35e42688a9b0bb21c94657802113da42e643e8da4a16f13441018e18a16b1bbc859c0f91e6542c626984cb1869310e2de88b31886350a63ec8810cbe20cc2de8a63004618bc50a8c7d1e153f0638380130022003c54b8fc10e421dec4f48f4b153d42be3538e02a15b004c008800f107603ec1ba8957130a22cc2e290ab909227524a2c94508f942a6440865f15d9429e4418da49a7320dc69c4c2d8f4230b2465c205119542963bf877d00e5428e071835aa14320dc2fb909f9c021bba093c1270a51427602e8528a13713f427f8c28a13310842118072a12f25644135095995e177a849c65d1d81424610b86d2a11f1c5c35087a30d7a4236732908b9a1228a26efc82b0d42410c6ef508990fe34ac5288e6498d720a46355087a0861af2842c2170efe1df41ac835d030e01ca841c6a5064e24d2840c8311cda41fe4388dfb844a37ea83ec3ad070541ee01e8c3b20f532ce1a48cb30bb9045e0d68116a0f716140d08c26a0f30dd416d8376a0ef171c27785f6a0eb09241db8284a0e7031419483489ff7222c7fd4c398d4e30e2838c6cb0d9a15ca837c01700320102836c7c30dfd41ae18c821aa0d3137c3765067813a025c2958b0a8cdb19b4437506589821a0a831c5bf0c45418605d80e6a0bf0c644064ddb8f5e13cc6ed500b83ea402a82ec027004a000c6f48feb14d9416e098905991ea275a82bc9830c4141560a7814901a9414e2ef9051997a24da69ac39d1a69413e25c84e2a09b1c5c6ef4f2187363c82825cd9b18ae3c726efc2031bbd412665985dea08f1c8430e504590de33543d48c0ea087312448650419be21f9a81fc20304d940f604e809b0fdd40c6225902f8f6221c263ac78f18e91d361f7874d0c4d40a63bd803100661b5a813ca290fcd4096334901390923002807c849162d3f8e138826d05a20c3a7eac6a7136d3f2e3138621029e052431a8c349f4f0c941fe8fe29f47134c3b5858a9e7721245ff4f2188723c847aa88729e4f1e8c7954f2187ea3e1278ec4f71dff1ba441085f2931b135c4c688be9c0b0c143f840af800e02bc5c28ec5110e22145c08e051dfb1964770c84916f138165b8843910e629646f88b5106122dcc38d85b11c0a1fba76ec3a1038e1202762c007170538c61188ec69c171aac11586ea9c0b1e8c7904d71897615842714c798872404a4d9c8491d91251645889f6925b16bc2ad87e6920f07d47e548d589de07a2358c1c502ea1a5a341c0c30bd915ee054810489670b4c13744af89c21b5a15bc7bd09ea382c4b541e98b8e17ca0b3c09d1d89017664d899c800f001c057805d16d6221c5ab843902ce2d6c0f4865f16ba0a743048b32853b0e746b841e9910e2d5c1fa8439156e29c457b832510e629544b089b507ce07a45af85bf0c5e34bc63c41e996ae10e44398a5d116240e4599832507ea29544b083e707d2295c55b8a710c2a07a43048b5c83d3315c4a383f5064a16f42f98fe91f0224d4259819703d2225c44d88e311f6040c1c78fd482cf01745b581670cb221245af416780ba02bc0038b6b110e2d5c21c887314ba22c481c860b1665017600380af02ce0adc5f4805d178e10e41cd8d71169e26cc1cd84391ae22d3c1fa8aa9165e2bbc1928ed110e6295c52a8a5d128e25844588fb11eb2386c1a483e907ce11ec0fc80ab05fa3cec7858fe480bb222c60f805d18061964317829d14b6374c6d28bd8853b18bc32c888b183e11a45978aef095d01764458c1f15522cbc577805d14ae2714477894713420a745ec85b10e3615ec4d98b4e8af70c941cf80cf1a9a3b5c67f834b099a1a0c7d38d42853b296c6e98a591be2295c62b846915522cbc577829d169e23545ec85b10e36369477387ef0d3618ec17f830518763fdc0c88f811fc90f6e2de85f2853b29646f88a57128e27145548b2f15de0c941cf80cf1a9a0d2c0fa82031dfa303426086d70daa1d7c383872117b230542d887a90fcd) (ReplayFast.packedGroup 6 0x3e0c86e89e90042226454b87090c0a2a3c34f8011001e004c54384f7146e330c4ea85c50caa1ea47015075871a226454b806b002600440078aa70cf627e483a8a0914aa42b44fa839f073a29cc51d8f8321ba27a401087a9210142b683a8a55139e2a9c0098011001e42b42188d1d0c1228fa856c38d00d60e14077810d04b62a3a83ac011001e004c1c68aa70cf627e40358067005e00b401890ad21962a0c1cd839d14e629bc83a8285070205040d481d4a19742b4008800f00262a9c035845514fe28dc008800f00260e3433d89f911322a5c4148887108a41d44ed90cb222b20cc00350ad8022003c009838d0cf627e40358899152e20a41c290ad13b60e7c537810d151e20cc0039100a15b2a9c1c680130022003c83a90ad219e444e51b9103910e2112856c38d2159096e419825aa15b004c008800f21a6211283ac899152e004c00780111f0627a434f8d0910521c1c3988021150e1344814ca370d7a1d848894f8380d600b40188f6d8e5241d2716c5bd0bed2a7e17383209133004c008800f146a2a7c44c80130022003c63ec87d004130b612a808d02312a7e01980130022003c0188e2d0f0a28da44cc03300622a9c881889915461e1471648998026003c0088aa718fa27a48819029153e00cc01887d90f42226436c875f1eda21144438a83219e30b44ed4f6d806200cc44c86d90ebe440c8148a9f0026003c0088aa718fa27a43d0806b076e0ecc4ed8a83185b1c441848f830fd122665538c7d220640a454f8013001e00444f487a100d600cc01887070e5e276c44c83b315060c247c18f6d0fd122660088aa718fa22643978cf7150e004c0078707220640a454f89e900d60e1c07786a70b8642b4305860915162a3c41b84f70b7a30b470085f6a15b06c40098011001e27e408c8605151620b44258a7f203f20c40574f838022003c0098aa718fa2264218910320522a7c4f487a1144e32946a2c83110e133de178825498fb00cc0188f82913300cc01888990da929ee0098011001e29ec0248a2294f7071c0984899a20640a454f8013001e00444f48899154e01ac39789db14f6095463e4a7b95062a1c383806b14f631f6421838294f70234008800f0026170c4fc839b06121a9c035822514f60ee44fa804904de247c6388d3294f701ac1c280ef001e29ec547811909ee182c85085bd151529ee008800f0026170c4fc839b0c1218144fa8a8b0092033c0e3826f19fe23cc4934899a20601ac553806700220ecc4438383070a39dc422872104aa023417284a30272074a2e1c06b005e00c41d6835c85b70b6c2e1470383c6076c1a345c385a211ea035c0130022003c0358a3488a30cbc2e189b680d7004c00780110e0629dc017803106ba0f144fa835f113201ac5418a7b087e28dc20a8a7f0656114454790ad0cd242aa228c70314ee00bc018835f001e00440098a37082a29fc53d832b00d62a0c21f883506ba0f144fa83c313b60fcc44c8a6914c618145458a871102071c0248c7912f625e44bb88ef12a62584652813102663b1c22883e90b1221cc07980cd045a33da44cc70314ee0e3433d4703a22a2a3c32f806b150629ec21f8881107635145378323071e29a4531802f005a008c3818aa70c162a2c543882d0b7a31f44a8895712a632bc68389851ba625ec52b816d1f02443c773911710ee03bc0808c3b0282309c0dc889898fb003c009801114f60c8c88a8a8f1a8a29bc0358a830e062a9c3058a8b105a31f44ea843f110220ec1c7802f005a0dd407781410372407c52e88b11a9221444ec501f80d629ec88a8a8f142a2a0a381c0130022003c51a9123222a2a3c32f806b150629ec21f8881107635145378323071e00cc0098011001e00c430583cd10862a2c54389db105a16f4680870306ea0dcc07f823115361b5454b84d104061bfc3cf887714ae297444989c5128e22c40b69119203d1c0e4ab8953130a295c69c85f310ee2a6c275879f0e05448e88a8a8f00d62a0c53d843f10760c8c1c7822506e6254c890ca571429447e11688a6a1fb004c008800f21f94476184911b8b621fba88cc3ff03fe0d1a88bc3ff068e0ab423d51159a8a29bc0098011001e182451a436b86d608ea889c847145d44460098011001e28d221ec83b06460e3c21e810106e9443e33884f30be535261c784331a9144363d18870a03f29a453180231aa21b0480f86c29a8b004c008800f1a8a28d2885c4cb1135442635389369a8b004c008800f1a8a28da882c65d1fe9351600780130022351451f91050c0a2a2c416806b15062204883c29d21fd44160358a8314f6004c008800f086643fa6a2c06b150629ec19180130022003c6a28a3d198627542e286551419351653d80fb107601ac54181c706460e3c5348023105a033c2de812d11da23ac6578d071862326c6a2834906ea41e47c085f70c7218ec1ff907aa207004c008800f146d440651b90ff90962762035c0130022003c03590fd909628da346c0cf105a1a3287dc12f129e0dda87cc23109ee3a6a69dc1b905ee34ea824c2030e32412286ec73121b943de1298704a1eb1ee44634451906a11441ba819f10e543c605581509f8320d422880f706e9330e019802f0c8217b2201c40312db22944b642dd9112330a035c0130022003c51a800f0022004c51b8a7f14f643a44fc90f500d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c016802314ee29ba011c06b005a004c008800f217600bc54d80130022003c011812312f6420454183ff146a004c008800f1f06276c1818a52824700b403580130022003c5398c57128e17c444c8a97004608140078013002212d451e882b005e2a6c83a83ff006628dc1a38cc3103e27545538f830c0a276c5478303215a048c68082708047003c0098011096a00bc54d9075209243f444988ef0be2268451a800f0026004451e8899152e3e0c4ed802300421c5c6b58a228047071c44c8a97002600440078f8313b6080c3028a8f105629a453180230e4a29ec5438d0101f2012467f90b3202a09b413880cb099e0b4445350fd801e004c00884b5147a412451b8cc313aa27bc8888605151e071c32a91230d2d43ce4238a36a1a706b408c50cf8cd23352824c00f002600440358a73005912d6016806b0026004400784b514e719ec51d44b591322a5c41580130022003c25a8a7313962534535910094e741d406784b52092226454b882b14e6177a65cc82b0e32134465c90cea093226454b8203105620941a58949189241245434a7391322a5c0098011001e1344511446d8f3e11b225ac02d00d6004c008800f096a29ca017c02d00d6004c008800f005e12d61db8a3480670ffc1028344806303bc1c5402f802600440078a35005e004c008800f13b64204541802d20ea01ac1d683b913f227d406781c7096a23b467f8a22805f00c45478837002600440079081150600b40358033005e28f488883b913ea17b40e3862d150e13dc51b8cc313aa171432a8dc30be5068e0a6843703453f3e181820104d129fe3d487ee94ef0ee451a44b591322a5c101882b1a12341c6d89005068a0d2c15a84011f9d00c625a885100d6004c008800f13b600b485d8a7f20ea226454b9081150620ac5358d07154e004c0078011006201ac01683b913ea25e463c44b5906212d2018c3f5006229da25ac0130022003c4ed89d521fa29fc44c8a9721022a0c34f90d311322a5c41584b4a1a7434c53b44b591322a5c0098011001e29ac1928943121e2a9c2df84b4806300bc01883f306bd42ee85d8a76a1a7003c0098011005a01ac85dc3ad14693f3e44c8a9714d2008c2ad84cb1f9e22ea840c02d00d6004c008800f0cf70ecc51a402d802600440078a3521762a1c016907511322a5c03580130022003c33d89f910563e8c51e86050c162a3c41e8fb3205201a4691911514fd01a603580690022003c08c8381011a069c12a84a30e4a0c72814c06b001e0e0c1c3845b02313ece0098011001e42027d1c899152e004400780130cf627e4415870709a240a44ed8fb31f46280c65e90d30bb13e8e44c8a9709a220ac38380130022003c6d790cf0b16008406880c90eda3e8a814c899152e1344008800f002619ec4fc882b1f0643744f480210d3e16c48148899152e1344008800f002619ec4fc8a03197a0b5c29184f7147e18244fa80cf0bb6434e31790f2a19f080c824882318dd42ee85d8aa69f67226454b87190022003c009867b13f220942de868d1f6628fa85dc00f0022004c889802ca167226454b820300260044007858b0d8640143af86a1153628bc3e18fab0dfe13ac112852304d2168c17b880aa157131435186c29f9f298c0118329064e30da016c0130022003c0168a349d730bdc23d446f81de11ba033c225050900b6008800f002619ec4fc806b21662a2c5418a37005a27d403383850862003c009801111322a5c414910680cf071c06790750026004400780ef025a23bc4bd903921fd00b60078011002628dc016884511322a5c8598a8b0c122a3c543865f215642ea016c00f0022004c51b867b13f2226454b90b3151620a4017802d110a00848698a8f0b7a3ae45378067107a2a1c0a090cf09a21c5407789db04b6273c6848caf0b16177c3b680c91f4605d42ec4eb9a1a62a3c32f80130022003c51b888500422a0c0e38eb90d36004c0078011224d3ae68598a8b21a62a3c32f8011001e004c33d89f911322a5c4148a83217e18ec0e380cf106628dc442802100d641d45348a63004627bc4f589f7138a23bc65288b1025a03bc07c838508623ae424086e107fe0c047e750d3802600440078a37110a008433d89f900d642cc5458a8320ea226454b860913ea033c0e390d313de27dc4778d9b116204b40778385070e10c411284811cda0c2454d8f8314e5434e5418013001e004430489f5038e28dc442802121a6003c0088013146e42cc54590ab8c5e42aa869c0130022003c893869ca1672a0c0098011001e444485990d300260044007802115064444859860b13ea181454781c70cbe223c66189d5224a1a6c893c5b1144544962e2883300d627bc4f58c57194a17d4865911781de10c41c250b38026003c008860b13ea1814547867b13f241d44228a87038e197c85980210b621a6c4f791170b8a27546618a36a1671814547865f038e1c1c83a8899152e29a453180130022008c00787310e4a276c4f482030092448c34b89ef11de17c44d09117026209b46b49015016a42ca891c033005e18b42f651178e0e226454b80130022003c2f88c571a722a6c7c1872513b635ac01050cb8cd221ca856c5c50caa17d2033c06b00ce04e40ea81a9070941d60098011001e41d451e8a35071a004c008800f0cf627e430589f5073e0e745398a3b2103) (ReplayFast.packedGroup 6 0x1f965968b01106a10fc440887102da2ca43988b01106a10fc52b87e514922bf23f2c95310561f9445b8d62949322ac71b48b78146027c1c783231c82311c1128af5079a0a1a3f2c953128e028c04f838f064639041128283050e07d41e68da915e905b6596816d0fca22d63048af48fcb05b48af8b11160220d421f8881155a0254041808114ce02140e383970fca194c33186650cb22c6445a897b13de11f424082af0602309c71e8d7d0d3922d6580839712a6268458685b10e2a134429184eb0c0603bc1ba832b22991f961cb81c704b210fc440809514ce22d452b8a5b14ba224c4a98dd3116236bc34d847d090216bc2d482af0fc6454c3f288bf1f82244c52448b5910233020b6d15f16222c0458a865f0b7a05b457a88b308ef315c890416da2be2c4458a85bd0cbe20a412c8b01106a10fc440809514ce047c58685b10e2a134445a89c113d6289c4ce816d0bb21a6c295847700961db471e88b6916b197c6528c9b10ee34e42f9879f164213ac39486fc82db16c432f8881155a02544e089eb144e25dc4ce816d0d3638c42958523037e012c27988b522a6231c3d887eea2bf2c0458685b10c0a2c548af860b15e9457e32f8835087e22040e38cef22bb27ac34d515b906a197c6238d8d1d8145662e286691a71455e556809512514556439819d0be9454e556809514ce31961808c64a2a30894720514f8e4221126dcc0a3014216ec1d980af1b72128a8a6c8511609452e07c86730be945261d78e6899e7326c6528cf2a28f08441af4c778e3601241d08c76a28b13043684c838982320a8a1c43f188d30963918c24a2830c242414f4b8e1e3d2a23bc4771af544fe1ae80bb151544f63178b18a2770ac423d51398456226a4dec9bd0b6544de2de8f489ba32c9412f8dd0a26b071c6eb4d4190521c546a051338e1e35fa898c5b109a21f9c84586bca25f028c04f822504622be41e48731050d44b619183251b722c02895c5c51d96432a678cca519e144a622787b105fe08b447f5127844a1c02643c84916310b8e22a83a700da44940be818107e2126c42782e3190e0d62892c3a706b5448e18d88089a5b1c641018d2d14d544563989113876e2112888c7610e9d441e5c38f75175944061c38cf7070943f600e80e894c310cc1958a6121d33f6c1f350b586ba0d640c390b4a1bb10442098072a1770d741ac86d30daa061c2b790b5859201ca859cc7119363bfc2f985f90f7a20842e385c921693bfe6388c9b1dfd42964c38a5aa1330bd4233808f0fa535063b08d409f2b15c40c58072834b172c7ca417b8c5621440d2817b02bd23064da88290c42418c4398583033202ac0b482df1182218461388fd1136152c0a88331136d421640a87630a5e1d3a840c86520eb17b4367835ea0df1c9c824c2470dfd25c644583190939114e2298971117540a65808017002a006451c4fdf91120c6c4084fdd8d421da414a875507d625a450f4e39978e2ecc71c8b9c9f6b00ac01486c09f6729b457988c29f471e7c63d4f83905a03446d78473112926be29b89af11f9392657a8017003200544fa4e4186460e3c1b94e318b5e18e40354daf838a18ec34b4d6b83620462680c18701cd33163d08b7e949b0c244418a4c99872fbc5d288391c6131d6051809f0506210c13f4c65860e229a0f4c4a903d1003e0079098987f003c8374ab9801e31d2553c00f21492a8e00790849537003c7ee4a25801e289254bc00f1fbd02260078088810f003c0434041801e0102045c00f0115010e0078042808b003c0224a8f801e39223cac00f0f291dde00787769517003c7204005801e0012543c00f19892a0e0078c6494f7003c61f4073801e01ca3c0c00f0f0129de2b784e294c719a44374a3585820c8244cc17f02bd1f6e3ed8887146919ee007867a8fb7298c44c87db0836003c0448359057e0c7413d88451469226600780430082298c1c3800f14ee021c0448a72891f106c247889894ef106c531849c94e7212c2334a6f830a074a3edc7db14c70efc51a47db801e26e4444841b010e010c020808914c60c6c18c8a6f10ca212c72487db06b6127c0c4813b01d129be3c28a69843a0d62531c8890836212c3ed849c913306041ad47db870e119a33dc79f0f522ae44f445c386b60d7c1e1821c832b16c4729412392fa37c46bd406b8cbe1a4a034c5f70b0a17d2017c0f90bea0654096402d840207ec61a4023875e1154734401383fa0c9c1a5401181f604b2007c0230246003c009801100d619ec00780130022170c51e802d0c1628d2016c011001e004c2e18a3d146a00bc2f7802310f601ac0088fb3108a40a4034802d070a2a8c3928cf68b872a1c0098011001e28d444c8a9709a200bc2de8829004621ec03580130022003c2e189f90fb629bc77c8707005a2a8c6d7872513f6280c4f48c9b05ae13dc69c86850a451f6e008800f0026170c4fc8899152e134401785bd1052033c2ef87db13b60e7c65c47db938e31244e08c7100d6226454b84d1105200bc011887b002600440078f83076e27a4422869f09ee20dc38587310d7a1ba43ed8020896b033c65c402f802600440078a37004600bc091c881150500be0078013002228d4008800f002643a44fc8a3f005a2a8c011887b00d618141d98a8b0c3a3ed486e8a871f460e7c4ed402d90fa008e03580130022)) (q (ReplayFast.packedGroup 6 0x2048088b1100ba2c740318a7b0dae006c0fa81a115ea0f2c04f41a1905a01246408da8800f17bc57c8085010602048088dd1105a16c43ec8fc922a601244788999191614a427a88ab1a0a20c43d4800710de21c43f781a105a6455a455c88306121fbc373826e8f5b18145908af900ba2c7404187ad1602356c1d6860922be084412a910107063644218835b07e6385c58488831f091eb63028b110b62182457a88ab07322ab404a8a6711060c240e389ff0fde354c34e8afd0f561eb480e4a7f861229fa3c1cb2d0c0a017458e87210e5e1c1c63a87831ab72be42f78fc9074222aa3c1c707165a017458e872f0e4217bc3028c75134217c44778b1116422be42d88d5b16023f241d6860900923b5c26684c322be07d4108827104da4404182822b01de1e0c097515f951644fc00d91009ab7017458e872f15f2182457a80491ab622aa63ac8ef16222c8457c87d90bde020c0408085202237448a98c751169454e57c8085010602048088dd1105a2c047e480cf19fe01240e3812f161203bc1d98d231a0a2c1441880069f1b020c0408085164a321e66a8659190d25b63958c9081d71c6c7c640a1819e0e4c1a4409f80c203ac050809f010225b26a5c0611a9603ac050809f01020f344b6c96d0281352e02e8b1d0e5e028c04f8d4a92d7198c4b5512f81c644b61e0835c9a97085c6a55121842e3fd61dd83589373017458e80850c9e3fd42f684dd1372143c62f4ff580ba2c74030860b0bd2378c0734eb5887e390274fd0ed142131d641c8231064616c402485f112a62684137826d06ee3b5c29482ff03f212a427a8c7492db182408e41ef83de0872202c96d0809365e6578d091b2d384e12083829b73006c0f68a8a9b2f3a7c2ec4d8186460dda63acaad012a299c07b80f3185122ae70b8b0886d326dc4e7405d80ba2cb20b6c7af0fdd01760b68b0900ba20ac7098b3080bb05b45848e1711562c443028b151066197c3058af518ea2c340b68b09014602840418081010a404402e84eb1b2e324c57c82030e320e7c02483691b0234146dc8b0101f60c8c68182250e02210c25184a508620fcc6778943068d340e1bb8d0304d901760b68b091aca22ac5888605162a20cc32f860b15ea31d4586816d1612324c57c871900920da46c08b291a0a36e42d88b010a5201747604d81814a028c39287c3101d31d658688ab1622193c0b68b090d66028c05080830102018c030808500ca2c8434f870b1b2e181458a865f09ee182c1b48af51b02006c00e84e30bda037c8088221109e211c63a842d076612926c0cd811c2f24c45984d818c1618140408119164220c458a865f161a13dc57a80850cfa193c05180a10106018c03080652022039c2f684e3003e12ec1108c750766348c251815f225a18ac70f85c5163131d659080831602095c74d8c751b01365e0b68b091acb221c59848ab966222ac590816d1612020c0408085110e24c4649901115f2385c39288451aca365a70bc8ab164205b4584888719262be40428083010224c48088829014602845948d050e2e365c25184a5225a0fcc2078b05161a02bc40d88331b3237461cf8fc89b2f0e341d983cb16022bd4191868d161922ae6cb8b290e1234140b68b091662221c4fe88ab0d3e20c4414887114ae224c4238dd09b2f0214041808102da2c2459889312022221c4fe88ab0d3e20c441480a30142365c25184a5225a0fcc2078467108a44543838af9161a080c6cc8c6f073e27ec7e485bd121d365e1c683b307922c0457c912f06461c3470b914c9afb1c6402483a1038e0c242d8869b13de27c42f889a11be209c476b86b91af535de4238b3082db2cc40b6879f165a35dc6cb423d922e08f26bbcb2d02da22ae4558b3095fb0ac415a8482949315742ab869c87bf198c7fa416d965a05b41ef8a490b76359457c4a4982da0f7c38386b300c62c84386870915f22ca41db8d771afa292411043df88d2020c04083df103e20c44198b2d16422bf4890846495fb05b47e48b15161a16ec57c80490742071c44086b300c6454c077813111de25ec8908b051d6a40e463c837f049e2bf41f98a68a2a7020c04080851932404434686051621453634f86ea87bf0f7c21c9121160936b632c886e87bf22041ef8b211b5a2c5432f887714ae315c6cd8f1d161936b659683df16421a7c0b685ef1f9236b452b8a5d1b3622c437582251d6a44864258b309d6b2204234808301022c14232903920fa2bf26ffc62f0d2d36b6440887087bf05b41ef8af90b762cb21efc3df1661311e0f6821c87bf2204359816d04b22cb423480830102211c4258b0508ca311c1d68383049e0f7c5554c4781060204042901104bf20ac057416d91022c040b68af91d6a2734590825f1659282e3b688ba939b20d421f869f0e1a08c450586ea84bf3ad4580816d15f20e5441a843f1102359412f8819105237fc4388b1115ea295c4a98c471ac11f9652b8c571f01097e75a8b3102da2be45808835087e220412f8b29108e1f943b08b2484bf02940518dad0e4a22143e1881104be2c943af86a1139a21c275acb310f3e2cb44558d97964236b459487a31b2d37fe414860b162122ae3d48b29110a37fa3f2ceb51cc905b605280a302da2ca43f2879f165a1cc4455880e9afb028c04f828903da0a1a6b1c8810cb2330245bc4bd0a21) (ReplayFast.packedGroup 6 0x2db2777c6550d253bb65d4820316a93b4603686509d8302fc0af4ded8e2a13446f64eaf8e161c245ea4c3f800e005461f4cc5970233145be4e9d8caa387a70bcf871b6d38460e390bd1609091612283829c0f033c1ce8d889bd7001c00b8019002a28da6f3c1b118b537961798261800e09826d4c82b1b5136162de8d849aef20a46bb4cd38e22334a6e8c259015d36ee4158ed08d1b0e7c3464d4b8ec2352a6a2c4691a8936ce4188e9c99530e5c65448ad864622b2686c7211ea52c9643e8d0c95eb0e4c59248cb8ed2232a3e8c82b20991f3e4188af48c9b1f3c04887d08c931924037864c9b5317147844d978b7e3f2a6c8cf131de5361640a8eec9aef1c548984cd39072334a6bac83b19dd1a3638c868c805b00a40164d65906e3c726b0c82d217d356e01e909a9a9721fc8474d45906642a26a1c335015d32d64168cb49a8300ec7994d158f423d2a682c8371dfd33ce4148d9699af20cc6794ca99066450a643c8372095310e4168c42915b0e4c4564c79910231e214ec82d0539320604c902a98eb2a647c84c3d8d424442598c83322952cb64168da8965320d46c24b2590763842370c87d0dc12c86419910e963b0e6c88c4b159056420a588c78720d12c3641d9092919720ac4654b09910240e2582c82d1a85292e3868a4a960312c47774af990763b0257ac6a71ae92ab638790c494ff1a846a04a6b8f663512533c7c920dd290e41990ca947720cc85640139056004a512c82d1fa127f64168f5893d320ac5354931875e437a468c19711a10cf6175833c916f165445b4117817e045a45ac007002e005400c89e88fab001c00b8015003228ea327c0bf21a510be5b4824918250d460038d1484c3005c51240a597d2096c5fb4007800e2c32051c21b0dad025647a89ca810b11247634083803608445454007800e2cc2040c6590d2d019647785f1026211bc1364063871e36ca030c0c30bb5017675784e0800f001c02e8deb1639001e04a8b09010602040428b2901462cb40038b210e1e1ea44188b311092290c58c8a570cb2315c6cd8f1d1ac1001e02e8b1d000e028c26e809501060214030888f108e1f4c052406180c20194327886516610186032805d163a028c39086d3000e137404a808300c60184042829f04c221143e98351108e10ba14fc859111d098602e8b1d010a029645086050a1d028e04a8b091652220c2d88007162213045988083010202144238849164a2c643d186590b7e18bc34989ef13d6271465285d9102621ba04fc1bf187901965968a7f164a018c03287990ebe2ca42d8800700ba2c7404180850fa6027c27084b904c1027e53f8083010a1f4c592805d163a001c3af8b290b6213740524095800e017458e8083010a0194596809509c2028c3af809f14fe2ca459287d30b6202963028b150a1e0a7c450870f1641028e596805d163a029405187d50e56222c40847d5800e019404a84e1165a130402e8b1d010602040428b291a0a16c46bb8b250f462cc444389fd10923afc3058b1915f22bd432c871b10ea16ee6548ed6812b025400384b9165a017458e808300c60214032875f013e29fc5948799164a1f4c2d88261914216ea04acb2d1aca007c02e8b1d165a001c0418063010a025445a82610faa1c8442286d3077e324c10d42618976007c041806304c21d7245acb2d012a2ca42d8805d163a001c25c84c1010602143e988a1164222d438785230a5613dc58a86091d7e381c57a48b590623414594899d194a3e34598409580ba2c7405280a31bcd001e596805d163a001c368809f165216c4031806514fe1e64592875f012a16ee590870f16521e840418081010a341441887e7144e32946434095812a2c543028b1100ba2c7400386d1013e29fc59486d503ea020c0408085116a404449885bb1602341459287a3106a0c8c4168083010202143048af5019e0e4c1a58943194a33546178659160a214458c493180ba2c74368809f14fe1b5404180851f1207b43e986fe916b018c032805d163a001c368809f14fe1e64594875f0daa07d404a8b151bc624c457c8b090e360c246bd8a2b0be222d44dcc049074209c204ac00700ba2c7404a8b210da21d7c04f8a7f16522c942d889b91bc62be438d829e9373001c2f780951642017458e86d5165a299c368809f14fe07d40418081010a40447c485bb16020c8c55684eb0a1e00744dc8b111a9616f44168af5019e0e4c7288cd706952ab602e8b1d010602143e988a094cf021400f81ed1157143c380429f9652341441987a31b7631d204ac00700ba2c74368875f013e29fc5948b250b621c3c3d090c51b3628ac455400780ba2c743838007162a2cb4395872f0e422ca457c809516410986427829e812b13dc41b85b1155a0254533887d0cbe1ea477f89eb144e267481a869b0fde1f9c294852305fe0c24182855b0092098461d86f11fee313c0c98a5910ed31d632f8cd494ff017458e877b16611eb62fc8c951a39001e02e8b1d000e37945944783821a0eac1c340e78036039a04fc05d163a1e1459840078bde1c1c02e8b1d0106020404285b1165a1cbc390860515f22c84588878312f627bc5158a570f5a40446e88007013e2c244418a7e813f2c84118808501060204808832306c616c43ec805d163a027c3af8b310ef62c943d088ab9a0a1f9a04fc0850106))) (q (q (ReplayFast.packedGroup 6 0x2e7290dcc1116ce2f545cc8b4b21f22fca81cc0fb2071481e0da81af240e18aa29dc84d0a7548661848bbc8a770d94710808d0a76007c00d84e300de057c3158f2d242f181433e521590561b0a909c06514ad48462fe850ea417482c6064195a4221b045d48c091726301c5e787a3032948464fd8d09194a28a4439883517162e5c5cc80eb16a5483e41a8b9a9a97307c6a58bc6a41b1af4905cc1b0ec2307a904cd9d1ee9481e4268e20a40b21cc43891d90f52476a29dc3650a75480e4188835172933be67789faa40330344148be8a3ff22c48ab453b803e139427086cd0ac214ec39cc1b5035e18aa29dc01706a20bb40f9425f981a097c5c2448d82fa057a1b2c8510a760d943668849109a023c0488467091a1ce48f4d1fd23a946265be8b77170241348f44739811e0244233848d08ca181c02691fd0c0a1ce420683af03e6462413f51fd8e56308286ecca514d51236048808f0036213412781f321ba0a8c036815f0c5616542cc8d5c86cb023c428809108ce119429d801f0036138c03785610ace057c315884d109219d42cf90dd184247542608707091a1cc4445880d0c16121c08c85e9070e0d6c1128bd9181a2dac5c28c15169e080c415839f00920d928f5cc1b1bfa30528f4cb7d16ee2dfc5568b728a77007c8f486cd23d614ec25751fb8d4e1baa8fccbab177e2df481b8b46a3ef2ebc5e18b81053a2d2a8facbe50b7a2fca8f6cbe30d4e2f828f5d1e910a20244047846723d63cb48f68675109a21248f9c72b23a947c61d38358a3df2e942de8ba2a3db023c00f801b0c56057c03784e0a3d71b34048801f109a093c27081f300e20a8a8f4c01f09c9479e6038bed180a2f3c248c4f70f9d1236248848d101947961de90a29ff33fe460c51e3980e1ecc60251e18786454a8eacbd923aa307a8efc65f17ed477632f8beca3b7197c5f751d98cbe2fca8ebcf5522ad47565fb8c1b182a474e8268aaca15f2fcc6088c1723a21ecc85751d1982213dc5ea4e59906239628e7cc1f17ee306c6068be90ec220a435e82671649388e7118c070d4e30128e6c65f17e9472e18a82caa393099c35e51c7916228128e2d1c5107620e45f751c5971e20dc5ca51c38ace1382800c01520010dee41a837a885b01bc038842ca383080c1cd826ca37f11142238c26a37b085c1dd8360a37706f434b819f026146e611787b70dd5385e3538e16a36f11642514d3d905234f28dacd510bb216fc5f551b380e6105c8b14f3384123cca8d8c1110c0546be39191ad8416318a641c4c11bc5148e6f88c8b0fce320c2914f4b9e9612028d5c7230dfd3bde0a48ef6a3530bc412946bb903a204c35d51a79036204c10186bea11b1f443b0908ca34b2dac8d1cb4f15ba307a8d0c62f1609467e09b85eca33b042c1c4519b8a1601128ccc7230e01465e38287c70f92005a8cac11508b60e2a8c2c50d08b611648c251938a161c128c8c3af19cd463e12483af0e4e379c8a4518d85ce20328c5c1130c05462618a82a2a30f116c1a883a708b230fc1c35185802e45ea8c1c80f100e0b0c16751819332322c137852905ee168c4074913922622fa8bfc795101545f61d48e68a2f7142c2868015008928fe00c8015002e28fa8bcc3a919cd2a6e1288a9b0c0545de0548106a2eb14e42d08567097d45ce0c480e8a2e30a1c14282bf064109161d48244a2df2a2c074806d043945b615f831ca2d7163c287507184220d7268bc35d06b62aac8388416988732bc7b048ad9a2e1a62201cc4301f62cb4456863b0c72381c1028402a2d316f44198e1ea2cf0b9418e50f58f7643d28b2c7271fbd458e070835a882f106420b80729ee711ec1b883469ddf18bc2688f731ddd45861288382a2af220c8ab4dfd8f6637f4699515786123b728a9c20906b1452e63c8f551ac511d64f4882b0d3e11d27a0c6ff1e821c028a1c75f1afd103612782410e71102e206840b00e544ee29788a69d772ae475d513188aa0e0a88cc6691e91444627b8e1ea21f0ad489d4f95872a0cb41148b28800f001c7ca50b5800e42d285dc0072175003e003800e9573001c55c4aa7800e2a9a551c00715452a6e0038a9a952f001c54b4017800e005a00ac007002900660038018951f001c5474795800e1e52725c0071c951dde00387769a37001c68d4005800e0012543c007150d2a0e0038a82809b001c0264c5b800e316a039c00700e51e0600387808c87290c601463f800e190c31f8072a1bf0ed47bf5001800e006480050dd8b36167c6ae50d3800e085c84886d50ade42d2865c43f1785393e40a88130f521c3c72750bf800e4372854c18b0855400e00380192005379e00383870e02379c37f509b887e11245e38d3f17650d961b29004a12713d42d28528a11f0bcc1295083803631fc1d680bb155541be43f9069887e21da46cc8d911c541366278a590f5220cc43e861aa09708c438986eea07313dc41b8aad1c0338042fc502b8b2a12f42a14ff78e521bfa7e8c1130715397e1058e5e9f970234048850f1f93007408c4ec1835a3b027c8c665184d3e3638f86fe9f0b1ecc5bf45ad8b5a133c2914f5985ee0a1a7a9c3190949163608880868abf16342af437b88920cac1bd4f4b837e059a799c24305093c7612886fe9e13112477fc9b714aa21e24e6c7b3139925ce26884f70e1625ca779cb6f0656) (ReplayFast.packedGroup 6 0x4aae2198bb6a553295457052a7847e07ca952c15d010d4a8e1098358907f20fc5c152a18b32388294fcc0b10562e0a94ecb9f087e2e1a30dc61b17714a6e246835e9de72fdc60a8d3917b138ae7158ef2a533197c6fe529797e24a1c68e529588922e32949cbd9182a2fdc947891b2523367443c528f976611245ce528d9766305460d8b9d0f6630ba945cba908722ef2944cbb308722f1a943cbad08722f02942c20317094a0e00d821ca50310cc5de411790a2045a93fd27d10e2367493f527da4fa1ea43d18c0ea4ff21c452c8df10fde30445ea8bf31b6a305a93ecc110f66305a93dcda5176949e61df835aa4ef1cac2714fbb9f762fb293acbf7170a2e7457a8b4ea4e706c461f4e4f97022df45b98e4f16ed49c643e8881178549a643e8c1ca3fb34446d24cef97d216f45fb411799de1b3408b856d24d2137442491fd1e5a062e390872f031648f2328cba31a862dd20c5c18b0ca1393e27b8e4ea4df0b9c13f51fd909247f20c5c18903160d7a934c1170bca49a2916c08f245949b61d4835ca3fb47f4677526b974a03ec59c526999de1b3408b856d095d499e60e8883178949965f28883176d334e1958cd2a4c70eac1ae52618362497e0d780c1010d497620b835aa31b0bd48c64cef822e1794677524991022f1a916c09108cd29365d98b9d178e305460f8a4d16d5481e3828e22a3d30c649164cef822e15b42744117909a045a214d0bf06bd045e428811686fb36745354117909210a408b8c2106cb1c8430291f2822f0df421486cd0e0e0d94610872b0e421cbc67781169c67441c906922299df194c2189203241a21cc52fca571b36121660d8b9d182a3dd45b54117a3d2119c0488a5f1c4210c4315848d090a045c8838e331766306c5ce8be917ee30545b58cef170938ce60b8baf17e62e646088b671702474419286a70f660e447194cef864a33ba883cbe9105a2e1208bc6030c12045a326cbab220e2d521b2c37d08b247a4214836518421c84913864d249247ca326c7210e5e1cac32683b323e618ac90391011d82180403785b78b6e1682762cec51761489e2b084bb09c148965d587a9175d481e61f8a5f0c05330e5c78cc316b918a620b835e86fb21241be442797622e0c19283e886fb0df48f4846501220d9417382ed08521b3490384dd09be02242138629244a0302213c0df01ba109c1658072a40f0df48f484650852308439587210e5e0bc4230920d244e31fc903525b853a2d3a92ac0db0181490e89f838686fb47a423280911c420bc4230862b1092490c1be4001800229b28d2d1a517b1491e5dc8bb5177e2ab45e151e9811e388439c437d88c210a41b2846501220bc4710862b06fa02fc8f48386a48b0c941fa83e8a3d3210c610437d88ca0244710862b091a0b9c17882f50d9a02240af84b902fe1c141af91e90e0a1184301837d021a013413f8c210e5648f690692079fb62ecc5f48b85105a02ba7edc831182910a642884289f1f1ecc43c4429909210a2399c81f17622f145a683e91fb631e2214c429240e4914923873308ce48f490387331f1e119a399c7330ca6481c21884c10e0e49242f48c210766495492cc72923a94956906920b247e21cc52b8a59112637c492a81f506ba097c92bceed16dd49563608bcf180e2d840758c08a47f20cc5fb4d0b9a163b5a399d23f0e664752929c0bb220148fe22c9207184235c4315923f04c21be437b85a10ace16da7c2cf8516f9494660d8b9d170a2fdc60a8b4f0f662bd4927cd9f10f149361d38aaaa48f4914903924708ce024417a82e7246e20344458c20a48f4914214920706ca10c438392470ca6492461087251cb2306c5fb8c1517b21ecc43c8c8714ad492e606882b1709492622c86751bd5491e9038c210e621c946b88cf7247e18aa922c429240e119491e8f8f81223e3c33e47338c0a1cca903c08f240d48f62148091011a0bd417882e71c4218ac91e92451c4218ac61086050c1620f44218e79094a05fc0af801d0a1e1c148ea524588c2490e91f8c20a48312e4287523f8c0a182c4218387017e046291ec2e705ea024491b880d107a308291dcc1b0f66305291cc3c106b548de2b3831e885321442145235843e0b2a87bc72921ed48ce1188c38907f2e6c1c78bc48853212421481af157910a641f84290c5606d4232846706ca3084329921f09821c1c27284e9003201c433a859f2466473e6068c1b0d42473a919c3b32402222c3988725101a0874711848706b248c65f48bb317b22fdc60a8b85064a48be27b9168a45b2224406522b9052302a914c8311825123605e848ca43b20cc5fa4cef8b7a334a41fc2f105ea023490e843110921c14796883f24521164677920d90fa307a677d20309821c1c90686531c464804677520d88522af43154cef99de4834606522988c2487417882f50e0a02342148735157a0edc3158387244f023404892258bfe19f241fcf2d1092480490e82f105ea1c14173808d0122487c21483650e6220342748abd10f6222c41f8071085618ac2308387043a19f41ac810d2442488e0578bb2a443207c4188be116c630145e88b7d0d1a2d1a55ec4e509d2007455e521f8ace13a2215c06f00e210aa90ec4b909c90d9642883648a77307c43f8bc686cb0d94903801705da0d4429d86cd03e540e65ec8c1b182a2fdc60f8b4f2072)) (q (ReplayFast.packedGroup 6 0x4260848040a61f1b2c3be90b4a61303841b0521781ca485a979c0c51a814bae5ce928f188912ce11784b28d9319cc43c41178d92045a94dd0f511754a661cf812ea08316c482050cb90e621bc86587a925d5496650b874ea48f2f6427b8bf6a42f18fc2f6423f847e09828d9c3bd2365473e2f680e30c213b46463893d061d36d63d98e0294bf14fc00c44e980e23b420c5c3bf1555045e6da81170ada13a44248f2d022e15b46da8a5f10a21b340c550f796ba2fbc5f88b8f046247ea846c5b1179138065ad8231171936d62f28116999b1a7c48d44bb906e12ea55ec8831781297e39584e88ef3297c97a44bb9b6a13dc70041b39c522dd44148b7a83572dac5d9923f1ba106565d08b5917a22e2c71d8bb482f748ac5f34117822e065425d8f2d109a21240d5862b10a205ec3bc92d3097212ec00e86cd0e42473c94d81b3199a47523bcc17b0976007c428801d0972137430292590ef1057e0af848d113201b42e147798c0a1cd43bc808f011a06cc3e990f710860e123bcc62b02be123444c883d10861de4923417b8976007c428862b09721cac39887251c4605ec9008abd011a06cc12a8ccd071629a65d98bd9182a2fdc5ce8be909ee197c1959168858348c45c2417b8e4a1cc425d801f10a218ac00e817b0e0e181426c82c114d202340d9825507164bca534c7250e621cac315870702be123444c806d0b86210c94c42c19116210c3bc849f09460b0403941ab90a206ac0ca884d1e5a045c5348091011a423433e921725a7483468b52178e0e1b34390872f239e4b8c1d692d2a39f1c84397923c92e3388c4b8508d94d20234048921694d313043838a69261242348e753098cea19dc00c508d8e4247ca534c4b9003e007426e860514d24964928920d0e6a43dc3058ad5247e32648464a698c0a4964928873514d243da981c833015d49462cf87d2a48f48341ad923f211b492c846523197b22fa45b58c0d0d1a2d3a90fd2471781345e9058c1f18362f645f49303181925c64498d9b0d7a479a216ce5925e906ae42488511e5a1c94398872b032a12ec426801f003a045c9878971243e13a4038821d2492388c329870703560efc5458d170c1204dc72c8ccf261106ae03792491c4610b4900887b0ca6210c24f81ab0c1248c24b8d249003e007426c87310e5625c49288a698766182c3028ad5070925c620b83bf12e229a2928c7250ca6182c302920324a14c3e08b8195003e12ec796884d10a24c3a988cbb31fb602ba987c7250e62210c9878385070606cc2ff8255012219f2987c70709094c365e78bdf17da48bc602530b87520d6a94dc89925354c2660d8c150f664a4a940d28117514b36966886ea60f22045e253058ec24c0e35087a31aed4c065ba820316b54bfe43992f719aa432a973d2e717354bf65de8cc117254bee4f78696a5f316f469c52f7978233045cb419590a2065297ad27d10dd44e689c88be9d1733543d18e8aa50b4a145b552f18f46307a865d0cb17314bae5df843f17294ba695b8b8ea5cf10fc5e2527786be04fc1ac49cd97de2d745dc8bf1139a2e3a1b2cbe116b62edc5f189cd1719065642483651e5a045c97392770e4a1ca4271806f00e20654216883d0c16181442192e9093a127c18e808d03a54ba6925920d109a48fc846c0af25924b2c5d48b5516de2e7c3d1908c832b35c4271806f0ada01c4392920d0e52130438385e9107a210c1ae8aaf25d207d4623907d109a482c9758653251e0652975c62b02f6057c251808d06394b7e0d98118a4ef3cb49738365022e1c1c978873124ee35c4037856d25be10b441e860b0c0a210c94c92eb093d4a664268e592496492497980af07062eac5d68ba5044a4a6256cc09115b14b7e93b80710e624bd41df85e90c1618141ae8c4720fa2ecc60a8bd916d62e749478bf7169e13dc19592dea5eb10ac2f4884306b54bce9248484a5e33cb497392ef8c0a4bb642691d4a5d706ac73c862aa5d310ac2f4835aa4a34a3c92852e786ca1392972c84d09094b86623842b06b10d964248364a43747445f944afa4362e021b2c4af1e5a21341b252df8732456a719c5e906b912be796872f0e421cac3668117095e347c913806f00e2213496f842d25c238cc39787210e560ecc1c1838522ce3b0424d862b23e63dfc0d552e18e5e1c8439592e11c67480c71952e18e5614ec883872f0e42210c1c28ec10c5617fc72c9222a5bf1cbc390872b0d9a1c1c97092df25c7483424252df877e4b7c8af52e18e0e14ec2158359075a121296fc3bf06ba04dc64c52dd980a2d8c5df89e916f94b6e5e9923316b14b665df843317294b5e3d48de09c7708c471d52d59d4a3f0c4374485890a367494652d39efe457a968cba108722ed2966c873259a4a1a967c261187e0e22966c7b325854b0657892c117594b2e5d78d4317014b265d68d4316fd02fe05f8040a58f0b5c51852c3975610e45df41b383664b0a962c43f173d4b0e0d6862aa58333545d7461b8c3637845d94fc39f862f0a95fc3a906b14af65f788b3168d4aee5f888b316914ae63f782b10fcd3dde59f8b5b1eee2eda6f4cde914e91de60bf8778a56f2e2c69c8b94a56b2f845ed8d39179136fe5f08b8d1b7e2d6a489c913040d4ace5e1843317314aae9558b8ca43348645b052b186562e6a957c23901fe356a956c0bb0081) (ReplayFast.packedGroup 6 0x2e1434f85bd1d4a3c0c52a40a5982a323c9248237014a18244268e23085618ac45b8603227e07d45f48c0d25122f6460d870b14d6099c637442b8a220d6c1ae842b26c1029664792492402185472c8bb315522bbc5978be9181a2fdc8ef8bc725121a7c2de8ea514ae295452d89c518ae24d44b08dd31dc602942f9832b06620ccc6d780ef09fa13fc5ce8c9918fe227c44d82f111fa22fc232900907ee06341f5828d10c1323e9d68c8f07920ecc9d94c8f822e323a288c0bd02fa03a211bcfdb182a2ecc6b0860919d6222c11b925b170908de6068ceb111613a48548d61108218242888be9066a21ec31692010d3e2aa45778b2f178e2f645a78b9d09a21c2c19583972732462c12c84c71126254c35e8c6f16520acc11b44c7838e33ec4bd89ef14ae31e424084c70d3a438c73083f707f20b542d588a6a31721ec9724c4b904a312c1ad451186b60624074801d2316044c560851118fe0bc404784649ab7356c2f953b1803e08826b0c62d1ac1496e5d9924917d22f1c944925aa72f2ed459d80cf1f6d35866068be917ee477c6bc8bd899d7045c9d88c151fb618b44228d610c122ecc9cb8ceb07862fa49248cfb169e2f1c14e8b8499d748045f48c0d173a2dac5ec8b4f19d648c29cbd249075a0edc71493971829358672c8c15276a49249008ef9075a0edc12f9391174a2e8c5cf8b390cbe35829dbc4d127314ed69008c15181a1a7c534537f97162e3c9bf8b92a763045c30e93b1077e0f249d9c3cb1c560b029d7c571275d4ec608b8844a75f15a4408539799d64e5a9d6c11719214eae3898b60a753220c5de4e158b7a13dc2d88e14a74f220c5df53a591062dc29d1cb7b0ec22dfa8fbd1f717c9045e4248116a743044c880539f979220b45b94dbb910236ea9cecbbd17522dec5ef8b4508720a729cdcf5516114e6682885d8a72f4e0c34f80af27222e8c5aa8ba124ae2ce4268868d104a3862714cba916f62ef471493959102350a9c9c881176d4e0e415882916e947ce4498c6c822f045c60a468587220e7c59b41179e5a47cc3028f2d27061cbc08b868524794e4680f8b6ea3e73cb49c1884d23e54e3e96385289f0f3e1c48d53839e5a4e0c3028685183e30345ec8bf7271b13dc82688f892e720dc4b9538b8f52307a9c4cbb317d22d3c5e38b8525df4a2414e41179e5a045c34292eea5c7023422d853f84aa41f208bcf2d27061cbc3428707109a4b8c4268c1b0d4e1a1460f87a91fb63cb49c1872f16d62f649c481170e0e0eb43048d93169e020c10c80492202044c51b920d0b62049c275853f178e4a248eb92d68a7f0eb425f883d0a7e14f48c38073082e4cf424f4127824e1ba29c4c84d0d0a47529c3c08322014e1663f8c99044a10c41be8c38a7071a149c0c84d25a5364e1d68d92a6a34ab45555293802a4d426b3c1f51acd1a164268684a27313dc4188049073e42cc4fd891f128626746d8826d1f6235342948557227148c626890d484c713441ad8359018607d4131507f83da010a65dc83109ee32ea342cf2d107a30543428f2d0e56388c39887071766306c5548aef165e3f6c5ec8c0d16d648ec30291df17ee4a4c27b891b0c16341425d8e03189e2d3c4a1899d01de205c52c804910f2149c80a8431202e133c64c8c3317091a1660a8f2d0e56480471187310e0e1a14924883117d2306c5ec8c0d251248ec242931114d60eb452b88931b3631bc6668bf703ea364e304915e8d0b3cb43958e230e621c1c5d98c1b17d22f6491d868523be44dc5fb468597d22f6460684d116d648043428b9d21aa262a342cb6b181a2f645f48fdb24020ecc3048b4f20fe1a145c2832524611a16268915f03ea31bc4fd8a03194a31c416b8d331dae08943428d9320f941fe1d980af22be07d463789fb194a31c483f8d32a1ab0124224839921a94dfe32f8d78a6fb2ea47818b7aa52b4a545d1537b8f662fc29bcc7b317a54dde3d98be2a6eb0afc16284a0a6e70e445c153718d52226a9b7c43305394db662e8a26a6d72edc5b88b2d16754da66078bc1172e38ec5b2536797e2430c5a45365838e2d229b1c21724d908de11b8910a6c30b140bf8072a6bf10cc861535d971a2db45828b36a6431564990535b84264afa9accbc307ea2e029abc59d0b3212fc04553558d4e4cda92ec3bb24b94d4e71d8c5120954cae0c88c80989b17243308c4c963f2c7c9958b0aa6a3005c00c89e094971da4525534fa6962f3a9a6c5ed15560d74106863ea68f2f1c5ce8bf7268e2d3a9a5cc0517be4be45f6534997562e945d091ef1a714d1e0e38010a68b305497c8be8a42f01b490b4981930229aa9a1c5bd1d333c0c74c5341942e30f299fc41709354b5e60f8bc725ae2eca99ec18103060d6a99dc88910ca12940e88004a67310c477f45d386461a7c10183911eea174c5045337864a243a99ac78d083a21922e9cd091a0e174c4db5333803603a2997c431087211245e2932f17354cc65d2832516ed4cbe54383af05b94cb65b78ea516e14cae04e8097162613dc29446b58bb6176406886b4a6530e8463c53278132026c2405003802a400a2bcc5790dd14c960fd8270a64708bc3df914ca643157435e531f807a00ec37741ef857607ba877c58121dd4c760778386a637461c1c2531997561ecc5d6531781be17b298acc171e8a1f9a989ca1b14b1)))) (q (q (q (ReplayFast.packedGroup 6 0x74a6d0cda110e150868288b04a83f1a7c3858262a217222c30e4403864616f445989cf13ae341c47a8402865f0f2c307432d938a24d42ec832f065a442a65bccb70bb9507693e8870a837117c0878c98994316f4650541980de01b43cc541780da0864541541589ee412aa09c72f2769446e387911aa8230c9c783540f88760c042404add8b622b72834c65f20d12b7663287ee8fc713dc56e419385a61f8c61381930d3550360e1869688e3295c51589ef08e21a6aa05c1bf0d3511c643b84710fdd416670390591f0129a64288a68a55f0e3c4a98c57087a39041ba92af0be5356e6ad8696a8130e5459454078e5e4242778c32b1de129a65348f2ca80b085c9b0940385120a14172825694d3212453450098d4a434444d88bb11f60fdc8048e62a803211c5d953ff9092223a9feca5718ae096a9fdcb57193a2e229fccb4517264fde4598d8d1ac14fd6112907ca7e71c3c48d53f1909a48ea9f7cbbd1a6a2d129f6c821183e37745ec53eb9b1a2bd29f4c80f27cf15ac40453e5909237aa9eec01500324f729f1c7a11aed4f8600a8019002e288a9efc3cd1ced4f7600b8a3c9e530e3c031834903fa3ca29edc7a117c54f664248bb2a7af212492453d587ea0c9469a89e916654d0e44287312685028641680a0a77f10dc92253a1905a034431d85dc98db1db41028c6c898f11a426348c18b7e23026adc8371ab5174e41685d28c37492430d4671906619c27a8c8371ea14e1600d93a09c6321f4718502390fe408a666c70b19991c36418870c993b1c449ea4413905a3272171c41305c544e638c91389183009c46044038726100a6adc0991ab526ee3dc89ba9e1720b478550b3906e42ca11bc82d046d1ad641686b4a4ff396493f4f87906e3e1a2e9c8390ba54d4e4189384a40b39649024eef8b7a3bba6eec8331bb94b5e1d393be9897206462550f790624b5a678d1c521ed06861cf81a08ce319c4678512b906644aa6bec8831af9376e4198dda9ea313fc7a842b790620ada991c83926a53b4604d8ed0922300a44884dfd906237f2075c87d01d53e0e31d8f829a5b20ac6964dd1866a37427c8c8331f2134d64168d3492e720a44b94ccd906e33326d3c8391b4d1c3638693229dc720a477153d5907248ca8d7c01f235d46e635391b8923720dc48d45ad8e2a16b2825c839209541be41a906e9a8b0f546a24a9784a22a5a7d3c82d1f4d3a064188e80a3d31e348f44e3b907238ea9e9c5bf23413cf641a8f3ca75b11a49d6533591124cd2877c54d21dd48461d38cd8925b166c90840078592001a26ac92d09a94f4604c809b09054f3e3bd86d29ab706fc3438d5aa79b19849e5c1bf0d2d08d611a86ea9f23197c74040a59092029271ece3d1f214b469688bb516e60a7459e53c9976a2dcc5848b3ca78f0fd40314fad9f5a2eba7cec4391bc23e7492253c5905a3c0a95ed2bd17294f0e2b28796a74b04dc88052eb978235dc5da4fad978610e48fb4e8998122e045a58bd50d1a2d9a6bbc7611aed3a0e4088593063d39be4408bb89b2722045b84caba74a2e0261ac4d1174129365c68b6d1f5a2cda45bccab02a5045e7448bda814b029408b83b307920efc242c38d24063054715884d173a2dac60d8bd90e264bac228cc511ee9045e052811707860eb44269249182a2f64242871316d505f68838be9149a2e1208bc8b714d1029653480a5022e2114304804d10f611449b08c351116213460a8c1f17b23f6c60d870f1cde4efc9c28d9327421804020821902fa1b4474184be9cdf39bc242417da44e136c20b807306b605f49e0c1890c554efe10b92bf251b125c1444f4d9e9a1c4c3878b669e9b2f543888b589cdf4d8410b8289050a0c4412b4c3588a229a40528117108a21ec304884d176630545e38b4f17b23f6c91d81c71bc2295c4a98e6f21a6364c61a8b6a9cdf30549da8b9d1c762daa61ac1f50e260e84024806488a329a408b884510f6182402691071e9a11a4445884d24fa2ecc60a8aef165e2fa45c28c1f169e2f647ed9311183616c43878dd108a230d48fd8225050e124c1c14c35a4fa313c6cd8a5914564bd487190310fde4ae43318e6e88a3305460d86a717660c945978aef15522e7494683931ca6295c52a87630eca251c6cd8faf08a227f47428c349e9b29a408b884510f61442534ce5914d2483460a8be917ee307c8ef85bd1e994ef610b92be9ab317246ac5361842242ea534c11726c2324453453b98ada1b42534d361022e441c534861d10f62ecc60a8be917ee2e148ef83250b7a4ee29ddc493050d4ee66d982f894d3213460a910718361a9c53453b5842e0f0c85d53b38d4e306a9d6cc8f072e2cd29b0cc1517d22fdc2de9249251232ec5ec48e791ce040a9afc21118c54d0e1e68844a4b72cfc21c918b96123d5468e5141875a21126b0c32b072e4d7a675c39f0969019e0fa8066991f0e3c1c98b3a949b307c5e38bb30a760fd46478b4f079a0ee45264c8f87ea0c941c681c7053a033c2198349173a341c1db897922822daa4c5c32b212e38ea11bcbf723be4d0a052d381182a0294647924924022ecc5f48c0d178e4a2411b8b8526220a741e68b4e846f0eb41e18b6b0e1a4b92052c237014a323c45bd2490a232ecc5f48bc725122e1414e898a846f305472c80a5191e49249008bb317d230345fb91df178e) (ReplayFast.packedGroup 6 0x1b62a6fc0192929537639488a8a9b72ee45e0883b21861a8484b45f7930a17daa6cca170ea51e263c4880aa9af1c7c37e52d9977e2f4488e8b62a5574aac7a551f9a5b247e27a5cbb716ea40dc59f425783da095a15dc1711e950a8615d82a0a9ab085c1e083589e630c1c3b287e88f4f1e9c79854d3849246aa716c03d007238b456954d18eca0c143f454c9a9922eb2a67c1c71679533626688a6a95352a45eb54cb97ce2f5c2688c0aa9932e8453f8ba8a1d7198487554c7a0662b72a62c3f71875530e3508e1ea9831c8462f54bf807238723e6c7290f9952f659993f716a552ee195883b1c3d52c66d785b11dce446c27a94b0a97316c42798d7b296352c434d54b7a11a2f92862cbdb17ca2f248628be0a5034a045bd523384221b5a2accb47166e48cc59945538ab2154c349547d98361a84606528197264a04a3e4b0d89fe2c32a5ac82507d152ce0278140841f083c36954b1837e3192a0acc0f17e22f4ca0a8b64a95f0f0486954ad97662f1c81b8b84a6db16c43a7936d0fcd50662ca8e210da2506411f54ab97ae3074a54c7151815529e6158018a1cb439424d54a5838a11f2a51c4bd0df952869b68c3ca93f143c37e5235854a48d2a4ec24922e1526e1cd8b32a84b50fc6f29424a9332efc59d8bb9176a2d5c74f8b88a92f4b745d550279a1216c481350499d3e13dc4108e508fc71c443f14e9f89ee20dc118839901f63a7c82547cd8f9a4122a4ac50f18bd524e6318f89043601c4270549184920edc6f38e68a91f2e845d7871b16a945be8b78aaaa91b1d7c368920aa9172ebc7638b98a91350c45e05487978e2dac5ec8d7d169d52165db8b5b17922f7c6be8b3ea8f351e45bd41d5a67a07526bbc6a11aed47fe5da8b5923fe2cf26a7c9531a9d0cbe1978844a907093400b459f88e636922cdc59b0b3e1bf2a40c2e905ca1bfaa3fc2eb05de1bfaa3ecbed17262bd45a2547b98122d2c5b38ceb17a9518ea318be4a8f32f7ca3493eea8ef2f543d18bd286a3317c1a88c5b0dfd51d617a87d2a8e71d3c9898870a8e330342ef84d117b111de72e91df17ee2f1c5ce84770be551be02180450e0130ae2848c2aa8db221c649546b97962f545928bd2a8bf4eb4a2f546996f60c8c5c954678e021bf417987d2a8cb1ca41238700a8c71e8c5f1545f887e3682834c65f20d14bae5db8bbd17821a849755069995a41a262fc7011bca1bf22ccc7290a1e317ca2f45958b32165437e54618dfe1674380545f8a1e010c3805379a6f22f42a2bc6a70ea114f629e8572a77708c46d04ecb86463b2a9d5c2310f52368267accf5179e4eac60245d3977e2d5c5b88bc10ba62e22967c2c7044148f607d8b3a94d3007c7c4448586b601cc160c181094908fe11f86d10aca01ca050c323014108fe36a82c70da10296534885102fa08fc445884923d6182424280a505823244383945e814b05f411f884914d2222c3048851014a19dc33a83b3030637aa242c17d047e222c8f5884910a23fec395896d090a211211fc84d047e1de642492d2847f21444268a69014a19dc33a865302fa2124906923d24061de496083c90e5e295c3048947009a50d45f4945903ea0a1411f9402a47b05f44248a6910a2029433b8675259e515c91e52cf87663afc39786090bfe013449892cf04c24eeaa2fd20117d230545d98b6b173a30345ec9231169d5176067834c83070c4c22c8182a8b7366c6d34779a4064834a1d877894732a745718b23114d288e54a8adb1636229a4fcc5710f3127d651e89db1446278451c89f528a227e2a2ccb85173a0c8c5c28b9d169e51261c98b2ca3d70f244458731108924467ed91ea82fb21440528653109251640be8c152492480c5768a5712a614465d98bc716d638ec5ce417da8b2480c0be85111092492419a8a6910a2029432982590e6218241e1804d280a4804576884d14ae388c4498d9b17b22fa460a8bb3178e2bbc91d8b9d181a5124a258ef10e160fdc7428910a8973054606869f289551662888a6910a2029433b867528af17fca1e53d7910202ba288ca6910a24f5c424851086cb0d945ef54559022201c17482cea8a744d4439545186461a32160cbe9169e0b045c28c0d16d62f64a27c82519d5513608a8c3ea89330545a78bc7173a306c0e383972891512e3858c6ea89310fc4c05447819e04ca972c697203f071c5a7417d90a2407c0be9271287621249725445977a2e4c71d8b60a58b0dd479e92c482fb21245348851203e18240269381111e50d40be8e76a8832edc59f8397171950d639783c328094b469688ba0a70f50d45e0501fa882212442880a50ca629a430485ff109a4b4c80f83ad270d5106424888f28724e02a1ed44118fd407e938943d176e2dc4416901ea87b49c47d6943d17c22f8c59f908d038e50aaa1ed27d287649c4a1e883125ea296452e8df11162510c05793c9105a44745a85443974244745aa544186a23262a1fc26122e1407e5cf901f177d50f69618b4716fa0a745d5543b9e9a30445b1871b17a150e61db8e76a86f10c45355435a6ca3d1434d5433977e37f45e05431982e2f4c5a48d7d16c90df61be87cea85f0e3c1ca8b50a5d72f0c9758bbc9a9f0e3c6a7542d97262e5c3b08b98a8571a6c6888e80a853033c87d5427842a1b4aa12c2e9050d508e0208043070d060e251849d0306)) (q (ReplayFast.packedGroup 6 0x492408592010bc618245a78b6b178e2e745f48c0d1592071c41a8bd90396012438c85270a5604cc275867f0ba2373e7d5947d1de11626230897b14ae2e745f48b4f16d62f1c21a8aef15522cbc0ea88351d520fdc2c4901c8bc7373c428810b109654143928c91249248042fe8ec9178e178c5f68bdb171e3bac6604dc59f3e295a2f1c7251922373c4288ec9109649242f18bc71cba2e7450a8b4f14b6374c52b8c57138a541408592010bfa0f1402785f50d2e03bc0dc8141018651c45f445e39b9e214442595050e4a32442fe8ec9178e492472e81c70d2e27ac6528dc50bc62e3a6e2d2491b8a2e726e7cde51b9d41465f6882917b539c6275915a9bcb17f44248cee9b9f042c3928c910c1e0f1402b8d6f10f62fdc72e920108c2197c68e8a5718ae17cc2758fab173a51f47788bb29a7b197c68e8c9507b5343e350905099f719a41ed411d8a1e45ac048811c8bfb373ca758bda88c333ec94e424d958a2faa0e5cbd909a230320dbc4d11a790576074818910c9046e5c8843f1775042e08d94d70e4a042c9b083ad003e08446b681b70f0a1e7c3c383c5071a504c64892491cba05740619249173a426c8ef8bf7268e35d447541b78c0a318a0aec35f0852547c1f984608237046c392810b0422504c126801f1922318c302916b0a1e04763e391828237042c392884126c1042e392811b1a1e04741d69491021622847c6850b09721424128860f009e1b44a6f81cb0f29042e0db811b0fea042a08ec11b02ba142c08d815d097204720aec72529ae54a42fe411d836e1c9408d8d0f0c1e00746488de30da21e543fa80e11f1a094c046811d02b9373ea758e709a1f06dc08d8725282e2c4426e80730da2039442085ed000e0d6a0dbc11b0e4a32448a088a9108a015c68985fd09d612e428486d50da20d543c28795036e17b490b8d270c5a1bec8c1879f24923974764886f14ae296c62b8dd3115617cc2fc85c5158922ae5a08dab177106de08d87251152450468980570c1d046e3929413036e046c8a085fd22d6143c37d825328c11beea408d0e8bfb435ca6b446194ba075e45881d5969e2dac5e39329176505761e281d52965046e0db872528de504c08d808f011a05740eb810f04a622aa0aec11b011a023c44281b70e4a51bca0994170f2a01cc36885610a1e3eac380825328360574429411b836e1c94a379413282e32440ac846102361e5436892411c9a150e04882ce88c31bfca3087c900290566a6b87c72981046e392946f01b601bc44281b728261bec23083ad078a094c08d809128fe03040ab81590a86214c3b9875c88c3036c037888528261c94a0b8c9106b642fc0bf90a90a1e24b404885950c560b3c42987731c9906de392946f191206dc2308c5f002a3794a4085fd0f2a036c9f488410c020d6c0bf80c08bfb349c40544618e4a3224a0994171922023408882cf1b9e075c693917e836f1c94a378c910dfe1c043cf87c922f6044463f81d70f2a1b440db84c108c1075e0aa9254836f1c943688c890c12504ca0b8c911a4e515444281110c0a21042fe84e100de075c0db815b0855118608886090862118430281af1096214406092492a0a2e740618081906a21c452b8a5b138a374c2ed8bb717ba2cfc0e380809b9f044437d82532a5a46c2085c7c30e4a1b4495087c90f8e4244a0b84b909b60064380804f00e6094c1d6933d0216373c68d81152a5b06d464c410b821654b20e5c10b039654b60708140aa5717a49304dcf9b9e183a0aec10f02ba3264060873901b615b403955299c6e1fd484855278dfe202ca408252aa4b4e2c437458793122644463805f0b0e4ae2a91ccc1087e353e6a78a56aa4319645c852c5a58a20d4a8e52c59c564b12a8fce61253a21c2962d2c52a3b2db459b8b8916122e1aa8dc5b10ec21f9a951d2a300e554664258464aa2f20ac1a455159eaa40daa89c0fb107642b2505c76b141554464ce8c9b22b1543e10c8072aa1b2214a738e8310ca211415f8279092a0b3aa85c01f2a1307b47a0540d8da220f4432537189d622822d3c0f701e6169c2948fcf89e213d461445a78fc2169c375937110c12416319940c832316c481a869b032232040e4890518761db417d87f0887743ac07f889b10c210ec11682fd1f9e05c445f4ed59daa2f9aa83cbdf0c5e2fe2a82cc030c5e2fa2a81cb7b17f216fc3178e10aa0330dc20088baa9ff1ca442254fb983e53ec7a154fd8e525242a7dc5ef29f632bca7a54fb94aa273c2e28655106653f4a7d920d10e610c464c80ef0be953f61dc8bd522b2304485680ef19cd53ee35083b90b8a1acc67c94fd08364794a7d8be4a9fb1acc67c883314aa1a8439d83b90b8a19545e192711d4a21bc5d7860b28c61054a7dcbd529f320a413154f790962ebaa7ac6150c162f545f284d1105218bc8da54f389a220a46848caf1f8a15166b385de8a0716542a2400980b2266c2de8f810be638740048502a9e3211c61054ef850e0a1418a8220a9db3484612845b18b51926428884b0c9153ae2df85bd17d553a61238311050d39a673482491bcd10d617e84351db9539e32e809105d2349c403465d8b26349c40844f98476245c48e889700fe171c32e84f90be5263633a85fd28cd154e2a9898ca9cb0e5c5a654e384321b4aa70c723212128be00c8015002e28ba36cc4c10e0e) (ReplayFast.packedGroup 6 0x477c15e451b857a35bc42885038cb2300a15ecd6f02be2fa415e810b1ade057c392884510f6010c6489201178e30345fb8609169e2f640e581c70d2e27bc4f589c5194a1aec2ec8ea50b7e2ecc215c85118050af60858d6f02be4804392884510f6010c64885ef178e2fa46068cef17b2072c4198d511382271c6578ca51936260c62489ed1d4a0f6c3498bb309d6146c4288fab180651f460d886f0c421cfc35e415f82be18143058725108a21ec6b78c910c362fda0afc50302bd07be41987ac82bf1c94648810b008635bc422887b0c1618140af81ef1d9210ac5f68bb916ba3d1c5e588ab074201240e38719057910ae3928c911ade2f1c3928c910216010c6b7884510f6182c302815f03de3b24972883313de27ac4778c57194a21cc218907d1932093c0778aab1476030c71c42bd93de23bc0328d67026507be5e38acd1dd5057e3058725108a21ec6b7810b192207bc0af879f0f8e1f24215801f057a006230dcb4f178e3e7c5ce42bd955e181455580c30bce214415e84611cba1ce4438442b8c0a2abca378f41049e542c6ba415f955e18140af86ff0dfa41fc496850f06b2023c1ae88511132179c315415f8c0a007c37e86ff09721424215867d155e4d342f3885102be18aa215caaf0c0a023412982bd0bce4d320f7c6050e4a07bca518595293d07be085860b0e4a35bc648879f1ae24d3406188510c35010e0858725192218b46e783ad1ade10ac305860515aa2abc620808f03de214442682bd00861e7c30d8e210d05186e302923f0c35010e37f86fd049e12f4021461b8c361ce652b88ef067b2d3c5b58bc71b0e2f6215ed2df0e7232620f7cdcf075a042c2158ad5155e310439286050c1635bc6488ec917ee36246f3845f049e010c55580e510a63eac3e18777097a1d740f7833d057a0d626c4c833228221ec1d6907d1932093c0778aab018636244758ca5193621bc74685f89b132d3c5b58d89178d38e65a18bbb16be36261d08d889883373c1d6810b08562b5455787250c0a182c08c943d070e1f1c12780430a121bf256acdcf0a071c94a48442b9b9e0eb46b78725021610aca488ad5026e140a56ac609075a0d74a858aaa8a0718245fb9201228221ec1d683871932093c2188aab01862fa467781cb1a3a31042ef442b9b9e0eb46b7950510a21c940858c911cd210ac56a85ff0cee2a5c1c3442b8e4a18b46e783ad1ade54144288c91085639a4085862b109a165471c8387049e45bc00e850300e24b8271cc3ad02161c9456c9483049e06c483e4ad9955602ec8b74ad5875a2b64721907d1932093c9a8801d15a9373e13383c31ade1c946e78605173a54144288bb3065632442308609009a38dc43d8b2f15522bbc5a78bc717d20e5c0e386390c7620d471c88711d521e7c7fb822506e6254c7f982f89c732f1c52b8a5d12a622c471c8e7f09013fce4bd8a5718f221c41fb929a9b9f099c71b887b078635bc392810b192239747f9860b240254144288bb3173a33bc23b91df09d6373a7f9c267078635bc5ce87251922099c1e18d6f1c6e21ec5fb8b4f178e3e7e8ef835319813bae5a78b6b178e2e746018bd917ee071ca89804901f6416a73dcca51ac50d4e52b895318ae39ea133c725192218b413383530c1618147758d749d27295c4a98f3c9cf73a4c6544d75a4922d3c5b58bc7173a477c5fb8bd92136071c1cb804901f635d473d4eeb84ce181472e860b0e4a324431683532492042c775801f21b20874275850900e20b1c18f95270f3e2d3c5e38b9d17ee0e5c834843f104a456a775cf41188e07b415f82c71c9a43622c4cb9116862eec08d83970b11379625c90d886a7042c3928c911ade22142f1842106a6217400794550ace17b22f1c88510ca1e34002878b01ca17b42e184e3803e138a2c4cbcd17222fac5a18bbb16be2b1402488811aea071c73d42678c5a042c3928c910bc6162430488491ade221442588472a0e0e34644826710ca0fcc21094550b4615ac3178b4317762e9c5af8bcd18f21c648644dc593423b5a2b5cbb7171a2cfc5d1914b17b9099e230875f000a15ac0b286fb23061e7c1338bb715122c3c5679393171a2d6c5d18bdd17c64f746178835065618c4350818d14b251cc6d08f0d0a62447a133c8290c5e2e445dd8ba716be2f345fe88810e3213445748267185d2b262f185891ade0e34085884b10921c943048c911b8a2cec5de8b8916ae2edc5dd8b9f176a20a441a85bf0656134456493991f561a845e04dc59bca2cdc59f8b4516862cf46b188290b7e37126f2c1c71bca4e4c5c685d117b9379644084c788c2379456b8a9117222fe458b8ba716be2f3441a88290656131c38c84d1138a254c4d085d91d8e3e547e08ed711ee08b47f94de5838e379441485d1172537962df81c70cb21a5c4f789eb138a32942ec8d6325fa13445c545898e4a178c3048c9124921624658d5050cfd2b262758bb500921c642688cb08cff2d3c5e38b9d1806071c2e8c6591bae358a2c4c7251922492408585e30c1221442c4884d0ba22d3c5978aa915de2dac5e38b9d17662b2441a84c717b11746900895313422cbc5548aef169e2dac5e38b9d17d230345d9947d072e3e5441a832b126a3cd47e088f7045a309c5ec81cb0b4a012438c852a8b131c9464888512492178c3048bb30b1223bc4d087251922))) (q (q (ReplayFast.packedGroup 6 0x1f541c689d50c1239249f08017003200543028a3d1316008445a80a5227a075a4ecc84304c2182400a8017003218141e483bf292627d24eac017003200544c58c7c84c3005c00a80191316008443e801700320054a1186091c92005c00c80150c0a28f461f826118fe4044067898b00424f842d8897501260ecc1db87d52006071c18480490e3633fc47888ef1be2322c4bd89ef1af644742948a5322ae1a6c52482b505be100483d498ba7c2262c3028a3f13aa392462087d51aea40a400c8017002a28dc4248b190b8a19a49fb90fe93ab182c4c5c0170032005451e89d50e4a029458c85bf15aa278445a869f1aea40a441c8731200620a462087d5146e212c4c589d893ab359c4ea4cc98b7e33224eac9d51bd638dc8084deb9bd62c6400c8017002a2b544f08a3d09a220a44d588b50d3e35d481488390b7e0c8c72fc62f273137ae00b8019002a011413087010149275600c8017002a35d40228deb13aa43640524deb8032005c00a8ad513c228f441484d118821f546ba90291b0f16fc3178cc98bb239ec4e04ad5803231043958ad520224ed46f5872b110a1e1436884e10ace01c4a2a4ad5802e006400a872b18820cd456a862d146e22143c2884b10ca391427086d095ab005c00c8015147a01140ac80a5163216fc6ba9029116a20e43958a370f0a2b544168323228a4e6265bd1031bd531061308019002e005401f8cb1188240443ed8dea99631cc46644c41866a35d48148835002e00646208d8710a22c646588a3f0cd232dc51f93e1002e006400a8a3d0b7e20b46ba902906460114268862f273235e435088b5145e38f63928faa99634f8400b8019002a361c51e8c4110a22c642df9003066a32c44f08ceb0c123922658c017003232c26e7c23107220c8c07d90491b1336346c04d87a7c2182c7248015002e00643028a3f200635d481480450cbe43e445a872521b131066ba9029002e006400a89d908923104302860b147e392457a80fb12ae261451d93e513a9310600b8019002a276462080170032005451e882d1aea40a4224900307220c8c19a8835111622d4052823116320dcc2df89511e061a7c3539293145e1cac3b986d320d619726bac019002e00546ba83b3284535d600a8017003230fc1308a372a320e2a6b3c8851bd532de9498cb18e56524a620c0170032005402282610e4a1c0256ac6a7108e28ba4d5c019002a005ca37499b9342315c80a88d5185126561e1815e925b0f7c21f847d09020abca0785b10d3638f434e48e9a49232c237dc84f1835095e12b82888c372fdc924861a86df21ec0a241478df652043e493e6828b2dcc5da8b3d25a221445e6812b8b7e18bc32c8e10820f01242d8862f0b7e3694310906313de27c4297853111de26846f8836f132a266c474892d1876070c0a380cd028a04cc0958399020d24b63b28e04825318bc2df860929ba1f6467c86db0bde04a454a8b1b179e2d145b085b110fa19640248da513de27b44f889eb138a26844da8df1194a3b5c2948621099a130c2bf8505132a26ac29b80eb19aa1d944098c3b019a1772094c62f105216fc49687d919f218bc41485bf0c122cf45428acb16b221f432c8ad50d2e1a4c48281bd038e16bc2d48bb5077e04a45c58d0b0862461465b8a57138a17740618c40996f21f4414887310ea206c3cf87b10fba35740b38aab0402030c65b86be9a170efc83e8ccf15b3093c56c4129838e2ed40dc865910fa2b2c5858a85106a04a452a8ae110e62e842188e7c825320d41cc81bd0cb221f431788290b7e32bc2ec85dd0996031c094802d1182295c2f8827104da0c1417f8efa95ab196443e8acb161618bc41485bf13de27b44f589f7138a17c465288b10bb2177477184cb01860334063802d15aa2ed46208b8b106a2306460886e988348445ec4ad590fa0c241d08cc122ae09a45c58ac988624fd2496c4d10bb232bc4f6887d11ef19646d2489982be010c1d68ac890db134438c85b11a1629fa3d6c5b10e2e35f476b89a7134222c4515915710da4472370c3c30e5221140af8605179a2ffc5ee8f9910f64c12091c4390e2a1b84871903118ca231c45d83f70eda048c23f477791421ce684787008dcf309428582490e465184a698fd128de395c72f944c8cfb14c43da874e867b0cf432c85359ede296a28dc62f0c0a2e3219ecb95240621f43d48dac857b54443f141d786121c3c2d88049038e1a744f789f10be226846f88a010a521b9c88d41d5904237720afcd6f057a140c33e884d0e4a32440218d6f108a21ec0af810b2402146c15e8609009a2fa43ec86650cc62f1c6068b4f17b2072ca3e8c1b25122ecc0e38535067a07544e5873903ad07565d99289178e2bbc59786bb1f6e17646f081d5104a29546138961052e0f9a39cc9c1139632944588c2f08fe1ce45ce433d97660fcc1ad80c30bb627044e58ca511ea30bc19e8e69173914d65e38b4f038e2ecc9448bd915de2aa459786630cca21a43dd90f5184e24f40ea89230bb616ac4e389cb189223d4458833d04b214d423f85c187f2531229ac30d05620ab436241d585722f1c5a781c717664a245778aa9165e185406180c7019a054c29a85d92732272c19588b106b62e741f98e6903a914d64d588250b8223dc14c83ef12ce374c34e85ab187614d41fb8fdc8e7309247ac467d9ade) (ReplayFast.packedGroup 6 0x137c039479d8f462d22370cbb10b87212c61042c7858e087223ac59b18bd06164278185109a1ca466f887b026a022423a877d00e2478439485c32922030c5f492012a0a300c2df85dd138232945d98b9d0cb22b8223ac185026a0eec1ac8aa3058e1e720c2c185026a022420c8aa7109a1ca466f848b22fa102443d8475122627cc32c86e093e719645fc4913983e2f646068c0304c22fa223ac5fd1d922d3c5fb8b9d251e37ca0c2c1350112061455389130e52337c304887b109a48045f48bf7183e2f6460684751805244e09a8c208f033ed454a418580de01b420c80e1237a1e7209ac781030a211c09a418588360eec18d8889000a09dc0c2933a826b215409a4797a3361bf49ab9466826b0eec3c0841b0f2e09248bc917d24224afc09a8de704f612923cbc0890ae2244c391817b241e0eec3c0841b19b20d6406180d9058e08240438797278615bc42484bf09d6466c7648ed517ea32845f349139226106c7fa491388360eec4258c5a8f03106c04483bb10aa27cc66c835901b602ec3c080052322212c4898c5b98b631cc24e831104e61f4e37f94610fa531ce0d4922d06a1316e252849f04e6426437f49f388360eec1ad8855083602240748181108e316c13b872313e5316e20d83bb108e0d6c86980e913e64cf413b4913909215c4907821708360eec12c870704f61274218817b066a2cac5528c0b173630646008be717622f5c350832b122531063178b90963306d471245718e5230fa044c3bb011615bc2b28571262e022420d83590412021c25f919b1632473c61fc88719bd2c661dd841b21461ca430849f58b8a27d222bc72706360a02044c08908ae038c1ab804d18420eec394928d19bd02261dd835b06b2037c104808716321ca46104087810e022258cc3bb06b208241ad80df2146022c2b78de30aca12fc275919b16321e4c6108cdf292221ec427884d1d9239745fb8c3f0b8a17cc62b8a57251e21ca61fcac517222e9c22481ee96330eec0af861081170eec76184172545022604580890029115e1dd835b24ba001c2b785ec8817102c22b84a084af1cc43059115009a095c1434ad58f921f1c00a4a478cd2300a364d0170d92309a3a9c833219e296c6e986691e26171452a89b51f9a285c4b087a30656112408080ff07de291c31886190eae1d4c35686af0eca3bda523c6210d2e364429981c90eca240c8068750947f2e941958b8e947b0eac7bf4a3797721714a6d49258f0a2492517c1ed04a5244e2df8a4704c6134448689350ece1da41f993991892258c1f3863718de07744894a019486325451d49f58cd232b452149e5a9a61b9c1248c2518b606c41c349e1906e3a8a4edc3b70e5e39a24ecc0390076360455f42df90de0b7c43949d5877a106c24f49ab878e338a4c5cb8b171a0cf60528b910b6221f4317833c92eb19a489b49198cd236d2483cb8f1cba298a45ac71b1332322c5008c850a4d017636986d104ea17942b6805c90ef0cd40d983f5068e21dc9ea930090ef4fbc5ef47dba7b62f923eacbed177a4fe45d4467b9052507a31ec4d1167916b61d6835a81032fec5f08b9524fa18bc04045a7968e30444af8bd08b3320a423ac5b11ddd0986414862f03af36942398e2e83ab26e44838ed6806b071c34e4021979e1d845e940199d1e2f7a00bc62f0b7e32d200ad0010032005c00a898b004221f401a4193846221c46d08a571046516a0c8c3250b8a053c07a80c520e602e44a54093864a11d2022c833147619a47af403f8b8a19a46ee4035a7c200fc51f8017002a00644c58021006a22d4387865f0f5241340ea891a806b005c00a8019007e00d42cc89da806b06440248017002a00644c58021008a53044f087150b6200fc51f8975012600d432f867b03ae064c76b84cf1232296452d8df11ba64ae43f790350d360bfc63941939066197c38a85b1133a322c4d08ca513e228ac43b90352572279c3f787e71876064a0ebc671133a40520c8c017003200544c58021008a53044f087150b6200fc51f89750126197c33d819100f619c427989eb144e26742d6903507be447495c8ef4832300fc51f865f002e006400a81d7008a530401f8a3f13160084419867b10de005c00a8019131600844f087150b6200fc51f8975012600d452b8a5914b6315c6f88dd3223a4ae44f390350d2606444528a3b13ca18f20ebc017002a00644c58021008a53044f087150b6200fc51f8975012600d42de84d10cbe20cc33d8ddb10de295c52c8a5b138a268462b8df11ba63b8c76b825b223a064201fc017002a006402286050c1209844ec803f03ae5304394916f13e9075e01f89d5002e005400c898b00424f843028a3d116a075c4ed872f13c21a7c9f190f3145d075e00b8019002a181451e80a5163218bc2df8261205222d441c803f0e0e27543048e4927c2262c0108975012600d4024839903ae08c43ea8a370fb6404419180cf27a632d487d89c1138e07e46388c311332322c1b9826f0966169a01fc9d913aa098481486091c924f8400b8019002a181451e898b004226ac45a80a5163218bc01f90030732075c65b87d4807f005c00c801513b2262c01f8cb7287d27664ea8017002a00644c5802127c216c43048e490c0a28f4421884113b21f540e389ab014a2b5458c89db0c5e22a434e901113de27149e94ad593b2)) (q (ReplayFast.packedGroup 6 0x13d427882251c0218242428b3f16ea01241cf80c51312052c468d31d118b0e7c098812f037a4bca0a5c8ed11e2285c64590851d55031640c8817118e30dc0de80f1018a052c09888c511d512ce5f3819d04722f840528bdd17ca3b2c3ed87cf211a07e442287350d662f245ad871117c62a245878acf102a204c5048a0f1422258450b88f305ae26143338959210a45645ed8609167e012476b812721263aac25489891322263c470882f073e327425988d1025e04c40628343037a350413648d186c62a24587881901de23446918ba307d20ff41fd805e896712cc8038058993b2d6c5f08b0f159e20644098b8d1b7e311407b84b3118d07e65e48b5b0e223b2c5f18a89159e206440a8813071a0f2c1df83b3167e4e0c5ba8b8d1c0201240938c9d09e228245078a11142e0b5c3338959210a09b41bb8eab03f203cc78047cf97ce06745f28bb710fe08e45ad8be10e223b2c3ed80a517ba2f8c409865919aa29646f8911d1791067611c80a517ba2f847658be31032067443d88851116441c9009377176e541439586591d02295c52d89531ba60b4c1d693610d2e44040e380ef167e01143048bda85a72d6c5c68e012811067611c80a517ba2f847658be31f3218240ce86590f9e313c52c8e8105a64e4c7fd83b303664e148af81ed22dd1f3e7cc80a517ba0674665865904722d6c5e48609167e01245f087131d962f8c5448b0f0f9e34cc27a84f1044a0b4c52b8a5d11de22c48018bb727260e840e38131026603bc0548c7f1a82212c5ba8f5b1745400e6658ffb0c3a0ecc0d993852422106c8ca917310ca14e4800c80109490b4e765937717c6204c43c8e8108624e4c83e8ffb0365067611c8b5b17c22f243898ecb17c62e347ba823916b63e643048b3f171a0e645f08e011792012438987d9159e20644098a0f14220b5c3338959212609bc1368c4506ee0b4c156819d16523b427ccc8151d962f8c0528bdd17b608e45ad8be117921c4c40b84f71231332e88392010e56450211cc239240206cc6658731110a22a2665c239199537d643e8be499972f845ef8be50e123b2c00c887d1d962f843ed8be5014a2f745f18813296e19646fa4239847250e47358bb71d962f847cc87db17ca08e4a1c887b014a2f745f186592002400c6fe82251fe62f6c02280ef19953fce0528bdd17c21824a5b8ff3167d400e387939ea0030edc7eec72f21a53e6611c9439076e1cbc44290d3220d08e67cc91071d962f8c5e48fdd04723fd47fbc8871d7d3fd65db8be1167e02945ee94b724ca3fce0e38659285508e65f08f9917923f745c68b75167e0e4c0528bdd1d962f8c5448b0f159e206440991eb27262edc9bb8659038e517c21f9523285608e44c080f70b4a16ac1ff8401114d3f767cc9107171a2f843048bdb09ee1cbc1e6860917b63b2c40b88131cee440c9a1887b176e1f6c8344f998e5e0f0ca028217009a3e647cfc13d06c13e665f4800f0f1e501a7c1d50f06b13dee32f80ef03dd3dbe1e291629e6f1dcc79b4f658e5e0134a02431d894a0b9c18e4f5f8caa4fda7acd11d14a237824a2c94500693bee0fa80649dd72054409891b1b3a298a765c84717d108fe390823e9d6f206440b83e90c4e3a3e4c389669cff204c40a94728bef17dc49b4e7d876a4672724c01f1e81035e09881330152035a534d4610e023d049208a688def007c00d907f0dee1b4a197c721065d38960d481a707151eae44788448af31c243d585790fcd132644b84c9187537ce19590971d8d1f2e3e58eb6925f3b2c66048f9811e024423241d586121c6c4ff875f03a9134e7b2915885531a7c26584d30056366c2df88311cda1ea447c8935263e21bc0f18a5514b226d450b8df120c6188481e80b70afe226c49789ad0a6e1d847458c611a5e0aa26f5c1d71bd630247a78bce83af301441481d69bd7204c6f54c978bde39642fa927d192d37ae41881d686df21ec65789ed1b4a0dba0ebcc1117a2075c6024da997aa38bc6044d6797d636a45e58d111acd37063d48a629b53358c5dc49afa79a1a4c0a88577135d3326191882d107622046b18cc91f06548c52b8a551e16132c07f8c5709a236a26dac5bf1c2136465ea8883176935d69388d7b1aea05126bdcb452a062ef26bacd75170209845bc4d7589a235ec6ba8bbb04c22f0a6bdcb4b03ae2d0a6bac0cf038e42f42ed4d6797e6429c5dc4ce3960a32bc4f68e1124f532b659a8b4b16762d0c59e882d110616fc6d28dd3108e32b265bcbc917ba2f6c2fe90e11b8234e2656cb37168e32b45a44c73905a2efc5c48bc110721a9c6394cb59732304460b8cad864620e48844035910600d2642cb81166a32ac5b8803516e531f64168323191e2c149d0905d16762d0c59e8b4b168e2d245798ab30cb6220c41c870f1faa28a4a6340358b6200d2639c3232841316e5b992f916ed037606e80868eb70c8ca244565aa4a30522a3c6d10ebe0eb49b082170a7e44048a0887b0232021c3028601014a12fc42a852d0eb615942a3809104aa0e0c2188c15106248ec60d86a728e514fe1d69101011a06c429f44858c12210c30280830e42029441e938522be4b8c880808704321b3430084bf0a72121483e9167094514e699e81d2890b11548c384590a8214e48b68853001e1212354c6a91ef52a8e8b8808d2849244e36986d10432) (ReplayFast.packedGroup 6 0x175602c805d183a01945ea8b4b105a2e041c683bf07862d9c0248bc3038e307c4258baf102649c41178ea50baa295c33fc8ef0265168e117862f1e7508be9388bc3226a3a92032c05d00b2307c4168b81183a212c5d788291812205c409806510f6221c5e18ea514ae315c117860917e617d42f980ef064313ac3048bf3078a4d84443884b23a2228438080c505e60c844239467011e119464c877729c2085c14488631f3d08be3908c1117aa4be43048bf280cb0164416805d170230741e28c1f10962ebc5938aa11052302440b881510262124423860917fe305c5f98bd50c5e39dc02b8b670e0e1c8460891d125f244dc4e789d30f6a26d462790630c421bbc0a6814f0a66350202ec05d00b220a40d9920118162124a83884b110a38dc032860913e62d141178c91077e106c1de886506b60d640c491730c96006c038821c877b106c002880105820d6a117c813177a4a2c440945280cb01644148c0b240222140d98e3716c22f3c424950710962ea45fc8b1b15b62a544168817102a204c828860f1e22047c1e2805702be1c1c602934b226e13dc4e789d3195e26d462790630c423f34377814d029e160c11788c71a82235c25580d30bb5017602e91071842042c60a80a50e562f641de887b1116541428185a328260eb49b08bc7182a2dac38990bb03ea4404077867f17ee18245a781c700920e8403292fa8cff205c40a84f7197637ec85045a3978e308440b8b9d0cfe10fc3048cbb17ed0ef68838c21021602943958ccb00ae25b4474405d877a01644168b8310921cac4428785273e168c36986d1108a344c2b68d1f00ba007c10d806d0c95344e68988850e561e14369884b10ca3914a864d13910a1cac42287850da21874646832f0cba344c24a8d1f10c9168e4168b7d17062214395884716fe1e1442586d3108a3e145b785a31ade2d4413c865c9adf20b45c1872b110a1e1436982590cba230ea7382bf059d168e422838d1032204c30e91eb16da2d442248231188a1c4c62891fa877b1e1402c8815108e2124425892512de2da460c8c011762168c383871f18262f5c3d9897517ea35bc461841b10ca33743098707102a204c1de835906b6086410886cd01b246cc0438563097e13ac3748c4f14b221e421884491efe2e6a461cc1317ae01645e2884718321ecc4248c01102a25d45fa884b1762204c66e93071daa230a6b7c05912de211c60c87b31092300440a897517ea212c5d8892516d2204c43d888919ba3b545e288c39d4a37f44618a5b044a1e0c6e98dab1699168e02c884b12de2ec44248c01108e30644928b6915d62a9459587851032205c40a88130da607d42d1887b1112337476a8bc51d4a10e452a8961136a18848318d2f1f9a14bc2998531029a0f9c1fb88d39dee22ec7bc88d28b471e1436982110da2505c425896f1762211c60c892516d2206440985a30836219466e856d00e60624908835b17360e342248d6f18261ecc9278c449adf379468f45a390962ec44248813178a515421c8cdd260e3b542d1853510e525be492878512da221439594170cba539c16748c3978a20645cd8231072a2ca44a98a571ac6404a203cc3b202e230c4b78819080e0fa40a68c9c9a1720543b282950ea1327640c88bb11863cbc463896f052e101c1f3498f908e4dda3e7c0e107560d6a3c8c0db010d03163c894e280b32f9c062805917ca1f3c883810b24011f3e5f380c500b22f9439288851ade1f3c8f58c9103661e1436886d30cba0c6424a821b10ca007c68f47db89d646623e7c0c500b22f945f38d6f110a1c943e781b30f0a1974a7386d3057e09e416747cf97ce031402c8be5110a38dc44c42399f121ddca4985092481045e1128a6880b3045c5db80c517ce3b2c5f187a310fe08e452c8df100b21c843948bdf003239945ad405997ce2fa402c823914b6374c08b8bb70c122cfc5e481c710fe16c434d865910922f72259c71b223901665ed865f018a01640d98b750472296c6e98a591be2295c62b8953022e2edc43f8ecb17c61e8c5448b0f159e205c4098bc9211a376c81a85f30d3613ac0df8701298e089438d8b5b184a3ad45c6405997b62fa411c8a5b1ba629646f88a55142e045c5db887f1d962f8c3d180c515122c3c5678817102a0cd44258ba30cbe2f248468ddb206a1a6c0df94c70e2a1c6c5ef893b16b60164a7082970ebe1d4211cc117176e21fc7658be30f46204c6f08cd5174621440cec65917b9045e7658be3033a2f6c5928be7018a08e43908117079639d208bca5718ae2f9c06282390e4206745ed84b3220e221c424861d17ba2e3408b8a3a89672f9c06282390e420efc73a4239833a2f6c5f38ecb17c6031490081b3003215c45ad8bc903f32c9452880ea833b2f9c7658be30fb21e8c0628813033a48040d98019109618242b88ba316b62f248468cf910fa03ac7298a27171a32947588d0a833b2fa45f380c50e4221f43598ecb17c61e8c5448b0f159e206440988871092440c64986090c3a2f741c68b5b1792423459f8b8d0cb21c6c66a8a5714aa296452d89531342285c6f885231ba63f0476b90850f4e24142c384a909ad052e0778044818b2f9c3e78e6b17ce2f840528bdd047206745f28ecb0fb61f3c84681f917922d6c3888be315122c3c5678813108a1cd435984b31b6e30e48dc8e0b218a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec1cc88b31b1a3cf22d1d3fd164915661e5910285f3186c447914081c313ac62840bb81f60112040d4130176183c040805917b201742ac887b01762fdc40b80e11bb62dac57787d91026047c44791df08d20be41aac5b10e362c9452b8a5914b6315c6f88dd31f021e9c34d9035265503862ac887b06aa02045ec80bb17ee0384365805d102e204c60195050caa05cc4f789eb18ae32942f990ad09d603bc3bb8c990862190a2acc05901022dac1aa8bd901762fdc07086cb00ba205c8a0884500ae337c5ce8777071a2d3c5e384eb01f6394402489d313ae22d447a85a286ab020405d8bf701c22f6440c8815182a0d548a08b9d00ae2d3c0268e9f286a2daa1aac0a51806305402e887b007d031632a90c0817702045ec80c5017602045ec80e10c120134365805d0fb2204c1618b6b0e36176c428853b0f560eb41aa42c38786085ca708289058615622edc08101760384304805d0fb21eac1d688e8817702045ec860900ba1f64409920d017630542ed95050a0636944f789eb13423294437879f114234342758217234a1c6c5b545db81022f6402e941316d61c6c07083bf10a202045ec80bb182a01742d887d9241a18245a786cb102609641aa90bb109a086460d87a30bb621c42188c9915820e0c08a8797010e459c29c84db267d176e3ec8a5714b226846f88ed70fce1304a46435584b218243ec8777251e13ac8d1899d109a32948868c1a81771b6c05d40e181022f6439080c5982a02ee052805d0fb2204ca82920d0a063d3a040c0e10102182405d408181c201743ec8609009a30fc04083ad018a085c95f84210ab1031606280a50102450443d83ad01c230fc365860900b2212c42390bb270a44042a380ef098221641ad80c306aa295c4e288ef0bb618bc71c435580ba204c62288130cb24112062c081228221ec1d680e1187e0164425884700ba204ca48884910b221541ad86d10186130406283550862326430086fd0f3e36b4622435580ba204c6688c44818b295c4e285db0c5e3112040c0e1187e1824026884b00ba1f64040884510f603142ac884906a9156610b90cc86ab211c230805d0fb201644098c450c5e196497f8d6f23fe2972040c0e101761b2c42388490786212c02e87d901020d5493885590eee18048cd80c1028601743ec8059102e204c622862f0cb24bfc678d0a50c4531165d38bbb179a2ff45af87a313ab1c6c7ac455980ba1f649388059102650ec93e85590c5e33c2040c0bb0d96211c42483c3071a212c3698c630daa1e3c26084b9001e1ddc409805d0fb250ec02c881906be49c423080c3283a15640408a570c5e254c5c8898b988a2d7a365c01f26bd02ee05d8843010502ee42180ba8ab301743ec927108c2156205dc9d50175156602e87d9102a204c93e941d14ae296452d89531b3637c46e9819525b236946898da72a4102ee39787210e0e038442588470ab2106c4438cd906b21b2c432815d0c5a02ec02e887d014a01743ec8813131636fc9608d6f14ae2f446cd92da9b7f194c32c8603174e2fec5fe84eb08920df26b7c7d923fa4b02689c05d10262d8c5af8b590cb23d3a2acc8470e4202943978707109601743ec8059102649c4230941d24fa295c52c8a5b12a6366c6f88dd3032a193496c9369223615649fd8309006a18bc5af49d581c21c84052872f0e0e212c02e87d9270a44048af80870d9a211c242860124e212fc296805d0fb249f402c881313aa33c65d38bbb179a3d645af49d5902e204c3178659259a4294310415d86ae05721b0d4cf176903863078361075a27549b08cf101c2036455c8087018a1b4426d807299e30eb48a0885906b527561b0805d0fb2275493883ad1096016440b881510261c1c390872f014a3b246789071220203bc42392cd24fa295c52c8a5b1342315c6cd8df11ba62c7c71685f5243e4b645468bcb29621ba2678c84b06c22754390872f014a3b24383805d0fb249c440a8813108e4b3493e8a5714b204dc6cd8df118fe089437592d893ab0eb420d88870c3a484475f83590e4208449d2860e86c301743ec860f078a0d8418ec41b110e30fc397835b24ee04ec10c831d13a90d861b0805d0fb249c45dc8bb500b2197c42584611a3a296c6e9805d1b4a18bc431c84917750d86425846100ba1f649388059102e204c68980a5240a3b2452b8a5b12a6315c6e983610e5e4ba49a481951b4a18bc5af8e3b17f50d8602e87d924e2212c230920514b237c452b8d9b12a60294764860f078a211c93e8cf1042e4f7ca02813d06c2218ca034cf180ba1f6402c8815102650ec0ca92d9226e33c2689c60f078a212c02e872100ae4d8442387b50eee13ac4d987d924e2205c4098aed14ae296462b8df10be62f2c5f88b5d0f4612ca665c3c31ec931463cf88a0880f29544b089b5142e3f343108d0b210a14c420347b5842e538455c88632611175e5aa8b5716be1954a5e45a38bae04ba032c87f1bc1017602e8c1f0b4601922eac72f1151168e424865917fd019602e8059183e20b45c08c1d10962ebc4148c09102e204c0328b4b0b461c1c390872f18222d9c2ea8847215e305c2428b99046211241cc8f7518a2522a2eac06500b220a402e8c09183a307c5a585a30e4202945ff862f10962ebc409822e8b47016402e8c1f183a212c0328b4b175e204c2ea91030b45) (ReplayFast.packedGroup 6 0x4c0432c8cd10e3201241d98a97252a344c43c8a57112617c44a388cb242a09b46a684cf045234d60d288be9a27209440e879f26ee2f8437f86fd044a13ac1b9918112a9293602c838d149a0ecc7158a97106a344c69a929517be2f8c5d186590d423bfc6f9879f26ee08947484d359a2620d469a8b35168a2ccc5a48b3d080e080c350862f0e32386269ac059096a112469a8b7b180e541c4f993d32842270465289831f4a21e269acecb1daa35ec69a8b729d972d945ac86a11a6b18bc9db4d1397f22f345af8b79168651445ee4a4d80b2344c7588cd1149a2f345af8b79168633f43464cd196ea2edc5ad8ba3167e30b64f48371161129361e7836300b2334476586590c5e1c6426885d91c3232bc10189ed0b022cd24d8c059108a0e3464691151c5611846898a4d106a26c459f8b431692101c2df86a11cbd26c62308a4d1362343c2b585bf177630b45d3456b976e2e8c1fa856a9a1f2de42df8b74936320d4689805913622de45b78d7b1b26196477849b1906a38ac02c89b117822edc5dd8d0f27a526c641a8e2b00b23c9c1fa8f531a6a1a844a18ca513613d4e02c893512f62c22793c835174e2eb444086590d4224ba780c44921853bf637f86fd044a13ac2f9918113a512d65b78ba317522d5425a8ba09dcb2ce45a08b49167a2d1c19587b31f0d3b865cb8bad16ca176c5a44eb190363ac276ec08f011a1f5a76ac203002d3b2e5e48f6b11024b42758cd7b0d422f049ca8bac9ceb2d541928b509cd72cec5b88ceb176d39165dd8439174d38e65f68bbd11023472716cb550e322e82714d3c90e322ccc5848b5695632ea45588b09177912465b28b5909222d7270ec881177537ee06080869a6b35eca3c86a117822d2469a8be2949b01647158b89170e22045264deb9cba24d441389371be6295c4ac8985044a4d9c724896f257936fe8e28b6d172a2e4c5c78b8b09ee20ac32f8e1e9b5b4a044158b7716e2358459a4d7b9dca2dea6b7d37f172935ae71180591dfe4c349cc84d126f1344e4f98bdf177a22046bd4cfd864a2e8c6758b38915739bc455410f821e0102672cf0f1c5133465ab8b5116aa2ccc5ad8439185b220414e4a9796da2e4c5a98fb917161a345c64365a7260d924c5d2031c46118402c882712b2065454b86592a42262c5fd4a97a406388c02c893514ae118467e887927264edc8f149b1972e2f046b18bfc92df11247c74945a966183a469cbef0cd22fea24ac8d30e561e1436982bf0da222144b7884504f2086c461801f092a21942f28d1e92672cd45b88b7916de2ddc7af8b6c91a71e14442872b0cb9230e32e88c30da516065b88d931b550a6e2c0829b126626c403f866f21dd1ce63c1810d1d7a2a5a0c1c08d03051bbe1c28ce5034e14e2355c2df1c3918f620e8f52886f0c4c8db41e38d5626dc0f186ee8067004c01995010689101e31e8b3e810330b4880405da0fa35ac63f405981023084423884b00ba020460c80590f4611a420382ed9e5a30020d9c7a31ca505ee39c86fc80b3020402c817b184220b45c188d300ba06cc3ec843708462ae420a8421001e184c1d5926301b21b5c36984db010e103442381f307060bb4151443780b220b40408b8311a601743ec817b1842212476a8bc524ce06cc5758aa5257e0d7c1ac8b6901860e341d58309169a071c4258bb119a2455c2418435086e0fdc1fc816712461a7426089f1128a37c43af87f10e0e1b52668c05901020174610882d1706234c0d9835907562d344248ed5178a25fc6e9803517ad327621c8a0718a33d5476e4945810205ec0d986d691fb071c1cb894491a70204610884b0102308402e87d910923b546009267102619644238d6f17ad170e8708a2d096506ce0408c2100ba3c9c0408c211e560174040805910fa170c5d8882d170605ec10b8b6903ea2bac5528b2b1842206440b88151026212466e8c011daa21bc52a89b5142e3f343108d2f0c46342c84285330a6206ca3cbc3992775101e02e808100b221f45d88aeb154a2cac4168817102618bc32c840710dd170e04085c286ab261c50e41b3829a234a040c08100b220a45e7805d10fa02049008059105206cc62842919032204c1f483e71fd2054c47d88fd11360a4445241b380b220a40409201109606cc945805d0f2e414430a8a4314b6374ca83817283670164040879720a220a40d9920100ba21245fc8669007e30142b8805910522d84900846900ba414440b8ddb15b6204c307811f06aa3e6a3cbc0810366480402e87d900b220a464e888710fa1e5c0948c50993b0174040805910522ef443f920110962ea440985b1188a31464248bf88a6b14d47524c45940e196431785348f2f02945fc89f32a0e37aa040c797010201644168c51188a182459a4c5180b220b4040910700ba1f6462888470f81314602e8059105a020443e8a5d220e204c77e886e988b017443e8059105a02048838efd00b220b404091071dc20164317896900b220b4040910700ba1f6440b8813188a11a44238b7f0f82335452a89b5142e1884311853118a2212c5b74c5180ba421402c882d14ea2bec55d8d0b029a052464e4c45810201644168b71220e204c0e3869713d63294425932c8f2f0204883884700b220b4040864316fe2ddc883805d10fa2c9452d8dd310922de43178da5273d190e32f8b768bb7)) (q (ReplayFast.packedGroup 6 0x60e4ab85d3110a182c1d98183002a212430286791d92211c4258825103a208440b82670e4a1cc43838495098217946b887f310ca0fcc20f8a8703a6152426c85670a2616843cf87f9094610c443c8a5714aa224c4d08d9b12e2258402d8b1f23ce1b0c92b82b307d20f9c0ee87ff0b8a2f3448d8bfa8fff2fac56985cb1ded1fce3ff878b0fe6413c2d045d38c0a255c305884b103a212413387250e621c1c24a8d35075a2abc423805d1d92174c112808128664b340f68a5d1b0622c41f98d5f0b8a2d7c5a19329174d357e5f78dfd17e134d6305884b1042212413387250e621c1c24a8d5f17722a345f68beb16262b4c5e58b5d17de2e945a08b770736012410189e9038e25244a58c49133223cc90a91c1137204cc267822b0606032c69a4d5f8b8a171c2e48bf9179a2d7c5488b7916862c5c5d38bbb17f60e6c4f48049038e25244a58999191623cc09891c12126334607c8d4092af182c13387250e0e1cc4410884b12ae21246688d478c0a344e5dc8b8f16ba2fbc5d28e3b12aa313c6d3884726f5255e42482670e4a1cc424a860b12ae33443028b7719eb0efc20d835b0bc7179c2f14cd1904a20842e28bcd16be2d0c5c88e9f17f5255e3058847109218144ab8cc3971e17145c84957904a212413387250e621c1c4ab8cc317962d745f78bf11682080c1c88049046229947ba4cc3903a17145e68b5f1686373c5fd4c8d84ce1c949018323139a20ac3988707092a3234423884b1c462a5c4a88a090c1619341918ee508920e4c7808cc2991b099c39292030646273441587310e0e125442588471c462a5c4868a0914aa3124326941512de2f445b18d4717c130d64238a979c4626da51bcb5916ba34e45b149cd892a2deca348b9312af12541338725180a20e43988b61072208c44ab83730892212c5d44957892a099c3838725180a1cc45b08955189e3dd47cd48ab9286243c4238e228baf1a7c888458997da2e945bb8bb916ba024c5f74515979e2dcc5d08b59176a024c5e8436597be2e8c5ad8be116ea024c5db4267892a2214424884b108e21141c683650c0a182c7648267191a445471b87d51c56118421d851517122db45cb8b9110562204350912a8a2b11847158ec90faa145459d8b71177620ac51b45159d9210ec23087d5142a38ac52b8a5d12a622c4962936724d62b1444086a11b5a44aa21dc461174a2d047378b7717722e3ca8a8cc084cf212444283650c0a3b243058845071a211c42584950a2a0eb41df8e5d0faa162421d8e6f17722e3c4e68cc104ce296c6e988aa887717142eb85c508c210ec5c48b3717162e1c0e388811a8a32ec52d8b951ba6099c34b443b88762e7c59c8d63192a544a21dc5c50656176c5368ab315e62cf459d87191102358c52b8a5b14ba17c44a98c571ba622c41ba8f9516422354572843a8b133b242c447d597da1f542e28bf88a2b212444283650c0a3b2430588451096125428a83b3152e255c5b08ba917da2e4c5a2898b17f12a5e5a88b7916ee2db45b78b35131717142ed4957892a212c423888506ca181430588491d92211428a83b3131620ac4ab498b90423eec3508ee092af125444283650c0a182c4248ec9108a14541d98e5d109638ac234838d108e1f644ab8b531f722e5c55f8b8f17162e1c5c882030e3201242e28a971b7e243c70f8921139e262c4fd84f304e22cc42258ab191963b424abce2b12ae3bb45d28ba7167238b454b89cf2a25255e72e8e2b1d9211244ab8b4117962d7438c804904062a5c4a8898b19852a5e6848d070d861afc1a584c10ebe030c2f68a8f0c8a0c64741498b92422954136846d10f1255e2248e2b20ba3974764895716862ccc5a48b3d0b8a530c38c8deb09d605ec77249578892357c78080fb0b8a25444ab895317fa2f345af8ad7162e342468388f314ae1c640248203119635340988879037a26ea28ac88506ca182c3028845071a212c4248495131614541e7836313622dec9458ab11eaa38e24d8c8171d9220ac5a88afb157629d45bc8b7716de2dc46c98b3516e64cb464e80490e32295c52a8a5b05fa0c0c4d08c57136a374c80a8b311f9a2b94453498b90963c3c4198ba516822ddc5dc8c2d16b91456423884b10923b244c5851517524f5c5de498b8ba602bc5d285c5174d174e73785c51c3914567588515015e364c73783251e06243c70f892112f2273c4a184eb1c524f2469c94970e021bf4112879f1dfe10e459d8b57009240fa28aceb116de2e7c7768ba516aa2ce45d08e2d038e22040248515259a21bc3cf8efc8a2b295c52d889318ae374c36185150be50d964428845108e212c424849500b20d941e283cb0c120ee49a18ec919ca17f472e898b0ba62dbc5c38f27173d174e7588e5d08c238ac0578d931cde4f144d88a5519ea35142e949b19d623bfc7469168931701645d19393015d0d964428845071a211c4258849092a26c41d68e37077e22641b284c7913229342638ba913162e4a263c899149a2a5c2638b36952f262c61a8a96898f2e24440862f098d2a5e02c898b1b0e2e7a4c5c5bf065618bc4c54a4d99ea01645fc8bcd16be2d0c5d38bdd172248c45fd49b1910a2114423884b109212544d88a4d104a343c54b8bf9179a2d7c5a1868d17b92a5e1c68059104a417440e88210b7e2c3c5678bdf17c62d6c5d18bc9167e) (ReplayFast.packedGroup 6 0x1c94711805903061c1c30785ef270a488425a822507060e1c0f99195086217fc3008041002a1f948ba95070f3e160477f89b714aa1a0443844b58a26173c9108e2300b212d4a838581136e28243758d3326f23e147e3868d16c916062e78e750c5e1ffa25ace230b9e016446886eb141232bc54b85d90bc612d2289cc050dba2f42027c88504ce0b4c1d98801086e173c42487250e62219424f84a508b620143fc8015009e062432585630a26183c9c280e88a270b4c1d9884904ce1c943988609026e19e488085a1003e144a027c2d30766221424f843104ce2004432862d108e212c2e7818310921cc40278725092a48443f286090282396476480ef1ad623442c047e59c46173c02c92210fca234671185cf00b24de47c2931923c6134419293989003217480047e58fca27cc4008937273222ae65e85e2900339d432c87ff979a33f45bc47e58b9e016443c8a5714aa27142ec937d0bc7173c2688407179a4f4c5b945d78b9e01640778139094610c477f858190f21f9499844c79c7e005225acb7b064a2ea2169c84904ce1c941698bb5179a2f4441884b5167a19643178881038e1a5c42589eb1742329450344b584ce21241698bcd0e4a125439885cf03061964317884b176a22045e88831179e1a7c5ac8a8500b22e84752860914ae296c5e58c571b3624d46e985350e1a0ccc1988d5a85a7173c0c1884904ce1c94169884b096a131c5fd8bbb1c8a160430485d717d51606424884b174e099c3928bfb0e622d7c26885cf00b2060c24a888516860e8452683ad22be507c0fa83f3200a471c63c44c78b9e0b4c25a84d10306099c39287310e0e12542c084c7075a457c0fa88471c4618bc70c44c78b9e160444282d3096a1344425805904ce1c943988707098e2d5c5c48bbf173e435459d44c785a6212c42485cf0b0222141338731092a2b3442384c68b03173c16984b51096212413387250c1239642f187ff1d9216023ffc5cf00b22e245df8bb9173e0cac34f8669245d178e133872505a6182472c811f0b9e12d4425818310920d8c764862f0b022b1c58385e3177116062e780590c5e38bc44089c1194a326c5039348896b212c02c818304ce1c943988495177a30149458581096a18245f685d7910232ea25ac49510962ea44248bf904ce1cc45b087250e0e2d1402484b48b0330144188ba9172651141958c3512a112d65b08b450742301441883ad22be07d4440880085a7173c02c818304ce1c94398849505a618242c08b7b16c22ef46028b45073620c442584b5064a22ac2eb458185a618240c1884904ce1c9439886dd0b022d7c5bc8ceb16851b765be8b6319d62d1a2c0c26703061cc42e782d30c12134402c869f106216045a88b33019e177c4e0890f109639d22c0c1830b9e0b4c304883100b239ac36e8b350c5e196471784730b011b76675809310962ce2169c1831092099c3928731092a0b4c355c5cf00b22fe45f58b5f17f62de42688203200a27ec7648c9b1a710b4e42582d28bc7173c02c84d10bb227044c19063193632946bc8b2114763fa45df819711021aaa169c2670e4a39642e781830e621c1c24a85890cd233941698b7d177e2d8c6dd8baa8baf0c941ce887685a734e44e98c4f1916273c68484f70b9e0164268869f0bae23242938c6f04ba39d20c1c849030617f430482d30b7e1b74133884903061c943988495110a212c52642d38dba099c392884903061fcc24a85e30e621c1c1698bb70ffe07d4980876f877e106c1ac42d3971a174c412882105a62554627876e8fff060c13387310e4a21243f986dd1c022e3431e85d30bfa2084383860905820e64024826d123e31c43b7c98f1b4d1b7613387251092060c3f9863d092a178c39885d30bfa207438386090582012436e876f1a1e0eb4425915f270a45bc0fa81ed20fa211c21887ff17ba2edc5d193930742200650381c724251ffe41085bf18de2eec5fe89fb110243723b7c849030617f430482c104ce18f424a85e30e62174c41288210e0e0e7c101876f18de329c596476f84ce1cc442481830ba617f430482c1073e1b7439287f30c7a12542f18825103a208440b870715122c3c5678bdd176e172c4258ba310ee10e469688471292250c5f193771892313c64f8a4b0ece382c77b92448dbb21240c188850bfa182416082670e62174c31e87250fe612542f18825102e1c1c1d9938502ba343c1cf905d04061ffc5878bdd0b962004424818317ba2b3c58782670e62174c24a85e304060e7c39287f30c7a209441088170e0e1f646848d071b621b0c1a3834b099e0ad4065884b17462094410876f117e069411586dc90030e7c02488ed1242267c1369093044a23423ffc8250d191fce5fd85bf17c118f65e685bf1791178e5fc85bf17bd174e5af85bf16b50b0659f85bf16850776038806d0c964cd20aed211077a05745454183892a255c2e981832422106c2f141839092174c4ab86051d92211c1d9860b1096207413387250e621c1c24a81dd17da2f2c5ae8bef16822fc45bb804926f60e7c101818308b60e0c1128a6523f5060e2e989570766221430582670e4a1cc40c187f3150e18f499a85ed10ca01cc40082c08c7b2a3c537863c8fe71e2c32288650bda340400d925283bb205c2e285c70b922fe45e68b5f15222de45a18ad7162e2e9c5fd82032271))) (q (q (ReplayFast.packedGroup 6 0x27ec2798b3104e209b446582d11da1016e424805d0082181476482670e4a39644258847092a388c305804f08d2060c398870700b62b2c5428bcf16b22c2c78d8bcb167a2dcc5d0937910564cdc701839f064a3bfc4fd894309fe3ec46a68db10ece3cba02dc7251c461c1c049808100b62fb48f18f48810302045d2409396ee3e147a4405b8e4a396439887070fb220ac1928255121e0b5c4c289fb163e34e451b805b1682080c04940419096013c02081831092099c392849500b22f7c5e48bdd17c22dd434f8ba3064a04dc3048bdb106e13dc74e41378082212c5d1804f092a2f7c133873126022dd43928be116b62f245878a8900b2017423481830e0e1f6459f8093873e0124192869f10623c0c4878921141227ec4a182710e1a48547d88d4d061e133c45e404f809e01741d988851092099c39884952422088c20d8d8303ba311c63f9083026e057202ec04f0082212413387250e621c1c02e86090126212c1d693850c0a2a2c5e48b5b17c22edc5d18b3f2726067441881f5087201241d081c7242621ca049c05d0082099c392813910960174020818304ce1c9439884950c0a20c41b2405d9096065402e82670e4a2eac24a8ba90d3e2e940c188490e0e211c7648081a6323d2202ec1950082060c42482670e4a1c1c24a805d17be2f745f0869f17b6263c88c405d832a060c42482670e4a1cc424a805d01022fe45af8bfb17762de45f588370125020613387251cb202020c8cb7d106e2dda040c19500ba013c30583630306099c39287310e0e12542c480811532301456f8b63168e2efc96e8b7d0092080c1cf8949129a20ac1fa83251332209c0c891c113721a942a582fd047909564158325126d020624a82670e621c940c1819500ba1624305884922b2273c62b8a5701021a7c4d88f031b2602ba040d28b1c710176027860b0306212413387250e621c1c24a83ad155e211c02e8e591d92388c112808103da360c1ae83f3018609540e88e6f1abd09565b18b47177e01241d08c79038e19fc4bd41d189ee427c69c4195809e01040c1884904ce1c943988707092a2f445e48bcb176a182c41b8515075a2abc423805d1d922f4c11288811bf903a63348b5e809f03a402780411092099c39884950c12182c5ef8bc917ba2d6c5c68bdb0d3e13dc8258a0f130a4562074c04104ce1c945f0860b009f01040c1884904ce1c94027884b01d22e545f08b471756088c1958bbf032a2fbc4698a0c832b03a41338725008204e63028be081d3013c42581831092099c39287310e0e125407488471c46088c09c8b8b172e54843d98f491a8d04e602780e90446099c3929203108e212c3988707027206545ac845117a504e602780e91096088c23082670e4a12544238e230306212439887070272074440c94991a262b3427b846316664c8c59c4223892a33d20e8ce23240607441188e231dca0e6411184f7174a11246f942239c46412c5048a0f152e26147288a3e83a32d7c5ae8b5509ee19a4a5d41398c0a03a642580410306099c398849500b22f7c5ad8b8d167e2e8c700869f10720e6494a8df2809f212c02081831092099c392804f16fa2e545f0860511a63232027ce2b009e01040c182670e621c1c34f813900b22f245ad8b8d167e2dd49808e0110720e7c0744139809e1a7c71581831092099c3928605238a04e45c58b91171e2db427b882b1d3904e613387250c0a4714027869f1c56060c398813916b22d745a88b3309ee03ec41585f68273099c3928605238a013c34f8e2b030608c409c8bcb16e62cf407d882b0722425c1bb41398c0a013c34f8e2b02722cd474f8b768273099c3928605238a013c34f8e2b03062124383882b040632341c88139168619a45a04139846203a60248c54809f010413387250e6212545bd8b61179e30145ef8b93168a181441c8dcf17d9010602782670e4a010490185cf00b2060c4248731092a221442588471c56388c49b8cbd01d21824526862f139a178c9cc40e984ce1cc4020884b0e0e211c39284951c46173c02c92030306013c71589b71412193452a89cf10923b249748c8d282a25bc5be404f84ce1c94020920305a6173c02c818310921cc43838495110a212c1df884708360ef4711886506b618b41ac80c30bba07744e0821d18e2243c00d864d22e60cac3048d6e80830b4c2e7884904ce1cc424a83b303ba0104027841b24220d6499e813b250603a2027c8471096060c42482670e4a1cc424a8139090e013a09cc04104ce1c9424a88471c46212c16988850766173c02c818310921cc438385ef0c1212d4910822507063894218848914de1f9443295070b021d7c49b88ab210d013e02082670e4a12544238e2310960b4c44283b30b9e01640c188490e621c1c72c8ec90c1e074409c8005070a0e1c2188489044a3bfc43c88650bae4cc452b862d0d5644dc4e28e2f180901061338725092a211c711884b05a622141d985cf00b2060c42487310e0e10dc400804f150e106c42f80410c12131c72c8ec90b6a088c1128255003e13942b9852d090e175c2d08b7b17520c9498645d797a22e845b986eb278a28222d0c5cf00b21aac3178e2f0a273b4c31044879cb24de4468862f0d55088e1c18387090e37642eb40419092173c16981dd04ce1cc424a804f0836088c543884b108e22141d984370546) (ReplayFast.packedGroup 6 0x30320cfc05917c220c4328415d80321f9a0a2cbb7160a2cea09ccbc7169e2e745c28be926de2eca088c65919c5024e4238605008203047fb860905a60104302872f0c123fdc06080a50126504c09084a7022204e441282c10b7e343c31e8bff15222b5c58b8bbb019e16c438788830f42071c1ce81450c7218ec0ae88f1129227c47038b2d0d3603bc0fa86531db61b520aec7a10e1e16fc40e86a71be2313c50d85231e6230e427a88bb09ce3c7c0f08d54828b071c44185b1006a248c4f789f111de148c28c813282731cbc30486051fee010406080a5282604440908059027205740a28b4b16861e843178267287232b49ae865718f905169e98145177505766558b81198a2de45b9862f0b621c3c64285d913e213046f88e96828b071c9e980cf073a2ffc5e685df11061e842d8870f09821b5436881f50ebe1f9c51588ef128e366c0998b2d0a32207c6db4139995e27b44e588f5138e37c439786090c0a3fdc02080c1014a504c088812102722ffc5488ad7162e2eec5a18bcd16f2220c3d08e07038e16c4387803522361a6c81985230c7616140cf8c64827332bc4f6860900823fdc317813916762d2c59e888311ed04e67fb804101821824a098caf13da18bc6428cbd0c0a016409c943918e632d401a8883028904865df8b4717f630445f087f317a203b4317830e8127211c3978605235a3fdc090872f0c1201340608093060e1814a0181f510960574180412182421814397827518c5024e0908605008203040528ff70c1250e41db824110f6021c56088470862024c418823c8497030c9b1423d977e2f445a38bfb18222f8460785b1038e196431787a30d3a344443a4093908e50e443d8605008203040528ff70c12024c5df8bd1168e2fec6088be1181e16c40e386590c5e1e8c4564093876e04841208087158210c4423943910f6181402080c1014a3fdc304927d10e2295c52a8a5b1b36024c6e9823d17fe2d2c5f28659038e37fa11ec121108e089430280c1014a08f45fe8bcd0e1e30e211ec121108e50e443d822501823fdc3048605008219649c38c391fe61c3c3178dab167904867fb872f0242182402083b7009a0a1c8b882e704963f4404341219096181402080c1014a3fdc3048307060208f4043812117322e245c88b3716da2e2c28d93d3061f11cc01a423d8c0a088e39791ac82431cbc3048ff701820c1c0ee884b0602181402080a5014e211c088812103ea318a0eed3ad191e2dc2090ce2b02422cec5b8801717750486715819511060774090894b103a20e465e80ec832b2ffc5a58017170104867158059044625ec0ee8943129632f40ca843323f204843538d0f121d07767158059047a2cb40ee422380b227144a38195047a10cc14e81dd84462dca0aec041014a49c4901927d08c20574a8f91f714ae27144a381dc860f182466543018c1218147fb9441018202942b58b7485a73fd45f1426790f6181402080a50b7e18bc9e980ed169620c432c8f4f1679060e32c8e80827321ec02085bf0c5e1964708836f178504460208c1717822d245fe8b7f157a04aa076cb4717f646845be40c190963fdc39786090c0a01040608701114251946128225009a211c161813924a238ac0888c6303ea21249388461030647dc6578d0703ba510407641119c12023ca3340c18082181439786090a16318c0fa8217018214346fc804d15460e341db80ed1c56211c02c813702224dac11e8b2d17022dcc42482239c562cb45b78b6d086616c40e38b790c5e088c34e865b01ee068c4fb423d966e2cd49e38b38844716c471580591bd2071c5968d0f15f62aec5b78b6d16f22dfc317869d11fa27bc4f689f707ee0fe44e289b511621764240940f099a020463286570c4104de02092708223250c65280410f3e04445e18137178104464a588f30002341c4bc8dd3008203b40888baf16062b0c5d08b871672071c49641118f3e0442090cd0712f20fd49e88f5b129623cc0008cbd1286327c4a38059206e47dc7b9847d07ce2acc5a182c116920c0418381c5053218bc791865702410446683897912863294617951c81db01645db8b7524ca2e8c1fa92ab06e2386a060c6050e5e142c631821703ea46bc043860900820894124824704ea45eca7f9103022221ec42388491096216442b885508c238ac8fb815d281a060c2708caf1a0e258403780ed032a03040ee8143248a2dd20eec19525a216c40ee8b4316f21d6c5c841dd8b7e18bc622883526b906565d38ba316724f4c5b7418392a225e4a8e93ad165105760208b8901262e7c52a8fbd185d04e63cf8bc10c0a01045e1809314aa49c409bcb89106a3354a8f865910a22eea049c041176a2edc04980a5177e2eec3178bc324e219644188f4e812732bc5da8041178616c43048b3b176e016436d809316ae1c6c4248bbb0b7e4f4c3178b710bb21774717884b0982030c5de8fa1173e1b44423875f1572108c1ad83ad24e22e247de8e52812701046578609009a2cec5da88630e522edc02c93d30c5e2dc471782c317790206298913a80bb2fcc5a08d7d16b9016e4198bb8809f211c43e8c1680831f6424a82670e0e1cc4392884903060174234804f10960104423860b0c0a388c72c8ec900b6301456f8bd116c62d1c5f78bab16fa303c415820300920e7c19282551e064cdca6189851242)) (q (ReplayFast.packedGroup 6 0x27844e78caf1aa213342618c5713de274c62789b5106e195465085bf164e2b9c55090630c42078c0b480ab186e226c48189ad0392178c29b8199032e1cec64b41c980f616940e486948b03182c5f28bd50c122fcc02c8239014a2ffc3178c1109ee27844e78caf1aa21334261865518ae295c4f789b5106e32842c08bc28bc726d42df90630c42078c055889b1a8226b443086f10f6e14da2c0c6550c5e20dc2df927120c618846d78e8125aa02ac4d74475908e42ba190c0e324c508e660f860923b20c844e08ca5047221ec131888710962f0c7528bae8643160411c860923b220f423a8c09183e182c5f28b81047221ec131860917e6221c4258bc3175e10e475288491a7a295c5ff832118ae03bc51d44758c1253d423a45d788460d6a2c0c2390b02221c60f4581847218242c0860b0bae2fcc5ff8be500b23024390888f0c5e354426088550da1175e9ff82388b0316043058be48b0316042688bd48b0318245f985bd10562f0c19a823910f6098c08f8b2715ce2a842ec85df02ea03248ec8ee30c5e2ffc4288baf064a4d6421c8ea51a7a295c52a8bd509de315c58a893512c2096c44f83e9032e40244734239983e08e41dc914f181218245f9858129f63cea2c0c2390772453c3048c0917aa182c5f284d123ea01641318b8110962ebc19288470b6908e63048b990bae08e46048bc30c1601645f28bd509a2160460f45d7983e0f2c8a78c090c12182c8fa8be500b2098c5ea84d11096211c5d7832b0b6b305c42486a11cbe2ffa2d0c32304063f822c4c7211df208e69ef87210c16015c11c8f6314d116066c38f3a88eb2ffc4248c1e853f007c285877684c730744198bf30c12160441a8b9910662fcc4188c11183a0a7c13185a10e42114423a845f098d11d61a894610b361622228d18508b611d2131c83517320a7c228845b10662fcc4188c11230a3074131872108eb1c0423a858987022a6a131cc1d1062304441a8b9929fa0eb42c08be517aa207440d8813181233e4131841b183d11465a58bd51062304441a8b99183a53f45b38049075a0a7c2c08be517860e8422881c70122023412882f5287a490c07781f5026223b46fc8d090b1111464188c11106a2e644198bf3183a53f45b38b4b17860e845ea8049053e16045f2881d1026071c2288465022a31fc1278b190a161be493091410186223c099884911da310c5ff458997aa206c6048cf918dd0a7e2c08be517aa2d2c41a8b9910662fcc4188c11183a207440985890b6a0eb4a7e8c9920fa2b0489f916116ce03bc08a824f010e45b402480150a7245bc450872104324d5c8a084c109b601cc2eb8bc3053e0e840e3835b0262030c84a88ec8baf106424d45b590662fcc60e85890b022f945ea8b4b106a2e644188c11103a204c5c085a1019e04ac450872116ce355c3808049073e3e2412884c10bbe272c47a812f01de180c9288847183d168660e8b810b022f9441a8b991062304440e94fd28f516264188c1110662fcc285858117ca20d45cc8c1d103a180472b8c9923362e04560812b1086524ca3d458190662fcc3028c1c8ad718bc26887191a6104ae5f28609169604ac394872f18220294604869f10622ffc9e985bf197a09545d784519096307a183c84d0a3504ae09583072206307a183cbe5066a01642638851183e2ffc049830682570cd41e683c9076e2d2c9388bc3173211443028be5098e21440958bfe88a347642288bf28a971cc41e4888b0636095c04893e88a7b445c68e45238c0a186a28dc849046e18148ea84e5846e2124394860b009a13944ca88a907863ccc9058793241a223ca7484930a360a2429184091836303460f8bd9173a2ecc3d185b10e2a394a291ce0d0426021c1ad863f01ca17a40398c2b0b7214f228dc4970fa609cc1ac44939a52124c8be44e5846e182c02686050e5213941e4851b04921ca411b860b009a13941e48c9310f647ac291828903ea181472e88492496482c60d8c0d28fa307c8ef8bd90e2a399a291c2370c0a3974272884923d6482c649887b05ee306c6068c1f23be2f6438a8e8a8a373924a7744e5846e182c02686050e5221242728e490a2a186a28cd2cf044201c474145158e520edc28a44e5846e182c12486051092186a0eec1dd166e2db41ce8b8889c3197c5c74237814a1ca411b8d21014a1384304823709ca1ca442888492492397423086fd09d62fa469e8bf6846f139427080a510a221243cf8779132a146430492491cba08da28cc3cd0e5239a2272c84923d64b4a270c4e523d6138228acf6d1a520afc11044e190924924270884910a24e22272c4e5014a212443d8c930a7508dea3e8be9176608dc5c2450d90922e72272c8491a2d138642480a5132a1ca4454887b1a2d131e9388fac896b21f405792c917522d546ef8b6e892b129424e81a914dd121e5e58bed17e24c145f94425975a2e8c59c8baf17522d544368ba0830f061c16283570849114607d8437906a548a1b8cc1717e2303c5e98f4524fa197c3878c8708e10dbe1e694fe832720e436d8b7116a23a1c21f819286cb0bfca668ed6861f422c35f43078c5e19646ba43018cb20982088c62f02210b4e02c8b050bb2101c5a2423d969e2fa411e8bd8858343dc60a427584ce2ceca4d8b3484cf099c1cf839d16ad099e5b883a116a108f65c28b6b19d6) (ReplayFast.packedGroup 6 0x2932531c665281526b638a85b118ca26b43f887b1118e282a45ac3a10092266445a8f5d18ed29363a98bb2812b173c02c85df012a04ba2cec6591bae1672125c24b0bb9031631780c48eb30b245d08bab0eb22e8c0528ba7149718bc418865912ad1d665d5833f175e18143ac4a478c0a2e92509d401175927d641b8e8114ae315c6cd85f908de29024f0c6551b86456248bc883059102d662b8d9b0be617e446480b519a1227e59c8ba506a7285432f83529133211c5d648638cb218bc2df870910fa227c52b89c50552176242ec60917490b261648bb28f33221c5d9475990fa2e845d28bb3007e1d4e4248ba68e9b182c05246e59072208c37283768e3b08c447b459d8cb220c43bc456fa802532228bc7150eda08047e244bd8886395225bc72329da452219fc04117650b260208bae8477247411d42bb8e2e0c246a981710576231c50589fe848f15bc3cc423989d612da092d4ab183a049481d8b68824b30740928c130e1e2f5a092c2590d6604945f380590e0e1b845528aeb16561b6c11c87010dfa309411282470f3e2e6c9078c2f0656112452b8a5511ee27144a98c5712c20e341bd90d301de2e0ca788c1928ce49446108faf0aea180c4248bf50bfa3004334912b020203fc357889b186e218450982970e3a0f9c19f83db0a2e177a11cd4f1183a30643d186db04b204945f380590e0e1b845528aeb113208e42f7850b10ba318c0538b9b241e07d410b832b089230bc5c18a5714aa251c4a98faf12c226d43ad8c21109230042df93c50d5e225c4718917059204141bd822504760b343e942c98cde05343a64239983a30643d184eb0dc22fd411c8b9b185e295c62b886305d908e636d82591a4210bc734859d0fa60ed416441258e0e30745eb94ab0e1e1c6c6098b69024a08e4690842f13c239a42ce8f41076a490425e8dcd0eb21f4c164d4751f960e2a11ccbd7173608e427586e1089248745fa82c9109a27d460042c98dc2112490e8bf5183a30643d1887114ae315c61088491802473475042398dc21124195921d17ea2a945758c1d0e021bf4112879f11ee30bc1c68a5714b6434c4a98dd317060dec57a8e41020253c460c9467184215d44248c01239a16c481a87530d360a5c6404125983a2f5c38d8b690e1e304ca55870729e221743708b9b0892483c60e8c190f462f5c3038b4d0b620b245c1832518423374578839314ae296c47b89531342374c1128f3d1b4a1a6c8cc91ab0fa618b409284eb0a160bbc11c852509821b442f680dd1571217660e8bd70e362da43878c1329561c1c69089e10dce1674a3a42c9842e378c84885e909be0d7c42e82c90f3128fea788c18946f043c0aac1551bf5281e1d78e6893c3304c383871b085e1c024e6c5b1183d048e44181229363220ca6349af90724aba4d6c88315b9263e4158f28865b20a419649718e1643521b8ce5906e10aee44182ba8d9320cc36441298b9e04a2238c88108e1168641585a092af21f47a7487788d221da3d6c87d0f5925560ee92c4925b2204834482d905a508248dc883288524663f28d848c7f17bc31f41d1906e0742481c881193915e634f85788a6b220429a45c39106170a0f7c65f03dd23f6353891891ef20d46d0456b905215aa473c3631e69234e00f8de491a31a849f148bd906a3bc2455c041265d22a64148eee913f20c46e047ab8f563082111c01f0445226600f91ac910b0cac7804185932a061233ec6a70cf921b641990ce90c720cc67d4843905238ba402c8391b9d20064408a068fff20ec87547f9905a5172259c88309651fce3848c6c82c320cc53140df932a2262043c0df010d055e0ab808682ab0554043415b82b6021a089c113010d036606c8086817b02f404340a7814e021a00ec01d02c1006e00d81608233006c08c47e5804e16f42e780590056177a3bfcb4b16762ccc79c8b388dbb18bc9e5456594a235fa06dc77f0dba036c426877b0ee618243d58b8518062fa45a793d3138232947ed85030ac91eae43d8ebf0a751e5e5ff8bfb179a1ea48994793a8b22fa23bfc6050efd1e4632a85b10ca21a6a3bfc84d0ef61dcc90685108efb1c3c6b2477990de4b5491246dd8ee61dec36e920d01b62134a1d884f0c0a3054601938b26222f647758bf68dbb1dec3b9920d00b21dec06d884f26211aae2df884f174d1a760cc8b4a8d2b2cf41608f168d032d7c9d58bfa8cff03b45f04651a03e2f1a326cd7f0f362ed231fd1c5257a4adc2fa8d3901f62cf22ffca4717ed17de10881f281b7213c06d454798222eac5fd8b63168e2efc1848c9c858319645a140db8ef61dfc553877d0ee6504c160930f216a2114367887b0bee105c8d9835b01b6151c9018bb3182a2dac5a7928f173a0cac9c587968bef504c16087aa8a23307c5fb8c15180600fc5ec42c1877e0eb4160449f97662e745fb8b6b0bb62d3a0f1c4a503c6127a160c53b182a14446cf82c08bc7518455145819582384c043451f8f5248348ef8bf717b24fb482693f288eb4d843c8835a8473082c95341e385ce45b20e4c723026a42420ccc11f047230445ea860b00b22f940528bff0b7e18245f984f713c218bc32a89cf18ae32bc4f78d510b02066460f86930a3e11d20cccbd5014a2ffc32a8be5182218bc6bc8c0910f63afc5b38c111e9a11a45f28bd500b202945ff862f09ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1964a44491ba4fa06643d18bd30fe221245fe811f0e423efc7e3887d123512d6a31805924fa1c8439487f1066a24a4425927d0e421ca425a4929833251ea48dcf451151217634e8bff10ba2fca48bc62f1b51226634e8bff17e62e0442ecb9927d6544a377c0f90345116e37781e308b614e232ac655206a336a3f8d2f118350a7e390829e8fcf1c8436847d798ce14da3dec7a31879078e20d81e306b119b603588c721ea19b2156c7e70fe20ab416a830a8f3313dc57c478f9f121b5436881ed0fea37e22bec79f0fc215f4382471d86561c722f5ca8f084217aa3acc0e5084641d22f5ca8f04320d7c54782190c8e2ae42f586d68ea72d4c5c584b31711028e038878f0145064e5be8b7116a22e0443f871103251aae5ff869d27a62e020c9cb7116fa2db4a1781928d0b0bd4939467380823032338c69f09a232fc12a466f8d0a2cd41cc8b6c8cd708946fc456f80822e720d5d24b035515663948d208953098c965445996e2016c6a1445594a205820bcc0cb02f110962e2866b01f217d2204c4431d4d0fc61d590a286d720cc751415b82b60fc21a7c6770cea005219fc8090b261f5a175c3ad02bd0b8e6cf88ae854315a418f41f18ce645520d6c45908b6005205fd18714790076a828d788037102417183a708aa348c1c1801b07e20bac0f882a100f9006e00e81ad0035007605f81ad0039027e34986970aae027a12ec8bb14160814360423f9bce0e0a0dec02f1761041e3de834e80d719bc221887280d31d7c432402f8eb200bc5c394fd047e2e8c5d0810717520cfc035860916aa109403493d90d55041e19f8baf10fa2e8411f8ba30eb200bc5c3806b0c122ce42f781bd0db629f458181db16aa523c5d98847175a21245d38659020e24ac6d241db876e2792035cba1067e2ebc0de8ba510fa197c6d289eb194a2c945094069867e2ebc38b887d047e2e8c02c81bd09a216c42ec89c7195e322c4f68ed700d6217459c402f805e08fc5d185bf149900be11f8ba30eb200bc5d087211752134419f8baf00b206f42ec89c7189215ba017c559005e1d4c66f402f847e2e8c2548b390ce22e9493583631cb647bc0de87590db62c0c5618b6f1c56033c1c989d11382272c6188c9b11ea25346c0907900d204bc017875b03b6218412e836a8ea71e642ac46718ce22ea42ac84a9167208fc5d18ba10ea62dbca288b550792246a3a9cc3f176519c62ac8363067e2ebc3ac8ba10b622ecc61f8ff7053e1d6411f8c6303ea12a459c8ba116aa012419f948f17462dbca49875b03da25243808c8b203515665d984a9173e0cfc5d78b39037a2e8401a89eb194a245c1b18461106a443444c44a9867e2ebc0de84a916de182402b83c5174a21ec5d085b112362e7c03589eb194a2852254cbb30ab2182411f8ba317662e945cf81bd14fa2b0c32f8cc90ea5114e445832e847f0cfc5d7860b09522d543ac823f0e42114c5cf8b39037a2e842f1c0350aa722d44f844a98eb208fc3908453173e182c59c8bb30082024c5d28353170e0924a6983b7009a178a11fc23f08a62e7c3058b390c0a2e941a98b87076e08fc3ac872908a62e7c2548e69170d08fe11f925716aa2ea411f8b6f0aa628145d98041175e1f4444c45539766199c3058b3908a62e7c0208baf18ee2e82229c23f16de1d645d98041110e211c5d78c93175a2e845aa845317521d843e88d09145203aa229c60b167208fc5b787591766221c6498b55073e21245d387210c3a18145c38e2b1cb62e94534926b15a2544a11fc60b0aa60efc5cf823f08a62e1a2a9c759047e181472d8ba502be2e845d785b1037a21f4035865f176627ac4238ca5258108fe11f85e90eb20eb4305804d167208fc0af81bd06b60d7416286050682154c39494dd22fa34a42498a9e8aa72e845d785b1058a13045aa948f043a3b5c26f8c8b082e27c401a8b9e847f182c3ac83ad1742057c5d78363037a2c0c5618b390c0a2e942a983410bda030c0728087113e09245aa823f193203bc7e4818d009221f432f88331b4a27bc4f588ef194a19c40978d1d05be0e84494423f8eb209245aa83ad02be2ebc0de8431070208fc22d8b9f24e234746888034847f1d641d6815f175e50f428484bf047e15045d48bad148f1d840fc489f875a0e0c63f81b11f910d061d6824f0681154e1d685e706b60d741628a8f17650d061c18c7f059306c408c41bd85920d040de8631149912a630584538c0a227a1a0c633149906f61a08a6517462ecc3058b3910922e9c32c8847175a291c5aa887d0fb229f45818ba1291e16c402481bd1dae14a42548605174a07e459287610eca296c6e98552837b1e8c5d3865910fa29f4581899d1916268465289f1145621bc43a869b29a21e9c41a81bd08a5291e1a08b9f0eb20f24394891ba2062eca1a0c34117411f363cf886e8b0f07b410d4341952e291c5328ba3151616c4234887d0fb21d6459c804d038e0d043948605174a197c1a9869b170e27ac1db8ca5293a2c943e68bac868316c443e87d914fa2c0c5618b55291e246c4ff80490f620d044fb89a714c614a44d685871d550d061d080490612071c47a8667116204cc63b8a5315fa0d042024a4794ca2e8c2d8887d1462374c54b8b39038e1a6c32f8a46952f29943058ba29517198c2d8887d0c16181459c8ba5038e19c48ae4a658c5e) (ReplayFast.packedGroup 6 0x1fc38d8b2f08362c1c44187ef1456224c53f8b1b0e4242ea560c3f308364f445834ab18982419a2b0c2030136025c1358719161500363b9800d0f8621343ae856120563eaa551c43315452abe2758fa29547360c57f4a9f908e2cba54ecbff06d62fca54dcc0306d62fda28cc3c911160c6c3988cb11c6e0a240f68518953313dc07d83931862326c6c08e5120ee1e645868c4c952f483c91483af0492115a545c4f7024d29f65758aa51851299641b8bbe94a72eec7fd8b90949b0e4c7498ae094271c9c89144ad895a3f4a4fbc78319ee3dfa4e8c5a90cae1a4a4e1c5eb01c617b24cdc8652102039455c46dd8cb61b722c2c57f0b0a1882494c06519d231da48ecb5f16f237445d34869891e1fc620d81e306b214e4046916c8fcb2d2c5e18b991ac22fca38ecb5717122efc7e1871c83d3296c6e98a5718ae27146a887e51c6207a451294111e151f865b38b4b1732176c5f941558b1a055208cc11926a104de09b92488fbb06dc534468da89e1a323e0c1c7074204c23cec79f1bf119b64128e9e88ab11543f7445d88be117400a457d960218822a9c0f901ea30a2247c887077e106c24e84a50352123c0e942e98ab234a4174949c83ef07dc51844bd83ee25fa212c5d909821f9a1ffc3db139e32bc6a8436d97da20ac5bb41f78742012438d81c70b6223cc16b8dd302663b5c01a80c3138506de36a81ed1f11065606781b6825703bc0a18dfa80ff017403f869d04c6307c42484b503ee2e640958bf301f619a42e285f513ae25641a98fbd22060e3479e94f6825701fc60f8849096a098c34e805d0cb21814a31862f032a04ac3e08c3f109608bc017419580fe307c02e927d109212d430294630c5e19643cf81f7173253dc34e8b670732098c0cc832b045e30fc0ca836d1d1107de03f8c1f0d3a098c42484b500ba26947de81f70f8253dc149d39b100107de03f8c1f109212d493e805d084a19644d28fbd07fe305c3dc87bb04c61a745938aa115ce212c0178605087220041178bf328ee295c52e86330c6217145008c57018e03bc07a88d5118e309c8bc8c7f112e22ec5b382250d5e0a4c19881f71199109602e807f183e269442484b504c61a74a31884b005e18bc32c822e87ff017443d861d24e101fe3d1807f1835031e41984bd192a2cc203fc7a324fa1e7c03f8fbd018e0ffc3ce84250ab20174424807f07fe12d432c87a316ca1e747de887f24fa51dca188fbf0aa64e1a212cb9706a61f721ffc60b018f01fc7de887f109212d43d1927d0f3e518c31780c717e251dc7a290e1115227bc7df8c57114213ac1b540c78c12212425a946300fe3ef443f87a324fa1e749b286590c5e1a5c4f589f7194a22c442592f7250e53f48ab8b6480ff212425a87a324fa01743cf8887220630fc30e8c93071a0f2c3e08b9716ca1e74191807f28c6031c5f88ed5002e3efc1b6c1f51a19031e2df866906d901fe02e88870c3a49f488183cb1926212425a86051d922fc42e2836c80bb19b4063860b00ba1e7434e405da4fa19b406387f100ba3ef4443860b109212d43908fbf0e5201fc3d1886917e220cc33483ff0766212c22d804f0f8220ac96443ff97e2182c1b6c84b1dc101fe33680c70c0a49f4a3b87f10e42212425a866d018e01747de872916ce01247df8c170d421ee43dd826315ce221c305870717e601fc1d9845b0f8220ac101839f109600bc78193371242273c4fd8271084a2ac203fcbf324fa1fc442484b50cda1ca45b386591732176ca7b405da4fa1ca43f087a30d3a51dc0cc866d018e1fc442484b50e423efc32c807f17320d4c302805c80ff1f843d1869d038e49f4a3b87f1109212d432c846924e21ca45b383a10092098c5938aa115ce1ee43dd866d018e173c4348bf3123603e446388d700fe249c4cc85f111e6374c4be857d120a2b9452980d707fe22ea03fc7e10f761e8c57387b9164e1a743f88849096a49f43948b6728ee01241d081c7123603e403f891d01ea03bc1b1865904c62a8433687211f7e1b6c3838f7d0afa266c0fd8b1504da0db43e0457d93de295c2be491ba0b628ea434c66d0c0a031a3f0d27d0e5211a433680c70fe221243908fbf0c1624a2336c7f1109212d42df85c528c619b43eec60517e119b63f88849096a16fca3185c50f4618145f9457d8cb22204181866d120a375225acbff0f462ff2063d463096a031c48d87dd0afa2d223eed463096a031c3f887dd0f82212c017832b104649f43908fbf28ee134402c87290e0e1e8c34e8b6717320eb4a7c83f308363ef41d0854512f231e22a2cd09195e151436147dda8c612d406387f1064a16d6425802e8afb49f43908fbf17a613443948b65182e208c3f8870719d601243e0884b005e0cac5cb83ad29f20fcc20d8fbd250e21fc1d0830908f625ec4bc89a129e61f7429544b5a4fa1c847df87f11092098c43488670f462ff41308bd2818f518c02c927d0e423efc39487f1109212d43e0891b0b6a305c5718a9d16462ff45b28bd3169213442be8d09195e26dc28b85df0d461a94063889b0bb2033431a88be8afb49f43948b6517a6246c5a480490e423efc26887f110922ff460b87070f3e24844cf852b0a4e1f843ee84eb18d6481c2be822507320e841358b971f7a07d420d8d828b6b518c02c927d0e423efc3f887a317aa13442da492997fa)) (q (ReplayFast.packedGroup 6 0x19640208ae710f609e456d82610c0a2b3a13cc27906f20ecc56383ad1576036c56f86091566076c55b8721159600e43028acf1c0e23c445a830086f309e41c680db15be1c8401d803715de01040608ae7156e0a7c3028acb18c61c6c0fa8f15132e09b213cc27908ee2b5a13cc0db15be18245598605159e01645658037007209e41bc89c71396322c47a85fb1576033c0978393073e2afc0ed8ab68bf7036c56f8037007a042c573871b0b622adc641852486f318bc2df80db15be4f4c2ec8abb0982042c6f18ae70e362ada13cc0db15be1c843028acf0c5e16fc3048ab300b200ec01b8279157e0de44cf89a7195e199c9e985d9157613046f186d5156e07d41cc826c86f33c54180427981b62b7c565914f0e4200dc01e81db04f2149c78a84c115ce1f9c0af87f5036e3e3213cc0db15be076c55b8605159e18bc2df86091566016401b8039133e269c65788f527a617743e08abb01862b1c66c8aee81b720c457580db0e1217ec5698aeb101e036c3838605159e00ec01b8039108a2b2c1c686090e262acc55b94390baa2afc55d83232851036e2fd8ad315d6203c36d803b007a1b8c353869f15c62b6c06d83790de21e7c3d48ae70e563cdc404884504f2230c4b686050da21b4c913875d949e1d72371d31f06f22b6c50782d70bf62b4c5758037007a2b2c30286e3159d0de650889590cce17ec5698aeb101e1b6c01d80370072229c55d85d5156e276413681f515822afc1bb8379065600bc69f843f158d2b0630483ad0c0a457a4ecc80f0bf62b4c57586091566175455b838d07420e644228ac7157e1cac24248a79422256450788f315d6203c4538acf15822afc4ec838d072239dc55b4ac195d6203c2fd8ad3006e00e4304943915662adc0679298914f2bac2fd860515a5203e4078aea88330eec651872d042e1064541480f860220c44078adb00761ea47368aef189e221c4258a59158e0194561480f901e2adc01d803d15de0104443884b15ce2b1c56187a90e2220c46de8064901f17ec569809315dd1c2656d8709060117ee01e803b08ee2b5c2e28837007219a42fd89d3189e2904571884715dd11de4248aee86032b9c0208aee84d721f4437409d8c5e2f6a04dc24922fa0ea46f3409997fe01046004097a7d2163c4074079985e13844374077a51e1e4c663887080eb23a4428813880ab33bc23b4053aa0a01645fb85ff173a2fa441d81cb07fd00960288025006e229a028cb2f201e2cac0208b2701362c4c04c807500ee014c03c805100aa025c63a803f1615026e597826b15ee2cac04c807900ee01d402a805100a60104049860510922c9c5118b0f162e0c04585409996562cbc020887d164d025e597809710f62cac1358af70082324c5808b26812f2cbc1358af716561ca404d807900ee01d402a809900a2014c0208b27012e440c5838ac1161e212c5818439013a2c4c04994fd0c12288c5858aff15e6134438a839720ce436c240409d8132027432f8ead1a392b06583826b15ee2cac394860b0c0a2bcc589804d06a60ba457f409784d62bdc595809b012e02641c683c3079a0f241db8afb15e62c1c57f843f064612044bd88ef12a632a45898605288e2c3a55ad3af1d05292e2f585ed09be003c1af426b84d62caa15ec41b23e109ae03a807700a601e4028805504d631d415e80a5162e2c3c5858b2f0082292c59342bd965e0af48074ab18fde2a8e423807e857b0af4585807500ee014c03c805100aa09ac63a8b2f00822c9c38886071626544458f42bd961601d403b805300f2014402a826b18ea2cbc0208b2715e60af43028b12953f033c67f4a39875a42ea493c88b15691dbe6b984808ac313744e1426b96562a7c029805500ea01dc03c80511562288c3b781f504d6158438b8af88ac3014c03c805500ee014403a8a39013602747ec85f114562cbc0208b2700fe1d843f5426b80a601e402a807700a201d454f8a391562288c350876f03ea096404d809d071a09ac3838725164e01fc585876115461fac57d8a2b112617c463786bf165e2c3c4098849162e15843058af313720e64583845b15fd158604d887b0cb23a2a135c38d108a21ec13589271ba63c4c59788490cb22c5a135c38d00a6015403a807700f201445588a2304d61c5c1328b270ac2057c57d426b8ede07d404d809704d608941c6884510f6025c04e87010dfe13ac3cf8ac10a522c2a560c09b013a268451587ef15f12ac63b781f5153e026c04b809d16162cac3908ac1164e01fc38d8ab11fb209ac1c68225229e1c0443d84eb271e40f2558c7210136027449385f105ae28ac3f5875f15621b42560caf116551dbe5958b2f00822c9c43e876e9547014c03c805500ee014403a8a9f1472026c04e87070e421fac5518a228edf2cbc0208b27153e1dbc57d805300f2015403b805100ea28e456e8a2b112626843e88b1b0e421b542608041164e2c2c38d90669547422c3e8476f96562a8c1ae83c50edd2a8e566876f95e62cbc5958b0d153e0104425876f164e2c0c5838add074228cc458932715822a8a586caf1164e2cbc3b78b0190fe2c1a57ccb2715e301045974add80a601e402a807700a201d451c87d900fe026c04e87ed207a1d7c3b087070da62c6a566ca9f1656014c03c805500ee014403a8a39013602741e280e302be0d645858b0f164e) (ReplayFast.packedGroup 6 0x734205450f82b21ddc930810f1ff628dc1c287951082230a08ecb6b00b22f643058b4f009218145fb8817102613ac28780911656094c7fd8bc7023a21ec42091df0be6275c62b88f514ae14f43e04b2b844a2fdc1278b9d0cbe3a6a3c4c06d0f120afc5414b2780b2042c60f88db1dbe2daa46dc217078638cc6f145778afe15dc294480391b622fa3acc72d0b730ea486945919006163e02c85eb0eb115ce02c806f0c8a15cc2f686070da2039c83080a30e5a16e42c8858f0c052c7e02c85eb163d036e30a88130cb2036c4374b2399122b5478e8014963f1d644324b1b8a5e205c68588a71573186407e475995721d6402c4405855e101258cc2970532154a07ec81911762afc1f782970532231c07e8a1095830fa452fc3e70c32229a401c0590bd617b407289130dae0864108835700e6021c43285731e7e200c2c785b889af153426b4739909a18fe03f8f68891b20c41c38385044a18fa1a7c739074e333c1c19161022a093c1a7811314be529c1ad848d0bd24f0487e458d8b1a37ea0b7cb1910962ec466e8c01154a25844da8a170ea23c943ab8bd70eca14cc298816f15820cc452d8dd31b4a18cc30c8abf07dd26c64d881e89633337440d86ad0d5e335452a89b502de2f5a58bcadb162d2b0650b89b510de21d440d881d089a112c3ab88ad9f9a02020b7cc010fb221f409285b1184222b40b790330ec614bca6c8a28915b1d9495c8a29144e285c6528751103621ba0b7c87d154a212c5d88adb162614c458b86331f9a207441285cd19aa22b444b8a5502de2b047ff4b1791762afc5088875066629544b083ee9627189c31281a50c6622fa587cb6926e62e6a586ccc706892c2e2c6925e916f07140df88b711752c1e1a98bbc92333b2409b90cb14ae315c2fe8b030bea000c02c893514b6374c0cc92b50be62c1c317817313a22dcc52b89c51232269a583cbfb1a722f32581cec917d62f6c3178d6696031004a524aff8082304434f86728c7f10c437244af84b250ec25787a90c7d2be650888ba95eb1c4c57c46738ce630223ccc8c7117503a65ae80e916a22ccc5ac8af51b1a1e6257dca9916d52be627b823101f60e6472890a113ae208c8764a9997ee2f645a78805170902ee5f78bfb01762d1a378c5ff20711b96948914c8c7f08c44378a5712a6315c6cd86eb1d0a1bc441088230c7e2a345e58b41073223dc7e086e5089e03cc57b405180a22a6253ec05114f907a60288ef4806f00dc0f44553806e01442a942ad80a20ab212ec05104b9027e01b8051013d195601b80510ca90206028803701010d96028803706c926b601b805113590aee0288037057502d602880b4853700dc028829a8b8301442e048c580a22312505c05114151326028803709910a4601b805105211b2602880370d9100ce028803700652bde01b80511f9d230601b80511181048e02880370245002601b805100112bce01b8051216113e601b805109f12bc60288037297126c601b80511361100e028840295df0144a5f4aeb806e35624d7c051135d263e01b898e95cf00dc783430b80a20c2a196c03706592b8e01b805118c92b7e01b8ed08d6b014401b86b495bb014401b91be95b700dc0288ef695af00dc8684ad3806e014487a440580a21012567c03700a23ba20d2c03703492b360288037216500b601b805100592b2e01b80511b2d2b1e01b8f1e9587014461949bb80a200dc4dd4ac1806e014480b4abf80a200dc7974abb806e32020b3c03702cd228e01b88a2912f00dc44b4ab780a200dc7914ab3806e01447b8489b806e226a508c037186d283e01b8051184d218601b805110c1231e0288037118d229602888a480bf014402f48bf80a222fa4ecc051187522ee02888ba934f00dc785499780a23502453c03700a234ba407c05118a512ee60a8bf717b248ec60d8b4f01f612ea3e6c2bf1d051f161a98b348e131e7c43a46e38cbe2ee22a5cd9d1999095e445854b07920c6c3e282568d1b13dc65045fb981a2fa4a3e81cb0d850b261c382c90705174e6018c0d17d216fc0e58e188a4f1a747af8bf2896b04dc98344779712220c180c56f173109e69588bb0833b2e345d1819d15c1036e96086590969025606c835a807b2d6c02c8b5f0ba63d8201bc03715d500ee741886506322a3a01cc3af13c900de56580371fda0254569865f012a2b4c4198301007200f42fc89d3191600ec55d8f150e2a17ec56d403b807a0254569803b1d362afc01e809515a620cc01c85f918ae295c4e98c8b0602036c56f887d1e2a1c5438d8adb156e1f34a694037959e00dc56d809515a60c0401e85271bd900de13c8ab3006e2b1c1e58476806f0c043ec80db15be09e4559809508d216245698acf006e00e401e85b10a4e149426087e7111e168c3bd8ae28a4f00e44ce8c9b04b511de06d8adf0e42440c57743798e4252ba13cc11f0c1e025601b8039007a09e456d8acb0c122acc23b8ac7012a2adc38c8605159e134429389a711ea1f0204ac4770c122acc06d8adf06f22b2c13c8adb007600dc01c94dd29fa2aec3028abf03ba2b3c19184d1019e43ec40e809488ef036c56f83791926182455980db15be0de4565827915b600dc01e8ab70e32181456784d10d1a149c55d899f077e057c6848ae714fe2b8c426812915ad0de6577837910922b5a1bccacb15de))) (q (q (ReplayFast.packedGroup 6 0x10b452b8d9b23ce29646f889e714aa285c4da896118ae224c52d8819102e20544098797262a1e043f48d7f0a6614c47e68f310ea222ec5718bcb053228440a68b1b1ffa02e23dbc753173108d6297853300f22054409814d15b6052404087b7046924ce2b2818290bb20641fc8149204211f2420c817102a3d22417cbcf10562dca401c82b16e11fde5bf882b180d035e40180d68feb082493647e19676220c34e47cd81220234a4a47c590264834437477f970220ac33946f796c220ac5a846d596f220ac5fc458f94ae29644a98df11afe1f92214cb411772257c5e5435790fa394a174c77f16e10b3e07d8d892a25047602c841709be1b541ab85ec818f03c45a6407980f2031c08e82cf0f0a10a2167c11d018e01e417484290e0e016436986d109be0b3c3e68a8e859f01e408e8707018e0ba4368884b00b2137c4238c191092300443283f3150e0b3c5e24429a4d20492174c11d10960474423807908523062167c07917620b3c5528819102e204c21c88010cb20ba2214c079176221ec1678b83154a047440c8817102621240928c0111122f1466e843907ea2004174ca5512c226d452f8426859f01e455280c70d660474383852d00b2173c19a858f0b2220bc424884b09be30044238bb117ae003c848891318322c7c5b481650a5e21ec38988a5024a304c14a8889178a0b3c18183f714c22e6a03cc0c7023a1c1c296805900f2163c2c884df09ba003c4898b1f108211d203cc7c5005e1bdc02c811d0e0e031c03c8ff7026e0ba430586050082205c4098847109201fc764886f14ae295452d8a5d12a6315c4b08dd311624f2442084290fc239a42d347e18e1e34e45f947c5909604723bfcb6d0f8a2dda37bc059023a031c03c8ff7026e0ba430586050082204c424884728723b2497f8a5714aa296c52e895312c2374c458884b08533b2409b8817005e118421d893312aa0f3c9e49245049a18640b943cf97024acc42e42e99fee0164302870700822f0c5dc86e3176a1c3c1748bbe86ff03ec56888b285d32dc402c860b1676205c409927113b607745c480fb1166275c62b895914ae3604236886e80f3016408e87070082031c40b881305d211a442489a50c16211c881860500fe0e34a1d8a69044a212c0178ec90fc221f403c8a5712a602147b5871b16a50ba602c811d0e0e01040638813025650ec287884700fe21240b58177229e181443d8ec910de2974458884b052300bc21c8b090efd05de020884700fe016440983cf0c0a29a40db824f06fe13742f4884b1bf600bc09b81431f3905ae37b8b568257182c02c40c7823a031c94f804119f20164383812b0ce618141b68bcf0e1e301430581cd168a013428a8b9328da2c1a095c04110562e0438a8b72818f047417480c7181625045b440c7823a0ba421481770fea0fcc20a800f176215240958b4d178a10e45fa8aa51032205c4099307239a071c68e80c714ae295452d8c5712c2374c2f983e90d2e12c430c816b052104ae02c80e3178a10e43228bf51032205c40985ed260e473426c8d1d14ae29548978c5712c208242fa812b07d11fd608e82e908522f140bb8c0b00b21fd45fa811d0e0e206440b8b4d17ae1c2c609809b1736409450647f581c648e2214c4290239176e5a6805910962ec4444841b17ea205c2ed8b9b24220e9c07286cf800a21945478319092910a602c82e90851022620d80888853106c60594ab17ae222438c870b16d2304c044c08b011219144324177823a0ba4605870700b210a460e8bd70e321c2c5b48c1302ee21244238c01183214c429786cf083604d418d808b275e2192367c0591912299c00a818d10962ec44248c010c0e2d345528bc501362e6c1cb84391032204c0e388811002295c52e89531162120423e8e95080b17045074177823a01643038b4d17ae2a9419a87071032204c43d888919ba2f140e3809b17364b9c1cb8cc114ae296c52e89531ba622c47e083730d2e0f7c2aa848108fa0b440bb8a0f0b821012214d4a905d301643028707187e016402084290c163abc67c804d0786125c367871517862fcc608835305d22e62367cbb517962f441a982e91715125e59e87150d3910a65f68707187e2ef402c86731106212c01788130c162f3c5a285b1038e197c7568ea4859f0164588941700e603943fa84dd085235b41088a371646525456a809129ae45ac7268807059e125c892442980b21374588941700e603943678773064210a43088b23011a28dc151824f03e51fd602c8b11282e01cc07286d50da217b410880070f9e18445918a370f57142c79f43c181c60f0410b835c8a8751547418543063d118e27b84628f3b182c0268ebf11b64b5ca1a46f7976a1c6c5e1453d9ac6367c594450f96a22dcc38d8b80823b308408e8c1500b218143058bd9248e1c4c3878b6b183e47ac30d8243a3d62fdc40b83b72492477c65d9289109e27d460d411d984204749258c0d17b21c6438a8b6b132a307a08ecc210e0e2c9c5c2811d00b2182c5a7860504861eaca488b9d08172fdc07d8393102e204c8ef88b313ae315c4ac8a571b0221bc112879c848701348f5861b1a6e15643fd9114839b090c724411d964e2e143838059102e2dac302860b17b229a438d81b7183e137c26e85e9023a22840ac91df0a1e093c0f686f70c36127c54187f50fee) (ReplayFast.packedGroup 6 0x26d47e6896114ba14bc299853101722a9402c82fd060602040df814d034603f47f740f1902e02e432c8813100229544da8fcd14ba22c44b0852f0a6611a49838aa51032240c0e384350606020445d814d03460fbc078811d8532284208cc4c11b8902e605c811902be04ac56780590c161c84a7e83ad0a5a01641a08aab010e227c37c85e9097d04660af80b929fa04ac17583ad159e01643059141068204644478ec3034e122c1c280ef0c9e09440c58913000e0472128c0790a5a016440b88130bce17a40438343097e2fdc5ec8b4f16d613ac2fa89cd009242720d3c34129fa0bac1d6852d00b249e48f885e9010e12fc44f850904a24c6c8c3801522da069c24d411982be04ac8a0887b00b22b3c05c860b06820bac1d6852d102e204c4238849187e216403f8ec906b621bc2f4808714ae296c25f8c571ba613ac54e85f3085102e60af812b075a2b3c03c852d00b2205c40981190c16450443d827b0082211c424884b187e216403f8ec9005e4b541ad90af14ae296c2f48d9b1ba616448f3921f270e1d8405c427b82be04ac08c8079159e450443d827a8687194c3158ec884f7205c40a8bf7182a2a0c5ec411982be04ac1d68acf00f2016440b881504f60d0c395873117ee305432f8bd903a2089463f860b02310d0e13d8acf25da09ec9068acf0a2109ee02c860b159e2124764884b005e0104423807f02be04ac03c8059102e20544098243026e4b5452b8a5b18ae366c6e9921f215e2554375822518fe03bc51b8d390851090e02083ad057a221c247827b08b504ae0af8acf00f204ac1218041108e2124425807f06860dfc764918908c60f845e58bd3179a2f545e883b310fa37f4237804488c70dfc1a182430082211c03f884b109204ac0af8acf00f2205c764918910560f843cb90af110e0ecc020884700fe01e402c881304d621f42d88a5914b637c46e98d7f0fde1a6c3af82f703721294543841d09be29ec36b81ed05910f86415802f102604dc96a8a5714ba366c458921f23ce1cbc148437f8686090c425802f0082211c03f88490256057c5678079102e204c4d28ec9231204dc96a8a5714b629746cd8dd31162487c9e490af214e2c247ce861916850d0e121884b005e2124095815f102653f41a18b3d179a2dcc41782930e4226945da434382be090c424884b005e04ac409834316661bdc5a88b5f0e420a4c4d28b568687057c12188471092212c017804100fe04ac56783430d661c844d2885d026e24e21a1cec900fe01e4409877f06da1fdc36a826b10fa16c40fc8531008a296c22a87610562000c6e982ff0caa2d12121c12b02be2b3c5a78bd92496090c390949116d629a411281b709820d0c3cf88a109d601e440b881317ee40b44ce8c9b23be17ca1a1c4c124961c84a488b6b169e01e45c291df06863fec4e685bb0f890d0e1cf80491026194409b886f14ae23bc2f88cff068609b2121c24317b22b3c03c8817102a2fdc52f8c148487057c567852d0f3e492c1f0923b0ee63cdc121875c82bf04ac0af425794ae254c442415f88c6057c5c58b9d14f2197c40b8041108e21244258b99172e01fc5c8802f10fa376c2978533164a011452a8a5b12c226d450b8dd31f9a342c55c8da482bf118c32f8acf102e057c59e88b318ae295c12b8041108e51aa12bcbd902bf118c32f8acf00f2205c40984ab04ae0dfc5a7861b11660efc62b8a57115e21bc017884f0976057c03f44ab8cbe01e440b88130082211c424884b00fe00bc224887914ae295452c8a5b18ae285c6f88dd311662c843ff92bb14da1a745a1852f0b6221f4685903513621a6a231cacf10262d045c78bcb0956095c1b68041108e212442586b317e62fc476485b110fa335421d8a571fee118c5ae44ab959e2f2c5c78a8d00f201642e7881710260cd45fb8041108e21244258bf317e201fc7648beb005e16c443e852f19aa0d5c52a87610eca26d449d8fcd00bd118e024839900f201642e788191026254c4d08d9b1f823b5c29485770956153426b89891326139c4638505237214da1bfc87b241a04dc71b8c9116d61c945164257959e206440b88132496095c390812b169e118c43d914f071a483409b91eb17ee477c1bf8a6888c704ac5a7924b04ae2b3c2058b8484af0164231860b00b22b3c03c8ad114c22dac12b861a88c72f6456780590c162d3c378802f08922e141c9846318291bc602c860b10a2213c3784ad195323052567c60500b124e603c80590b9e205c409893915022cec5da8bc11776012432c852f0b62335452b8a55134226d450b8eab1f9a342c564c05f132124e603c80590b9e204c032830914b229746f888b10f361fbc811893b12723d142a8881300ca295450b896108720c2440c8d0b0e8a0f9c1fc805f1f66240c548485d808249c4425802f1092211c02c85cf10262a8434e809916ce2f0c60b89030a5e071c1d0843905260c0c42e805f12752a0e32f8cbb15920742530c817102a30545ec8bf72476297e8ef8f48848730545ec9247048528de5e59379008a2f32231c46317ed28b602c8819102a2d3c60a8bd91d3e0d9a506c04113cf181490d480390062ef24afc02f251610e440149558082296c6e9860523b6169a4a0ca2d1afd1e5e6028bed1e2221045e74781959e289a08cd07d113e06c408c442d8aca335205cc0791d92)) (q (ReplayFast.packedGroup 6 0x3124601809914fe2a4a041c083017206165dd8887180505de227902e82b70efc44588870e5e085c304804d25ae0a24a0283151bc642440c2824682b340645289030827b088c10b8233009a04f489640b982ee300a006c72b021635b4527800d10a6056430280b882b3042c6b68a4f04360b1415f815908be056a0acc72b02b22c8c7264233842e1cbc1e1828505120b941618a351b06500a0bbc469010621ec0bb884b1c8a08cc5f58d1d14ae366c126872f042e4f3c5fe83c317d602640418bcd155a2fec3da88db0c1d0936041887b109608cc5f58833005e02645af8bcd041a2752119c46910963914017809901262d7c5e6820d0966289c5198ca5116234ac8ab8609058105de04c8b7902ee024c5af820d179a12cc51988b1204616d2106c041154505de0208aa302ee2fec7648beb16f2026410682330c1617f44ed883308d22e4408d8323071e41bc4968a5709d6254c4e4919884671c845a1835329222e42106cbeb1066020c764809910f62d7c4378a591be212cc5e6417781321ea45f588331d9205dc52b826a82ef2f34060cd9b18ae1df2041c083177605dc1b18835087e08340608bfb18060264119887f0f52024c2ea8871049a353c5bc40c1980605dc1068b4301062eec0608beb072e10fc41a8099108e212c43f8bfd005e095c88640c18e4208345a18083177605dc21f8835179a04dc60180990182211c5af8bfd116a2964886420d84a208345fd4251a7be020c0bb8c0304671b6c5dd8b5f072a20d404c887f06fe16d20bbc0831776300c04c887f179a08cc5f581770c16162476485fd1bba2fea0bbc23317d620cc5c894391806020c5dd809910fe09445fd8721229e45045bc817710962472128c23317d62e44a1c8b5f180602645e6871b01062eec43f84f704a239141be8a9284672e44a1c8c0300822f3404c8b5f01062eec3048847168601fc11983ad1096453c302915f005e2fec0fa8831125108ce3048b431806020c5dd809910fe2de44258605005e391414e8bdc841b18242c441a38082300a041c23317fe1cac42283cb168632445bc846914a6068c5fd8ebf16be2f340418805041908ce0d18bfb1d7e2d7c5488711179a020c3058b430c0a2fac76484f70fc62b344ce41a39d7e1c8466f861d16f2300c04c884710fa068a041c05901062fec176827a81072f3460082331d7e2d7c36d834316860c0c66f896d17fe020c2428b9110fa0e64128802f06ff0cac224868081070efc0418b430db62d7c2fe8beb15ea2e4429f91011f924ab466c8c0286870f2c30488450bfa2fac3958ec917fe21f46ee430398023afc02c823304a200bc05782ed90fa0b5604c8c0284f730041198ebf0e42337c057802f04a3212c6014233906220d45fd9047172108363028bea83472d7c5c88391066a068a0dfc71b0ec2409c3e841a39802212c0178b91008201fc617883514ae24744a980591e7a182c302824c82f3304c9d38041182104ae0c485d681735424369400d8e3e003203cc0b900f228fa07ec05900de137c05180e70bd9026e7e6892b120901e604d80b900f2204c5eb887d01fa212466e817919aa1cfc09541798f461f649348cdd0859057e54391ca825729543a2816e813702e404d8bc502be4a7c02c80fd0836479460e8889025614b40bc808903461914547885b06323a0c24a83a7037e08d42f38629041a08ca11ac51d0dea47a2119c4bf04664dd458591a915aa1c12119ca6f1cf216320dfc5e500b1068e20d888900b24cd4432878b000a039431485ed09c608720bcc0b901fa337404d8bc502be4a7c20d884b17623074444807900b2204c609817910ca1e2c002808b01ca2da490881a7173505e64448645151e216c04583190e6e3a0a0afc0fd1092026429785310172212c5d88c1d01362f14444812b154a01e402c881710261e1401d815f18262e0c3d981a3150e219466e862d151e0a9c18c8e830e5a2da40d38b9b037e21e42188abf093a0ff47e68149076212844f18b4d037205e20dfc0b9154a205c52b8a551b3626d411a8622834f48244b741a38f0a14b402c84df0ae504ae05c8c210172026c5e2812b17ae2fd460e807900b2205c42480990076062c609403b8f0a2224588871f150e00ea0c5c4f711f9057e20d8b1e825702e45fa8c1d00b2308494f88491112026420d86690256022c322878b10c904ae05c929f00b2308420d91e50bb62da204dc0b90dc210e404d40fd81723082078c1c707421f048bb8132818f0a5c14a8080813702e460e8aa5102e204c0788b6901fa30040c585330a5e19644008a5714aa29746cd8961136a22c47e6815f07ee0fd445f8b8301360a5c14c8081113606fc0d1812b018d026e05c8aa50a5e22ec299881907de053411a8adb01022b4c60988ff04661c9c04d8b9a831702e40788469260e2a9402c85cf1032205c40a8813180214c4299852f0cb2200452a8a5d12c226d450b8fcd02be0fdc1fa85c100be24fc49d830d05aa0b4414b8b170ea21adc466415f81722a9440c8817158103f605c8f2c81e302e417680b908d24c1c5528819102e204c29885330a5e19644008a5514ba25844da88b11f9a03c45a680fd0256057c14a83f707cd057e45d88c715a60a5c47f8227162d04ae05c8469260e01640df814d090211fc922838d07e6428c5c140fd902e1964409880114aa) (ReplayFast.packedGroup 6 0x2fa40368bf710660cbc43d8075170a1b2c037928f1a7a13aca09877680df02943908075170a0efc0368453183e2fa45fb8bd9109a434c60d941916d6168c0fc80ef291a4c6c2cd806e80eb2f6403680a508a6273460f832f10f6477c428802f19de2fa402c846917ee20cc6a1860f023e53f4017832517b201b45fb8ddb0e4220cc3598aa9173a4a3c4578d3d0246295c52c89a709d627ac62b86390c761c04450869b0ffe08943cf8abb03d20bec14682e080db2f64036872b00ea2dac04c810b19122e143048b4f073e04f47fd888b173a0a7c3028147106a0c8c6318be903ea28bc00b87931f1a300c4a1894b0f3e214465288f3251e01dc43c8689153d04f60368099021618245a78b85249204f43028bc7057e2fa209ec06d24922f1c3048b4f0132042c5c280110a0618145f495051b690266304809882732134601409997b201d45b58c150e263f6c036872b169e04e47fd8c91173a18145c2823117d20294a828323034202642df81f5105a3cdc9d94139969e2f1c9248651027204f4302817c827b2f6403a8b6b182a1c4c302806d0e56140c008807516d60e845ec804917d254142df8dab1c2227bc5c28a39075a3bea03ac06d0c1247ac5a78bc7249201d409c860500b22fa405280992a0a140c2df8dab1c2227bc5c289c5049504e630280a511d101d603691eb2492182408581db0c0a01d2036cbd9183e1814906817f00da076c30482d510a2056c09e813882b72f6460f860502fe01b40ed82d510a24a3c0178b9d106a1c84304804d241a2fa4649815b07920bb452b873910e10bb65a78b9d170a0e4c4a3895328b2019c76342d597b2307c302817f00da18245a781db241a2fa404c82e511d227bc649815b138a4f4c5c2417f9fb6305405295050a06255a036c609183e2f645b5871b139a48345a7804900da37c464591a30a5613ac26088a10fce1e7c8a1406d983e18145b58b4f05aa1c849068bd913e22964172885105da2e74228884d02fe5064316806c85db21440178739185d05fe4f88bd9183e181490682e502fe214452c89c716d62d3c16a872117d20164228884d18365064886806d103a13a44fc842485cb54142818da482ff10c460f860516d62d3c16a8721241a01645ec8851251e2134a0c806d0c5a13a44fc8da50fce21ac2b69223082e0d3a036c721076621344c6862b1cf20e143008ec1114201b40bf90e485ab1c845ec8bc7116a178c4be950522ae214494442c3a3d6186a160c85117650afe42892ef005d0ab657d8b9c851301243e0427b8f0e4ee205ec073082e06241ad406f814a1c841df860f26c2337c428806f09d2347c2b684b9082e01cc3e7877680df183c9b0862b217608648d9806f09b63b0405e80950932251212bc9fd117504f646d813c84a303240688af8849b197c5ae423b80f239fa0c2c8a3047503c60248435030a03c204bc31b0e4e025c37e42478c9a35fc5ac42238b6235fc963852a8387133c45d41c18b622f420d1c5071ce504261da8109070d0616472886082370a1415f828680230b540088c0281071ebc507401181322f740088b5f01062fe44238bfd0ec218145e681f917d502e641a84091eaa354a04ccc03108e026443e804101062fe45fe807f1aee2f3202ec4d10f5901464ff908b0b1500465e6805d0e5252440288bbb180606143048b43038e0264441801117ba02e431c863b01062fe45488b9102360e5c0d186630cca2b8c3b789ac8347014408d8bbb00ba1ca460181850c122d0c0e3801117ba02642d8808317f2220c34d89ef13d626846528ded1d1a21d20c2c01117ba300c04c85b101062fe40288bbb110602e431c863b00ba1ca45488beb0bfa3b240c2811b024627ac5138a631bb626b20c2d4fd00b9048e4198ca5193621d474683da80bb2f345fd80511806020c5fc801117ba02645dd8883044501466018041013200445ee80b904b2020c5fc8a9108d20f2444391031096211ca7f8707005e2ff402e8e23179a29fc3b089fb1a123174514874f18c2153c14b82950b6218ec18587ea80230944091818517f6004471b8050802306145fd812300224454028c60517fe091c5f5401181061b545bc8bf9179a06145fd870b0d3e02e4316825915222e4441c81a317fe16c43028beb00a207044fd8a27128623ac4ce93211bde13043418393064600441a5868f03861ae415641c19106071c2d88b9110720e4c385869f023e2a44562805113f627ac4bb88eb0fe64c84882869b281e07040988661004906160918c9329fa18141268bba8247095c5fd94fd0c0a2fac091818484af18145f581a317fe091e0418bf9271a2f3205cc0b917ba2f34123872917f6068c5ff808317f218149c68bea848f02e45ee82470c162d0c302884517d60f241db81231775091e0d180b917ba2ffc6018605110e2fac5dd824704a3182c5a1424781062fe41a98b91179a4e34a7e8bfa8173300c05c8b4301062fe44148099179a1344123887b0c1246d4764859e848f02e45a18bcd0132020c5fc836f0c122fec70a8bea817302e45bc8c03109600bc04c808317f22a4412394dd0ae221ec5dd80cd179909365f5812386a62e42066c1c709a21c542d88035124627bc4f689eb019a27146798ca50d761dac0914247980602640418bf917f62f3443e822391a22a4a05cc0cf01062fe45e68fb7138e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d407c86b1132e00b4136400d800e30340198b6b001a1c645ec406f95a622ea019c06d23d653f403a400d8c0a182c5a7806d17ee20cc8ef806f173a0bac5c28007181a1c948858bc7185a2ecc12c82670ca249245548bd900ee03d40068119104a0c9c01989fb194a326c66b82df11aa154a019c60b169e0124036806f173a0bac5c28007181a1c948858bc7185a2ecc12c928504ce492c3288aa921561b0c44d84cf109e306c46588bf01962274019411980de2e7403682eb170a001c606860b169e1c948858bc7185a2ecc0068bf724921944925825904ce4a148ef8bd900ee03e4554813102310036003800c826301245018a0511e60b5c6e98667129a33fc80a85550d6226e458e89d905fa283a08cc60b169e2fdc036806f173a1c948858bc72492194400382eb249609641338c0d250a2e146168bb323be2f6403b80f910662aa436184c1109e306c465811919fe030c06585ed137618b468c411991da23c44758d07133232941a389b908d6347203bc049123610aa037c06d0e4a0d8c03a8c9100de2e1203ac60b0a4501be0038c0d04060c8c415860b169e0e6441a806d0e4a2aa4445860517b22fdc02480fb1a063fac1128229019641b460d947d00de281441386c311962bac0e1406f969e2fdc07d8323066a0e641b188f50cce25344ac813104e20d1c69d927480db48343028bf700da182c5a7800700de2dac3948077192601340e68119173a03ec09e884f10a201fc03a413d973a1ca4017928f115e07bc52b84eb12a6449c1bd411987921ca4249851480ef182c44791130c3501be8ef8c1f0c16001c6068259290e477c5fb806f0c7e213403b40e185c63cf203bc06d17ee477c037863f183e1ebc3d8879f04b2182c5a78833000e303455480110cf201dc5ce83b317b227340708a9b215a13ac0778d5d1a4606ac926931b010e15048ba85b681c31c5c4e98c571be227bc32a876d1c0901de5fb80110b8a096430591df06c6213c24f4075808a0042037cc1f000e303438b860b169e20cc5548bd9139a01d44378c1f181a1c5c52c8df100de35fa03ac01102c2171422a8ddb14b60c1417f8dd30ca901be426920a80db3054302807680872aec34d400d909e51f2003c00700da2fdc5ec91df249201bc30d800d182a491c021884f183648ec4fa8f91076e295c5b58713190d010e036800d182a491c003806f0c362d3c5fb924900ea477c5e38833005e4a2475281ef14ba03bc45894ad0b720eb49b09100801b0034003806f0ca201b45a78bf717b249248ef8bc71066214401792891d4a296c52e8dd311621a5c34d94ad00862732006c00700de19440368bf717b249248ef8011001a278434b809918290036008800700de1944036861b169e2fdc5ec8075178e00342dc82f9075a4d840218b6b22020e8402480ef1235003600880e1000e01bc328806d0c362d3c5fb8bd9249201d45e38833170a0e741498bb302320264a488a690f222dac12781b7183e01242f484dd12360034077879502ae37ea08cc01100da2fdc4198007178e01bc5a78b8505262ecc2e2924923be30547798c5714ae3e4437d40e180da183c037c06d17ee001c9248075106601bc5ce8ef90c16223c02c8be901c2037ca48878f015e29a42608bb3049e2144a4980112a0a12e46a888a113821e7c652816081c301b46778be900b22fdc5ec80072492477c5e38833182a02949a28cbb1ea20044a8289cf18ae10e422184410d1a26d44f78a0f0c460ae435890f080df001c924807500da477c5e38bf710662f641b1843f00de2e143058cef1982015465d8a5709d630544a991510e0101be003924900ea01b45fb8bd900ae182c4478cef021632ec60a400780da001c60a807500ee3fec8f5888b19222e745b5884507962a62003c0e116d6001c5ce872100de00440368bf71066046464884530c162e14534866f169e0894167411980da2fdc5ec80e116d6001c5ce806f0022307c906871b01320b943058b4f2a2603ec4e9804519161e7c9b891a281c3001c5ce872100de00440368bf710662f648f58c1f241a0264172860b0f3a2d3c5c29513072603ec4eb804512b21e7c3358d80813327bc4f58c57194a0dac0708160800f1c84037801100da2fdc1d9861d1ff621ec00394ed1a4209243cf814b0711001e60f8bd900da2fdc00885c51bb627341b1883316d61c6c003811f0c1601645f4950505ca27bc4f889eb138a315c6f88ca50bba42b40f8901901522bba003cc1f17b22dac38d8721139a01b45fb8833169e183c0248119000e0264260852b133a329464d8a43222e42b204cc7210fce17b455380e50fb9001e39085e50bce1f9c00385ad0fb901be0368bf717b201bc03a860b169e026460a813d139a051ca488b6b109a046660f871b18362c940fc8a57023252320a3c06f027a483403a860b169e01b48ef8bf7173a03ec0a3879d170a29341604147973a04f404c8c1500de01d43058b4f00da2fdc5b58399028e0efc4289361005e4a3c3bb832b1ce1051e906806d17ee20cc5c2840b10a2488a09ec099182a01bc03a860b169e01b45fb91df10663fec8f58c91124e2e745c28a69071a03ec1128e9b1b0213ac4a988a114ae1e7c428928f10f1026603780750c1601b403b8ffb23d6324415640778a3e307a03ac06d0e561c8460f851f182901be052872110a2) (ReplayFast.packedGroup 6 0x18bc32c8c15109601045d58c110b6214d20bfc6091cb105f640a80790e9d056e29786350c41055e1e38eb282a732541b5415181520dd20a3cbb5177200fc5df405b9066016c5bb902316b904f65c58bd116b2334c5e9413994ca2ee2098cbcb106e2f42097c69d1b562f0a091c719216d046e1cf8ed48233329443a40f596e6033c59e40ed9b4a27bc4e280cb01d9037e60280cb9062255a05ac0ab02d2054203ec1530572283a03bcdf100fe12ca03ac0750b9e016400380410b7e2f542938093181213446c34075838e18bc44185d080d7212400840679096001a02ac375129e04ba029cb97171634545ca403398ba243c3a7875106620096299852f052a2be200ec833139e315c6578a571aa2177426588c0803729544da8a57138a18dc2ee81690c45003641985bf1aa227046528c9b130601ac16f8a3b0c4602c45774007803a00cc304801b004a001c0068be903962f6402c8c0d17ee17fc41995051af20ffc60a84eb1c7900ce0038c0d17b200340128075002100760068be9004a00442df801d000e072c5ec8059181a2aa45a7804d00a62e1411e8ceb019e177c4e089c7139631c462488b129fa3f6c60a803328961a7c3858671064e0ca40fa820506760cdc5d98055044a39b446486eb183e13c43df8519112e2bdc5e3893f0376110c186847880ab0edc1c1828504fe44c4218873105ee2f1c29d847a80a72f640068025002200740038c0d00aa00741d68bd9001a2fa401280110b7e001c0e58059181a3f6c60a869f0e1615144e789ed141245645fb806700a6490c89f82251cda232460f84eb1c6e180c43d95050ca61a5c8f5865080a700945ec800d182a001c606870b0d3e014a033c02517b2003460a801d000e303438583ad0d3e457c029c1f52a0a174a00dc00d17d2009400885bf003a001c0e58bd900b2303460d947d00a62ecc0338b6b0e3201dc60a807d047a0eb400d85450cf6457c52a8411188e0e0c25a943680fb00345f4800728fa00940088c0d17b2019c5b5871900ee305491d89751fc901de03b806716d6014c5d98c1b004a0074003800d17d2072c02c8c0d00360bac6a5407797b200345f48007181a019c5b5871928fa009400885bf170a541485b4067803a53f4003947d004a00445ec800d17d2303460a923b0e1625d45fb860917b2001c6068c150e1648ec7ed8077170a00741db947d001a2fa401280110b7e072c02c8b4f009a033c0ca85df241627044e3873118e231248a68067289501de00e805317660edc003947d183600345f48025002216fc0e58bd900b2303400d80771fb6305491d870b0a8a282452a914d044a0e0c218924914d501de0128011003a2f640068007181a0156175807480a700941ea8852804b2f640068be900b2001c6068851005e00945c2832500aa2dac9428719109a17ec502894d00a618245a7839f1659014e5fb8cef106601da012c01d001a0294175800727010076003800d17d2072c5ec8c0d173a00745b5807d0c122fdc6778053014a214401780b501be307c9068ddb004902d65ce800d00a6214401780a500fa001c00e883504be492490683cb124d014e03e860923be00346778bf7000e30345ec801d16d61c645ce883517d20044a8280531af213ac60a807501be1c945c292851f560c8c03b407d800e30345ec800d17d22e7400e8b6b169e51445c2807d014a213406f92d280fb001c6068bd9001a2fa45ce801d16d62d3ca288b850e32072c02c801111d254141df8843138e31246458ed7139a037c4458c15289625c40fa807d176500765ec800d000e303400e804d016a0044474851900eb01d460f40b5801a001c02ac84d046d00765ec800d17d2001c606860917ee477c02a8c15014a007202ac60923be00346778bf7023e2e740038be903962f6402c8c0d15521ca402a8c1f241a273438a88a918062144017928f027a22f409180ff13f627044f58ad70bbe3b8c81a88d704ba034a02ac729001a33bc5ce883501be2e1419180b523d63eac2758054816b00345f48059000e1394a3e9505273101de02c947d208617ea03ad20d00ea2fa2012cbf7183e1c6441a89cd23be22bc0ac8a5714b6224c4e289a118ae374c28b8ee30a561ffc81a802480eb54141728473108501b63d8822d11ed00ce0068be900b2001c6068c15014a1a7c00885bf20a500365ec860500662e740038c0d001a305434f8fdb0c162d3c5fb806d16d619b457a406d806601b430582c28067003460a8fdb00da182c5a78007181a2aa4019887b2492445488583b316d618143838bd9248e2fdc8ef8049159a23ac4ce8d69212601d44e98c4f0e1a2324112822b0592154c4628b8518fe227c9a8407595522dac5fb860b169e003460a8fdb000e30342f98a9b0bf2172407780f9070a265c21893f10dc900ce1b38007181a003460a869f1fb601b43058b4f155217bc32f8bd9248e1c2c15b8033178e47ac1d98b6b00922b34475899d1ad202d452b8d1d08620e1407785f913a6313c4648225118a41f45c24033801a30540038c0d17b21c2c32f869f056e17bc923860b009a01b45a78aa900662dac3988077044a01d203bc3b70bde0b2408d8285044231fc83e84311ef501d60068c15000e30345ec870b0cbe1a7c48881d10b8a04e2019c1c70e16197c1d08049159a27ac48f88eb133a155414481331ad2)) (q (ReplayFast.packedGroup 6 0x36e020884710f6019c164801100fe05840228a5701de315c64c836b11f213aca3a883d0df9027616482cf0c1620cc00885ef00ce00bc085809d29fa0eb41758341155601fc0618087094e227c11280db16761f8434e83691665036e03f80db177a2d846048bcf03ee12ca06dccf900fe197c033802f01b650c40e3814b06022d9c5508bd5009204cc47888eb1332322c64d826d04de405485681fb05fa154a0a5c1c70b8a1d844418247145628a4518889318ae285c6e98fb5215a391c58c8c6081b72d5c5e08bc3148e2ed204ec10b0022171432f85ef00ce00bc02987d501b6265404e807f0295036e033810b0cbe17bc3ea8053002200bc16a807f02962cec5a480db0d39052e2e2951327ee273c5e08bc3142e0d9a085c0110b8a197c2f78067005e236c085807f0296014c1a988b305ca2cec3f0869d06d3275459e43538cbe17bc033802f13ae315c4ac8a5704d61f920a5c10b00fe1c848a0887b06a6052c64c435390f6019c21888f902a6077e275946681b72ccc033802f06561f64441876100fe39945158a2906a6077a04ecb491676019c017805306560044a6e899510f601fc2938b3d092e02743b0858f01b50d9e2e286a1187a01e46c543619366001a1a9c07926810d3e09b80ae869316fc1a1c8490021019641890230f523d54032433d8c1209d219dc831176e029400886590c5e255a19bc8310f522752186c067061a00ba185c2d500ce00bc5df8b6318220c2c3048b47061b10e48ab430b85aa30449d3943b12fa37c496c82cf00fd0c160a683ea860713dc0a943018d3a0e845b342ff97721b8c5e08bbf17862ed42e28d1485f704ec29c42f98126001a129c7cd04a50bb60088f1117da371c5a242e59666544c5ae4155a8da001a06ec0dd02a90b8e34986970b620d820efcc570b8a544c49a86a1169104165f88bf317da2ee45e5888308521d8438a8940813b01fc3f08b450d3a2d2459e86a10ec21c54820890c80c72364082400184b2004404e80530bfa20ec1708cc114ae315c4a985f501fe04040018a5d1162251c02c862f16ea0c8c031838f125e3ad400081df05b613e2170c62f176d000602988390db6004402c80010d52295486540019d9217f402988351232432c0ee8a57138a23bc4a98c570cfe000458182e10bea3d4440742e196520ddc91e8bb885b317141b485f485ab010400342cf908e001a164c849000d0b0e5ae8bcb09662fca160c81700f2188215fcbf317da2f6c04e8bcb0b3e210a0a9c15314850ae63558be4856f16fc418865912ae2dcc6718b3c855b18bc4ab87a9008a2f2a14fc4fd15cd0a2638788408053009c0148344850b14cc2978af884cf1cb43684261862e0b2a0bac5550d2e22ec0ba84010691097e1c38db9220109764ec89bc84972b8c3f4423d8aaa22ea0a8c0ad02a108de1d5800f0f9e3e0a111c24f15561f7c06c42218ed61db40e288b714160fbc0f08a1083e3059c0f4869a835b09243e581ad229107be1d38382833731ec1b94011802230020b4c079142e1d5a05fc31b07761272055c9f7021a02fc51e91850b2e180a03ec3f5064a25ec4bc894712c20d241f3924505b2066c055816900f907460038c20839b292c2f486d682e70c6c24e8277224606a456a406b936e0ccc01940699736014e5ce8041173201a45ca87a92406014c5a9871102e601ac59b8b8b009216c40e6860510422a2c5c741cd971601045cc887d02e601a45ca8605171e13846ee417380d207bc5c5406980d215bc43e8b9880d315bc5cc806b02e601a45c68b9d110e21245c88c410b7e2e2c2d895210d2609844f78b93138a1c8466f935c80d305cc2b78b8b039a2db45cc805316a62e2c38d806b166e01245ce8887108e2e5c03f81bf17261c843028a69036e13042f284df04462a1c03441cd82e615bc5cc805316a618145c78b9d187e211c3908b97285a07e20b9c56f1732014c5a98b89061201ac59b8b9d02e62e343028b8f10962e1c2308c511a8905ce0b98b930ade2e245cc805316a601ac59b805d171505ce2b78b9d17122e64035805316a62cdc390884902e62e3462085e3171505ce5ce884700fe2e645c4806b166e014c5a98b8b03ee1d4a029c301171601ac0298b9d28da05cc2708b37039a16c45c481c70d3627ac65287d91092211c5c8807f120d05ce0b981cd80a621ec649847682e70c040298b9d02e651b45c441738c0a2e345ce8093172601ac59b8a7910962e1c5c581d10199014e5ce81730c0a014c4248cc280a705cc30284e102e618145c780411732211c0294173971a02945c88c4102e62e240358b37038e11dc5ce8041172a212c2ce4173973a0f248818b8b0e622e643978b93172a07bc302938d171d01ae305806a813318b454782a701021d5c1f1862480d72e740208b9901322e4c3048b8b10fa2e345ce8041173216c45c788a900d502665c68b9d1716073443d81ef0c122e3c4248b9d00822e645c88c41013205ca0f7cb8d173a010419e8b98839b07345c58b8d173a0104422914f108e18243838b95172e01fc2708b8f03b71a9c89b41cd879a2e345ce83cb08ee1434a908b8b039a07464248c40839b01045cc8da513e237c455187b68397137c4e141c38e761a9c6c794d7182506ee02c8be70b7e3f520d5c195182506862d586870b8211f20cac60b02fe02945e88be117f6) (ReplayFast.packedGroup 6 0x2bfc3bf8837020b171470f409d85aa0084033802f013a2f0c34e935917e603c621c8f56813b182c035805729fa001c1a18067005e396416a865902c22cf41498bb480d7015ca7e82d5004230445be93a700ae182ca7e8067005e2efc5f78b472586462a02bc60b00ad019656d807480af015c032806b02720b545e18bbf0cbe0084033802f026e02bc3d48289176901ae02b82d50042019c017806b16fa32ac9c884391c9d01ae032865f00ae0b54033802f026e396496a8f550521019602b82d50042019c0178bef16ee2ee45ae806517e5015e16a802100ce04dc02b87210c1629a40db84c100d62ddc5a08bcb17722d745f984bd052101ae033813705aa01ac59d8bb516ae05ac5e185b11dae001c4ce88471092329494b886d002101ae419865f05aa0084033802f1d4a295c52e89a111620a449e48b510a1e2cd47138b8080af182c01ec067004200bc01e8b7716822ee45ae8c2d17d900f6033802f026e0b54010865f106602bc37b895f0efe200c790887323ae2cd2010c2d5059e01fc0108199007a03c4052801100ae18bc5f08bc923da1c3c3048bc90bfa2f6c76c8f4880af00f407880a500220164167807f00420664033802f013a182402b814b0bfa21ec0358ec91cb209ac0a381ab087214d415686b312ae295c52a8f450b5e000c5e589c51faa34f46a8833106660a7a04ec007007a027438380f1014a004402c82cf00420664033802f020a2f445e48bd30c7a364409e860902622f2c32f935301de0ab2082c0f1004206640bc81950c1204120cac021007a0652082c0f1007a0294010819902961c1c0828179013a0044033802f018a0cdc5ae4179807a0cec5df4105859e01fc0108199007a49944418179157a18245dc86e303b50276397809d004103c63058021807a008416a81f700671814085402185aa04dc167803d1cb2019c0788361259a296c6e98a591be2295c6cd8c5700fe487c0e2801103ee042c0828bd117aa2f3c5e58bd900423abc2bc8032820b04148ac85a683ef03c41e1804d0e5e4d8411941c587863f7428d41a1a94235fa019ce2304b20cd4033802f0cbe171441b8e03141a13dc27e8b3d150a2f4c5e781c7013600cc03c8c3d143a287c50b8dd30dde28a42aa824a806717140d083310666228c019891513f6289c35f8f31040d06862e282d9126a03e450c80c681e3001c07882cf1092004401e8041287601fc033802f0c0a0bfc09b8e591d920dc46f084390a8e0df452b8a5d13ce366c458816109220c3459e40f1859e010403f8849007a183c1858137106203c2085c0a50022019c01781370342196431782e117c22cfc5f284391062071c0858d1110e5068605280110cb204dc033802f00b206840eb88310ef2295c52d89c51ba60b8c48b41a197c22edc5f2908d106214d20b0c7a90ef2295c52d80c11ba610a20a5cbe1176e3b6465b412f8d3e2f3a035c0110bfa01aa04ec03d0e9a0044304860b0bfa0b54035c0591cb21964033813703321de415f8a5718ae4ad49a7862f10c6075a01ec007041a0274003804100ce00bc03580930e42182442480110c0a04dc32c80f1103a098c41a8053228228e442c885503ea16b43f380c3098200f44f78a5705c634ac170403d80b227142f8803d0bbe2edc59f8c77179103c6008865900ce00bc4378a5b1ba603c4317869505c608ba078c16117c901d658986310c4901ae04e8605000e01040a5869d1786019c0178be500d653f40298075068501ae003804118122f545f284d100b22f0c0358cf906022d9c42480110c5e245c09b869d00922a845e18067005e271c4e58caf191623d445889ed1dae46ec21a812f0b4a283c07884330341052e04e8609029505865db8bc913aa2d6a0a5c14b000e0b3c424801103ee05840e2809c82c32124008804100ce00bc43d92eb0872196443a8a5102c107de00382cf10920044020814b00ce00bca6e94fd10f6014c9758c2f0cb2296c6e9810b05c6071c3178b3e838b04a432c948482c333e412380210b621fbc90c87612911052e302809c818f1d44063874e813b0274035800700822fcc5dc8067005e052c5138ca5108e212403f8ec91a55052e0208aa30585036e1cb81c71106503c2028c7881b30e5c0e388831982295c52d8a5d12a6374c4588fc10d361554a078c790b52101204ec06b013a2f6c0038bb900822fcc441860f06f2211c243409d800e0104035860b13662ee45f9888300ce00bc21489eb194a2b8469580530f3e1562035c0070bde02743078833026e17bc06c8589008206641648011013a01ac5de8bb50b322eda035c5ef01b216241b7809d0082066416485fd0022197c033802f01b6042c4f689b51f9a01aa06dc5ef01b216241b780410332027416485fd00220714035c84719f2016432f8067005e01fc06d8a8916b62f245ef8be3003212cc3508a2900d6289a06dc62f01b600845e98b59150a2f3c3cd86a10f01036e31785b10b8622a45b040d9813a17bc02082c90bfa004432f8067005e21ec06d84611846054c52b8a5514b213ac4e289b51be23f3441e884728ce15d42ca887b013a17bc164801100ce036c230815309d617f402c80530dfa1c041798a010202000c0208199078a21641ac835b1ede28bca8580c301b252bc10984bf00e613042a485df176e2f244d68bde82171a6c34b862f2119))) (q (q (ReplayFast.packedGroup 6 0x847158b2905b603c434e8b0102ce197c11281f5106a00dc00983cd0502182c3948535014a0002001c0030066014c41a82d524e200f41c78067005e0fd4219803704b2004c0108e2b17da30248ee8a95115e03846d18a5714aa297408080ff18ae258445883e705b607845e784f90f520302001c2d524e200cc0298067005e0144570800314ad01460098360800700cc029803d071e00840338e2b12a62ca4112894700060b54938802f07ea10cc01b801315c210ec52e805711623ae2001c03300a620d416a9271007a0e3c033802f07ea10cc01b8259004238ac32f80f1115e038434e8a5714aa2974001810101fe368c4b088b105b60f9c00381e1109200442e28c5700a1016e4578a5d11620e3c1fa82db14ae315c07080ff020220d421981310b7a014202bc72f00ce00bc1e6860b050201640fa8e1a807b004c019805305aa0084033802f16ee2e04321883b007a4eb45b9860b0b622dd400388490a6a18bc008403d8066014c010801316ee20ec32182d5170232ac03380371c5600f45bd932d05d2368c52b860b044a315c5ba8c5b07b61f6c5be403d8066014c010801316ee20ec32182d5170232ac53a8067005e10cc71582e9265a368c0708a5714aa296452d80ff16e6315c4b08df11ba616c4853871511aa40d434d860b16ea18bc69e8ee704422bc201bc0130042019c0198e2b00a60b54017813708c2397401b8057007a0db437b88030332197c4578395061201b47908a5914ba02e453a8b7b1be222c438b90c702e20fdc0b3816d0575015e033802f0066004c72e8461026e014c16a802100ae2dc45dc8b57115e0e4452b871d12a61c8408b808480af019c0098021006638ac02982d5285e015c5c086430326368c390811680af004c01982d50042019c0178007109200441e78067005e0fd4010803300a650bc01b8079102e004c72e8461026e38ac32c88010a7a10dc7908eb714ae295452e800301622d740a68c5712c222c41f382db03c201464d784f8802700cc029802100ce00bc3028059002620e41a782f90c0a004c36d82d50c12042a009c60505aa008400980a50c120482009c60500b2004c01bc1370066014c0108067005e20d405740138c0a01640108067006638ac02982d5005e1ca409b8461000e024c30484c703ba4e7401b805115022dc45da8b3b09a2033c02b89c112864e5c2ef80a1002618e456383fb04ad015e0198053106a04dc033802f194a30c4730846d11cd0146033802f004200cc0298e2b0c0a04dc23080070c120b5426381dd006e024c9ce805114ea2dcc59a80cd01b218ec31c86630cca26b46b980da80a3019c01780210066014c7158605026e1184003860905aa131c0ee803701264e7402c829d080e361c1838010806f20d402c8b75176e2a245e48f4b167e0fd44bf81c701b20a4c6348dd307be01f46f04033826e015c2e78051014a00443178037004200cc1858609056e015c2e7803700660144010833d014a004431785bf00b20b54033806b005d00ce01b8609000e00dc049805105aa00ca028c137006e015ca7e860905aa0084033802f00b601dc0288b7116e62d445bd805d16690146033802f00420b5402b80370c1253f42e7805b00ee33e413a8059064a417404e8b3b168a2ccc59e840707ea16c46cc805110421a8c352876b0eda094465c409d800e0d0c033802f00420b5402b80370c1253f402d80770b7e044203bcb81064a3a2202dc0370c120084a7e827500ae173c003805905aa019c0178849002216fc317805b00d71a745c09359019e0c94659405b8c5e0b54003884700fe1c84010805b16e22dcc5a885e31669016e31785bf004209d42e7805905aa019c017832520ba016c59d8145176a2d5c0b580cf002e338c4e385b1196607fc32b865b1be2322c3f783fd06c9016e19285cf00b20fd404e8cb31456033c07a84b31665015e01b82d50042019c017805b00d6015c5ba9265176e2f8419283f50c1253f459f82751eee2d6c5e494b712f625f42f88947134237c40ea887680d70b540108067005e2f0c34e8b8104c6307c149834280b700dc01086db00ce00bc302883116ea2edc05280110526182459f40578c0a00de16a8067005e015c035832500b602942fe8147033201dc01b8bdb1db22f245f08837014a004402c84f70e1e134c70b8f052a0900de02d8e5900ae016c05280110c5e0b540a3819900ce00bc01b8bbf23b6070429a403780ae016c05280110c5e0b540a38199006e2f2c7648956806f015c02d80a5002201dc16a81470332019c017806b00b2197c062862f25aa218c01b407785aa051c0cc83b900ae016c05285fd00ce00bc035832500b221ec29d93a711062ee409c88450e0e2ed427b88471c2e2af202dc05700b20b540038147033204dca7e82d50042019c01780af08b220cc02d8b5d179625f44238076828f015c307413d85920042098cbb724b62f6a04ec3f5064a01644e289470bb221dc7ae834680d700843218b7700ae2dd416a8cab16e20164033802f10663a940578a5718ae096c0778ced18b62df202bc2d50042015ca7e806b013a2dc40c88b771702190c5b9870f0b623a1c0608470813b01ac02b94fd05aa0084033802f064a027443d853b1b222124a1c80110262220c9d48bb902721b8c401869f020b13dc082413185aa00845f991d923a2) (ReplayFast.packedGroup 6 0x400983bf000e0104443848f00423fdc3f840218002004c01080070c1e21240088887008200dca838c0913e604a40144037802600040108007187e212400885bf0006183c383841b110e01041df94f90d3e1a8432c80370c5e21f409481d6806f01047a1402185aa52dc5f280130002019c6fa8007109230fc247870704860bdc0ce8a591be22ac2009c2d50026016401b80030002019c01780071092221ca368011008e182401080af0952207441a8053076626948a787070b62016c5ba8b5b17be2cfc980839f00920174515884700fe057202ec81f112617c44a391a704e20d1c3af82f707e6015a02dc6590c5e42e44f789c510860b4c5bd4021800e21240088659006e004c16a8001000e51b442480470c1200846fa805b0e422694029883500ce00bc224884700fe21e452b89c510fa0ae202dc87d1d11011e02382d50026183c43e8198808f00040038887006e004c19788491d920044a3682d500b2016c15f40138592011c009805d2496010443e877e80bb0b5400980370002011c43d8c93000600443028067005e017403f806b17e61a745508b8116ce30248ec8c170b8a0c94350826329863bfc7819337126a0b6427784f3089629544a18a1916321b247928ac280d721f4023405d908e4832023c0370002055416a801300ce011c5c08c09105612a2023c007008e182c009800319f21814033802f1092211c008807f00ba204c40a881700f20db43fb85b10cbe01ac4158b45013601b43b28763008a376c0ac80f9144501b69b6800280d7000c5bd93a303410176423807f008e181402e805b16ed0176302801300ba016c5f6405d908e181400181bf17e2016e0339303005d015e24a886480a30c3c6bf40478c16004c0018cf90c0a019c0178a7116ba2d841268b330b62001c4248847002201fc5b285c50ec21a8404d8d7f145228c450b8dd30a42031a009c0010026000401b87210c0a187472e803700021c84302861d00a60b240288ec9008d014601b80010e4218148a7838d0c3a014c0338ebf14d20894042802e808f019c017895314ae001c020884700fe365201bc2c9006e011c0288007108e01045f2800317c22f7c385801117c601fc00c887d12650146000800700823fdc01b804717ca019c43e819e808f001c033802f008e014c22486051cb2004432c800300020104423860b113201fc2d8887d04d602ec2578a57007e1c3c0748c5717e20d5c7fb876105d9011e00886590c0a00040038041108e2694383804710fa2fcc2e290ae808f000400389a50e0e000c0208605108e462403f8e5900221964033802f25ea295c52c8d9b1be2011c7fb91e71c4620ac74c85c517e6546c5f840478002001c42380410c0a3964008865925ea29646f88a55136a2694383807f110e182c0018067005e02bc39a881700f242bc3108d7f0c5a1d7c43280fd150d00f60098000806f00443178001000e221c2e780590b7e000c033802f0cb200dc0148ebf108e00f443e80ed02fe02ba01ec0070082173c02c80110b7e019c0178c110572098c5c08c1726aa270201bc659000618bc00380410b9e01642df8067005e210c65789ed2172304434e8b81019e098c33840298006037c33940038002019c017800300b2001c020884917aa004431e865910fa00a45b9803717a220c43d480af1d323fdc097403780ce00bc0148b73064a000c5e4800700822f5443e800110920044443805908d251b45ac80af106a20cc7b58bcb229e18245e7811b167900a600080031792001c424801100822f5444383bf187e106c0148bd11e321ca409481e30c1e00ce09d835a805300040018bc9000e30fc383841b077e01045ea887d1092004432c862f0c7a016441887a910de295c52a8a5914b627144da8df11ba61764625862113a20aa4256854d09aa36cc3eb402180ce00bc192887d1701000e00186051795004e44380068007000400183b30cbe17bc033802f150a001c0208849108e182c78d89a500fe2f540088b3d0e0e090c2e28b73064a004c5e886a71c0613fc27e887d28d601146d98a55163205a2009c067005e2dcc1928001109200442e2804117aa221ca36914f16b22f3c4198dde8007182c029800300ce00bc32f8b59167a0b244c5801080072cf407d813d000247ac5ea883b00ce00bc8568c5714ae21f44574001826e00040098bb900062cec019805301f600843718b7100ce293401740038002000c3058bb6800700cc029801300022ee4033802f026e22bc52d8dd305aa2f0c0108b7114aa2ed42d886e30d3640d44b08a5718ae118408f8a811c5616f471887ff1bb607a455d83fb051a0f9a000c03300a6019c01788350002295c400813c8003004c1b0801305aa00045f9803300a600f41c7802100ce38ac4a98b29044a00bc79e80ef000620ac1fa89471c3607f410281f5086620d4a8b8151018600a44d09271006e2b8421d8a5d18d20f344588f5b1602352423d82db0af6059c0dc82f711c605041408bcb0992011c383852a800300f4001803300a60e3c4158067005e0fd44a38e1b03fa10cc4a98835004238aca8b8151165200a416a9271006e0964009865f01e222bc52a8a5d11622c04000805b0b9e263c2e386a31e0500060198053007a0e3c033802f08660b5493883f5115e2974458847b05ee251c01480031056386c1028953087a)) (q (ReplayFast.packedGroup 6 0x3bfc0f489611f16173445d811d07cd00f600080e1111201dc4328a8f0c8a00f40478edd063e417a01ec88910ca2a3c18c86470032212c0de834301661a84359815f0122164c3838221045e015c1d7803c845f479430383b1008e04a4029849d064a171499c4221909606f4059806914e605c4250849d013a0f1c0e9415f9112219454786450d66057c00a4215936a0b020afc31911123a0c18f803d101a463416e82ef04fa057a04fc1d1013e0d0a109c04700d204c4191951683ff01dc00c80010a963e4204fc1d1009e027c0fcc84b0379078e20a83f0813f196425a807f00ee1da43b380930872027c52a880110ea207440f87b90f761d0439f81ff03bb0f9c1f785c103f1027e03f843900ee1da43b38093013e075e4da89610cb21ee43dd87410e7e081c31989d9141e0534313882507dd027e50b89b512c201fc21c8659096a01dc3b487670d42024c43a8a57013e1d5c10682990c6601d41f283dd03ba017204fc1d1013e21644da896100fe10e432c80770ed21a840498745041e3f340eb861907de0ccc198828483af01e425a865900fe10e44b0820f117a01a443a8a5b1ba626d41ea862303ae0f9c1fa804707e236ac020409f896a01fc03b81d10ed21d9c35080930ebe212c0598343037a10e40f188650c5a2a3c04f8961136a285c160820710ea2974458820d0e8a083c45e86231f9a01a40a681d701020f9c1fa804726b60fc404e84350081083e412861f07dd08363ab86210532172c03242078f721eec39f8625029a05243cc409f80fe06f421c84b50ed2024c4f68a5510ea1ee43dd809e83c701fc42581bd08720d0c05984b50ed21d9c04983f303c629544008875103a207c3dc87bb0e821cfc1f381ff92ce261c7e6862713b207e60a68a0e83c710e43b48767012625840f488bb03ee078c43a41f78e820c1456941e394ae024c21c81e903c601720f4c9b512c23f340a494b483c7285c4da89610ed21a840ee882506660cc4142875703c30f9431341dd8ece1da445f89d90d420f9c1f48745052e0a640a68adb034a283c26284ed1201076e192843903b629544008875103a1d0439f83e71d1e18820edc32512c226d41f39245114e0a642e58ada83af06f4198800283ab26d40ea85330c4107564da89b720c60cc456d41c580ee01ac3b0803e838711cc6d541c18e460e347348130837718c40dd41bf8e5a0c5c1078809037e085413041bf85de0a920ddc63315c506e60348395013906de72e805300d206f408085c51be504e6027805900a61714334862f1aa20ffc9cc89c109d6329409c879f10f106ae127823e81571e0c1788a3c803b19a400e401f803e02aa090c87d0241064643e819082e71c9c0b940fd81fa04a20d3c61510a5068630a864a82c718540b14011a54a00420cfc6410021067633b8010833319d40084195803e142c0bd419390960742006c669001900762e2801c81570eac0554121909204820c8c7a11265062e3fe83bc82e70eec0b9417f80e208d20bcc87d13a9006e2df801a81fb03f40e841719072069a0b7c5c5031505b64198d3c82d703a4960416981d22bb20adc5bf02b5057e038815e804f009c1284161875627da083c831020d0576440840882ab20e44b7402b80562bca042c8350109052e1d3931a828f18bc4214141876a05020a2c4b9238505060868ce6827b18ac008413b9016201c1898066800300047fc41398002070a09bc001037504c6000883e825f0004587412980024a7a092c00123990486000816e8237000454b4117800209e2088c0010c25042e0008a7c820300046c740ff8002049207cc001295503d600094ca81e3000497340ed8002473a074c001241d0386000922881bf000490e40db8002109a06cc0010e65033e0009268819b000491540c580023b12060c001081902ee000842e817300047f840b380023372058c0011e550296000860c814300041e9409d80022da2049c001154901fe0008bc480fb0004448407780023062036c00107a101ae0008c1c80cf0004446405d80022f5a02dc0010c21014e0008bf4809f00045f3404780022e0a020c001169900fe0008c0a807b000439b402f85060f1c02640299d9a17140598fe9126e261c311402194ee17b200cc0011825004e0008b9b29ca2f12003c84703a1000e0008aa5176230640a78149050900060018013007a537401e80070026006430582d500020efc43440038006006401082d5182216c4033802f007e301438a8007108e182c014807f181e014c3b08356807f001c00c80130002221c01bc41b006717ac4cd4021803200847a3813d00420b5434e800310fa00fa010c021023e1b6c01985c502790086010811f0db600ce00382d50002004c00c800300ce00bc4238c3f091e00a4302870705ee014c5f984490b6221f493f4021823e019c01780210892014c00380298002004c1218c3e804320dc16a80030cbe34e465d8c57241a013c52b8f8e80330b54010800100260efc0018199006e001c4248c3f0836182400885fd0e0e006476480330e5200a4a7c869f0c5e21f40eb40298002004c0038c3f00661ca442480210c123b2401b9507005100ce0008013000e106c4438021077e00cc0f14019804200040038609006e06640018bdf17b64e345f0946d108e2d6c00c81f917c500de01080070002004c1df831c8043) (ReplayFast.packedGroup 6 0x434721822280e3222420d82bd24220d0c0b9886503120684038821d188e1e0c999411b886210e48be8a3d00fe0e9c6678ad903dd032602980df0b7a24dc4c28f8101de03242188439199e01fa064c93513ba024c77f83430c5e081a040c17f0d6603343b487670d42024c064811b0f721eec040805301be16f449a825512c632f44c293a11f02276455f8a0f032e0fba040c79f0ed21d9c3b086a10ebe02041a48123046622240cd809d0406063c4fd86c700b9063e35980cd0d42327c99b83e713520fcc02088650c5a07b2091c7bb0f721e7c35980cd0d42024c4a1894b193e4cdc6e983e707de219c1f983f507fa01fc4ec88890336283c432809d031e18b434c812304b9046e064817f0ed21d9c3af811b01020d0c35980cd0d42024c2df862f020e07b402093d31382272c4e28ca5129a2adc43a823313520fcc43d809d01a32194393831b156902063b486a10126112c22683430b7e18bc0f6804101a24f4c040851281a318bc2df80d113ba3f320a4c38d073e3dfc020411b8d660334350809300a6037c2de94c3126a095477f8a19197a31649d0857f157d032635980cd0ed21a8404987410292032421c807f07ae10c40bf881d01be046c7b38041044e1fe2064c2990e8205fc3b487670d421d7c0ec881d01be03241f983f500fe222408d88650c5a08340f6804113522cb404e838d06361252064c0df066a0d8c1ea86b3019a1a8404982350286036c4b18893128e08cc234811b1f4e386c3fc834d114a03244ae802b074a017438c86c2846b037c40e86b3019a089c119811b1c361fe41a6838d0082030c013810d094e0e1c1278dfa846712d403f829d13d208be02081410139089e106821f8c5e0d0a106c94b197a1a8458281f7808207b60a0809d0246017208dc1f50406046c04e40d181a21acc06689c5128e178435c8fa683b31acc06680931dfe21e45638a57117627144a3863b1f4e1ae435a417f81d205fa0cdc889142505fe35980cd0ed21a840bf873f069224d44ee83430c5e18820bfc0930291057e3af80770ece1da435981d1038a000c04780cd0d42024c070800102930d0c083c5bf0c5e24d477f89dd089611344568620811f0f5435980cd0b9e01dc3508093104a207c08b8325008e023c00081071112106c89283a7057a219405983430c5a06240d081d500e2295443c843103de0b7462341078d66033403b86a1013d00f6077810d0079023e35980cd0d42023c04fc07f096a207c412809301660d0c752862f03aa2952047c3d5022e0c94023881f104a03342e780931112106c89283a7057a21940b980b3068618b40c481d50342273c0388c47043a0e1c99980ef0f0600f612d805280071acc0e281d100ee1d7c027809f1112212c0de803d020e219454783190006045c192804723ca0e9c02b40038d66071404f804f03a222243af8077007a041c4328a8f063218b442581bd068602cc3b487670d42024c001804723ca015c1c683a701d201a4224808f10f2295c52a8961136a285c160820d126a1d14107408f88920c64444875f0f3e075c404895102fe066a001c6b3038a074404f88890ebe01dc01e810710ca18b4027884b037a0d0c05987690ece024c04783fd1176000c3dc8741040e2b4c55f89e3029a25a41f740039112219454783190c8a000c3938e828007024c42581bd07fa22fc45d882b066a22244328a8f063218b41a180b300ee1a84359809d0406057c0a4896312ca259c4b08a1b130e29543ab8531157e21e440e8623029a000c4638227119d057e4448865151e0c64322834305160a641eb82cb034a087c0f68eff01be03a48ca8e8302fe465a0a4c1bd00ee05242988c59143a286c4c38a590c42189440e83d910f1052604988bf117606f403b86b3157e0fbc0a7814d118e0b3491a81d9034a0a1462c83550c41023e41588890ebe219454783190c8a18b442581bd068602cc3b487670d42024c0af81f7013a080c04783471292250c50d8c9f1306083429887450291023e1c6849d092a10c404782218c0e037a0fbc093231e22ac074808e82bf1ee43a082071d1e0522083c04f109606f41a180b311121da43b386b301261d7c1f9885f0836011c0948325020e1e7c3dc87410292259c4c3815f142602720a4c3ed07ce052455f415f84061cfc3a087bb0f720c943b487670d42081c31989d911762afc50781f7029a258c03a8947045e233c1328702820f0c9402787690ece1a840498107103a023c2258449089a01a402e918f013a080c38c822f02be258c4ee8220820f0c9402787690ece1a84049810701d2463c02e809d0e32080c117896313ba3f341198a5713b2053411a8ab707ce21d43458619052e0a64507806509da242211ac14d0896057a119c3ed0e8a189a117c893128e1b0c832834c82bf0c940a483e3114a020446e87571432251c70d834d073e4152083c3250d42023c12a893508961134117403d8d6607440e2804f013e212c0de8343016601dc3b487670d42024c3af801901c2000401e83f30836011c094832502be01a40478431089611340838255126a08be4c38a191f9a02043ab83e30c4d041e3b487670d42024c2e585cd00ba1c2c1178a09020e453411289971a4a0272117c9b5142e08bc30f8617041908be4da896104430fb43a2829900e9023e047887882bf0554224808f94aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0de80c510de01e40658a5481cf00fc3688723013a17b401d80ff00d601742d885cf0126479491980ed0082021c02484a70f5614b4065899f13da3aac4828ac88197024c4da81990241028e1f9841b083a2a1c20f804709be1b4436b85ed0e4607d4061821b0b0e039c8cf8221027e0e1c437812f161902661a1809900da06f405c8003007e027c03b875f01960104086887b019e05cc4328a87083e137c2f686d101ce1cb4051410d8cb21ecc3538093030636cc52a8a5b0b9617344b08a171ba6241402e8ae501fa04ac15a82ab0eae187c1f640fd8126048408e815e81971964065810d1b65032e43d8865150e017426f86070da2014c383816e813301dc3d98831037a02e40018093102e032c1a186590132273c52a887902aa10c4034805d1ece34e402940cb80ee01b40de80b9000600fc049875f01960d0c04c8a550305032e43d80cf02e6219454384df04ce03f204cc65900f2205c3d986a7106226d450b82c10c4e3f343ab855d029a0a5c155829907c604ac4ec816700ca21e45078a5b09f6242a036c1bd0172000c01f8077013e024c3af862d0bd62a3c0cf8047054e107432c81530082026400c80e10002032c43d80cf10fa06fc18c809d092a0e7c036805d00921c4c01889b50582049a018c71300921a9c476899f1412295484986e91a6621e42788225118a10c401841278d4e341c4da8a171faa353409585570aa23c940938625052e0a6427a8ab2819701040cf8659151e0a9c31680931d02296c6e9805d01962b94482812a8133067c32c8a8f0bd6011c3168077012600ec0d0806b019e18fc02e809d1b4a16c41cf871b13de27b44f889eb128e26d450b8df1194a0b043d3886f10ea353440d844d0131054e0cf8659151e17ac023862d0ebe054c00c803b00d6033c0d0809d044233546e8821514a90686391942682a72a3c20e819f10ae06840a98a5483431ecc4188659030621e40aa80cf086201a418c8fd682a71a9c418819f0cb218b44da82c1136e04362e281a0817301dc25a81d1021a01040a980190172295c62b834300ba45640d0c60700a5054e086804103a2000c01f809f00ee212c03f81bd0236011c1fa843900ba12d404980b30686181c0298a4302a6295452d84ef12c226d46e983e715ca1d141558199853201920cbc05d0126014c46a8ae515b5046e1e080e3039615844e18a4b0c0e08dc10886cd04a63d02086c1d1096a000c01f809f00ee1d7c08f8197008e212c2f58173037a01f4086801929c23f9c588871f0422003c368891309ba11d402d80a101ba2c8a086c03f021a01fc21c81c7130229ac1fc8a5b0236374c524419783a207e403b81d100fe12d404f8b0908720fd44bc897712c232941f38741016621d208dc7d90126046c15a812a82e700cc00784df19c217b208dc07f087200fc04987d9021a04ac63c82ab21d102e605c8e80821b047c03f801307421d6404e40a5a9c2043204fc00302360294020809f013a01fc0b9807f096a048c0e3881f012607440cc8a5b14ba374c4588a490742071c57e915708fa0fe4095410d9ada2c4438f810c831f070c2ec41738872048a04fc003007e1d7c0e8809f109606f41928047042e073204fc1d1013e05cc023409f814a013c00181d1023601fc02081c7096a207c4118819007e01dc3af94e1042e000442581bd022e10e46f092bf14ba0fcc00788b108fe1524158809e8247064c0de40a5824602940278003007e074442581bd064a011c0b0c1cb046d043610c8542814b074410f800303a2029408d84b500fe207c01f80770ebe065c0c782a705620acc155876500d604340b089c1194a0666059887282c31d94035882510321d7c2ec84c10dda206441285d909821774061875f003229ac52e88b1221e0e3419c80472466312c1ae8415042e058408b410d80fe2094411881900ee10c4078844108863dfc86f810d147a0e3404e838b008e08942c3832706523f9c00c80010332270448f85d90db209a20cccca518e231744b58a410eae12c40854197823612d441288190aae156c2ec8caf13da02cc349418f83a2208c40c884b013e06f20c4c43903f105fe75281f8814b173c0524173864a07e20afc7650ec622ea095c05f14421dc208dc003007e046c095819303a2045c0de8325008e0ec4198832b0666013c08f80930836484415e823729aa030c1088095094e136c44b801f11c6014c0928343103e209440c862f112a270464d89831f02188c0cb81028257046c001803f0256064c0de8117064a0ec402390a301c6105c26f85ec8257000c01f8193037a0c9402385eb03a10336383871f0199046e08d81238326045a08dc1d1103e2094001803f00ee1d7c42581bd064a011c20d80b306860464432887b111201ac31f8cd514aa26d4090874503c1046615e8219042e084490883a70836215c2f5812b017a015c87e856d255a1b4412f83870e3e459a068c81f104a1964678886e8007074400181f8819b3dd400c40c9903a07b4074408f82461f2478e40819112103c068400383a202cc3af80770ece1da435981d1038a000c04783d5019a173c350815f02fe020402380c900e204648be91790e4e092447c81150d0a520c8c98112823301fc2e784b502360f5404980ab00820d0c3178dab13da27ac0eb8118824706740cc801481570eac51e80ab0f06) (ReplayFast.packedGroup 6 0x37c407f8d7e8087014c3ff804281db08ec073c44903f1033620f815681971e140e840c5839e2b52060c88906363f7c3c58005150e055a04fca5500f2496204dc1f3022502462df843910f229544da815b03a9023e38c902c80db142c25f40618e3e2c8a025c72d0095009e35680268097033404e403d87260102013c6af004d00e603f84b51b550046092805d020a014a005c789101609cc2c34003800600fc03b875f0016013c01e8039013a012c0238193037a02440089233042213046b686d300d6033c31f81d100ba018415e80c100fe17dc259828b024228a2030c0e900d205e47d4807f14ae439c4e2806080cf1c7c46986d0802301dc005804f032606f4048801100d6033c31f81d101660d0c2df805f13da369402e405f8686024c4da88a702410046001809f00ee002c027803d0096011c0c981bd01221d7c01f803900b21c7c36884c101360044092808e80231c7c3688c891c42069c0368067018a051468f805f033a004409e40c582f6317c08a814a80cf1c7c03388c2813700fc3af871f0da213043ec8091012602cc0478c89068616fc2ec89c1138a260c3108fcd02b61d0c0959399056a03a45918115029601fc21c8ab6811f014c06f85bd1aa24e644e0874313061884039404b8096048a036c195011e346a025c039013a000c01f803d0016013c02c8077013e1d7c02580cf03a212d4039871f1fce16fc32c862f0da207d4260806d00a6037c6a8939913821d0c82b406d8c5e19642df806d01d201a42ec93990892270439e86908097002c027804b012318bc039404b80e601dc001803f013e002c02c803d0072350c06f80e90122013c32c804b02b626d44f68ee700b9024619a82a705620acc15a876503a201ac7f3871f1646086c2c381150356395c8ca838d08623dcc03f404b8cb200e400580591a86207401e804f00ee000c01f809300961c7c035863f00ba42e44f789ed13d627144da8ca527421884046c8750a622afa025c09300ee1964025807f0072002c02c8d4301d2037c04e8003007e00f4027809f0ebe1b4c0fa806d88a23d9c0a48017008100e6001803f007a002c027807701261d7ca70804700da01ac06781d10eca1d8c01c807f109602cc1a181bd0c5e012e1fa81da807300f4001803f0096037c01c80e8809707440fc807700da033c035875f0006002c01e81d10136443452b8947138a00fc39186d303ea1b4426087630eca5384023804f01263e9c45f88b9018a0244046804b08261d6c029806906a21b9a025c091012622fc45c8a57134201ac3918259009601742d881df0a49031603b80cf00d6443452b894703ea013c01f872304b202e4034875b009601dc035910d0982017452b89a100d616c407f852a817309243e9409b807e1c8c04d884b037a1124034824928c1026e218803f0e461b4404d92410dce212c03484490379026e01f872328cd01b6001803d013601b2051c08103a100be18d802f08ad026e3af8099863600fc39181d111121972036c03d000600fc3af8723001601b404c86ff04e63f9c0e8409985ee12d403f803f29c2011c027879f15aa1f1c3fd809901d203c4098887114ba22c423d81d107e60fd443286490379026625a807f049230942758099037a11743738e7d0716014c09280df008203bc82c409988720a740b680410282014a036c4b500fe1d7c001803f001600f4a7080470e46013c02c809f00da1e7c56a80991022019c7f38e350da207d404d8249184a12e40878109071601042188e4b053a06f204dc03f0ebe01fca70804701d203c4098887114ae251c1a383f503f1026601f879f096a538439186d1028a0704612806901e223dc112919880db1c8c40586d1028a535a01ec75f000600fc04f800b00da01cc03b80190d4e0004070804f00b216fc32c862f026e36cc77f89cf10f6033c0e884b508320c6c396884b008e0cfc0de882d08920104034803d126101b60918077013e002c02c804f00320384000809d00da01ce1a181d080db1a9c04985bf0cb218bc49a88271dfe041c4ee844d08960acc15590630c42053c2998531132e2334085400b8016074202fcad5027645ea005c84b017201dc04f8003007e1d7c0de806d0132006401d806b019e18fc02e87650ec616c41a1865901fe017c260800b00e6027404d899f14aa0314437409b8ec61d940908745019501ce0058003007e1d7c03b809f017201b404c8019007618fc03587650ec6017c26f84dd037a033c1a18659096e1c8c0d0816b0da601cc52a820b02ca029c07e400b800600fc3af8077013e02e40368099003200ec31f806b0eca1d8c02f84df0982033c0de834301fe196402e80930016172c35685330146026c04e84b7034205ac0398a5714aa059448089b50242057c2768075052e0534463409b80ba16c4049809b018b088476b8040814714cc00586590126267c4ce89b50242329403a83e310e9026e29986ad0b96002c32c85b10eca21bc0ac8a5714aa24044da84ed00ea3f340a688c702bd017e01f803b019e0d0c32c81bd014603fc035805d0b6211a404986d10dae17b439181f501860274073804700be0314437815901da205c03c8a5714aa296c0058947136a04846e980751f9a0f740a68345073e07c202fc05d0b9e024c409881d044201041cf804901360d2c02f89491322322c75540ed8cb2)) (q (ReplayFast.packedGroup 6 0x372a007c04b001e0c840f183ab07e2058430382c500a6017401f81bd009601fc0ff8343010e03bc8bc8102801f004c03f8041001e0194007806b000601dc025807f00fa18fc019803f0202212c05980ff037a34ac844843914ae027411d88931b924afa032c415037a0fcc035863f18f225dc652805b816634aa007c07700fe01040e380930026017402d83f3082a003c0de8549087231e44bc897712fe25846528dd307be0d0c32c81e9100221d440f80d90f760f9c0a688c7052a22ea02dc05b014200fc025805d00ee01fc02081c70006024c009884b037a0d0c0598439011e030c04c809d00921c6409988ed11e223ac4778d0912c226d47868ca512f627bc4398875086a15541ef8813103e0774574874b053213140324099818601dc12c83a901620e0c1c3809911f21a140779193025a038470792cc811f01740208003261617b41af809d098207d402487190d8227ec5018a05194a0b5c333887310ea023c1368aaf01c1028602e807f0082071c025801310961d643c281bd013a02cc02480a50142016a052c0c301ca04cc48988eb0e3e329407092cc814310e405983430eb202743c2805d0082071c00180770126292c2f691470d9a137448980dd014e0594030801901c2000435389810e26240ca3982af1bfa08ac142404b908e01dc074804b0202000c01f806900fe024c00980a100a6049450a8a5714aa254c62b89b5142e212c1a18117037a17143ff85f300ba2ca47e680c709d63e8c0ff40a180ee01a403f843f0096040400180930026181c02081c710960d0c0598117037a05a452b8a5514b629744a98a171ba622c47e0847d07ee0fe40638ad30479012e4238077009601ac034807f01d210fc8868a5d116201fc009884b00fa06f401983f3001e31e40e58040809701a403f80130f0a212c08b8343124a358c29e809d14ae08c46cd80190096046c05280671226028442c8474810f10e45004013896a004c03f811d071a044c077808706420fc416280e30207311c1c340e3810e038c00983f106420b145478423001e078c08f807f023a044c0778363066a096410483a30bda256c26c88e1014e37ec081818d02c60d0a043c84b037a010403f8013023a00fc21c808700ba004c03f811d022603bc1d0809d22f200641818342823b058402083a1013a4d8c10b93bd01ca3aec0074113807e0474043c0530686004c02e807f0226038c026884b00fe06f421c80130226038c02083a1013a0e340438359108e02640fa807700061964091811501620e0c47c84650d0a0b9c8c9828701c2006496680010e0e295c11d91f28163089405880ba824745e41c38019044a02c63858dfc810f01fc009811301c601041d0809d071a061c2f486590246021c0939179070e0064112870b1bfa02c2093c09d022a049c1c18245044a02ec00a870b1bfa068c03b4127870249bc23241238482384c1c3827f03620b9c2324113871a0d741ad82c5082a003c2118a8f0c0e17b402084d9074202743fa8581022654ac0b18dfa823b01fc1a181891401004e1c680130c0e048c25a807f00d2014c0de811d086628041a1411d81de12d41c680130246047430380e300fe01a40928cc114aa25840de835b07e6003c7318645028617b426c835d041237ea091c415214504760dc807e81ab054406a410f8cb6283a083c73b0006042c0878299020e2822087c09310c2042c4cb87a51c161bcc3898500804b1cec00180930e9e00943a8410d809e16fc02c873b0006024c48689351dfe286c4ee844d0ea2031c31b88a6821301a407481bd022e3c22048c43910f2024452a8295020f285ca2b41058e1e0642065c0b301f90316035871501fa01aa051c04d04fd02668a9808680e7073c18d88111d0626ac2b481b5035e04f201ec073000f0744423800710960422003c007024a04c4097803d019604140e8884700ee026444480530b8a397418d8069008e0c8c393819b22ca0204741879f037a159c2248eff0dda04a204cc1d11112211c18d81010d4e1cb400c86ed0182164c91b4007800e0414065812f026204340518131025e00f40658105021a041c50980c500d206f42248131025e00f40658105021a1c9c03b80e90636011c1918a1310223a0c4d5879f15aa157c2b481b5035e181c09e8059009e026432c85bf0d423bfa086c1930213041409881d1111206f4097831b019600f41c6810d094a12740e78108821b074403b80190002000c034809307e60d0c22486a70cb2055452a8961142e07a4731814d018d04264448489245a119c43282a12319041e44481d0820b074442581bd00d601742d8887d00d2211c03b800301fe06ca07ec87d1bed020e1a1887d0cb216fc31790b913de27b44f589c5136a32942ec862119aa21bc04184cd0986160c767408382ee3aa4041886e819704c4097803d01960744066c31b000a2224066403d80d200f402340cb83a2211c02e806b019616c4034803f01f203a4067810501fa208402381290ebe01dc31f81b31afe01445158a29144e07f41028893142e329435e87510f7a0a6c66a40fd83a2017403580cb019e03e43af80fd145235fc423863e81fb03a40658069008e0c8c09480fd136d04163af87b10aca05da07ec8470201039e7d481f881970174065877b03a1032e06580690c7e074403580cf01d21d7c073887114b2) (ReplayFast.packedGroup 6 0x1c18d80e901c21c9c0264021802a00fc40d8813000e01ac01180e101d2033c15e81ad0c7e07d400180f900a2017200ac007006a0c6c01080150f0a1cb47ef802f800e22243c285931a4d0086003888908360eec05f827703520bec1ad4015805e181c0038035005e222442380150032000402d83af0166000c01f8e2302520c6c02e870b091a04540328057094a0b7424a878d000a06041c080212762028a032c007083e217c0e99061094617b421884c1239221e202dc041008e212c0de8325016601dc01e806900ca05546cf8fc0805f00544238129000601dc00c804f007e017407a870b15d2280c65e814706850056003803511121c9c0178a671912025c00a879f031a181c3938007140e016c032c03d0686212c0948093008e000c03b810100d2010405981bd089221e452b8a55128e285c6a680c6805f001c01a831b0e4e013401e805b0252222401f8047009e03d4001810100d20c8c03280cd018202040cd855f037a2b54224802f0b7e01ca032c007006a0c6c3938065009b0ebc0a0804d1a5100be393890d1be6312411286c503ea00ba02dc00711121f0c3ba8a12806b008c01a805a807300fc035805d01f203f2011c847004600e4074800b01c100e60368023108e002c00c8077000600e4035406d80da01ba032c04f00d20c8c032406f809e0164034806b01060172036c069108e18fc03b8003019e01ac02e806d00321c3c6bf8a27194a039a036c069108e033c037860700d901be31f8077000603b2036c03d108e033c023834300821b6c035805d0b6201a419182590c7e01dc00180930cb2212c66a81bd14ae295452c8449149a251c4a98a171f1637c476380f301ee35343f682d1018e07940c2406580820d0c031c5bf0c5e20b2011c03f0252211c080825900ee18fc00180cf00d6001c02d883101d2038405d83af0282008c673805d01f201340288d7f03ea28ac514827f1126285c18a831115d21d3c15184c10a5a01b404d405b908e01dc01f806b00ba03e4065403980ba04141a14037819e19640b54035800e106c89040298392001a00ec7470e922b2c1fd83e6803706ac163400d806e001a004c657021d001e4238007068612d403f800d0012013c32c80590036038400c8001006a07e200dc04f0b7e18bc32c807701261e1402c86ed109613040de85d9087227046528c9f1306200443a815b114e207c3dd87b903b90026003804f068618bc2df865900ee00fc080800d000601fc3ec84b500b2018c00d800901be00740238e110192010200ec659096a001c00e80410282212c055401d809e18bc2df807f00b203d40c7401b8c5e16fc32c80770126006400081831b6629140688a5714aa296c00d80b7138a285c6e98ee30bb219f4a2b86dd0d26132c12e81e7051e042a004c00700b212d4027803f00c60d8c31785bf0cb201fc04986db0072011c708804103da014c00e83db0052002452b8a55138a2c544da81470af9002632c815d10de0b7c3dc80088073001c027862f0b7e196401f807f001a1f6425a8059066a05fc52b8a5514b6006c4e28935136a374c77181470bba188401c805a80c718bc2df865900fe024c07480f100d221cc45e8a5714aa296c4e2832d136a374c2ee88fb20c61b7405a404b8d421da4025405b8d2602b429885b301a6237c4df404b84021afa006c84700950026027862f00b2014c2de8e11003a0024268800c809718fc25a804b14b237c407f800300d635fc02e404b80d618fc03f884b00b606f201ac5bf00ee1a9c21c80030126024477f88790c6e0cc41998a55142e0092013c5bf195e341c4da93c50bbe386c0ad83fb004d00ce0a6806e801f03dc507400b8e46534c37382f50171001e25a8847001e011c03f800300ee212c0de83250872001c070801900023784353823b1f3a51cc52b89350c3e0d0a003c84b037a003c023807f009600d41a1800b071a001c1cd89e50139002e32c8439008e0fd403b800300ba00cc0318b111fce1c7c0fa8c89063e019411d879f00163e32032c43907ea0c941a38f7312860bdc65287091015018e03b800300d618fc11d887514ae29644a38df11c36402c6bf40338cb210e41fa878500d618fc43a8a5514b629744b08dd31162018c3038032806b01fc42581bd0872003c02383f5064a01dc06f8053024a347452b8a5514b6315c4b08dd301b60f9c14a8299032e0d0a019c041038e024c02e8033038e00d40dd848280c705349df404b9096012c0078129068601fc023803f00c60e747c9406380ba173c00785ef00c606f4023807f00ca038403e8a5714ba251c45889e9161208ba03ec00f00fe06f42e785ef00c60194070881b0cb210e402388750f3e211c001807d1a5a1c1c690809c80fb206c32c807f037a10e419283f50126000c03b8d2d013a050402080d9038e2c240a6897b12fe2b4c44989471ba6232c0ba4065808e0a4c7c940638cb201fc0de8439008e0fd4074816900d201941498a5714aa297421b895303d222c405480d51eb6018a032c07f042601a473d89428097003c094884b108e01fc0238053037a0404192843922560d0a007c4b5001d00ce2d286570d35004e0d28860801f211c007807f00962a3c21083f10082071c9ad809d0bd6040401f819f0c5a000c00986590082017402487190d2e27bc4f6889311de26d409982c10186))) (q (q (ReplayFast.packedGroup 6 0x7d47f380e0800b07e40008047000e211c001800b013a037c01191a7140a25343338a0305ae27ec4c18c5d01c201742f786db01660d0c10180770fb2024c40e881b102611a47e6804300f61ee40634001908e002400880010016001c002800d10f62224425806b037a01a404e800300ee00547d44005868601dc080803f0006196401c800708d2002420d8011000201a4005809d1096045c0de91e5004a0e3400780790082196404985cf066a008c0b8801900ba001400f801325510016003841b11120a9c1008295151e1d544328a19000a224c07289a30d81004e0248079102e112400986590126007c476895114aa00740428f3d1f8221e41608225045a08a4079879f13be042c38284c50471007e03c88170cb226d450b82c11f9a189c0be86310065003e020802300ba003c32c9087126a243441389dd189225647e686bf1e7a133c26280f30059003e22480130fb2024c02e800f00960a544fd8c5d193e083c3aa40138f7214c436f93130e9d003e024800f12422544009400f8092172c2e68d0912c21afc57481f503f6133c1af889715b6030c1f78055052e003a009c5cb0b9a0cac00f837306ea08b411480f70025007e223844515ba2b7c9928896803b18cc318868f01ad00464238343009e16fc317884b037a01dc005809d000201a404980590cb2004403580cf006e007445e8a5514ba053c0a686ad0d5e26d431088a70a6244a408540118002212c08b81bd0cb2007c00880070012106c00588890f0a219437680671a3d0076317865920c6429466a4011908e040403b803f009e002c04e800100d2024c02c8343109618bc2df8659022e06f40848935121a1eec3dc89dd02b63f3445386210c4614cc0a7814d021600b411481ea8013211c0048011001602740008069000601dc00e806b019e0054073401d80160274003884b068600ec0de8659003205c4389805c8013211c0238129000200f403b8101000600fc034800b013a024c1a1884b037a008c224865904060c8c35f85a113f628146528c311306253436f8879010a3ec41a387bb04520ff40044011908e00440278059008e00040348323012600f40058077109606f40578449019e1e141a1862f0b7e196400f8fe70dda07d426093990bb2009c35686af1382295464f8983003a21e200fc03500ed0046423803f009e0164023800100d2002c04e8093007a01dc080884b037a0d0c22483230c5e16fc32c9399126e24d46f98ab7197a08a41fe83fb144a00aa000c00b000e008444480110686106c4239211057a0e9c061802500b2013c059862f0b7e00a43c282110432219408c80bd012a158c2b6827b0bba12fc376801f0e0e270427580190002341402940298686211c001800b013a040401f856b00b90096003841b1112479476186ce8037001c1d382bd001601c40c5801a80230084005800700520d0c4238077013a009402980110076006402e871302dd004601080290686009402985c5024a011c3c2884b037a0c94423807700b2013c31780110dda130409c93991aa20ffc226844b0d5a1abc4e0898320c616140a7810a80230d0c02c8025008e212c0de8325108e01dc00c86a70021009600380210052212c0de804700160274049884700ee000c1a18659008a00ec00c800100ba181c0208031142e05f4049865900620e7c35380250b9a3c0a012c6a70cb2024c0188d07142e35343a8829900490116010802906861964023884b037a0c944238077005e00d600c80010d4e0432004c5cb0b9a225c5598285001201d2017c00700c23af408840298252211c023803f020200841a1802903f217bc32c88470006002c04e8325005e00d4027862f0b7e018c0fb40358db617bc005809d0406001c42380770006024c3ec846900ba1c6435f89fb140628146528c5d05ae199c4a680350f723e4c021c39f00923ec47f1893d127e264c56185ab1f2d00d619288790ea210c41eb8149068d00be1928077003200046d889fb194a31c462e890f10f21c3433e85cd0b961134083402983f20d0c02985c5108e002c04e820300064cdc4fd86bf00471c6402e4021801601ac04e80cf108e000c03b83430cb2335400aca591be203ac02e400b8016037c0038021002a1e143968fdf063600ba00ac847007e04040118029006a0064034800b00a6013c2de80590042001c0498889024a00543cf8a13019a04d402080471b16100a00ac00b024a014c02785bd00b2005201ac00b00a6013c2de8059108e01dc3d98125002900a6011804f0042001c01f8029231e0062014c00b00a6211c03b80030f6625cc02e40238042001c42381010016014c444884b068606f42e28669005201a408b8449004600643938089025200f4084846d036d008e0058053068619a442581bd108e01dc00186db0f66055404f80228053001c010884b037a211c08083af231e00a40238129064a008a014c0070636222420d91e501161e2c02b40238032002c0088342804300840058053000e11a4423800300ee18fc02e8023003200d40148069008e00f4191834300a619a42e2805d00d6033c59285b1008a376c52b8a5914b603ec4a98c571be2374c3f690351d2a010a01ac0190e46281c0034023a3a601aa010c00b024a00fc02e8847018a01da00ac84b0211002e00a80e10046008400a800701d206b40054023802a) (ReplayFast.packedGroup 2 0xe9c00487850e3e0864432827b01790026000800701d200141d3800d01be009400d40058002003406f80e9000a0884017804f001200fa006c0e10001002600080e9000a011c40e881b01be087c0f640058002001c0208005007e002401d80e0801300040208005068600fc023800b013a0e7c40f804f002e)) (q (ReplayFast.packedGroup 1 0xd0c0678659108e212c00180770c7e06f402e80eb1452289c4da8a170242017c6528fcd0e9e0a54318808c800b0004003888901d20034002841b057a) (ReplayFast.packedGroup 0 0x3a2002c000881b103a024c04e800500d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h60 h62 h63 h100 h108 h112 h122 h123 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2898,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3780,Z858,Z858⟩,⟨Z1493,(R Z4137 u60 60),Z1493,Z1493⟩,(R u108 Z2205 108)⟩,⟨⟨(R u71 Z301 71),(R u63 (R u48 Z3274 48) 63),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z3913,Z999,Z999⟩,Z1612,(R u48 Z2438 48)⟩,⟨⟨Z493,Z3467,Z493,Z493⟩,⟨Z1172,Z3986,Z1172,Z1172⟩,Z1768,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3619,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4059,Z1365,Z1365⟩,(R u7 Z1973 7),Z2787⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2926 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3817,Z896,Z896⟩,⟨Z1525,(R (R Z4165 u60 60) u62 62),Z1525,Z1525⟩,(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3324,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3931,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1637,(R u57 Z2493 57)⟩,⟨⟨Z528,Z3509,Z528,Z528⟩,⟨Z1213,Z4004,Z1213,Z1213⟩,Z1815,Z2675⟩,⟨⟨(R u7 Z706 7),Z3654,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1392,(R Z4078 u100 100),Z1392,Z1392⟩,Z2005,Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u108 Z3097 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z3847,Z926,Z926⟩,(R u63 Z1543 63),Z2361⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3376,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z3950,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2564⟩,⟨⟨Z574,Z3550,Z574,Z574⟩,⟨Z1286,Z4022,Z1286,Z1286⟩,Z1890,Z2704⟩,⟨⟨Z751,Z3707,Z751,Z751⟩,⟨Z1415,Z4097,Z1415,Z1415⟩,(R u57 Z2072 57),Z2829⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3198,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z3896,Z957,Z957⟩,(R Z1582 u127 127),(R u48 Z2389 48)⟩,⟨⟨Z459,Z3422,Z459,Z459⟩,⟨Z1132,Z3968,Z1132,Z1132⟩,(R Z1741 u100 100),Z2603⟩,⟨⟨(R Z628 u69 69),Z3591,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4041,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),Z2754⟩,⟨⟨(R u1 Z804 1),Z3739,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1440,Z4117,Z1440,Z1440⟩,Z2142,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2907,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3786,Z873,Z873⟩,⟨Z1508,Z4149,Z1508,Z1508⟩,(R u108 Z2259 108)⟩,⟨⟨(R u71 Z309 71),Z3305,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z3917,Z1003,Z1003⟩,Z1616,(R u48 Z2445 48)⟩,⟨⟨Z503,Z3479,Z503,Z503⟩,⟨Z1181,Z3990,Z1181,Z1181⟩,Z1784,Z2648⟩,⟨⟨(R u70 Z677 70),Z3632,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1373 u123 123),Z4064,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1978 7),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2954 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3827,Z900,Z900⟩,Z1530,(R u125 Z2318 125)⟩,⟨⟨(R u1 Z370 1),Z3331,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),(R Z3935 u62 62),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),(R u57 Z2502 57)⟩,⟨⟨Z538,Z3515,Z538,Z538⟩,⟨(R u57 Z1226 57),Z4008,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1824 u44 44),Z2682⟩,⟨⟨(R u71 Z720 71),Z3661,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1403,Z4083,Z1403,Z1403⟩,(R u48 Z2019 48),(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3137 121) 125),Z161,Z161⟩,⟨Z933,Z3861,Z933,Z933⟩,(R u63 Z1547 63),(R Z2376 u112 112)⟩,⟨⟨Z431,Z3384,Z431,Z431⟩,⟨(R u70 Z1103 70),Z3954,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1699,Z2579⟩,⟨⟨Z590,Z3568,Z590,Z590⟩,⟨Z1292,Z4027,Z1292,Z1292⟩,Z1905,Z2713⟩,⟨⟨Z760,Z3713,Z760,Z760⟩,⟨Z1419,(R Z4102 u100 100),Z1419,Z1419⟩,(R u57 Z2080 57),Z2839⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u63 Z3228 63),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z973,Z3901,Z973,Z973⟩,Z1587,(R u63 Z2394 63)⟩,⟨⟨Z469,Z3430,Z469,Z469⟩,⟨(R u71 Z1146 71),Z3972,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1745 u100 100),Z2615⟩,⟨⟨(R u6 Z638 6),Z3596,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1334,(R Z4045 u60 60),Z1334,Z1334⟩,(R u70 Z1946 70),Z2760⟩,⟨⟨(R u1 Z811 1),Z3756,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1451 u61 61),(R Z4121 u62 62),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u108 Z2158 108),Z2881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2911,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3792,Z880,Z880⟩,⟨Z1512,Z4154,Z1512,Z1512⟩,(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,⟨⟨(R u71 Z313 71),(R (R Z3315 u112 112) u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1009,Z3921,Z1009,Z1009⟩,Z1620,(R u48 Z2455 48)⟩,⟨⟨Z513,Z3488,Z513,Z513⟩,⟨Z1194,Z3994,Z1194,Z1194⟩,(R Z1795 u100 100),Z2654⟩,⟨⟨(R u7 Z691 7),Z3641,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1377,Z4068,Z1377,Z1377⟩,(R u71 Z1993 71),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 (R u57 Z3010 57) 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,Z3831,Z907,Z907⟩,Z1534,(R u48 Z2331 48)⟩,⟨⟨(R u1 Z379 1),Z3339,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3942,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),Z2511⟩,⟨⟨(R Z552 u44 44),Z3522,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),(R Z4012 u62 62),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,Z2691⟩,⟨⟨(R u71 Z729 71),Z3668,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,(R Z4087 u60 60),Z1407,Z1407⟩,(R u48 Z2028 48),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,Z3880,Z942,Z942⟩,(R u63 Z1553 63),(R Z2381 u112 112)⟩,⟨⟨Z440,Z3390,Z440,Z440⟩,⟨(R u7 Z1116 7),Z3958,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3574,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,Z4032,Z1306,Z1306⟩,(R u6 Z1915 6),(R Z2722 u61 61)⟩,⟨⟨Z777,Z3719,Z777,Z777⟩,⟨Z1425,(R Z4107 u100 100),Z1425,Z1425⟩,Z2124,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 (R Z3233 u61 61) 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3905,Z977,Z977⟩,Z1595,(R u63 Z2399 63)⟩,⟨⟨Z475,Z3436,Z475,Z475⟩,⟨(R u71 Z1153 71),(R Z3976 u62 62),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1749,Z2619⟩,⟨⟨(R u6 Z648 6),Z3606,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1342,Z4050,Z1342,Z1342⟩,(R u70 Z1951 70),(R Z2779 u62 62)⟩,⟨⟨(R u65 Z830 65),Z3761,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1475 u89 89),Z4127,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2188,Z2885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2918 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3805,Z889,Z889⟩,⟨Z1519,(R Z4159 u60 60),Z1519,Z1519⟩,Z2285⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3320,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z3927,Z1022,Z1022⟩,Z1629,(R u48 Z2459 48)⟩,⟨⟨Z522,Z3501,Z522,Z522⟩,⟨Z1204,Z3998,Z1204,Z1204⟩,Z1803,Z2663⟩,⟨⟨(R u7 Z700 7),Z3647,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1383,Z4073,Z1383,Z1383⟩,(R u71 Z2000 71),Z2803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3014 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3837,Z916,Z916⟩,(R u63 Z1538 63),(R u48 Z2340 48)⟩,⟨⟨Z391,Z3353,Z391,Z391⟩,⟨Z1084,Z3946,Z1084,Z1084⟩,(R u65 Z1670 65),Z2560⟩,⟨⟨(R u108 Z560 108),Z3540,(R u108 Z560 108),(R u108 Z560 108)⟩,⟨Z1272,Z4018,Z1272,Z1272⟩,Z1879,(R Z2698 u100 100)⟩,⟨⟨Z739,Z3686,Z739,Z739⟩,⟨Z1411,Z4092,Z1411,Z1411⟩,(R (R Z2062 u100 100) u112 112),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u125 Z3188 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z3884,Z951,Z951⟩,Z1565,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z450,Z3413,Z450,Z450⟩,⟨(R u7 Z1126 7),Z3962,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1724,(R Z2593 u122 122)⟩,⟨⟨Z613,Z3579,Z613,Z613⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4036 u100 100),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1923 6),(R u125 Z2728 125)⟩,⟨⟨Z792,Z3733,Z792,Z792⟩,⟨Z1431,(R (R Z4111 u62 62) u100 100),Z1431,Z1431⟩,(R Z2138 u44 44),Z2859⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u63 (R Z3237 u61 61) 63),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z3909,Z988,Z988⟩,Z1608,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z481,Z3443,Z481,Z481⟩,⟨Z1164,Z3982,Z1164,Z1164⟩,Z1757,Z2630⟩,⟨⟨Z656,Z3615,Z656,Z656⟩,⟨Z1347,Z4054,Z1347,Z1347⟩,(R u7 Z1965 7),Z2783⟩,⟨⟨Z847,Z3767,Z847,Z847⟩,⟨Z1484,Z4133,Z1484,Z1484⟩,(R Z2195 u44 44),Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2902,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3782,Z860,Z860⟩,⟨(R Z1505 u62 62),(R Z4138 u62 62),(R Z1505 u62 62),(R Z1505 u62 62)⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z302 71),(R u48 Z3284 48),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z3914,Z1000,Z1000⟩,Z1613,(R u48 Z2439 48)⟩,⟨⟨Z495,Z3469,Z495,Z495⟩,⟨Z1174,Z3987,Z1174,Z1174⟩,Z1769,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3620,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4060 u60 60),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1974 7),Z2788⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),Z35,Z35⟩,⟨Z897,Z3823,Z897,Z897⟩,Z1526,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3325,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z3932,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1638,(R u57 Z2496 57)⟩,⟨⟨Z529,Z3510,Z529,Z529⟩,⟨(R u57 Z1220 57),Z4005,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1820 u44 44),Z2677⟩,⟨⟨Z709,Z3656,Z709,Z709⟩,⟨(R Z1399 u60 60),Z4079,(R Z1399 u60 60),(R Z1399 u60 60)⟩,Z2011,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u108 Z3098 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3848,Z928,Z928⟩,(R u63 Z1544 63),Z2362⟩,⟨⟨Z421,Z3378,Z421,Z421⟩,⟨(R u70 Z1099 70),Z3951,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,Z2565⟩,⟨⟨Z580,Z3563,Z580,Z580⟩,⟨Z1289,Z4023,Z1289,Z1289⟩,(R Z1900 u69 69),Z2706⟩,⟨⟨(R u48 Z752 48),Z3708,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1416,Z4098,Z1416,Z1416⟩,(R u57 Z2074 57),Z2833⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3199,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z958,Z3897,Z958,Z958⟩,(R Z1583 u127 127),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z463,Z3424,Z463,Z463⟩,⟨(R u71 Z1139 71),Z3969,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1742 u100 100),Z2606⟩,⟨⟨(R Z630 u69 69),Z3593,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1322,Z4042,Z1322,Z1322⟩,(R u70 Z1940 70),Z2756⟩,⟨⟨(R u1 Z806 1),Z3741,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1442,Z4118,Z1442,Z1442⟩,(R Z2143 u44 44),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2908,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3787,Z875,Z875⟩,⟨Z1509,(R Z4150 u60 60),Z1509,Z1509⟩,(R u108 Z2265 108)⟩,⟨⟨(R u71 Z310 71),Z3308,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3918,Z1004,Z1004⟩,Z1617,(R u48 Z2449 48)⟩,⟨⟨Z506,Z3481,Z506,Z506⟩,⟨Z1184,(R Z3991 u100 100),Z1184,Z1184⟩,Z1786,Z2650⟩,⟨⟨(R u70 Z679 70),Z3633,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4065 u100 100),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1979,Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2955 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3828,Z902,Z902⟩,Z1531,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z373 1),Z3333,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),(R Z3936 u62 62),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),(R u57 Z2503 57)⟩,⟨⟨(R Z549 u44 44),Z3517,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1229 57),(R Z4009 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1825 u44 44),Z2684⟩,⟨⟨(R u71 Z721 71),Z3663,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1404,Z4084,Z1404,Z1404⟩,(R u48 Z2022 48),Z2812⟩⟩,⟨⟨⟨Z162,(R u125 (R u121 Z3138 121) 125),Z162,Z162⟩,⟨Z935,Z3866,Z935,Z935⟩,(R u63 Z1549 63),(R Z2377 u112 112)⟩,⟨⟨Z433,Z3385,Z433,Z433⟩,⟨Z1105,(R Z3955 u100 100),Z1105,Z1105⟩,Z1701,Z2580⟩,⟨⟨Z593,Z3569,Z593,Z593⟩,⟨Z1293,Z4028,Z1293,Z1293⟩,(R u6 Z1909 6),Z2716⟩,⟨⟨Z766,Z3715,Z766,Z766⟩,⟨Z1420,(R Z4103 u100 100),Z1420,Z1420⟩,(R u57 Z2081 57),Z2844⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u63 Z3230 63),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z974,Z3902,Z974,Z974⟩,Z1589,Z2395⟩,⟨⟨Z472,Z3432,Z472,Z472⟩,⟨(R u71 Z1148 71),(R Z3973 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2616⟩,⟨⟨(R u6 Z642 6),Z3598,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1336,(R Z4046 u62 62),Z1336,Z1336⟩,(R u70 Z1947 70),Z2765⟩,⟨⟨Z814,Z3758,Z814,Z814⟩,⟨(R Z1452 u61 61),Z4123,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2161,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2914 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3793,Z882,Z882⟩,⟨Z1513,(R Z4155 u60 60),Z1513,Z1513⟩,(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3317,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1011,Z3922,Z1011,Z1011⟩,Z1622,(R u48 (R Z2456 u44 44) 48)⟩,⟨⟨Z516,Z3491,Z516,Z516⟩,⟨Z1198,Z3995,Z1198,Z1198⟩,(R Z1796 u100 100),Z2657⟩,⟨⟨(R u7 Z694 7),Z3642,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1378,Z4070,Z1378,Z1378⟩,(R u71 Z1994 71),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 (R u57 Z3011 57) 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z909,Z3832,Z909,Z909⟩,Z1535,(R u48 Z2333 48)⟩,⟨⟨(R u1 Z382 1),Z3341,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z3943,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1656 1),Z2541⟩,⟨⟨(R Z553 u44 44),Z3524,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),Z4015,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,(R Z2694 u100 100)⟩,⟨⟨(R u71 Z730 71),Z3670,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1408,(R Z4088 u62 62),Z1408,Z1408⟩,Z2034,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R u125 Z3155 125) u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3881,Z945,Z945⟩,Z1555,Z2382⟩,⟨⟨Z442,Z3401,Z442,Z442⟩,⟨(R u7 Z1118 7),Z3959,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3575,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,Z4033,Z1307,Z1307⟩,(R u6 Z1918 6),(R Z2724 u61 61)⟩,⟨⟨(R Z787 u112 112),Z3721,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1426,(R Z4108 u100 100),Z1426,Z1426⟩,Z2126,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u63 (R Z3234 u61 61) 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3906,Z978,Z978⟩,Z1601,(R u63 Z2401 63)⟩,⟨⟨Z477,Z3437,Z477,Z477⟩,⟨(R u71 Z1155 71),Z3979,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1751,Z2620⟩,⟨⟨(R u6 Z650 6),Z3610,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1344,(R Z4051 u100 100),Z1344,Z1344⟩,Z1952,Z2780⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3762,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1481,Z4128,Z1481,Z1481⟩,(R Z2191 u44 44),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2920 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3806,Z892,Z892⟩,⟨Z1520,(R Z4160 u62 62),Z1520,Z1520⟩,Z2287⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3321,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z3928,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,(R u48 (R Z2460 u44 44) 48)⟩,⟨⟨Z525,Z3503,Z525,Z525⟩,⟨Z1207,Z4001,Z1207,Z1207⟩,Z1805,Z2666⟩,⟨⟨(R u7 Z701 7),Z3651,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1386,(R Z4074 u60 60),Z1386,Z1386⟩,(R u71 Z2002 71),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3015 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3839,Z921,Z921⟩,Z1539,(R u48 Z2342 48)⟩,⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3947,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),Z2561⟩,⟨⟨(R u108 Z566 108),Z3543,(R u108 Z566 108),(R u108 Z566 108)⟩,⟨Z1274,Z4019,Z1274,Z1274⟩,Z1880,Z2700⟩,⟨⟨Z745,Z3689,Z745,Z745⟩,⟨Z1412,Z4093,Z1412,Z1412⟩,(R (R Z2063 u100 100) u112 112),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u125 Z3192 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z952,Z3885,Z952,Z952⟩,Z1566,(R u48 Z2386 48)⟩,⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u7 Z1127 7),Z3965,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,Z2594⟩,⟨⟨Z618,Z3581,Z618,Z618⟩,⟨(R (R Z1318 u89 89) u122 122),Z4037,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1924 6),(R u125 Z2734 125)⟩,⟨⟨(R u1 Z795 1),Z3735,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1434,Z4113,Z1434,Z1434⟩,(R Z2139 u44 44),Z2861⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3264,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3910,Z990,Z990⟩,Z1609,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨Z1167,Z3983,Z1167,Z1167⟩,Z1758,Z2639⟩,⟨⟨(R u70 Z661 70),Z3616,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1348,Z4056,Z1348,Z1348⟩,(R u7 Z1967 7),Z2784⟩,⟨⟨Z849,Z3775,Z849,Z849⟩,⟨Z1486,Z4134,Z1486,Z1486⟩,Z2196,Z2894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2904,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z863,Z3783,Z863,Z863⟩,⟨(R Z1506 u62 62),Z4147,(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R u108 Z2252 108)⟩,⟨⟨(R u71 Z303 71),Z3301,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,(R Z3915 u100 100),Z1001,Z1001⟩,Z1614,(R u48 Z2443 48)⟩,⟨⟨Z496,Z3470,Z496,Z496⟩,⟨Z1176,Z3988,Z1176,Z1176⟩,Z1772,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3625,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4061 u62 62),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3824,Z898,Z898⟩,Z1528,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),(R Z3933 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1639,(R u57 Z2497 57)⟩,⟨⟨Z532,Z3512,Z532,Z532⟩,⟨(R u57 Z1223 57),Z4006,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1821 u44 44),Z2678⟩,⟨⟨(R u71 Z714 71),Z3658,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1400 u60 60),Z4080,(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u48 Z2016 48),Z2809⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z929,Z3849,Z929,Z929⟩,Z1545,Z2372⟩,⟨⟨Z424,Z3380,Z424,Z424⟩,⟨(R u70 Z1100 70),Z3952,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1696,Z2566⟩,⟨⟨Z584,Z3564,Z584,Z584⟩,⟨Z1290,Z4025,Z1290,Z1290⟩,(R Z1901 u69 69),Z2710⟩,⟨⟨(R u48 Z755 48),Z3710,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1417,(R Z4099 u60 60),Z1417,Z1417⟩,(R u57 Z2076 57),Z2836⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3210 u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z960,Z3899,Z960,Z960⟩,(R Z1584 u127 127),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z466,Z3425,Z466,Z466⟩,⟨(R u71 Z1142 71),Z3970,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1743 u100 100),Z2610⟩,⟨⟨Z633,Z3594,Z633,Z633⟩,⟨Z1328,Z4043,Z1328,Z1328⟩,(R u70 Z1941 70),Z2757⟩,⟨⟨(R u1 Z808 1),Z3746,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1445,Z4119,Z1445,Z1445⟩,(R u108 Z2154 108),Z2878⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3789,Z876,Z876⟩,⟨Z1510,(R Z4151 u62 62),Z1510,Z1510⟩,(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨⟨(R u71 Z311 71),(R (R Z3313 u112 112) u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1006,Z3919,Z1006,Z1006⟩,Z1618,(R u48 Z2450 48)⟩,⟨⟨Z510,Z3483,Z510,Z510⟩,⟨Z1186,(R Z3992 u100 100),Z1186,Z1186⟩,Z1789,Z2651⟩,⟨⟨Z686,Z3635,Z686,Z686⟩,⟨Z1375,Z4066,Z1375,Z1375⟩,(R u71 Z1988 71),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2956 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z3829,Z903,Z903⟩,Z1532,Z2329⟩,⟨⟨(R u1 Z376 1),Z3335,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3940,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1649 1),(R u57 Z2505 57)⟩,⟨⟨(R Z550 u44 44),Z3519,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1231 57),(R Z4010 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1852,Z2686⟩,⟨⟨(R u71 Z723 71),Z3665,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1405,Z4085,Z1405,Z1405⟩,Z2023,Z2813⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u125 (R u121 Z3148 121) 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z937,Z3868,Z937,Z937⟩,(R u63 Z1550 63),(R Z2378 u112 112)⟩,⟨⟨Z434,Z3386,Z434,Z434⟩,⟨Z1110,(R Z3956 u100 100),Z1110,Z1110⟩,Z1704,Z2583⟩,⟨⟨Z596,Z3570,Z596,Z596⟩,⟨Z1294,(R Z4029 u60 60),Z1294,Z1294⟩,(R u6 Z1912 6),Z2719⟩,⟨⟨Z768,Z3716,Z768,Z768⟩,⟨Z1421,(R Z4104 u100 100),Z1421,Z1421⟩,(R u57 Z2083 57),Z2845⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u63 Z3231 63),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3903,Z975,Z975⟩,Z1590,(R u63 Z2396 63)⟩,⟨⟨Z473,Z3433,Z473,Z473⟩,⟨(R u71 Z1150 71),(R Z3974 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1747,Z2617⟩,⟨⟨(R u6 Z644 6),Z3602,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1339,Z4048,Z1339,Z1339⟩,(R u70 Z1949 70),Z2766⟩,⟨⟨(R u65 Z821 65),Z3759,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1453 u61 61),Z4125,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2916 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3801,Z884,Z884⟩,⟨Z1514,(R Z4156 u62 62),Z1514,Z1514⟩,Z2276⟩,⟨⟨Z315,Z3318,Z315,Z315⟩,⟨Z1013,Z3925,Z1013,Z1013⟩,Z1624,(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨Z519,Z3495,Z519,Z519⟩,⟨Z1200,Z3996,Z1200,Z1200⟩,Z1800,Z2659⟩,⟨⟨(R u7 Z695 7),Z3644,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1380,Z4071,Z1380,Z1380⟩,(R u71 Z1997 71),Z2801⟩⟩,⟨⟨⟨Z88,(R u63 (R u57 Z3012 57) 63),Z88,Z88⟩,⟨Z911,Z3833,Z911,Z911⟩,Z1536,Z2334⟩,⟨⟨(R u1 Z383 1),Z3351,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z3944,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1659 1),Z2557⟩,⟨⟨Z554,Z3531,Z554,Z554⟩,⟨Z1269,Z4016,Z1269,Z1269⟩,(R Z1874 u5 5),(R Z2696 u100 100)⟩,⟨⟨(R u71 Z732 71),Z3683,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1409,(R Z4090 u100 100),Z1409,Z1409⟩,Z2040,Z2818⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 Z3186 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3882,Z947,Z947⟩,Z1561,(R u48 Z2383 48)⟩,⟨⟨Z443,Z3408,Z443,Z443⟩,⟨(R u7 Z1120 7),Z3960,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1716,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z607,Z3577,Z607,Z607⟩,⟨Z1309,Z4034,Z1309,Z1309⟩,(R u6 Z1920 6),(R Z2725 u61 61)⟩,⟨⟨(R Z789 u112 112),Z3722,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1428,(R Z4109 u100 100),Z1428,Z1428⟩,Z2136,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u63 (R Z3235 u61 61) 63),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3907,Z979,Z979⟩,Z1603,Z2419⟩,⟨⟨Z478,Z3439,Z478,Z478⟩,⟨(R u71 Z1156 71),Z3980,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1752,Z2626⟩,⟨⟨(R u6 Z651 6),Z3613,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1345,Z4052,Z1345,Z1345⟩,Z1958,Z2781⟩,⟨⟨Z845,Z3763,Z845,Z845⟩,⟨Z1482,(R Z4129 u60 60),Z1482,Z1482⟩,(R Z2193 u44 44),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2921 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3808,Z894,Z894⟩,⟨Z1522,(R Z4162 u60 60),Z1522,Z1522⟩,Z2289⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3322,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z3929,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1635,(R u48 (R Z2461 u44 44) 48)⟩,⟨⟨Z526,Z3505,Z526,Z526⟩,⟨Z1210,Z4002,Z1210,Z1210⟩,Z1806,(R Z2671 u60 60)⟩,⟨⟨(R u7 Z703 7),Z3652,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1387,(R Z4075 u62 62),Z1387,Z1387⟩,(R u71 Z2003 71),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u108 Z3095 108),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,Z3840,Z924,Z924⟩,Z1540,(R Z2354 u62 62)⟩,⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3948,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),Z2562⟩,⟨⟨(R u108 Z568 108),Z3545,(R u108 Z568 108),(R u108 Z568 108)⟩,⟨Z1280,(R Z4020 u100 100),Z1280,Z1280⟩,Z1883,Z2701⟩,⟨⟨(R u48 Z746 48),Z3690,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1413,Z4095,Z1413,Z1413⟩,(R u57 Z2067 57),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u125 Z3193 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,Z3886,Z954,Z954⟩,Z1571,(R u48 Z2387 48)⟩,⟨⟨Z454,Z3417,Z454,Z454⟩,⟨(R u7 Z1129 7),Z3966,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1727,Z2595⟩,⟨⟨Z619,Z3585,Z619,Z619⟩,⟨(R (R Z1319 u89 89) u122 122),Z4038,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1925 6),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z798 1),Z3737,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1436,Z4114,Z1436,Z1436⟩,(R Z2140 u44 44),Z2862⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u63 (R u48 Z3272 48) 63),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z3911,Z992,Z992⟩,Z1610,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z487,Z3446,Z487,Z487⟩,⟨Z1168,Z3984,Z1168,Z1168⟩,Z1760,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3617,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1354,Z4057,Z1354,Z1354⟩,(R u7 Z1968 7),Z2785⟩,⟨⟨Z854,Z3776,Z854,Z854⟩,⟨Z1487,Z4135,Z1487,Z1487⟩,(R u108 Z2201 108),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2906,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3784,Z866,Z866⟩,⟨(R Z1507 u62 62),Z4148,(R Z1507 u62 62),(R Z1507 u62 62)⟩,(R u108 Z2253 108)⟩,⟨⟨(R u71 Z308 71),Z3303,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,(R Z3916 u100 100),Z1002,Z1002⟩,Z1615,(R u48 Z2444 48)⟩,⟨⟨Z500,Z3472,Z500,Z500⟩,⟨Z1178,Z3989,Z1178,Z1178⟩,Z1783,Z2647⟩,⟨⟨(R u70 Z676 70),Z3627,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4063,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u57 Z2929 57) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z899,Z3826,Z899,Z899⟩,Z1529,(R Z2302 u61 61)⟩,⟨⟨Z368,Z3328,Z368,Z368⟩,⟨Z1057,(R Z3934 u60 60),Z1057,Z1057⟩,Z1640,(R u57 Z2499 57)⟩,⟨⟨Z533,Z3514,Z533,Z533⟩,⟨(R u57 Z1225 57),Z4007,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1823 u44 44),Z2680⟩,⟨⟨(R u71 Z717 71),Z3660,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1402,Z4081,Z1402,Z1402⟩,Z2017,Z2810⟩⟩,⟨⟨⟨Z141,(R u125 (R u121 Z3136 121) 125),Z141,Z141⟩,⟨Z931,Z3854,Z931,Z931⟩,Z1546,Z2374⟩,⟨⟨Z425,Z3382,Z425,Z425⟩,⟨(R u70 Z1102 70),Z3953,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,Z2567⟩,⟨⟨Z587,Z3566,Z587,Z587⟩,⟨Z1291,Z4026,Z1291,Z1291⟩,(R Z1902 u69 69),Z2712⟩,⟨⟨(R u48 Z758 48),Z3712,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1418,(R Z4100 u62 62),Z1418,Z1418⟩,(R u57 Z2078 57),Z2838⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u63 Z3216 63),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,Z3900,Z972,Z972⟩,(R Z1586 u127 127),Z2393⟩,⟨⟨Z468,Z3427,Z468,Z468⟩,⟨(R u71 Z1144 71),Z3971,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1744,Z2613⟩,⟨⟨(R u6 Z635 6),Z3595,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1330,Z4044,Z1330,Z1330⟩,(R u70 Z1944 70),Z2759⟩,⟨⟨(R u1 Z809 1),Z3749,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1450 u61 61),(R Z4120 u60 60),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u108 Z2156 108),Z2880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2910,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3791,Z878,Z878⟩,⟨Z1511,Z4153,Z1511,Z1511⟩,(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨⟨(R u71 Z312 71),(R (R Z3314 u112 112) u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1008,Z3920,Z1008,Z1008⟩,Z1619,(R u48 Z2451 48)⟩,⟨⟨Z512,Z3486,Z512,Z512⟩,⟨Z1187,Z3993,Z1187,Z1187⟩,(R Z1794 u100 100),Z2653⟩,⟨⟨(R u7 Z688 7),Z3637,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1376,Z4067,Z1376,Z1376⟩,(R u71 Z1991 71),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2972 u60 60) u62 62),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3830,Z905,Z905⟩,Z1533,(R u48 Z2330 48)⟩,⟨⟨(R u1 Z377 1),Z3337,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z3941,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1650 1),(R u57 Z2506 57)⟩,⟨⟨(R Z551 u44 44),Z3521,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1232 57),(R Z4011 u62 62),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1860,Z2688⟩,⟨⟨(R u71 Z726 71),Z3666,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1406,Z4086,Z1406,Z1406⟩,(R u48 Z2025 48),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R u125 (R u121 Z3149 121) 125),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z939,Z3875,Z939,Z939⟩,(R u63 Z1552 63),(R Z2379 u112 112)⟩,⟨⟨Z437,Z3388,Z437,Z437⟩,⟨(R u7 Z1113 7),Z3957,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1705,Z2586⟩,⟨⟨Z599,Z3572,Z599,Z599⟩,⟨Z1295,(R Z4030 u62 62),Z1295,Z1295⟩,(R u6 Z1914 6),(R Z2721 u61 61)⟩,⟨⟨Z771,Z3718,Z771,Z771⟩,⟨Z1422,(R Z4106 u100 100),Z1422,Z1422⟩,Z2117,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u63 (R Z3232 u61 61) 63),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3904,Z976,Z976⟩,Z1593,(R u63 Z2398 63)⟩,⟨⟨Z474,Z3434,Z474,Z474⟩,⟨(R u71 Z1152 71),(R Z3975 u62 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1748,Z2618⟩,⟨⟨(R u6 Z647 6),Z3603,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1341,Z4049,Z1341,Z1341⟩,(R u70 Z1950 70),(R Z2777 u62 62)⟩,⟨⟨(R u65 Z824 65),Z3760,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1454 u61 61),Z4126,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2170,Z2884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2917 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3803,Z886,Z886⟩,⟨Z1518,Z4158,Z1518,Z1518⟩,Z2283⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3319,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z3926,Z1019,Z1019⟩,Z1628,(R u48 (R Z2458 u44 44) 48)⟩,⟨⟨Z521,Z3500,Z521,Z521⟩,⟨Z1202,Z3997,Z1202,Z1202⟩,Z1802,Z2660⟩,⟨⟨(R u7 Z697 7),Z3645,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1381,Z4072,Z1381,Z1381⟩,(R u71 Z1999 71),Z2802⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3013 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3835,Z913,Z913⟩,Z1537,Z2336⟩,⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z3945,Z1079,Z1079⟩,Z1661,Z2559⟩,⟨⟨(R u108 Z557 108),Z3534,(R u108 Z557 108),(R u108 Z557 108)⟩,⟨Z1271,Z4017,Z1271,Z1271⟩,(R Z1875 u5 5),(R Z2697 u100 100)⟩,⟨⟨Z735,Z3684,Z735,Z735⟩,⟨Z1410,Z4091,Z1410,Z1410⟩,(R (R Z2059 u100 100) u112 112),Z2819⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u125 Z3187 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z950,Z3883,Z950,Z950⟩,Z1563,(R u48 Z2384 48)⟩,⟨⟨Z446,Z3412,Z446,Z446⟩,⟨(R u7 Z1122 7),Z3961,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1718,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z612,Z3578,Z612,Z612⟩,⟨Z1312,Z4035,Z1312,Z1312⟩,(R u6 Z1921 6),(R Z2726 u61 61)⟩,⟨⟨(R Z791 u112 112),Z3724,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1430,(R (R Z4110 u60 60) u100 100),Z1430,Z1430⟩,Z2137,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u63 Z3236 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3908,Z981,Z981⟩,Z1604,Z2421⟩,⟨⟨Z480,Z3441,Z480,Z480⟩,⟨Z1163,Z3981,Z1163,Z1163⟩,Z1754,Z2627⟩,⟨⟨(R u6 Z653 6),Z3614,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1346,Z4053,Z1346,Z1346⟩,(R u7 Z1962 7),Z2782⟩,⟨⟨Z846,Z3764,Z846,Z846⟩,⟨Z1483,(R Z4130 u62 62),Z1483,Z1483⟩,(R Z2194 u44 44),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2922 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3809,Z895,Z895⟩,⟨Z1523,(R Z4163 u62 62),Z1523,Z1523⟩,Z2294⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3930,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1636,(R u57 Z2490 57)⟩,⟨⟨Z527,Z3508,Z527,Z527⟩,⟨Z1212,Z4003,Z1212,Z1212⟩,Z1811,Z2674⟩,⟨⟨(R u7 Z704 7),Z3653,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4077,Z1389,Z1389⟩,(R u71 Z2004 71),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3096,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3841,Z925,Z925⟩,(R u63 Z1541 63),Z2360⟩,⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z3949,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1687 u105 105) u113 113),Z2563⟩,⟨⟨(R u108 Z569 108),Z3546,(R u108 Z569 108),(R u108 Z569 108)⟩,⟨Z1281,Z4021,Z1281,Z1281⟩,Z1889,Z2703⟩,⟨⟨(R u48 Z749 48),Z3696,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1414,Z4096,Z1414,Z1414⟩,(R u57 Z2070 57),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u125 Z3194 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z955,Z3895,Z955,Z955⟩,Z1572,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z457,Z3420,Z457,Z457⟩,⟨(R u7 Z1130 7),Z3967,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,Z2601⟩,⟨⟨(R Z627 u69 69),Z3589,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4039,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2753⟩,⟨⟨(R u1 Z802 1),Z3738,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1439,Z4116,Z1439,Z1439⟩,(R Z2141 u44 44),Z2866⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u63 Z3273 63),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z3912,Z998,Z998⟩,Z1611,(R u48 Z2437 48)⟩,⟨⟨Z490,Z3458,Z490,Z490⟩,⟨Z1170,Z3985,Z1170,Z1170⟩,Z1763,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3618,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1356,Z4058,Z1356,Z1356⟩,(R u7 Z1971 7),Z2786⟩,⟨⟨Z856,Z3778,Z856,Z856⟩,⟨Z1492,Z4136,Z1492,Z1492⟩,(R u108 Z2203 108),Z2897⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
