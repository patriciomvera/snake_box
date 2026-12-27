import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2471394 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980484269) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 3473749) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559979) (lf 138555109113976) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353743)) (node (node (lf 9961593105864873607174) (lf 140754200232120) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 10201636888) (lf 101716168335525) (lf 101716168335525)) (lf 35738356211743) (lf 66526426767385)) (node (node (lf 87421443301523) (lf 141304224751809) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 12080021521) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 4093878299) (lf 3178789) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091751) (lf 139650057355316) (lf 105015777091751) (lf 105015777091751)) (lf 13758980291) (lf 8302034753247350751392))) (node (node (node (lf 1089541) (lf 16175194287) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 3375461) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 14698569923)) (node (node (lf 1187977) (lf 208915598770236) (lf 1187977) (lf 1187977)) (node (lf 11611234467) (lf 14630821978) (lf 11611234467) (lf 11611234467)) (lf 105015911309487) (lf 136903762026649)) (node (node (lf 48930482233365) (lf 3195139) (lf 48930482233365) (lf 48930482233365)) (node (lf 106114751766697) (lf 15301640209) (lf 106114751766697) (lf 106114751766697)) (lf 125908377182403) (lf 9298167940976811278492)) (node (node (lf 14832345237) (lf 3178801) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558569) (lf 123157785346106) (lf 35737953558569) (lf 35737953558569)) (lf 14027432139) (lf 129757741613220))) (node (node (node (lf 1630343) (lf 62129856913457) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 3252619) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810909) (lf 121510330671253)) (node (node (lf 12013756563) (lf 1153060608667254972) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307651620) (lf 10201653272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 96716463925156082222497824) (lf 122610379350171)) (node (node (lf 119309428007061) (lf 3227913) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824099) (lf 116558433779736) (lf 12550824099) (lf 12550824099)) (lf 13893181639) (lf 17114603743)) (node (node (lf 10671579287) (lf 3309885) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719541) (lf 119860189937736) (lf 106115288719541) (lf 106115288719541)) (lf 5302214727) (lf 66528037642281))) (node (node (node (lf 1286289) (lf 1153054011731607728) (lf 1286289) (lf 1286289)) (node (lf 11745419427) (lf 3539325) (lf 11745419427) (lf 11745419427)) (lf 139101174472877) (lf 14966907031)) (node (node (lf 99516339626131) (lf 1153061709118554302) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 14630838362) (lf 7449485359) (lf 7449485359)) (lf 9445602264933595545776) (lf 51133398294605)) (node (node (lf 102815008792731) (lf 3211543) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973625493) (lf 125355600674856) (lf 101716973625493) (lf 101716973625493)) (lf 110514274869385) (lf 53332555735073)) (node (node (lf 87046200935750735069642768) (lf 3408201) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288604825) (lf 131956025983066) (lf 106115288604825) (lf 106115288604825)) (lf 16040845519) (lf 62129722662989)))) (node (node (node (node (lf 548883) (lf 139104396091597) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3391835) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 132506252353737)) (node (node (lf 1302663) (lf 2072827) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 12080685108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216705591) (lf 14564368537)) (node (node (lf 10671562903) (lf 141303956250849) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688745) (lf 12482723857) (lf 62125695688745) (lf 62125695688745)) (lf 55531042021443) (lf 139103053766861)) (node (node (lf 6241394717) (lf 3211559) (lf 6241394717) (lf 6241394717)) (node (lf 100617327796375) (lf 116560447045686) (lf 100617327796375) (lf 100617327796375)) (lf 14698537163) (lf 9445746396616225063072))) (node (node (node (lf 565253) (lf 140203907735759) (lf 565253) (lf 565253)) (node (lf 88255274414894044026257412) (lf 3506533) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311931) (lf 51132995510293)) (node (node (lf 1204243) (lf 1711436585126035516) (lf 1204243) (lf 1204243)) (node (lf 12550791339) (lf 15301910628) (lf 12550791339) (lf 12550791339)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 84628054252200188107194376) (lf 3260675) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7084346957107568115856) (lf 16643981329) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 125908377247941) (lf 53332690034767)) (node (node (lf 2214846491) (lf 3424565) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (lf 14027432133) (lf 1949862))) (node (node (node (lf 79791760533807327459983364) (lf 111225344864161882050265136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 3449251) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 972894631594852500)) (node (node (lf 29138736029715) (lf 8523604031) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 12080701492) (lf 15906218155) (lf 15906218155)) (lf 11806208975238511067168) (lf 122610245066907)) (node (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286613) (lf 131951596797976) (lf 33538930286613) (lf 33538930286613)) (lf 13893165251) (lf 14967070927)) (node (node (lf 14966579351) (lf 3440961) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719529) (lf 136352864600136) (lf 106115288719529) (lf 106115288719529)) (lf 7449731143) (lf 16040960203))) (node (node (node (lf 1417349) (lf 1728691) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 3441023) (lf 1384489) (lf 1384489)) (lf 7084401006900703232156) (lf 122060287819926)) (node (node (lf 117108525703317) (lf 141304359002361) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 16107044871) (lf 7449468967) (lf 7449468967)) (lf 9445602263833815416992) (lf 53332555767885)) (node (node (lf 120409073885339) (lf 3424537) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571348) (lf 139649252048936) (lf 846777897163571348) (lf 846777897163571348)) (lf 119310502109321) (lf 12986944728738332016672)) (node (node (lf 123705863954589) (lf 3539273) (lf 123705863954589) (lf 123705863954589)) (node (lf 7084382990303170461848) (lf 125359358771296) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 53331750412361) (lf 68726792429645)))) (node (node (node (node (lf 1597573) (lf 9298240007367613317292) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 3342687) (lf 12013887651) (lf 12013887651)) (lf 138001528610971) (lf 8855446076609772716176)) (node (node (lf 1695903) (lf 17114816731) (lf 1695903) (lf 1695903)) (node (lf 828759099802173576) (lf 12483338298) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115691405487) (lf 16711885001)) (node (node (lf 12282159251) (lf 9482770506747171700960) (lf 12282159251) (lf 12282159251)) (node (lf 62126769446957) (lf 13422362641) (lf 62126769446957) (lf 62126769446957)) (lf 55531042086981) (lf 123709890928797)) (node (node (lf 10805813403) (lf 3424553) (lf 10805813403) (lf 10805813403)) (node (lf 828762948696850582) (lf 131953610063926) (lf 828762948696850582) (lf 828762948696850582)) (lf 7315497035) (lf 1603340847951945796))) (node (node (node (lf 1613957) (lf 1958063) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 3285391) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 1531274456545656852)) (node (node (lf 1234000593027235859) (lf 141304224653533) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3020251173) (lf 16644087928) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751548590) (lf 51133398212635)) (node (node (lf 101715631349911) (lf 3416479) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827363070096) (lf 17046683665) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8412670172895966150788) (lf 69825498701855)) (node (node (lf 6375596059) (lf 3359031) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023605) (lf 119859653066816) (lf 66524816023605) (lf 66524816023605)) (lf 15906480325) (lf 15973531814))) (node (node (node (lf 7379382255801213173892) (lf 141303419363565) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10846928735012479320070) (lf 3187075) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 103916399665325) (lf 14564352199)) (node (node (lf 46731190542357) (lf 141304358985951) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 12483354682) (lf 12684992677) (lf 12684992677)) (lf 141300197744825) (lf 9224371956933029609626)) (node (node (lf 50029859676187) (lf 3211535) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387141674337476628) (lf 98967321215016) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 57729796874249) (lf 140202699612319)) (node (node (lf 35736342749209) (lf 3547567) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297257) (lf 123159530176596) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 137454927315146))) (node (node (node (lf 1679533) (lf 1040439) (lf 1679533) (lf 1679533)) (node (lf 57727649128457) (lf 1105925) (lf 57727649128457) (lf 57727649128457)) (lf 9298010295745849426076) (lf 66526963769429)) (node (node (lf 7822122132367603810436) (lf 141304358969585) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 16912449543) (lf 12819243183) (lf 12819243183)) (lf 1450199766641705027) (lf 68725987057693)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (lf 972888033719779464) (lf 123710025179345)) (node (node (lf 123705863938201) (lf 3440973) (lf 123705863938201) (lf 123705863938201)) (node (lf 9150449853405299277976) (lf 139653010145376) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62128917192781) (lf 16175177957)))) (node (node (node (node (lf 1335443) (lf 1648386740299874350) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 3473761) (lf 55528088969251) (lf 55528088969251)) (lf 9224227824150620029082) (lf 14295916691)) (node (node (lf 139273) (lf 16846119099) (lf 139273) (lf 139273)) (node (lf 1342097980676988962) (lf 13422862408) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115691372703) (lf 136904298930389)) (node (node (lf 18143619768341) (lf 9482770504547611443392) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494649641645491191824) (lf 14630469649) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 117111478853827) (lf 139103053717661)) (node (node (lf 10805813397) (lf 3162411) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558581) (lf 105565599039546) (lf 35737953558581) (lf 35737953558581)) (lf 6241755205) (lf 130307497435301))) (node (node (node (lf 581639) (lf 17114718383) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 3457393) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311925) (lf 121510330785941)) (node (node (lf 14161191059) (lf 1153060609606910172) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 17046741118) (lf 7315267629) (lf 7315267629)) (lf 9371806279240076607646) (lf 1558296054712582170)) (node (node (lf 101715631349909) (lf 3547567) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170899) (lf 100065759117336) (lf 12148170899) (lf 12148170899)) (lf 1468216364241534982) (lf 123710025195727)) (node (node (lf 10805829787) (lf 3391803) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 136352327729216) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 66527500738633))) (node (node (node (lf 630801) (lf 1153054011731837136) (lf 630801) (lf 630801)) (node (lf 100617059377319) (lf 3416479) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 14564253847)) (node (node (lf 83418980840616371454885892) (lf 141304358756543) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 13422878792) (lf 1433647) (lf 1433647)) (lf 106115557105825) (lf 53332555817045)) (node (node (lf 50031738707987) (lf 3326223) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447603) (lf 109962437656616) (lf 103916265447603) (lf 103916265447603)) (lf 99135754527527676485877768) (lf 1843297)) (node (node (lf 53328528777241) (lf 3342661) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184565) (lf 138552693194836) (lf 136902151184565) (lf 136902151184565)) (lf 14966972619) (lf 137454792818858))) (node (node (node (lf 647185) (lf 1693419987324829752) (lf 647185) (lf 647185)) (node (lf 89464347826474012186542088) (lf 1187845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356244527) (lf 66526426865689)) (node (node (lf 1237015) (lf 141304358904001) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 10200743953) (lf 16040452267) (lf 16040452267)) (lf 13624729795) (lf 105181121517887267174711324)) (node (node (lf 981886983818403986) (lf 3178785) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3691307031) (lf 125356405981236) (lf 3691307031) (lf 3691307031)) (lf 1486230763086635074) (lf 141302345474265)) (node (node (lf 8265006124671624773776) (lf 3342673) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1414164371881811994) (lf 139653278580836) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 114912858317001) (lf 16980484325))))) (node (node (node (node (node (lf 286725) (lf 139104396091621) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 3490133) (lf 2885984291) (lf 2885984291)) (node (lf 138001528627387) (lf 139654620758136) (lf 138001528627387) (lf 138001528627387)) (lf 123709085556937)) (node (node (lf 1302673) (lf 16711876792) (lf 1302673) (lf 1302673)) (node (lf 101716705222823) (lf 11274616837) (lf 101716705222823) (lf 101716705222823)) (lf 69823350956087) (lf 15101272277)) (node (node (lf 100615582834835) (lf 141304224686305) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 12080783412) (lf 1450033) (lf 1450033)) (lf 55530236715075) (lf 121510733455565)) (node (node (lf 6241361947) (lf 3227941) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091735) (lf 102266795671606) (lf 105015777091735) (lf 105015777091735)) (lf 14698520779) (lf 9445746397716005191840))) (node (node (node (lf 73733) (lf 17114734831) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 3391845) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 14698569875)) (node (node (lf 1319057) (lf 208915598639164) (lf 1319057) (lf 1319057)) (node (lf 12550774955) (lf 15033171973) (lf 12550774955) (lf 12550774955)) (lf 105015911309471) (lf 136904298930377)) (node (node (lf 84628054252200188107210772) (lf 3219847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030833321) (lf 15302008932) (lf 132503030833321) (lf 132503030833321)) (lf 117111747322053) (lf 9298154428528259072156)) (node (node (lf 14832607389) (lf 3211569) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558553) (lf 125356808634426) (lf 35737953558553) (lf 35737953558553)) (lf 13758980293) (lf 129757741613220))) (node (node (node (lf 1122313) (lf 62129722499121) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 3375481) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 95507501207548606221221916) (lf 990910679573217476)) (node (node (lf 14161240211) (lf 2089087) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 11274616839) (lf 11879686315) (lf 11879686315)) (lf 11806208975238779568176) (lf 121510733439179)) (node (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 119856968712216) (lf 12550824083) (lf 12550824083)) (lf 13893181639) (lf 15101321375)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (lf 6375989323) (lf 62129453998121))) (node (node (node (lf 1417361) (lf 1153054011597390000) (lf 1417361) (lf 1417361)) (node (lf 12282290339) (lf 3359103) (lf 12282290339) (lf 12282290339)) (lf 139101174472861) (lf 122060287918278)) (node (node (lf 117108525670547) (lf 1153061709118423230) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 15033171975) (lf 3154468903) (lf 3154468903)) (lf 9445602264933595545760) (lf 68725718605909)) (node (node (lf 120407194837147) (lf 3227927) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 131952670539816) (lf 103915996881045) (lf 103915996881045)) (lf 119311039013063) (lf 12986944728738600517712)) (node (node (lf 87046201075363972919820304) (lf 3424585) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136902151184553) (lf 136354072559706) (lf 136902151184553) (lf 136902151184553)) (lf 8781650092566125297862) (lf 62129722662957)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104396091565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3440987) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 8265082710607389065360)) (node (node (lf 1433735) (lf 16980599003) (lf 1433735) (lf 1433735)) (node (lf 828759099802173604) (lf 12214255621) (lf 828759099802173604) (lf 828759099802173604)) (lf 69823216705583) (lf 15101272265)) (node (node (lf 12282175639) (lf 141303956250817) (lf 12282175639) (lf 12282175639)) (node (lf 62126769446959) (lf 12483436602) (lf 62126769446959) (lf 62126769446959)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 4093878293) (lf 3260711) (lf 4093878293) (lf 4093878293)) (node (lf 105015642742935) (lf 119858981978166) (lf 105015642742935) (lf 105015642742935)) (lf 14698504387) (lf 1876069))) (node (node (node (lf 1122437) (lf 140203907735727) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 3539301) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 1531274456747122756)) (node (node (lf 1543675923) (lf 141304224768237) (lf 1543675923) (lf 1543675923)) (node (lf 12550758563) (lf 16107044869) (lf 12550758563) (lf 12550758563)) (lf 140200551833775) (lf 9150593986187708924056)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 16644186232) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7822338331541218279556) (lf 69825498701915)) (node (node (lf 2214846487) (lf 3473717) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (lf 14832771277) (lf 15973531814))) (node (node (node (lf 79791760605864921497911300) (lf 13577312605488510795824) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 3473785) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187757) (lf 990909030104334484)) (node (node (lf 46730922074131) (lf 69826438225983) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 12214255623) (lf 11879686309) (lf 11879686309)) (lf 11806208974138999439392) (lf 120410684874907)) (node (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638464533) (lf 136349643374616) (lf 31339638464533) (lf 31339638464533)) (lf 1630403) (lf 17114587355)) (node (node (lf 14966841503) (lf 3473729) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719513) (lf 138551887888456) (lf 106115288719513) (lf 106115288719513)) (lf 7449862223) (lf 16040960171))) (node (node (node (lf 1679493) (lf 16778936498) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 3506559) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697964) (lf 122059885166742)) (node (node (lf 117110136316053) (lf 141304359002353) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 16107233392) (lf 7449600047) (lf 7449600047)) (lf 1597507) (lf 68725987057749)) (node (node (lf 102815008776339) (lf 3473689) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 100067638165556) (lf 828761849185206420) (lf 828761849185206420)) (lf 972891882211819716) (lf 12986944727638820388896)) (node (node (lf 106113677910169) (lf 3162443) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405433594024) (lf 131956428636256) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62128917192783) (lf 68726792429613)))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 1204359) (lf 1204359)) (node (lf 801734203301724323) (lf 3375457) (lf 801734203301724323) (lf 801734203301724323)) (lf 102816351084699) (lf 1745107)) (node (node (lf 1695919) (lf 17114816699) (lf 1695919) (lf 1695919)) (node (lf 828759099802157192) (lf 12885426181) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691405471) (lf 14564270233)) (node (node (lf 12282224791) (lf 9482770506747171700928) (lf 12282224791) (lf 12282224791)) (node (lf 62126769446953) (lf 13422960712) (lf 62126769446953) (lf 62126769446953)) (lf 97926681079912863791333380) (lf 139103322218701)) (node (node (lf 10537361557) (lf 3457321) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 136351656640566) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448837) (lf 1603340847951945764))) (node (node (node (lf 73735) (lf 17114718415) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 3342703) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 12544200349672429617172)) (node (node (lf 10134659219) (lf 141304224653501) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 16912449541) (lf 7315234859) (lf 7315234859)) (lf 9371810785588751548574) (lf 1558297154291458122)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282405043) (lf 17046839422) (lf 12282405043) (lf 12282405043)) (lf 8412670172896167501956) (lf 69825364451407)) (node (node (lf 4228112407) (lf 3408183) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 123158187999296) (lf 31339638497305) (lf 31339638497305)) (lf 15906611405) (lf 66528037642341))) (node (node (node (lf 7379454313395251101828) (lf 132507192107185) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 3219847) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665309) (lf 14564352151)) (node (node (lf 46732801155093) (lf 141304358985919) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 12885426183) (lf 15906218149) (lf 15906218149)) (lf 141300197744801) (lf 9224362949183415074970)) (node (node (lf 50029725442067) (lf 3244303) (lf 50029725442067) (lf 50029725442067)) (node (lf 1387139475112755220) (lf 100066832859176) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 99135754527527676485877828) (lf 17114587343)) (node (node (lf 53328528793625) (lf 3490115) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297241) (lf 125358553464916) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 137454927315114))) (node (node (node (lf 918828892453732484) (lf 2039929) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 1089543) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808193998979228) (lf 53332287332377)) (node (node (lf 7822230218758660702340) (lf 141304358969569) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 16912539772) (lf 16040468655) (lf 16040468655)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 837756402579759250) (lf 3195163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825655831) (lf 116560312827956) (lf 3825655831) (lf 3825655831)) (lf 972891882211819656) (lf 141302345490641)) (node (node (lf 123708011454617) (lf 3539279) (lf 123708011454617) (lf 123708011454617)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (lf 62128917192777) (lf 16980517101)))) (node (node (node (node (lf 1597587) (lf 1974511) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 3490145) (lf 29140078338083) (lf 29140078338083)) (lf 9224227824150619963546) (lf 1794259)) (node (node (lf 270353) (lf 2072701) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 14227767301) (lf 102816082665643) (lf 102816082665643)) (lf 140200686117047) (lf 123709622493337)) (node (node (lf 31338296188951) (lf 9482761497348356702400) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751783085) (lf 14630920282) (lf 106114751783085) (lf 106114751783085)) (lf 125907571876035) (lf 9298167940976811344076)) (node (node (lf 12684894365) (lf 3195179) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813353) (lf 109963645616186) (lf 31339772813353) (lf 31339772813353)) (lf 7315497029) (lf 15839568068))) (node (node (node (lf 1122439) (lf 1974385) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 3482023) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311917) (lf 117112149942421)) (node (node (lf 10403111059) (lf 1153060609606910140) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 1187847) (lf 4094009381) (lf 4094009381)) (lf 1581121) (lf 1558297154224209946)) (node (node (lf 119307817394325) (lf 3383707) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550856883) (lf 102264782405656) (lf 12550856883) (lf 12550856883)) (lf 113812943986883) (lf 140202833862875)) (node (node (lf 10805829783) (lf 3440955) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 138551351017536) (lf 66524816023593) (lf 66524816023593)) (lf 5436465223) (lf 66527500738601))) (node (node (node (lf 237573) (lf 1153054011731837104) (lf 237573) (lf 237573)) (node (lf 11745435815) (lf 3441021) (lf 11745435815) (lf 11745435815)) (lf 106115557138605) (lf 14967005383)) (node (node (lf 86321931657363) (lf 140204578693311) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 14227767303) (lf 3288719403) (lf 3288719403)) (lf 141300197728433) (lf 53332555817037)) (node (node (lf 10404224882845128286226) (lf 3391763) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973740197) (lf 116559507521576) (lf 101716973740197) (lf 101716973740197)) (lf 99135754527527676485861384) (lf 53332690051153)) (node (node (lf 53330676293661) (lf 3211591) (lf 53330676293661) (lf 53330676293661)) (node (lf 101716973658265) (lf 139652204838996) (lf 101716973658265) (lf 101716973658265)) (lf 16040714443) (lf 137454927036586))) (node (node (node (lf 385055) (lf 141303956054201) (lf 385055) (lf 385055)) (node (lf 89464347826477860678582280) (lf 1089553) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356244511) (lf 66526963769417)) (node (node (lf 30238247673875) (lf 141304358772929) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 10201735192) (lf 12819226791) (lf 12819226791)) (lf 14161600707) (lf 123709890978005)) (node (node (lf 981886983952621714) (lf 3211553) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437260579666835849238) (lf 131953475846196) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1486237360156401730) (lf 141302345474257)) (node (node (lf 8265006124671624741008) (lf 3375445) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1414163272302936090) (lf 136355548954736) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 123709085573325) (lf 15906676941))))) (node (node (node (node (node (lf 548869) (lf 132507057823949) (lf 548869) (lf 548869)) (node (lf 1306066984232058915) (lf 3539285) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 103916399648939) (lf 139654889193596) (lf 103916399648939) (lf 103916399648939)) (lf 132505178579145)) (node (node (lf 1433745) (lf 140754200232120) (lf 1433745) (lf 1433745)) (node (lf 101716168335497) (lf 11275378728) (lf 101716168335497) (lf 101716168335497)) (lf 69823350956079) (lf 14564368585)) (node (node (lf 10268893331) (lf 141304224686273) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688749) (lf 12214255633) (lf 62125695688749) (lf 62125695688749)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 2214830101) (lf 3309861) (lf 2214830101) (lf 2214830101)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (lf 120410416439491) (lf 9445746397716005126304))) (node (node (node (lf 172037) (lf 16175194319) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 3424613) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026797) (lf 1744981)) (node (node (lf 1450129) (lf 1711436585126035516) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 15033475168) (lf 102816082649251) (lf 102816082649251)) (lf 140200551866551) (lf 123709622395033)) (node (node (lf 84628054252196339615170568) (lf 3227907) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607917) (lf 16107044881) (lf 132504104607917) (lf 132504104607917)) (lf 125907840344261) (lf 9298167940976408625308)) (node (node (lf 8117414157133615939732) (lf 3375413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023607) (lf 131953878499386) (lf 66524816023607) (lf 66524816023607)) (lf 14832738507) (lf 16040648871))) (node (node (node (lf 40134926082057) (lf 13577312605488510992464) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 3408249) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 95509714830349899919622172) (lf 8117540287063797563540)) (node (node (lf 7748434236364146507923) (lf 8523735135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 11275395112) (lf 11611234469) (lf 11611234469)) (lf 11806208975238779568160) (lf 121510733439131)) (node (node (lf 7969714099905612644488) (lf 3195149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6863008549520194945170) (lf 123155503644696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1646791) (lf 140202833862863)) (node (node (lf 14966579355) (lf 3375425) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974297) (lf 125357748158536) (lf 101717107974297) (lf 101717107974297)) (lf 7449731147) (lf 66527500509225))) (node (node (node (lf 1679505) (lf 2056403) (lf 1679505) (lf 1679505)) (node (lf 12282355879) (lf 3383707) (lf 12282355879) (lf 12282355879)) (lf 139100905971885) (lf 122060287918230)) (node (node (lf 117110136283283) (lf 1153061708313116862) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 15033491552) (lf 4228243499) (lf 4228243499)) (lf 9445602264933595480224) (lf 51133398294557)) (node (node (lf 102814874558611) (lf 3277079) (lf 102814874558611) (lf 102814874558611)) (node (lf 6936804533563976614036) (lf 136350717116456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119310502125705) (lf 12986944728738600517664)) (node (node (lf 88521357631641) (lf 3457353) (lf 88521357631641) (lf 88521357631641)) (node (lf 136902151184537) (lf 138553095848026) (lf 136902151184537) (lf 136902151184537)) (lf 1712209) (lf 68727060930637)))) (node (node (node (node (lf 1204357) (lf 139104127590605) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 3277149) (lf 11476983971) (lf 11476983971)) (lf 105015911276699) (lf 8855378520966094717072)) (node (node (lf 1695879) (lf 16980598971) (lf 1695879) (lf 1695879)) (node (lf 792726454291169416) (lf 12214902838) (lf 792726454291169416) (lf 792726454291169416)) (lf 69823216705567) (lf 16711950553)) (node (node (lf 100615985488019) (lf 141303956119745) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416605737) (lf 12885426193) (lf 35737416605737) (lf 35737416605737)) (lf 55530505183301) (lf 123709890928845)) (node (node (lf 6241361941) (lf 3309863) (lf 6241361941) (lf 6241361941)) (node (lf 855785096552530086) (lf 123157516910646) (lf 855785096552530086) (lf 855785096552530086)) (lf 981897982156300482) (lf 57731139018789))) (node (node (node (lf 1220741) (lf 2089199) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 3309933) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 1531274456747122708)) (node (node (lf 1812111379) (lf 141304224768221) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 16107217008) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551833759) (lf 1794139)) (node (node (lf 101715094462613) (lf 3326211) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497320592) (lf 16912449553) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8412634141899923931268) (lf 53332690034719)) (node (node (lf 6375612447) (lf 3506485) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542185) (lf 109964048269376) (lf 35737953542185) (lf 35737953542185)) (lf 15906513101) (lf 1622182))) (node (node (node (lf 110512261243017) (lf 13577312605488242360368) (lf 110512261243017) (lf 110512261243017)) (node (lf 10846892702916925472774) (lf 3506553) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115557187741) (lf 990910679573102740)) (node (node (lf 46732801122323) (lf 1720444884026638398) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 12214919222) (lf 12685025453) (lf 12685025453)) (lf 141300197744829) (lf 9224371956933029675210)) (node (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661720085) (lf 138548666662936) (lf 33538661720085) (lf 33538661720085)) (lf 1695943) (lf 14967070879)) (node (node (lf 8191210140627843104918) (lf 3506497) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184567) (lf 139651399532616) (lf 136902151184567) (lf 136902151184567)) (lf 100949364644900102929465414) (lf 16846266539))) (node (node (node (lf 1417373) (lf 1040505) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 3539327) (lf 26940786647049) (lf 26940786647049)) (lf 9298023808194401697948) (lf 1777753)) (node (node (lf 117110136348821) (lf 141304359002337) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 16643981319) (lf 11879702699) (lf 11879702699)) (lf 4765294659) (lf 53332555767837)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 846776247694688404) (lf 102266661453876) (lf 846776247694688404) (lf 846776247694688404)) (lf 7969930299079227113608) (lf 123710025212121)) (node (node (lf 123705863954585) (lf 3195211) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150449853405433594008) (lf 136354475212896) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 53331750395977) (lf 13429734148748914294828)))) (node (node (node (node (lf 1335431) (lf 69826572574799) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3408225) (lf 1351717) (lf 1351717)) (lf 7010609527555859234970) (lf 14698586323)) (node (node (lf 927837191354318982) (lf 2056411) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 12885991488) (lf 1400875) (lf 1400875)) (lf 140200686117051) (lf 16711884953)) (node (node (lf 6715326495144419672198) (lf 9482770506747171569856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91880723694654925561987088) (lf 14227767313) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 97926681115943859833552900) (lf 139103322218653)) (node (node (lf 12684861595) (lf 3506473) (lf 12684861595) (lf 12684861595)) (node (lf 855784546461073558) (lf 138550679928886) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241787981) (lf 1603338648727093284))) (node (node (node (lf 188423) (lf 17114718383) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 3408241) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977645) (lf 119311307530437)) (node (node (lf 10403094675) (lf 141304224522429) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 16912523388) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751483038) (lf 1558297154291458074)) (node (node (lf 101715094462601) (lf 3482023) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550840499) (lf 92369177608216) (lf 12550840499) (lf 12550840499)) (lf 1630279) (lf 12913288357382577569822)) (node (node (lf 6375596055) (lf 3424567) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119913) (lf 125357211287616) (lf 66524279119913) (lf 66524279119913)) (lf 8707854109071898132676) (lf 62129454227529))) (node (node (node (lf 237585) (lf 141303419363537) (lf 237585) (lf 237585)) (node (lf 100616656707747) (lf 3375485) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021045) (lf 14967054535)) (node (node (lf 46732801187861) (lf 141304358887647) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 12886007872) (lf 15906349229) (lf 15906349229)) (lf 106115557171377) (lf 9224371956382669815962)) (node (node (lf 50031738724379) (lf 3260687) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387141674136010772) (lf 102265856147496) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 99135164195684672269221896) (lf 17114587295)) (node (node (lf 53330676293663) (lf 3178821) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703145) (lf 131955623329876) (lf 106115288703145) (lf 106115288703145)) (lf 16040730831) (lf 130857723052202))) (node (node (node (lf 253969) (lf 8121032793) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582308) (lf 1106053) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1564735) (lf 66526426865737)) (node (node (lf 7822230220957683957892) (lf 141304358969537) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 17046683655) (lf 11745452199) (lf 11745452199)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307581975) (lf 119858847760436) (lf 34638307581975) (lf 34638307581975)) (lf 972891882211803272) (lf 123710025113761)) (node (node (lf 7084274890716363292816) (lf 3178833) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638710399003) (lf 136354743648356) (lf 34638710399003) (lf 34638710399003)) (lf 101553310987325458780586000) (lf 16175177933)))) (node (node (node (node (lf 1597603) (lf 17114734831) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 3514795) (lf 55528894275619) (lf 55528894275619)) (lf 9224218816401005428890) (lf 1728707)) (node (node (lf 401425) (lf 68726792364093) (lf 401425) (lf 401425)) (node (lf 11745468587) (lf 14228168788) (lf 11745468587) (lf 11745468587)) (lf 140200686117039) (lf 136903762026697)) (node (node (lf 48930482233367) (lf 3162371) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751783081) (lf 15033171985) (lf 106114751783081) (lf 106114751783081)) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 14832378013) (lf 3309867) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813337) (lf 116560715481146) (lf 31339772813337) (lf 31339772813337)) (lf 7315628109) (lf 15839568036))) (node (node (node (lf 1237127) (lf 62129856946257) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 3506545) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311901) (lf 121510599237829)) (node (node (lf 12013723795) (lf 1153060609606779068) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 1187975) (lf 7315234853) (lf 7315234853)) (lf 35738356260913) (lf 122610379350219)) (node (node (lf 101715094446217) (lf 3178761) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282388643) (lf 105563317338136) (lf 12282388643) (lf 12282388643)) (lf 13490512067) (lf 123710025195679)) (node (node (lf 12819112095) (lf 3522875) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023577) (lf 139650862661696) (lf 66524816023577) (lf 66524816023577)) (lf 6376005711) (lf 57731139051561))) (node (node (node (lf 368645) (lf 1085498367919390896) (lf 368645) (lf 368645)) (node (lf 12282306727) (lf 3473789) (lf 12282306727) (lf 12282306727)) (lf 106115557138589) (lf 14967005335)) (node (node (lf 99516071190675) (lf 140203773386943) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 14228185172) (lf 3288719399) (lf 3288719399)) (lf 141300197728417) (lf 68725987057755)) (node (node (lf 10404368998033204142098) (lf 3277077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 99517816152213) (lf 119858042454056) (lf 99517816152213) (lf 99517816152213)) (lf 114912455614661) (lf 53332689952801)) (node (node (lf 53330676293657) (lf 3260743) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280873) (lf 123159932829786) (lf 136901614280873) (lf 136901614280873)) (lf 14966972615) (lf 1941613))) (node (node (node (lf 647199) (lf 17181909208) (lf 647199) (lf 647199)) (node (lf 89464347826477860678565896) (lf 1187973) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956091) (lf 53332287234073)) (node (node (lf 10256524826167014998022) (lf 141304224751857) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452263) (lf 11274616849) (lf 16040452263) (lf 16040452263)) (lf 945866985711370435) (lf 123709890977997)) (node (node (lf 1286173) (lf 3277089) (lf 1286173) (lf 1286173)) (node (lf 105015777091763) (lf 136351522422836) (lf 105015777091763) (lf 105015777091763)) (lf 113813212455107) (lf 123709622460577)) (node (node (lf 8265006124671490523280) (lf 3391829) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1414164371814563866) (lf 138554572243056) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709085573321) (lf 15906676909))))) (node (node (node (node (node (lf 286739) (lf 132507057823917) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3359067) (lf 11208532131) (lf 11208532131)) (lf 103916399648923) (lf 132506252353741)) (node (node (lf 1695889) (lf 17114833147) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 12080021509) (lf 97318121808009) (lf 97318121808009)) (lf 69823350956063) (lf 16711885013)) (node (node (lf 100615985504407) (lf 141304224555201) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416622121) (lf 12215001142) (lf 35737416622121) (lf 35737416622121)) (lf 55530505150531) (lf 121510733455517)) (node (node (lf 4093911069) (lf 3162407) (lf 4093911069) (lf 4093911069)) (node (lf 105015642841239) (lf 109963377180726) (lf 105015642841239) (lf 105015642841239)) (lf 13893198019) (lf 9445746397715736690848))) (node (node (node (lf 303109) (lf 16175194287) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 3457381) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222026781) (lf 48933972254741)) (node (node (lf 1712273) (lf 1711436585126035516) (lf 1712273) (lf 1712273)) (node (lf 11745452195) (lf 15301640197) (lf 11745452195) (lf 11745452195)) (lf 140200551866543) (lf 136904298930329)) (node (node (lf 84628054252200188107210760) (lf 3252619) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607913) (lf 16107315312) (lf 132504104607913) (lf 132504104607913)) (lf 125908377215173) (lf 1826911)) (node (node (lf 1302559) (lf 3391797) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 136351925076026) (lf 31339772715033) (lf 31339772715033)) (lf 15906480331) (lf 1949894))) (node (node (node (lf 79790579942186610048679940) (lf 13577312605488510992432) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855876) (lf 3424633) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95509714816837451367415836) (lf 990910679573217428)) (node (node (lf 1220629) (lf 8523735103) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 12080021511) (lf 12684992683) (lf 12684992683)) (lf 11806208975238779502624) (lf 121510733373595)) (node (node (lf 7969822190145161576596) (lf 3244301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 125354526933016) (lf 1482805) (lf 1482805)) (lf 13893165251) (lf 140202833862815)) (node (node (lf 12819095703) (lf 3408193) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297269) (lf 131954818023496) (lf 136901614297269) (lf 136901614297269)) (lf 6375989319) (lf 16846282989))) (node (node (node (lf 1286277) (lf 2056371) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 3408255) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100905971869) (lf 118761350283414)) (node (node (lf 99516339658901) (lf 1148555359906676926) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 15301640199) (lf 4228243495) (lf 4228243495)) (lf 9445602264933327044768) (lf 68725718605853)) (node (node (lf 120407060603027) (lf 3408153) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571364) (lf 138549740404776) (lf 846777897163571364) (lf 846777897163571364)) (lf 119311039013061) (lf 12986944728738600452128)) (node (node (lf 106113677910173) (lf 3490121) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614182553) (lf 139652607492186) (lf 136901614182553) (lf 136901614182553)) (lf 53331750412365) (lf 68727060930605)))) (node (node (node (node (lf 1335429) (lf 139104127590573) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 3318163) (lf 12013854883) (lf 12013854883)) (lf 105015911211163) (lf 8855446076609906966672)) (node (node (lf 1433759) (lf 2089211) (lf 1433759) (lf 1433759)) (node (lf 828755251310133384) (lf 12482723845) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691405495) (lf 15101272217)) (node (node (lf 10671546515) (lf 141303419248833) (lf 10671546515) (lf 10671546515)) (node (lf 62125695672361) (lf 12886089792) (lf 62125695672361) (lf 62125695672361)) (lf 55531042054213) (lf 139103322218709)) (node (node (lf 6241624093) (lf 3408169) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552530070) (lf 125356540198966) (lf 855785096552530070) (lf 855785096552530070)) (lf 5436448843) (lf 59930162274341))) (node (node (node (lf 1351813) (lf 1958095) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 3211631) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 1531272257522401300)) (node (node (lf 1812127763) (lf 141304224768189) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 16643981317) (lf 3288703019) (lf 3288703019)) (lf 7084410014100092207262) (lf 52233044189211)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827497287824) (lf 16912621692) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8412670170696942895236) (lf 69825498701903)) (node (node (lf 2080595991) (lf 3522869) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542169) (lf 116561118134336) (lf 35737953542169) (lf 35737953542169)) (lf 14832738501) (lf 15973531814))) (node (node (node (lf 6198790635083801870468) (lf 13577312604388730732592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10846928731713944436742) (lf 3539321) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 139101174472891) (lf 14967054547)) (node (node (lf 29139004497941) (lf 141304358985967) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 12482723847) (lf 15906250925) (lf 15906250925)) (lf 106115691389089) (lf 9224371956933029675162)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 1387141674337476644) (lf 139648178307096) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1646665) (lf 140202699612367)) (node (node (lf 1318945) (lf 3522881) (lf 1318945) (lf 1318945)) (node (lf 101717107875993) (lf 119860995244116) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 15906463915))) (node (node (node (lf 1679517) (lf 991287) (lf 1679517) (lf 1679517)) (node (lf 57727649128485) (lf 57349) (lf 57727649128485) (lf 57727649128485)) (lf 9298023808194401632412) (lf 53332287332425)) (node (node (lf 6641530511650192507012) (lf 141304359002305) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 16644104312) (lf 11879702695) (lf 11879702695)) (lf 5033730115) (lf 68725987057741)) (node (node (lf 120409073901723) (lf 3522841) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163456660) (lf 105565196386356) (lf 846777897163456660) (lf 846777897163456660)) (lf 936859236700815496) (lf 141302345490653)) (node (node (lf 106113677893785) (lf 3342667) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150449853405433495704) (lf 138553498501216) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62127843418185) (lf 13429788191944442740780)))) (node (node (node (node (lf 1597575) (lf 69826572574767) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3440993) (lf 29139809902627) (lf 29139809902627)) (lf 9224227824150620029098) (lf 14295916739)) (node (node (lf 1187857) (lf 2056379) (lf 1187857) (lf 1187857)) (node (lf 25841543503907) (lf 13422362629) (lf 25841543503907) (lf 25841543503907)) (lf 106115691372719) (lf 123709622493385)) (node (node (lf 1253401) (lf 9482770506746634698944) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 14228267092) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 112713432342723) (lf 139103053717709)) (node (node (lf 14832345243) (lf 3522857) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 139650191573046) (lf 1515577) (lf 1515577)) (lf 7315529805) (lf 13134568226422339960868))) (node (node (node (lf 319495) (lf 17114718415) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 3441009) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977629) (lf 121510330785989)) (node (node (lf 12013707411) (lf 139104127525053) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 17046683653) (lf 4094042157) (lf 4094042157)) (lf 9371810785588483047582) (lf 12765570287955624935450)) (node (node (lf 119309428007063) (lf 3514795) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170915) (lf 98966247473176) (lf 12148170915) (lf 12148170915)) (lf 1468213065706651654) (lf 15101321435)) (node (node (lf 6375858207) (lf 3359035) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 131954281152576) (lf 66524279119897) (lf 66524279119897)) (lf 1695823) (lf 62129454227497))) (node (node (node (lf 368657) (lf 141303419347153) (lf 368657) (lf 368657)) (node (lf 11342766243) (lf 3391869) (lf 11342766243) (lf 11342766243)) (lf 139100906021037) (lf 14967054487)) (node (node (lf 83418980732527781374738436) (lf 141304358887615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 13422362631) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197728441) (lf 1810525)) (node (node (lf 50031738740763) (lf 3293455) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 105564391079976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754527523827993837576) (lf 9371954918371161129118)) (node (node (lf 35736342732825) (lf 3227973) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703129) (lf 136353669906516) (lf 106115288703129) (lf 106115288703129)) (lf 13893198023) (lf 1126030764565676202))) (node (node (node (lf 385041) (lf 8120901689) (lf 385041) (lf 385041)) (node (lf 89464347790445215167578120) (lf 139269) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244535) (lf 48933972287513)) (node (node (lf 7822230220957885309060) (lf 141304358904033) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 17046757502) (lf 12819226795) (lf 12819226795)) (lf 14161584323) (lf 105180088500219139439820828)) (node (node (lf 981886983952629915) (lf 3277083) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309015) (lf 123157382692916) (lf 4228309015) (lf 4228309015)) (lf 1663051) (lf 123709890961617)) (node (node (lf 8264866511433774596240) (lf 3211601) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414164371881812010) (lf 138553766936676) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 101553901350691461298487312) (lf 16175177901)))) (node (node (node (node (lf 873787397950718084) (lf 16175194319) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 3539297) (lf 29140078370853) (lf 29140078370853)) (lf 9224227823600260169882) (lf 1728659)) (node (node (lf 663569) (lf 208915598770268) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 14630469637) (lf 102815948431523) (lf 102815948431523)) (lf 140200686117023) (lf 119311307448473)) (node (node (lf 48932092846103) (lf 3187075) (lf 48932092846103) (lf 48932092846103)) (node (lf 132504104607919) (lf 15033573472) (lf 132504104607919) (lf 132504104607919)) (lf 125907840311491) (lf 9298167940976811344028)) (node (node (lf 12684861589) (lf 3457325) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136309) (lf 119859250413626) (lf 66524279136309) (lf 66524279136309)) (lf 100344827939109294114947140) (lf 15369535652))) (node (node (node (lf 1368199) (lf 62129856946225) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 3539313) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810925) (lf 119311307415701)) (node (node (lf 14161207443) (lf 1139548160517701820) (lf 14161207443) (lf 14161207443)) (node (lf 7315365933) (lf 10200743943) (lf 7315365933) (lf 7315365933)) (lf 35738221944865) (lf 138003676373211)) (node (node (lf 119307280490633) (lf 3211529) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282388627) (lf 109961363914776) (lf 12282388627) (lf 12282388627)) (lf 13490512067) (lf 15101321423)) (node (node (lf 14966595743) (lf 3277117) (lf 14966595743) (lf 14966595743)) (node (lf 66524279021593) (lf 116561655005256) (lf 66524279021593) (lf 66524279021593)) (lf 7449747535) (lf 66528037642313))) (node (node (node (lf 9887797121271134814212) (lf 9445818464107209818288) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 3506557) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472885) (lf 14161600663)) (node (node (lf 117108257235091) (lf 1153061709118554334) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 14630469639) (lf 4228259887) (lf 4228259887)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 87421711769747) (lf 3162391) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 123156577386536) (lf 103916265447573) (lf 103916265447573)) (lf 119310502125765) (lf 53332555800609)) (node (node (lf 87045020344130017658339344) (lf 3342663) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614280857) (lf 125358956118106) (lf 136901614280857) (lf 136901614280857)) (lf 16040714439) (lf 68727060930661))) (node (node (node (lf 647215) (lf 17181909176) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 10200743941) (lf 97318121824421) (lf 97318121824421)) (lf 35738356211759) (lf 66526963769369)) (node (node (lf 10256632915856606773254) (lf 141304224751841) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040583343) (lf 11275477032) (lf 16040583343) (lf 16040583343)) (lf 1613893) (lf 139103322218715)) (node (node (lf 1946378261) (lf 3391779) (lf 1946378261) (lf 1946378261)) (node (lf 101717107957911) (lf 138550545711156) (lf 101717107957911) (lf 101717107957911)) (lf 13893214411) (lf 9445746397716005191888)) (node (node (lf 1335331) (lf 3424597) (lf 1335331) (lf 1335331)) (node (lf 105016045559987) (lf 139654083887216) (lf 105016045559987) (lf 105016045559987)) (lf 132505178595529) (lf 16980484301))))))
set_option maxRecDepth 524288 in
private def p2471394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x359633e86811abf2a8c4868aae86ef03e41bb8a8b1abe21c46b28ab69acf2a6c339867715462a5c3a08d5a9acb342c5578d638cda21f26afcd5f15153586293879e9abf21bc4388aaf156e23cc6aecaa3193b19f43398c9c9ab715143344d598a46190a6abc67d152d35564998a4692e329444b84d538cda23646858665155e184c4798a9b0ce62a8a6a5ca471a9329244e44d0b8cf219fc62cca9b19de2a8a4a8c8ed11d22a8c33f8aae86ef2a2c1d18005035e0094011812912ce25a4498893313fa27241bb8d491566342c23a805b000213142648429151e056c4b9892312a221bc5578d4b14f229c453b8a6f18b223c42db8aab061602026a4ca8b1a92342e014802510de18bc6858aae9aa3222c45e4d4d8e961b3a1bbc969126627246a68ab31a96053c6a8837709893546210843908522a1c54783351a9f224c20c4d4d9a9230e46a54d499a92352e4388ab69a9323a468e4d4794a625ca61cca7914e2221c47088e30eaa30e26a2c33b089e10626a1c58b0da5350622a84189a7f0cec1c74d3d878e21fa4c9c993098624d44e54d3b8e8a34e641988de9a6f14a40394cb3804e008c18987c104e632cc43c4d3586660f1c1c74d338852228a698c9ab04f234be49a89929a5b1d242c486d49a5714743214d29901e01ca693c3e310fd349637586329853225c6144d23835e016c0008a6f08fa120c0ad80ff12e6294c4b04d219506097468fc3c9072534764378aae9a37208c4704d178a9619aa686ca451a07296452b4d018d1a33c6486887c800b33c45578005023a046c0d780f900b6009c012800114de343454580ff12c2248c4b9815b1a222a0c63e8a93079a340c5438353135a24dc5018d131a01340e67e8d0312162aac44187c30d222a5a688c3d11a2d31f61f98027004a008c25d81dd1546341c6888a8706a6269c498898f18fa09ca688c68d14e200841998c7f078e0e3c13282631a21346634388809a2f09741c88caf1a2b152c6084d13805200943174d11896a343e60c87430cc934360148027004a21c455b8d071546077454988f519fa2a1c1a989ad126e280c3178d0b95363426343887c9a0f1a34682c8f310f9340e0148027004a008c13c898f126227f43178d01953633fe343888299fb0f6443f4cfb8c26199a67cc69110f933de44586ce99e3001408e811b01f221bc6788a8a99e71c9c3324cf1804e00946788a8310da2adc6798a93093633d454383530052009c0128023134e26b44988937131e280c13c862f0f8a327267ac33307820e3a679c1cf0052009c012802303ba2a8c3a08cef153618bc4fe8931131e09cc13c83130f8a2aac54b88f70d1618243c34cf18052009c012825d19aa2a1c1a989ad126e280c436862f156e2a6c6778aa303ba2a4c1e4849b072533be30986830e821992676c68b152d33ae47c84e6996732cc4c94ce98e9a19aa673c6830cc9337e30a8cde99cb207446f4ce38b161b52670c90110fd337e37d86ce935f24e44d74cdd87c6336e193829086f31d2c471424f88c201ca002c005035e000c0008a6f06f203fc4b2892b1316093a66cca5919af269c1a94cd586660f0c1c84cd38c5e334649b8a02999f24044404ccd91fe2202665c62f144f289c51d8a0099930d4c663ca03198b28744d64cc393c2330652c89fc997f0f744414cbd989226aa65dca6514c532e65238a49146d32de3a5866a996b1b744514cb39476292a658c69910f932be538802119530cfc19e801e800b32a40024cad920232ae1e6887e9953092463b8a970f862aac653c81b0f513296649887e994724ec4db4c9f8676327c1ca4ca194f229c41e683930932125c04a4c9f94f229c425184a10129277641187ae800b047408d81af01f20004537837901fe2594495898b13ba00124f3c027004a0d4a03fc3cd110100160148027004a008c002800314de094403f82dd0a7209f44c78995126224dc4fe89e70c5e155c64eca9b19372a5c64cc5451909325e2938574992b32444ca4c9387b20d4c5434c91926e279a647c7f9191b222445d4c8b8d3a21f2644c3d9190f242c43f4c858c261a143334c839046218262acc55134d320622f84e898ff0ccc1e3839098fb07741898aa3155631ee3468c79921221f263bc5450f5931d6217834e98e716bc0394c718a1e1e52637c6a7110131762d28c5c98db184c343866498d71e7c3ce85b1100e01ca634c79f0f3a16c42954c618bbe3182633c8390bbe0252632c2ab0fb5318e40d87da98c30bfc04a4c5f91e2237a62ec5a71171316e43484070d9d316625484a70129315e41488eb11bd315652c8a4498a72d140698b7698a3031c3164c4f842a1e82626c4a90eaa239a625c1710d9d312649a8a26988f24c44fe862c985f002c1128c2e988b1c240394c4388b230b2620c3410686007a61fc7d30fb60b542d38072987b0bec1094c3b842a084a61cc8351066025261bc951186b017c4a2c9231289247648e800a9867162c3ec4c31801630be02f891d14a2250a4d8ca65136130b640087ff00e530ae2c4874f0d9930a619a84490831309e3ef8c2588722282611c5450cc530862878bc2983f25440404c1d9266296a60dc4f50fa1306630e861f003d305e12b87ac982b042c3334c138a8a304612e87ac981f0ec45c24c0d970a302e1dd8b529813301c5c283b116d5301e1cf83a516dd) (q (ReplayFast.packedGroup 6 0x29c401480230c2631b433387270a6a17744958a970be615544f18933142e1d8c36b86dd0c862a7c279874d012a29bc5458265194129be538802109122a3c620898b913221aa495c6130005000608e80f9005200940118001156e23cc4748aa315660774094896712d224c449989fd142e24ac6368d25153524ae393874b0eca1b7454f4927823a03e401480250046249c549890d120223d44858aa315662adc555892b0d0e1a4454d8a9712cb1bac2f9863313fa24c44f08a150aaa1d8c29a87270e56353c335492b80520094011892b152e17cc4b28a9b0dd618cc4fe893113c228542aa87630a6a1c9c33449658be600a401380250046184c63686670e4e14d42aa89e113c624c449989a7142e1d8c43886dd06a62a2c54f8a87066624d644a886a925700a4013802519322a6c3758633140624dc4d68c931105249e08e80f90052009401189270d1a1a1c3488aa315362a5c0ee812912ce25a44b58931126624d44fe8a1713ca18cc37586d915662a7c47e861b155617cc3b485550e4e14d43354927823a00940118001156e23cc47488f115462acc55581dd025225a449989c9099213141898439150632fc5434001823a000454d8027004a344c5018937135a29da001c5450ccd000608e80f914f229c4012802300060004537861318da199c2ee8c19025206ac0ee8aa30e86025416c8871151603fc688892712ca2a0c64f892b151e262c1288c7c9833009c01289671262269c53bc87106a62a2c44183c7150d265e40280729323117c45e495192a2293a08ec11d1a162aba4a8c27906e724e44cb411f8fe2217208ec66d01f2047c549895100fe2a2c07c8951023a0dca4a8c90d1ab9047e08f8d62924f29e4538802104ca098c68741b39492264208fcc191516047c08e80f9004e00940008a6f1b1a11d40d98d3501fe2a1c4b1892712a629dc55b88f312a22a8c559867308722a6c1ab8c6d13521d2c4998a9f14b632d253bc66d14f229c453b802114de121423e8081151e16dc64f8c9d04ca098c5518d0f9a1e02526c6c027004a36345438353134e344464e893115062a8c4e3890909920c4c5554d8d8cda361e1e38882983303e44388c189b0725cc4514d57999631c26a7c61b153d348e293879a995f20246b74c39893633d24b9cc1d1351248e60e89fe87eb344c54d4377891e34fa02ec25d0f51016e19d84a51a9d001600281af01f2016c0008a6f06ee0dc407f8961124625cc0ad805d1aae32bc1fa8d87004a008c094896712d224c449989a71392279c5438c391526298e67a849b14c530e64368ab718722acc21484c4987329e45388c39110e12ac256809519671d4c69c4caf9aae017402d81af000229bc1bb837101fe2584491897302ba056c00280f91b060fd623a83f5072e0edc1c78333150d0fd6000805b035e29bc1b880ff12c2248c4b9815b07ea11d400280f9004a008c0948caf12da2a1c49b833319ea29341c78395152621e41e182491a462a0c55b87c519662a5c5558d8b904636262a287a69b07360c6c3c3bf076e2a0c6be8a869b070094011812912ce25a44b68931126624dc52b89c9149a360c549886d156e23ec24d88ef154633d45598a871b0b10bc65a4d8390f21314214842315662a1c4368ab711d62aac6c0c7c11aff2a0c6bec25d19a9355e02e8d0b81f2342c531c86d156d017602d81af000229bc1bb837101fe2584491897302b6001407c8aaf00ba11d41fa8d35150e298c65783b31aa532be0138025004604a41ab8d7112cd298e07c8377155e01743368a6311020f345498d231833355c55b4a638002016c0d78a6f06ee0dc407f8961124625cc0ad805d07ea009c07c8aaf08ea34d45438025023e0d5c4d4893314b605743568c191526348c55b895111e62acc65a8aa280bb2abc02d81af000229bc1bb837101fe2584491897302ba056c4b1892712a6001407c805d195e0e5c531887e9af70bec04a4d79872e21fa6bbc6330be635d64ff8d658ed6357e4998a1694c732bc53b8a6f1abe243448088f512162a8c5598ab715561cac36e8765142624ec53188cd102a205c0404d5f95260ee46a9cd11150532be0148025004604a44b38969126224cc4d389fd1392285c4f38a8718fe34d417d8caf1a921a343438aa315361b643194caf995e126c4868901156e2a8c559872b0dba1d92657c3f3152613142148ab311d223fc55b84b51546072c3958c6d0eca1b6454d405d955e016c0d7800114de0ddc1b880ff12c2248c4b9815d0d5a056c4cd800501f219b408f805d079a220460cc3cd121a23d46b28d5f152e2a6c642853d18da1774657875709320e3a02ec66d155e01740018a931832352454389e7084626944d3893b126226dc4e383f709820b6c14c4d49878e220260cca930cda0fcc6a98c19150e279c21189a91a92131260cca71004231fc69a82fb04c612d460c81cb0cc9354e4a88d53156634d42148a87098a279c6b6cd71138d0dde54583771ada2a4a6b9c3d9110135c652c89a69adb00146b68372994b009c0128ca49acf1cdc332437381f200a4013802500460dcc4378871155e2adc6ab812912ce24c44d389fd06a618bc5438a9b07b234626abc66d1ace19b43098cef0cce2a8c2a28d56944729645114d6f901601ca6b6c86f10e22abc47a8ab69ad729346b4ca1d12d9357e33c86731abd) (ReplayFast.packedGroup 6 0x34c1b48b029c4b020c03080c3818605d2711c0a7014a20743f9885e9c430c4c4234e1f8a1e18aa70ec0a50142386e1e88da89c33188c0b94e1787a20e4270ac3dd10fd384e0e987689b9f029405083970756373a708c2630f61383e13187ac9c1b1ee45894e0b910e23ac45d4e09910e23ac45c49cf910e22e249cc939139d381e44988e0983b30745124e05878e0ccc1b34e038be62112700c5f3109d37fe4388b069bfb21bc583839707762bfc05280a104ba0a226fdc26b098537e628687909bef1b5c27f864a9beb0cdc19c801e9be7018453e836706de0ce40784df191fa21fa6f7c0c706d537b634886871626143c58b4deb911a105a490ca53124137a62a2856e9bcf07742654c37986e02026f2c2bb056a132a6f1c1d5090213226f0c3dd0525371605280a307620e7c6e28b0e9bbf033c1a84ddd884613126edc3b108460d3a6ecc0a7014a23ac6414dd78db218aa6eac25d0729374e4a1805e9ba312542724dcf852209745834dcd8936372e12e8d9c9b93034c3164dc78f72143c3c8491f99961e4248ec91f123937165838dc38936139a6e0c439114536fe06983509b7b1e44513862a9a5b225430d8d2c9b77088c6da8db9997a1e4a6dbc47d119936d6069822307660d4a6d9ca5113d511b627a85a30a6111ae236806d08d536c630a86ce9b5f22f445d8719195d36b605e81149b570f246d4c25d0521093e231824e9b4f16b42d4879a9b4b09843d64da38c36184c3914da1904e367e13087a89b3b0f241c64d9b97ea1ed42a28bc89b3331742c64d9791be238c24f8c6099a715346694d958b5e14aa6c9c61d0a9636443d3866b104e209408980949b2300742a587a70f5a209c1334d8f8d1a2fa26c6c6910d1a2f0a6a8cd511b022d643db8bc49b031f0c3da8b609aff209c4304d778146029c58f868d0f0d35d65e687bd17f135466a88bf29adf00bc0188a990f7a359e3cf8aa89ac7358c4058809188a01cc23188bc9ac722e445d8461188935761d980450251354e3438bda9aa32f1c3de8b629a9f186c36a86cd0cd602ec3858172988b1c2c6224d3f893a20ac4724d258936221c4714d2188be0da268ec5430f4d344e41187a699f71a2467d4d1190361e9a687c19d0b6635ba685c321052533b64988a150ec9335e12a839093cb28ec4f24cd3904a1e9a652c7dd0f35327e1318390993b14d43d84c9b90461ea262fccc114892a0e168807292b309243d44001955e00041cb8a8280032abc4ac800098b3207462f4001800229fc34a887c95471e6c45886429527296c44f4959955e2564541c001023a29fa4acc00114fe1a544ac8a8701f2009c01283d307ca0f9c5458a9315060d4c4d389a9135a24c44998937138e296c5018c59154623fc48488f315662aac55b84390626120c2614c598052009462c8c6d0cca2a6c30d86310db22a7a62cc871156e23a43a58ab3153e10e465a4a6387be21fa4dbc3df110125b6189827c92b3000453f83f587be047634a8882800b1fcc45c400180022abc08e80f9000a0edc64e8a8b12b22a4c64f8ab7093600a4013802506a6269c4d68931126e291450188790c5e2a6c1fa8d2092b30edc4368ab70052009c012802306a6269c4d68931126e259c50181290c5e077462c400580022abc64e8a8b000a2a4c07c8a63150d24ee3f8879c87eb1f1464d400580022abc1de8c9d15162a1c08e800501f200a40128023194a327c55b896d02520774551874119de0fd454d88790c5e27ec4fe893b126226dc4f089591556208c47288df08ea12944438a8f156610a41fc495992b21efc6768668994b000455783bd193a2a2c543811d01f200940118c9f156e25b409481dd154633bc47b8a9b155632946c08878994b00a40128a45194324c44fe862e92db00a4012896712da24c449b89fd149a18bc43c8a9b19322a5c3e28d7e993f00044368aae87eb291449889fd07e932760008d1c92b300a401185350a8a256454b4c93805200946924c7d866a11241b34c1987aa0c9c26f4a7786ea13224acc7bf0aad24be040892f12b10fd667783f494e310bc1fc4a6f8be61da208dc61b1acd000608e80f90002046c6bc83790d1a1a1c3488aa315362a5c5378a71152529be01480251202242c5374a7187460ee46a98a8a94df2acc55586eb1aed24ae6ba8632924f27f452c8a1486f30e5c4414001823a001407c8029004a008c000892b0d1a1a1c5518a9b124e11d45388a9303ba29bc0948379156d29c65388d1294df11d401380250046077424181291516259c69a893119ae2a1a493c68715361a345518927152600a40128a6f0c6629c65018937135a3292537c027004a1b5c37586d915662a7c44588bd0842117c2278a87151e0d5c4d483f9126626ea4b2ccd313590de64b3893113fa18cc37586d915662a7c44383789257000443e49278052009401181dd0252259c4b48931126627f44e48633098a1b5c37586d908422acc6a88a9e8003047407c8029004a008c49380010d1a1a1c348887b15462a6c54b892b1526240447a890b15662adc4b28aaa925711d40148025004607740948967126227f431986eb156623a455b847d09062a3c69f8a8a8003249c08e80f9005200940008a93121a24045518ab312562a6c3758633140624dc4d68883004e0094649492b92162aac47a8ab712022acc4868aa314f2))) (q (q (ReplayFast.packedGroup 6 0x2172362c6130eda029c6d180a300c201943908787165e0dfc59186d70d8a2cac48488f3121a31b45938b330cc61f7c44f8a5b1492289476e4edf84ae1ea276ec61300c6018453e8abd10e21e4c3c88b07042a13fc2a5810b0222192400f80ef067a098c43583c706ce0e34201846e8d8b1db40538da30146018403287210f0e2cbc36b886d10de198c3328b33160e151447d86c502162c4c5878b0b15f61a0469986379a1a21e21bfcda300c2019431b872106fe1c8a76cc33b148f225c435437f8c261db405380a30f0e2cbc36b8665148e2ccc436887116562c1c4868e7b1c3a2c3c57d888315fe0ee41e3838506fe2c0c3d4886b1b821f1c52d88970f3a29245858215135231d2523c76d0c26199433180a701461e1c59786d711e623dc47d86c516562c9c5878b0b10de39ac76c8d33160e296c085854514922bec5898a471db71a0443c4ed98f7e2c4c64bc0a70142325a76bc88711bd3b5651d8a389da723fc3c34ecd8be6154a763c33510d518de6d1808500c6018453e8abd010e01947668b2b0ff222243cd879d10fa3b1c47f871d0a4218dc2c6886b0fb23b4662082ac9d9b1fe47668e469d9f317c3154ecd8f36368c443806500c2028c053876d1d961c7453e8abd0a4218dc4358665017a1e74105801e9d9723b43c34ec9867221aa763c08700ca0074104858d0fb13b0e30986629b471db403080651b461d643bc8d770d062cac39187790eda3b0a762c23b0f3d33163168a03940633141a84ec390da2ccc4438ebc9903029405183d919013b06211835092a7254c040494380be250c4f5ca5113d615e26d1c06100ca1c7439086891b461a1c59549fd903627f275fc88711d23af641688de9d6b200c7054da390da2ccc57d8b1f0eda1b5c75d8b271b4619b45238a49142e1a1458985f30ed6077475a4ebb90da2ccc443876d11d633926d1c6850cda2c4c6d18e7110f135960ee8d649d6b2c3c6928eb09abf07743b28d5f10f139c67388e6b160e34945874dcf877e373c57f4da38f7e37645934d2591de349250dca1d14351b1636284a5160e01940308da31d6a1c8275bc6131845368e36284a5160e368c75ac8f31d51368e36288930eda2af4032806114fa1c9430a886b188210346714933938e1312362c8930eda01940308da30d8a23a447888f511e6239c58787210e4a1854597876d0dae2af4032806314fa3adc20b833b18820cd45838eb516060e643ee8811087214844548a5b126626a41a78eb9842a1e7a75bcabd14fa1f2c4358eb5188138964d483508d8b368c4498eb708321b14712886a8d8b1b144354eb79d662caa75ac8690b1630cc20986d49d670cec758c86f160d368e449876d157a0194031806114fa22d46d1886918820cd4203847311f6338c3904da3916a224c6d14eaf8556107a6d1c06500c2368c4354ead8fbe1e42755cb071d5321bc5954ea7903a246a752c89110d53a8e449886a9d430f4c4414e9f84462bfa74ec0a301420f7c3508e349d371f743ce4e9991ea0294051849b079a139a74bcdab15fd3a5621788a29907029c0528c829d2720747034e918fba207442f49319262295c44f4e8f81062af409680b302293a3653089af069d3a2e72e8b069d130cd420c4e879cb22c4a738c0a301420e5c1cf83ab16062bec734c6891c6b03ac0a6476d9cd239c4599876d0e4e1b5c436887116562c1c3438e59162639ec57d8e35165e2c7c33e8e7d10fa220c48583c7161e2c0c742c1dd1d0710e4740c765114639fe6818a149cfb21f444183cd122d39ee05180a102160f4c0a54e718eda021c04187050e1e1d5a734c76d0c261b5c05180a1157a01940308a7d0e821d2c39088871cd239f45838e7115f61a24085814501be199c2a58e789ce339f45838b27110e1d0458f87271ce22cac33f8e7b16261efc73a8a171266291c43c8397077a370c5874e7d90de39c45954dc3814a028c4778dc29cf71a1430980a701422af453e8545193215b408885191cf3007c73bc33d10d539d62f9867b0ec539ce19d84169ce323a46844e6f818e398249bc937143539b623a884710262382735c0a301420e5c1d283bd160e2bec0858689029539a603080650e821d2c6ec87209ccf042c67d4e6587d603ac1f74e6189fe192271fc2230f251db603280610eda1d043a5871c8edb38fc58b8b330eda39845934e638d2a2bea730c0a7014a21b44388b2b160e23f472c887d10fe218c70e8b130d2a0f1c3ee880315fe2bec5818b230f7a36ea4fec0a7014a23f4430476d966638fc3b68b1f00ca018438e861b0d7a1afc36b8e5d160e1c9c58b89fd1626396472fc86d165527f63378e29142a24c44fe8e5f1c3e2c8a72fc08500c61fe43ec886b06760cf41564e5d90e22cca72dc7dd0f21396605380a11caf151434885729cab1a444414e538ce638b2728c0d306a538a633785f30ec51db63b6876f1c8e38a24daca491369393e111834f197a31c2726c3530c4e1e52725c0a30142392608583cb0295391e4368b329c8b1fcc45d4e438216052a720c06114fa042c08880f09c7f019403087250e6e1c8a71eca03126f380449b8a3c9c77018c53e820b047d38e60a08137018933b667689fc9abf357c5234e378842228a71ac76f10f938ce11187949c630c4c13d4e2f816e21aa716c1dd0ec938ae443886a9c5321f45954e27818e) (ReplayFast.packedGroup 6 0x3d7e378844111453d76067844106a1252e02f8a0f12953d6e36e8bce8efb1df44314a39947228ec50c4f299e522112490c92100153d6618a894580be25144d149d79482275a7abc2a9082d3d5606383509ea720b44704f51816a064c07a4f4f841209127a6c04d02853d2e41687a89e93204c29a87a69e8f1b7444f4a5794b2295c4504f45905a239a7a1c8130f4d3d0643286649e7f0aac20b4f3d8a7a199a79dc215069d3ce611d8c7c9e6f14f43314f358e96239a799c1b9032207da798c7df1e553cbe19d8f1e9e5b161c27e4f2b908e3ca64508d0314693c9e292879a9e4b107c20b8195187d3c8e44787d2932f201c4cb4f21912a1f4a78fc25d07193c763db8e209e37098c1ca44b3838e072c63644b18966023c2584f1994b6285c37888a3030e1d9278bc31308fa130a061c33b10d6105c20e84a301853c562518c609e271c6438b80729e231c4c38a80729e1f01bc03884689e1b072c25a4f0b91e221f2784c36b06ce067c0784f078932041c1c74f05912222645d54f0397ce224c5cf4c6998d23c06018879e9dff16b43054dbd8cde36f277dc62b1c47330c2ab47af9df6388c44388f110463b9c43e88e10eaa19543d78d7b807e35ea77ec82b094e238277dc8870ea6315a77cc02d0062192277bc66f1c3d3bd630986870c8d388e4788e229de71d544714ef1838e19aa4a7ca51129d3b2e5f1869d17813ade01680310c953a9647388df092a246a74fc62b144e1e52735c4a507293836661862a9beb23a476b4ded8be61f746b2c313109d353e1b0879e992f1fc44314c4194fa2af46fa411f814e029440d811e944b1a7464b49ff8fbe143c44f89e3924618aa4c5ca4913fd24c64228931146924ce3da889f116f30743c9440d949228921c1c37f0eda020c53e8abd0c363adc595893311160e0c34a840d0cd621ac6a78dac881b24cc1bf888b0c361db453e8abd10d6103436a8ea51d3d10363b6837f0c3624cc4458eb7165621ac7788b070a6a0e0c3488b130d2a2bec33686ff163e029405180850106018c53e8abd0dae13e46208e0d164e17cc2068e6b116e22c43fc8ebd164612e46f687b509ca154c5878d6513c510364168e5c87073adc595893306fe222c30d876d010a020c53e8abd0cca198c77988e911c622044c58383095e21ac2068ecb18813bce1bf861b0eda198c499888b1d163bc44354969949225a2778cebb19523b2e27c86d493170e0c44583e51b5a21aa499c9331d6e2cac03080650d0e1a34392493392663adc595837f0eda0214041889513163b2c6ff8b331d7a20b447a84af11cd3b2e1bf876d0c36198c53e8abd1d4b152c620498b86fe24cc4c54d77921621f24c5cb071cba186c75249339d6e2cac1bf861b0eda1b5c49987590df61a346bb8b170cca39ec4868e4115f62c3c597806300c23b2c58183c706660da44c5846e9d9710e406983af1b82389652d8a491c4924ce75b8b2b06fe186c3b6806114fa019436b87250d0e31b43318e7b02223bbc4998b3311223bc4077864909e63b2a778c37f1122186c3914933965e1a1c73d8afb163e2c3c0ee88c3161e186c042808314fa2af42a58ca9003e21ac1318899161612d4699842908fa0e3452b839714b224ca777c6871ddb0f344414eeb8ab2296c768ca4913c53ade6728e469ce31a1475b4e6b90d61f443e9858b04223b42706c37f1116186c042806314fa2af42a5886b18821fcc40d87d304220ab2672ce71164e3764706837f112239c4593876d11ee3392706ce71164e20743b6837f1ce22c9c4488b2f163e018403287251c1a39ac5228a5914ae1b5c47388df11f22c3c6998b0b094a3ac2706ce71164e029c052882310ba1e9c3f885451c1a2c8a735c86f160e208c473849b161e39ac43c866d0cf63adc5894ee982162c1a738ce4706fe225473887050df620ec439876d105a3af4473891b1da7126c7584e719ce23ac274fc08300c2030606081729ce30dfc74f888b0c361db4738810b0cd6152c765c86b195329f455e8ca89d77020c030833b067e05ca738c37f1d3e222c37f8e7110e6186c3b6808314fa2af4355854510d6353e30d866b0222222c19d833d1a9e162c00f4e9f9ce20dfc3b6806100ca1c943bc88951d7a391a73cc01b0a9604543354e719d621db41bf861b0cca04443318a7d157a152c00f833d1269368e2878632934f29f455e8df510d51c8e199886a86ff1db405380a300c201946d1837f0e3a1c8c7658ed30d8b397c599437f8d8a1db46d1837f16461c3c58f8e7916563aec593886d1666221c3d980a5014229f455e80650c2639c433186651d6e152c589852d0cf6192443c80c70166291400f8a5910d6269c107833d066e082c7478b0305123a7c1a94ebb9cf22cac75d86c49dcf23ac4118ed69dcb3b544e54e799cf2368c43e4edd867621aa73cc6c51b461db445688e9166629f455e861318da198c4388b070a96044473c46c586fe2c8c6d1876d014e028c03080650dae2cbc39087870d8a3b9c59387df113e296c5248a251dd22cac479890d1dca2ccc3098c6d1dba198a774c76d014e368c051806100ca1c843c386c51cd62c3c47d8e469dcf243c4848b0f1cd62caa362c76d014e368c051806100ca1c843c3837f16461b147728b2b0f662c9c43688f716653b965918909164e1ed47434ee3814e02943ee8ee19036)) (q (ReplayFast.packedGroup 6 0x1c6438b8ffb985a093c45d4b1b9636005c0098015137127ae28989eb13a93fe61f288809fef0f4c43f4ff5911222e445e846318593fce0ef892d12f93fc637485110c553fbe36c862c9337266c2bc4fed9fda0eec1d88b509fdb2d5c1da8b6e9fd73fac1d483b516d53fae5a8839f16a53fa62118ad88faf0a743eb4fe78c9213cc3334fe597da1b745f14fe38ea61d5400b4fe18ba617742b94fdf88ee10a42614fdd85563c927edc5f10bd630da7ecc0ed08ba0da27ebc1c502e93f561df804504f93f4e5f886dd17cd3f465fc87bb16d13f3e29487a09f9b0be417e82129f9709843d84fc985563dac3e94fc79ed61f427e2c7db158a0ab27e1c5dd0bb213f27e0c06b00ce1c8475b4fbf808200f43334fbd90e22ce27ddc1dd0ecd3ee623e848917093ede4388b829e0300bc7804fb58be601142ac4fb3805e00b41b54fb1866e21aa7d7c61710d53eb67d68faf0cf61a045a24faf978619fc59f4fad97da2d2c33e8bc89f5714642b64fa98f6e1f045fa4fa786d20dbc19b82408077028401d4fa59f4a2d4c1d18b349f4b0ee41d08b389f47003400783449f432e3c5758b6a9f3f0074108858d0fb53e7632481a10c853e6e19c861910d51af63b687030d793e66088838e9f2f0b0c3e94f9593721b745034f8589ea147457b4f519d2a227c3ef8b789e9f10bc3ef8aeb1cf325cc4504d63868a00f401f83929a8b00bc016836e9a83010401f87b095ef1f44562881095e72e4c4f9820d07192af61048abc95df2cdc1e98b6a95d7088c63a4ae5971e0f4c5a346bd8d7a1c1c562807295c30dac1b482d104812b76296864295b30eb456ac223069d2b4623b83a109852b362c584fc95931a744414ac58fa20b243ed4ac183ba0ee42654abd858a08fa55ac6dd173d2a86110879294eb24147c24a658c3a39e252cc88b1ac5007e556801e94632a745184a1d952a2872507ca8d141d282655a8a08940f2a9450349f3956227ca4f8cab913e127b654c89ec93a72a244e949d1950227424e1ca85138526f654889bc93732a844dc4a53911a3502528c48f1a89025653e8094933f29f44cf4a41805e3d3a51dc2ed1ea100ee015803a809f00ac027405180560142024c0990091011e04c804680970264025404980660122023c033008d012e019804a812b29d404a4017802e025200ac0150129004e0098094803f2bac00f4a3195ba007a50ecad5003d283e566801e94132bcc00f4a0795ca007a4f9caef003d27c657b801e93db2b6400f49d39592007a4e8cac1003d270e562801e937b2b4400f49b995c2007a4cfcabd003d022e045801e8113022400f40418082007a01fc03f003d0236046801e807b00f400f405f9386017a005c9c3001502065078080929328c44a4492d946224b2494ca31125124965208924930729044c149639482258a4a0ca411281266e52989ec9333294c4cd498794a226624bfca51130d257e528895e840b296410240b194b202c24b7ca591411256e52c89b892af2994503495593a226f24a6c9d112dd13c650e84f0858328ec16045cd93e617322cfc9f10b3d13c64e984f08583267c160420592fe0812058c95b016102064ab808092932554040405f929a017a4a3c94700bd24b64a4805e801724b400549299252002a492c9250015319644b8c649f0b22347c24f25912e3c92727c7bd1c9d24ce3ef89329b27005c6c94d91802e3642687c0a31a1d39e600b8e789b2f01046cb4d63920a358a7c9c8970fa53c560208f149e370cf478d4f0787963c1a6a0c3351a813e464478ebc9a7f23e469f4dc5872e37126a2c88d1a89319e0208c6681fb00d407e4319813a0c6218bc09d062d077e04d81de83c7026c0f141e18136078206bc02501ad036601280d8862b027418a4229804e08a2113c027044d03fe01a80fe849b00dc1264251806e094229cc0390a7114de01c85368a2700a42894515805214522fac09f0be9315e4438c5698572254615404980460122023c023008d17de04f85f68097008c0254c5b90ce316a7c7c88f10d53d3e1628f4e9f1b0f6463e4f51814a3e3279cc3d51e7132064808c809dff029c77f4e7b8d2a39ea6d6c88f18b136560188d948a5f00f46d64053806214ba01dc03b00a531364498c4c8c23029c308460b814e182a307c0a70c1d1836053860c81df00b407740f3805a03ca078c02d01e103d601680f4865702941954329814a0ca2197c0a5065d0cc6052833083eb028c0fa41fb814607ea027c03b009d07f605181fc80a300ec02841f7814607da630c04118c1045601e811484cf00fc133452b806214aa07bc02d01ed0cb6052832c848f00bc12341f9814607e2619c895186514c601885308a5b00c42964533806214ca122c02f048909060178240848700bc121423f805e08fa799c0a31e653c160168f509e073c14781446d806211b27c6c2c306593e2e0ee83af09893e2603884729f0f01340a54f85889e343c2744f838a9a1ec27c0c5890fa13dfe42d85d510c53df62c4882f0fa13dee27987ac9ef301340a64f77849214d43d64f7584720a4a524c7cb0f3926a652489a89ee706442714f7190e22e227b7c7fb0fa2168c3cd4a5794ae29127b6c1c50831343e45d8d0f11793dae3fa87f700e53da615184169ecf15342f1494f929e02027b2c74111c53d8e0e7876a9ec315642ad84ed0a29) (ReplayFast.packedGroup 6 0x225c43580b706820102550c5f5154227da8dec43d03ae132a8ddc40d0f2546e60df81f4a36f224c2528416a36b08ec3fe87fb06ce0dac0cf8072940f2c7c00a8013140d30be10e8c2ea36710fc3f588a0a3630f1c1c645c7807230d42e351af885e1b8c6624cc7998e18b28d6c3d718f946ae3a9883711cd46a647a90849ecb23ec7b251a7838204522e3c5c7234b06dc60f51a384ba0f4414751a181920d428cfc439075e26a41a7519d921632aa69bc6470c92068c69b4fc590ce3f128cdc015002e00f28ccc1f30299465e01680310c99465644a86cea3271a6403f51918a521e6a8c7c09f0132156c588518d816603ba62acc5506a1462e3d98b60a193085474d49e7921a4002000c025004600044f390c914fd4626486807e8fdb252c3f6518794aa255c359495592aa29828c2c30b0985460e0f987829b7f0ebc6df518191fe21f28bfc4f30a5945f630a86fb0c8d45ee351887ca2cb3fd438a9164a2f31d0c39f9070a2ef00cc01b8ae7044609e28bac09f013a21328b9c0a3014e0e0c3c24d29901a34a28b8d09d04462c828b7c1ab03c545b60cc8788a2c7458c05180a70eda1e228b5c70f22d3184c323516783e61a3c72451659fea419c2308f10a2c7028c0538786a0cf2224833431984fa09e416e83188dc3017c4fc41558d761acc0ac81550dc230c285fc42d217d45861da83ad1771457e211902aa2bb1f7445f4c238d16308a8adc3b921d545663788433114544862f9867d209a40dc3b486f12241145628a89d7128d10c621891578fce22828aac2e105d209ea8a9c2a7060145461dc81dd0991444644487f922221f4a8a7c643229b13d42d1852c95432a8461a50e388fa438a8a5ce7f0ecd452686b8e94a28f25044a351459272287a8a1c5eb0be2075423c8c36a1270854849514183b606343b2513f8c261a14321513d928e275c7b040fd815603f289dc6890c8d44e630a87050c8d43c644490f0a26f1f94422513592e63a52899c3b31b7d44c62938648a25f3a5473f8762a25b027c7ed47ed945a1fb2854c3af215144a60229128a2571aa44415129a0de15642808538a24f1a44611512592ae284a891c47d2023108c808512183a630da88fc5750f3615c42d6911d8ba2183a88dc42106a1446634e90c4a18f3bd487a90c6a1ff43fc36651178fe21e6a88ac7a122272af43ec5111957a1e72887d0bd0a094436311833f10d5440e2f99102a217200c3ce51058dbe4412884c47d220f108c7c5510582aa1ad2881c7c320dd44060e280c4a1ff0714369494983be25244be50fd8ed216543b250fb84ca1ec287cc0f9024943de2bb87d0a1eb064c05a80eea1e7256c4e34fff807200cc7ff8ad6a1e31fe445f50ef8a6a1562876c21706a5377e2168dde856710c445082b307ed402640b9008a1d711f487250e98b42182a873c61b2145439621490e383ba1312870cb030026005c00a89d2a1bf340c74a4f5b8dd63d6a86ec2e505311bde37b892d1419436e00a89c2a1b300544f950d794be435650d8764a06f1bbc81b50d384060ac414c50cf8d12433a868c5e90ed1433e085838f19f60e4c19e833f0c8613cc01f50cd818e3bd2865c10b029143264d68d690249431e44a8db0a18b149c32150c3842e30c2860c5210c8542fe06a8354a17b03343164505929e141460f50bb81a204a285cc6d7084222f285bc1dd166d14166e98505124142d682f904a815f02bc07f4761935a35a466889ab13ca034c33980450a1e387c6ae87610ab542ce27f879ea1631e9c857c54b18d142b64a78c1f12a624946e9905f0a0942ae10682ac99e703e467950a9884641f2853cbbd08ee2e5a852c33d067e27c2851c10b0005428630d909f04c619ac3a4907080071a4c001509f84c61534838509d8132027413e509b829e1b3a84cc2951e41425e17082e904e942564a78c1f1ba6417c28886328a0b1414315509389fe1e82848ca151c51423e583908d9cf62bea845c50f0f2d42261f283cd1671421e540908587ca4192841c84504de212a840c7f9117141fe354887ca0fb034c7c5907b9ada0d4283cc2a11e413fee4458ffaa0ef108c0ea84c4a0eb10b4839c0d506a141c600b8013007d41be022855aa0db1fe45fc506b8fc217c4422506984461e5a7fdcff50e121c2c7fd5067985a22ea832c6951101418e27f862ea0c31fe43d049438b72250a82fc6ed0dd230d282ec3b50855416e4f2896aa0b3331c31950578a1e262c315505581a6332482550538dd240da828c7bd18e1413e7148b48a09b17cc33e8762a09719cc6e4504981a62cd2823c7dd1c0141160858c98a087288c6b887951cde0d4a820c6130d1240fe0858664a07b031c760503b8d12190a81cc2151bb540de2f68762a06b08543ce50339ce232646c485e103921d5a818c4ff205f1e7c3cd82d3047d40b66d3860aa0570c4c261502990ce409e1e5902582160e3a215c42b2047087c1a7502184fa09ec1008250a03f0c4c560501b91121fe480d8f131171403e80e85f3201e2e4280ecbad079a2e1a80dc80f111222ec16882c70f421f4c3ec85210bb6366280cc9270c55405e27f8eb8a02b068c38e50138bd230da808c313075a130a807c3cd176d403630b852109f9402e2e8860aa0130c244265007891a122c61b50058d42400e1e98880a0031a847fc4fff8be615627fec8891fea)))) (q (q (q (ReplayFast.packedGroup 6 0x47fe008800f001a0d644f983b1074a47fa924c011001e00341ac89f310d200c4016866d0ce24912923c589012949163248a30a4870aa43e9524190d248f6008800f001a1b5c3758eb7146148ae9158011001e00341ac89f310ce21b44378ab9141e208c91e88e723561d5404a923f84ca1ea291ec00d0022003c1ac89f310de283c4368ab910d2236425584ad070e19ac2a68094a477206c6c452379e022aa2915c011001e00341ac89f3245648c64368ab8a457365c4339237245648c4433923990521d4c46f523790ce346a7d1c49509363e8a91ac6090ae948ce0e581c5083548c604a8efd09563e8a62bc74518ad48be0e38142a45b1d1c04a522b895212b47d151e38022003c00683591c7b21b44f94d978022003c006835913e60ccc6a2c86f15190ffe415882901290d661ff8a89066a38f46a283591b2e01a403388fd121611ba6cbce3d10fd0d661ff8a891c7a3514210833323c62a74433886914fa0044007800d003e0d6450e845f141248a455286eb1146297c50d922b157246a447a88810d222a6471487271b2e238c335849f0a5d48ae1ff8a89066642e2914c68d23fb24346b9435987fe2a241998a8d1c7a351419a806700d212ec2378359240d38f61ff8a8906662a3419a8a9123c62a74008800f001a0f7c1ee83d913a2270c54a84771c7a19b4348868d153235bc5528f011552143c8fe801f062617cc8a8906f244f32444e651fd9c7a1a441ff8a8907ba1a3443d8333151a0f64034806b19a6182c8fe8861244b1ea41778328a3fb208c9034e3d87fe2a241998a8d10fa38f488ec8f3240d38f68f18a9d1e022aa443e83ff15120ccc546833515220f6454a84770022003c00683dd13860f7c4e88e3d11e2481a71ecaa50ce60044007800d003e447418987b7153245442f980450a1e2724768855a99e7019c016802b24050ffe006800f002238f450483ff19e62a0434a88e91572220c1e990b990e22a32679d1e3153a33cc85c869115323c042878aa8a173003400780111c7a28241ff88ff11fa42e488e89eca17333cc006800f002238f450491e3153a00bc28791fc99e7003400780111c7a282401791fd23c62a74006800f002238f450483ff11fa23fc4808a95075e034c2a88a9921722a94679887b2446270c3b0c2230ec20d4a911c069005600bc909c28f05260bbc1964cf3a3c62a74006800f002238f450483ff11fe2a9433980d312022a540ee88fd003e0ebc2a88a990be624ac36b90b910ce33cc51489ad06a2108472d88be99e721a46b48a1b024633cc3b450b98022003c0068e3d14120ffc47e801f11fe3c0455487b513da1546348911c87ff003400780111c7a28248f18a9d10ce3c0443e887f155219b434886950d1a0e5c54c89d1154a143c06990b924262a141f183d1152a2a340ee83ff0f6a2ab43d78ab9090641f421088bd0dae18cc4958a050aa2253409443ff90fa1a345528011001a003c34a89d110fe478c54e8f01155219b4348839701a638f45048a990a1e42e49098a8507c62a540ee834707a20d1454688672446007c2f992251256204c36b88bd08420ffc83e88e109062ae2911c87f23c62a747808aa910fa19b4348839700220034007869513a2034c71e8a091532143c85c9213150a0f4454683e3152a1a3455288670f5e2ae4241922320f9489643385f312561b5c45c88bd0fba10844228351135e28fa911c4211c8942e64338a29145633444d78351217218ca910c695243f0f9c440521d844631c290dd1c1138548664c5862ca42f238490ac7550ea6127404a50cb805a00ac8654e3da3c62a741a38011001e00347808aa91c7a0e5c441887f0cda1a4434a868d15322744552850f073a0ebc06986eb141e2874319833b1216262c548801f14b63d4271ec031005638f4908c6910a8a15c271ecf011552478c54e8a990a1e38f44d589ad189233449089215150a485c441866d0d1a18cc3758aa4a42f478c54e886710d20044007800d07ce0f444e886770c661b5c37186eb13722a9439b86cf0d1a469c33252159e022aa48f18a9d24272a6428782231ade1e52908ca991e022aa48f18a9d0022003c00680d315021a5444183e507ce2a544e184391c9d38f67808aa923c62a74008800f001a38f40698a810d2a220c1f283e7152a270c21c8ad49c7b3c0455491e3153a143c0158011001e0034017835106a610e41118a1d150a34041f18293154a0c0c19386eb0cde007c31987df0f6a38f273cce7906a1483e52d88a095a30c4c568520d8f4e1eb44188266a4171a9c4415209921a349a48fc50f123d481e4388ab8a40b23fc43f5203829a05240dd81f8a23b00c4015806b0ae244742ba520183ba33b46e451ff941e0ccc54451fd955247ee3fc879ca3f3143c8fbc2231d3d47d64198094a3e7143c74f51f1946a340c45451ef8a22142461851ed8fba1f7c3d08aa8a3d720d404a51e9905e3f121accfa306b2477a8f3c1c3095d479641a88e0a3c721a43438ef8a3c3451426251df91d221fa8eec14323b706fc0fc51d983f2050a8ebc68322d147563fe87fb00e5474e1ef91d181d60da28e7c46508ce01ca639c8bb117211942338c72950722ec45c879d03462a0a8e6c6d92095472e3f888589407280c31751c988320b1c20f51c78c922f6a8e2c23b0f39470e18987c11099470611191baa37f) (ReplayFast.packedGroup 6 0x496e15484a7083d49563538d04a4a32224435524f8872130a861c21f218541ce21b9072a49b073c0a24ddd873211dc6ee51f585f247d253eca8d0022003c0068a7d249549261478a84a48b0804618511d8552107a53eca8d10862a541cc8011001e003488e8aa514fa282491e922b146148f621c923781a61bac3398cc49b2f2a94008800f001a365c7ca4a7da23a2a9408b8a8d10862a541cc8a7d00ce0044007806b001a48ac54e923721722ae4474888720fa42a421089bd117a1c7430d874b11be238c2548c61022a19aa91bc843152a2a341ac80670022003c006847508ee120c4de8ab9111a23a447088e30e961d4c3aa92359fae025417c841ea4571a1c7ed511d8d1a2a3488e887ca42f296c6e04da38cee368a90ac68d2301210e5468843240d1d860698760a32f019c018802d00d619248cb86150e4147fe4858884a3d7088c828515784ce1ea221fc43f22ad478e28685950aa54766018802b0c121a2c2ba5199806200b438291438c2a192a4dfc92d137d421e018802b246a35ba7edc6131df13f06379889e9de71a9c8cc4d978022003c00686eb247a185451848439de64854006800f0022421c7798d97151a210c9254fa385520252421c00d001e0044393806900ce23d44218e0711c2274c548847110ca22447ed8741001a004400789b91086274c5048aa51f823e5454e8fa31ace2a041f284e3039e4522843cd971de623bc44392169de7365c7798a8ca0ef2244367507590ca237a7edc397073e21fc5584ef39de6223c46f4fa38ce6421a779c00f001a004447a924a9b2f2a34008800f001a317c4478d972495110e49689bf0885365e24f88f51de5359e06991ae90870d64016802f1085317e41a91f494e73ecc544484387b20daa25ec449082d0df6008800f001a1b5c3668f9486b300c40178d670022003c006835913e6317c5529249248a29146b8924d141e0cec548833313a6365c54a8ddb084647fc1be8a4f1272292c76a92372456007c4348a730042089483a830b108621142f989ed1f46131423d84bd225a28c46ef8ef90d3e2a027d1ca7b14e600840ed81d51fb5210e007800d00224934507833313a60d644f98c5f154a49249228a451ae20cec5488d97152a376c11290752456007c7d186d7149a286c660878f108649443158a9ca0eb003c0068011249a283c19989d306762a446cb8a95084647fc1be8c5f154a49249228a4f1272292c76a92372456007c53d8a730042132c42684c303b6450a6cbc011001e00349268a0f23d6365a1bec00d0022003c9268a0f24aa204c7d186d718be2a949249245149e24e40068011001e4934507833b15220ccc4e98d97246e0d644f9886710da47ac55c8a9508460df44e88f8b1abe11d483a437d801a0044007835913e621b455c924d141e365c8f58fa30dae317c5529249248a293450d922b003e219c434810b2146476454c837d1cea41d639388e69f470034008800f249a283c6cb835913e6478c540886d24aa47ac55c90750216204c7d1507598be2a949249245148a35c40068011001e4934507833b15220ccc4e988691d6e2a7483a8a4f1272292c76a8d97246e48ac00f886714e601a40338021152a11a445f87dd108a211c1858311225a417623d90769f47317c5529249248a29146b8800d0022003c9268a0f06762a4419989d310d23adc54e907523c62a046cb886700d2019c7d1846922ba41727d1cd9710ce23bc7d188e0a0bb317c5529249248a293c49c8a4b1daa29146b8800d0022003c9268a0f06762a4419989d3246e48ac00f835913e629cc0108a9523b20f3c4e1831322be4174427847908f644b28eccc5f10ce019c016802b23b2050c8ed88e6a3b3317c0068011001e49345078067005a00ac256838723b1478e4348eb7153a317c5529249248a29146b88011001e00341ac89f3249a283c19989d306762a446cb83b701a60d4421191eb1439317e008800f001a493450783330676365c433806900ce317c8f188bd23d611a262fc00d0022003c9268a0f18be2a04008800f001a0d644f9886d1572042c3a0924ea3c7365c47691e315714916008800f001a0d644f9924d141e48dc92a887898bf497454e8011001e00341ac89f3249a283c19989d3246e0edc92280d310f2317c92d525d9b2e21a4018802d0e1e192a92dc6d70c59496626481870985495e4768ed6a49f21a49275251a49221a4018802d1df2192c36b876b03ba494225ec011001e0034915801f14f629cc0108311097a41cc7ed5241880a0ab28f6c8ef1175365e008800f001a0d644f98a091b2e26f419d8d449b2f0044007800d06b227cc91b886924822a9492b8d9714b6355443c886d0cda49144378ab91502283c3a0903e9b2f47b4450842f1b2e2a2292bc00f002200349269256a48347b4008800f001a0d644f992372492490444f8a5b1aaa21e44379257a4aa283a8f5c3330022003c006835913e6219c4368ab911de34947d187550ea647ac47052458022003c006835913e621a4018802d0cda19e49225255801e0034008833313a60d644f983b5150a0edc54091ff143a0e5c4368ab91f4609740858392a4a7096424b8392a46f0044007800d2456007c1ac89f30f6648da928c6891501493e3478664a49b0044007800d06b2492e43789f2a3db0044007800d2456007c018802f23d9)) (q (ReplayFast.packedGroup 6 0x3e544f9837d153a29cc7808aa90c9e00ac01787b910f22914511921b251d0ffe32783591c6e223494d8ab9094a23ac1c788e111c607241ff52778c9e0044007800d01f2042c93b89d0a33307740914e379c6e4a6c55c4e37801a003c0088a091f2a27cc1be8a9d0c9e12948cc92a1154a29143758d031c6d4a6e008800d001e3e5471e522d820e02528ccc8f7233148761b58a88a4373c0490e8aa89f2b0044007800d1f2a2a9490d92051411486e7ca8aa5001e0034008929313a62a547808aa9245a242400f922324361edc4e1522d9f2a2a943468884a4373c045548011001e00343ef8c2714b64a4490d51998c9e0d6425288931c0e0e3447182fd24593e5643f8011001e00347ca8a0911fa007c94989d30c9e0df454e8a9514e60d6494e89d101a607748cc8a17143e25a449c812301f20e3c23a84c906264a6a8ccca9500220034007929d13a207747ca8a0911fa007c8cc8359001a003c0088f9514120df454e86d91372492630d888b10d54666018802b0022003c006876b0bca17cc4f686910ae93e56007800d00224a4c4e9837d153a2a54539929d247a274277cce7f1b810df69158031005a0df475bc6130d0619221bec011001a003c4f9929f13a22a54552837d001e0034008929313a629cc7808aa90c9e0d641c7839108ea3adc50484391f1627246aa88790f760974542437d954a0044006800f253e274494989d3152a29cc7808aa90c9e00ac017837d08ea0e2c75b8a0908723e2c4e48d5510f21eec9244eb788ea184c5398f011552193c008800f001a466477c8eb713721a1436b8a990f7221e46af8a4f0e5624e455c9107094a26f21bec64f001a00440079293253e2a94089861313a22a540ee92a1149a286c1be8a0923323be475b89b90d0a195c36b8a990eca1dac39585f315722ab444388eb11c50df65228d03001e003400889d3152a01a4033889b08e60df47ca8dc0a54329cc7808aa90c9e0d6443c87bb1e3e2a121bec4390c262a941ac8011001e00345228a4f1a0624e47c58895254226f420b82a9012a16243a4837d1b814a86033800d07e611f4699817315721b5c3a58db0a53f1a24865864e94e70e5c008800f001a29cc558929313a64a7c4e883b325354a7e5398ab1072e4a76327869521954a6e9488a84a53323d443f52978bc2025294ac50f0dd618aa936c8f124d94a4e1ac8fb2a523193c015802f234529ce1cb864f005600bc539928f950a09741474fa3a50e3e8a946ca852517193c1ac886d1572126c78f52898d9a17843e8528790661d3c4735285905a1ec2941c7a50cd54a06178832ca4ff0f2c93ec10b06ed49ee085868f023549e625584ad012949de0ee80d3024504ce099868d03ed49c618984391e5549b647a9222a4d30c4c933c4c3114248d668189c6a1ab193c1ac87b10cbe0e5262bc421152a193c034806708ea129425584ad098a11bc04a81dd18ae2a926fdc347149e24e45228d71152a0044007800d138621cc327824921aa11d46fd50d58c9e0d641c6839502160fc26fdc4a51522108c6fd8dda94e70d641cb83b514e542e66cb889e9a8b0b9c16e84c2951b16ec2fb48438fbe371a3d7c5011861193e008800f001a3514933866d24e2193c5448843152a2a341ac802d0022003c006802f06d60db41ee83df10f610844e189d10f5e007c18990b908ea11dc2419235137a2ae455292751126077450488e30996365c39390d5139942e6008800f001a1ebc00f864f15120d64016802f06d60f7c4e883dd13860db421092670cda49c44218a9524561a343488a9d154a2a646b781dd008a17cc26289c9139a25a47688a1b025249b42ad47af8f5e42e455c47af80220034007864f15120d64016802f06d60f7c4e8836d0842499c43d927110862a5403480670d1a1ebc5528a0908de07749348e9308ea1312933ca8d10de21c45588ab924ce3c2c5565267951a21bc558800d0022003c4388ab90c9e2a241ac802d005e0dac1ee89c307be27446838aa506da10844218a9506262b044e38d0324ee23a49338a08a4ef2a34437887d156149d61ac802d005e49ce22a836ca46b0034008800f151a210c54a8477137a120c55c889311e648d2916c745245949c63278a8906b20e5c7d9526f8dc6228a936c6290ed549ae47e887ca4d3271c68192679b2e228a92ec6e30c59481e18985f31099408e21a9022a3eb10d41a791db856a130a53ec6eb1d29193e53e8a81151a0044007800d24ce193c53e8a81021200ac0168145037a019c421925d23b63d0485c8f45157133ce0a291db0cc9193e546920706b229f4540884324ba019c0fc8cf31f1e00b4015864f0cba0512679ccf323ea2a328a3d147008d47d64378ab118be37d2679c84324ba019c0fc8a7d15022a341a380690022003c0068a0908e647d467992678d2a492a932cc3512c133ce421925d14fa2a04546802d00560044007800d19e6051407c924b10862a5421c925d154a29f45408a8d0022003c006922b07ce2a744e186eb1b82498e1cc8a5b14c226a44da8939069e37ec1bd51f590862a5454683590022003c006847508ee26f4449841723ea239a930c9c71a06370292eca8d24ba481a92fc2ff096d497653e8a81001a004400792551a8b35144f9523590862a54546835900ce0044007800d08ea11dc47188e1137a1d143a3873b2469) (ReplayFast.packedGroup 6 0x3c0068a0900d6193c04a8a89078229cc1e389f31e022aa41e189c30f7621e45228d03149634bc1ac806900ce00b401788a10fba1f7c556881b1ade0c0c6cb8a99008a09e4124836d08de225c43587d3080243526cbca730022003c006806b0c9e025454483c713e63c0455483c313861eec43c8a4d14360f0454a885d0bca182455281dd18be1daa6b7cf0115521eec4ac827486cb29cc008800f001a01ac327809515120f1c4f98f0115520f0c4e187bb10f2291468183c1152a0d945048ab18fd610ec45043658022003c006864f00d6025454483c313860f0454a830d14e60f1c4f98f0115521eec43c8a4f127249d454889331582130c552847508fa222455c8271905a23b4470409586ca0034008800f04e228c408b809514120d6444489b98c2621aa04ac4bb068e01ac4dc809514b6309204ac06b068e12ec4dc8f01155229cc008800f001a35545588aad1ade27cc43c87b9012935be44d8f0115520044007800d2522270c8e08d6f0d3a421c8cb4ab19aaa29cc7808aa90022003c0068a8515624a444e18cd98f6e4702542c7b310f126e67808aa90c9e1f7c556881b00ba48ac1f84365801a00440078f011552193c0358a73143a0f341e489f313861eec1118879148a35c41a7842114e60044007800d00d6193c50e83cd13e63c0455483c913861eec43c8a4514460d9450489b924621f7444791ec93733c0471f8aa886cb29cc008800f001a01ac32783cd13e63c0455483c913861eec43c8a4512de35c4511822315d626f42478793001a00440078f0115522bac4de842106b21f7444e87df06ca2ab420c84171036053c15487d10aee1ae44dc816f248d09c67808aa900d629cc3278011001e00341388a1d079a0f244f989c30f76277643c8a451ae236d2138c0d31e022aa41a3811700d629cc018802b0022003c00684bb04e210d485c89ab1ae23b5469789c7148a27744e183f1061a2b046658aa513da1a8c2ba85e50c12484400f427181a63c045548a73150a088c66480d304e218ba665c50f199647aa138ca7301a63c045548a85044633644e38967097601ac1a3811704d20fc4008800f001a143c4f68353135631246e486d724361a8c43d8aa51b2e077436c8a09025226e444588bd117210843ee84cb04e21e4a90dc0d31e022aa45398a85044612ec0358347022e09a41f88011001a003c28789ed19b228d44c78031005615d42f29211155a1824552923d24d62822908cf011552088c53983130f6e213413a91d990262562865c03100564842542ca73150a27745228a4d1ad2432a4eec011001e0034327806b07a227cc12e8a731e022aa443c87b30f7221b455689ed0a8a277455c50cb81a63c045548a7b006200ac008800f004200346b89073194214442878c3513da24fc0258545025215c40ee868b154942e621a822506ad3ece0898f958e9a199271bd19f14b538ce186822104e9317e3ac8d96953b1de4367493388462a241ac802d005e1546210836c86cb3c045548011001e00345758897137904ce0898394812b27b43428fda80d701ac5398f011552193c1ac8011001e00341b280951572126c1c7813313864a644f992a1148a340c6b885511266224c7d98a9115d6274a499c8e111c6072462f45519e022aa4008800f001a23e447d801f0fbe42e2099c06b012a2ae40998ab124da349a099d28b00d50256008800f001a02549488e3c812b0d947808aa9012a01ac539864f06b201a4008800f001a270c499801f10da2ac494989d31e9e26f42478377071a09941958133121a1542499c09500d60044007800d1c7a1a448ff436580d60044007800d14120d9455c8ce11c790d963278359093634941b281c9071d0d963278359093634944778887071a238417e9296812b2a6403580951562321c1b243ff8dd627fa1b2c00d001e00440358ce11412193c94989d31e022aa494889c314e6007c7a789bd06ee123c0348359071a09941958133121a088c6cb89328267019c44284e7037604ca04ac06b251a02549498a88812b2a6404a8a731e022aa43dc8879149634bc5228a2306ca3c045548223001a00440078f0115522a642878a310f722a64327881b0f52092413c804515021a2486543659e0238cc554409594e63c0455487b910f229146b8806b0022003c006801f2526274c11180950fba1f7c1b2437d8a061e521b2c00d0022003c5048889001a003c0088a0913a60d3c21088bb10da23bc55c40958022003c0068f0115521ee45398879148a288c9498e3f13a501ae1ac802d005e01ac54c8e37243901ae54a8011001e00347ca89f3012a007c91189c314e63c0455487b310f2292c76a8a4f12724a6c55c8011001e003400f83131e022aa43d98031005601ac2a2856f0ae217943458693109e470c552860f13a21f7c40991510ba6282423a888911cd025604a8a91152a003c00680112526274c2118f9513e63c04554837d153a29cc32783591c6e27b41b283ff25420e3c1c68a451ae23fa41a88a8501a609649168a8087ff003c00680111f2a27cc91892790c9d0d96018802b24ed02561ac8031005a00ac008800f001a00bc1ff836513a638dc4f691d9154a486c04a92778bfe15042b7521b8022003c0068f9513e60df454e8a9514e6193c1ac92a1071e29346b49276812b193c25184a1012938de008800f001a))) (q (q (ReplayFast.packedGroup 6 0x46fe1b58367033e46fa8f6c33506ce4756228845300e5473e19b836b06ce1e743cf819f0b6246fe16a8072a36f24bc5194c3d8f920b4c61e8c44a36b0d041a18a0ea34b20d44734433913e228c3f284331ba5466e1ee83df009d464e3099192a32f188c3a6816d0d9d464e3438642a2f3223c04982f505f61f6c47385a722cb1d2c2c651358b66068c03950d5a19e223438a8c57185a115c45d50cf911a22f445c84591859432e4448aa508ce22f285ac40d0f29428612d87a8a13f1fa46fc4187a06e1d8c3b285e9030e30da833c88711de32cc8338ff5210f1d54838c49f11c5419e4778887203720e424e88e09ffb456437784311eb13fee47a8d269feb2c1c00a8013002e283a7eece711932072408a4fdb920a0c9c4314fd786720cdc63583351f8a13e43d347978052009c3cb4fc9924e18b24e8cafb002a005c00989d09f8f076c37687649f7f018c030849b094a11a27d1c36b017230fa7b5c4c5084222fa7b2c311186d31ce41687a6801b00346394f2f801a473a792c00d22f13c4e006919a9a5300346944f11801a4752784c00d20cd3c060068ffc9d2700348da4a83801a2a0a69bc00d1a6d38f600691be9c1700348674dfb801a3fea6d7c00d213d366600690709b2f00348504d6f801a3fd26b1c00d203535060068fc89a1f00347ee408b801a022a665c00d1f8d1af600686bc81130034044403d801a00f2657c00d1ac50236006808c807f003401f4c8d801a3efa020c00d008131ae0068d4098bf00347894997801a265a62bc00d1e2131160068f24988700347b54c3f801a3c22617c00d1b5d30b60068cae849f00341274a59801a296255cc00d18892ab60068c6a80e700340394aa9801a30fa552c00d18592a660068c42952b034c0ee90b9025242d449f804a8edb219c43486d30eda1b52548c1a3032e106a544c00d007e01043d64a818b6214b253dc5a30b1929ce1639240941306540b949d3858e1f62327c2c50559133e26788ef13e2240471e44cf801a274c22f808b133e133c32783d514e60caa327c45f0c9e219c53d464f801a00fc01e839110fe492c50744cf801a117c4cf9067001a193c22f80890116133c27483c1141229ee2dd88ba9413221c50444cf88be133c0ce8199117a29d643383688c9f117c27084e50782283c53a819d117a221c3274a75801a117c4cf906694e701b48334a09911a12e24e9c9d30782283c1ec924a93db065c0ba49d3801a267c482845f011200fc01e808b13a60c9c1928c8d001a32bc40182411f4e0d9c0d088671179274e006890508be29d427084e913a6343c657886703320da24e9ce0b1176219c1c884b8926716f48d245bb8b7622a6006803f00824a122ddc5bb13e621b44f845bb801a267c61684670ff22004444808b011a16ec47488bd188a06846cc86e1066a20b47e246e186d20db41ee82408c9f21c44f845bb801a27c401e803f18fe21c45074095801a02522a8c8ed139d100621c88a886b314442848c2e812b241c8b2406b8442086461840698792123c7974031843a0d4a016c0d3199500ae35191fe8043044c1c7401189363d92007c90d23250036010866d0c9e00c4016802b0022003c006806900d627cc33a86790ce227b45408aa5021605142a286690eea15b2035c0210cda220c03480210c9e0044007800d07a6274433b90cb13d901a6006800f00220084518866d1fb5019e89a8c74805f225c418924280430034008800f0c9e01ac0108a8107a627cc918800d0022003c7808aa90c9e01ac0108a81078a274c1e789c304460f2c54a83d313e629cc3dd8879148a35c46ed89bd06b201a403384a5112600bc55688231d26239c4758473236e016c7eb81c51126193c2528fa2805f0034008800f1e022aa4327806b00422a041e289d3079e270c11183cb152a0f4c4f98a730f7621e45258d2f062637ec13a40218c9e01ac5398f0115520044007800d012a2a241e383c1078627cc54a89c30f7621e45278939004249d454889330802077455285511572223c01788ed003e0c4c26184751ea51546035864f012a2a24008800f001a0f1c71e440180d6193c04a8a8907822a540109275152224cc5398011001e00341e389f31e022aa41e189c30f7621e45278939098a132c23e831315722ab4017c021110e02545448359005a00bc1b68a730022003c006806b0c9e0f1c4f98f0115520f0c4e187bb10f2293c49c83c11046315c1b2c8eb11c1008604a8a8906b200b40178551001a003c0088a0906ca29cc035864f012a2a241e389f31e022aa41e189c30f7621e45278939149627945228d0307822a5453d8021080216ec8de8ac111421f7c3f4878f0dc230d454c8a8d93ee01148378a8d0aad1b86327806b012a2a241e183c11e022aa403487dd0fbe2ab440d92251b2d16ee008800f001a2824035864f012a2a241e08a9514e60f1c4f98f0115520f0c4e187bb10f22914681830306262ab440d88a10fba16ec6cb89ec8b770044007800d141201ac327809515120f0454a8a73078e27cc7808aa90786270c3dd8879062610041368a4b13ca0d640348067005a00bc3c7906f0aae16ec3708a3106da11bc44b8d6e8dc33c0455487e906ca29cc008800f001a01ac327809515120f1c4f983c313861eec43c8a451a0629ec01088a318be1bd437085f69adf0d644dc44018022) (ReplayFast.packedGroup 6 0xba458f867d2529320e4fe8c8316654c664fe8b330f721ed45958b27262f23c464152f584021e4a8dbd1b7103128be4278b33111e0ba458f809714f2077418887690ed61c9c96288e7103211d451792f509894c564fe8b33262723bc7699222939f273c5975311844627f45998aeb069e2cbc21088ef110e22f2987c61b1db14c3606392ef88420da272fc2491cbd3a3e1d183a707562c3c57f8ffb1655397e4fe8f4b166527f64fe8e5e95bb12e426f49fd9cb227f458b92ef161e4c349878adc9c93193432386170a592b76032878b07062b7405180a100c23bd40778e491d1d4c3e9778b0f261a0f64441530d93fa1a1c58b4add8036186456e530b803603ba4fec2e9163e27f45978ee30dd6227c52d898b1d0e0ba477b8b1e93fb27f49778b0f1202349c57f8087010a020c64090e1164e1edc67082e9163e0e5c1f28afb0ec23a1a984c6eb113d4c1e4448916a60b1ef402283b903ba0c4c2f98769142e28640d98ed11daa09f4837878f1c014c0e3508882a5ff0ae415f84caa5fb0ba458f86710cfe19ec58b8afb208a2c4a868c72f21a14bd60c78c34a5df37fc97792f51656387472c8aff0f7a2c4a97ac7bb0f722bfc6098b12a5df37fc1b882e9163e12ec46180850106021c4368b2b0706423c70e8e5903ba2bfc58983b90cfa4bf497a84b525fe2c0c9808b171db24bbc30d8a171636262c36c8e1ea6030f1c67f52ff85d22c7c33e804504461d8458b86131dea1a1c82180c712ce04a297ece7b05d22c7c042808300c2021c19d833f06662c2c87080ef08fa42a477a8b16a5eb0ba458f8dff06e2423c72c8b130cfa387457f8045077207743c5806325fa03e409389691392285c9778ed916164bd488490e3070a098c581842104820d9a97ec04505d22c7c0428083010e34d41ca90e10492088c3b08279162e263c309868720854bee1238212a5df0ba458f908f03ba4bba97cc3af24794bde30a8b1aa5eb0ba458f84bb118602140418b0b096a442458191b1866646c2979c88d1db94bbe1748b1f010a020c043861b0c262c6c58b872b0ce61b643b24ee38fbe3b8c59352eb840e0902974c7e31ba54b863118621133d4b66041806125b200641558172a5b30214031899f02e20ab28b1c61f10d53a3e1c180652326184c3438ef50a5a13cc3338e8f11050ba61748b1322c64b0e72c8b2a85d30ba4595916390da4b824ccc0c706a203ac5814843928a0c5a174d16311e62ccc6ff92ef16164bac8b188f3166611f405192e9014e210c58b86990f021c9c4848b2725862cbc21483711c3a423c57f92d9008a1f0c18984c31392271c4e281b312b632ec13d827d119a0ba481083f71312266486952efa5de4b8296cd2d907462c1a978c335148d4bbe4218b170c2621c476c8b06a5c32ccc4218b170d064b82976c08700ca185430c86170b1a31944cf52eba2c62c3c47d890d0d893e162908f84a5d3210c58b86fb06fd047e08f8b22887b10f437a88a2a5c71bcc285862a90874b8c5998e5f25c62ccc421811710e2423a973c0a3014201840a6814b016603d2971d2e310853d961858f64a5cb1f9c1888846a5c71a3c970c0a701460e0c3a08780a5bf1acc44f85770fba1f4296ec7f116454b6e24d88e2a5b30ee470e8afea5af034c1ab4e97814a02843e08e96a5ab188c0b888990d9d4b4e11a836ca5a31f0c94ec045077225b28b9c4ff0f35210e57d92c3165e029c05180850106021c1c1884316561a3494e878111e6243439b8b33161e2c6c8b986771d0d45ce8b98b0311064b3e1e38dfea59b29a4533898b1a0618ac44f92bb89fe32928b9c6e301a637ce6e08c5592464972421cafb18aa2c8c42183bd161e391c47d917290874b4433c92bb0706029c05187810d162c4c3dc8879148a288c72392c3165e23dc4218b2698ab0e0c05380a318aa1a2c968878098ab2c4c57d8625259e37cc0418085010e4aec96892cd1636186c33c92c3165e0214041808710de21b45838b3311ee23ec4488b27161e1c8c3df90e110f2034c21c8c54a59b19e49618b2f0dc621bc4368b07166623dc47d8b27161e1efc43c8a451a0634cc9668b0aa5a31d0472352cfa5764b0c031806110de21b45838b330e8223ec23792cd912612947a252cb88522282964c8690c3e03c41b64df395f60e5c1db83bf16062bfc11d8df2a58f10ec26152c58b7a172c42252c3a2c623fc47686c4a583162c36652bf862639b673684c2a57b13dc4355163a2c64aec3468b2aa57745cc72352b98216050a95bc36b016630fa95ac1d30ec94ace15c84c2a5631c141bf52af814e0284293856ea55b074426252ab8fbe2c9a954c43906a14a9e3ef92a10f214a96371889ea54748d42624e91814e029474852a198924a7e52e889e9ba302940518dd0a53b1a348b151738e8245ca94dc4e7092a11c294bc5351a214a4e05280a104ba0f3c1485291814602840428083010e052c0a283db018e4384947c4391cf14a3619d88971f5e21ac30c899ea517047c59352798ff22cba93bc21d186149d60758646a4db095c146524b8ff6147c3e885df09f9491e2479243032630a2921c3c106d1490619a8333170a48c62148b82a45b0c9c42d446388c62a926dcc7bd044636e47f4522b87a221fa912c455066a105a911c88f1ea5487649c84c2a43706846ca801b01e1484644b82ab0fb1)) (q (ReplayFast.packedGroup 6 0x39aa769c0fb15f62cac4378b07021604bc4fe8b33014602840a5838f11ae1e9c3288f8e9d7732a475d858b0ed92a161048240937f115445f4447937e111a52bc12f165603ec57d82e914ae20ec48d8a85025e0ba452b883b12362cac07d8afb1da621bc93e8b069da73dac09782e914ae20ec48d8b2b13fa2ccc05280a300c601842388ed309bd3dae09782e914ae20ec48d8b2b01f62bec4fe8b3310de2c1c771c10b1871295e5938a57165d37166b8834e99070aac3e94a5793fa2ccc09788f9161e264459580fb15f6295c4378b0725264bf46888aff111e152c1dd8ca910f234347714a5793fa2ccc05380a50fba207442e4991965603ec57d87bb15fe4a4c758412f965604bc3d98c82825f2cac07d8afb13fa2ccc05280a3025e2cbc4c88a5707ae3b4c2734a5781f62bec7748e91161e371457f83bb10f229144378d0311422c1c92083c514ad3ba61748b1f0cda19c41c18b1701d645a2771c89f25b221aa65bc61b196d371607d8afb07b637141d28b07066603ec57d825d02160e426e2c0fb15f63b8c6e288789dc70ba458f867b208a2c4a6e2c0fb15f60f6c7488a451a064b2c585833514af03ec57d82e9163e228444f84210dd6474458b4991965e3a444fe8b33010a020c04390e11b8a2644587843914ae39a457f80fb15f621e4336886f1dd24a42734c4392382483a4c8c9fd166603ec57d8991150b0f2c7584991814a028c0318061253613a2097cb2b1cd22c4c4c8812f15fe3b8c58b9315010e021404190e11ed62c9c1748b1f13fa2ccc6e28671150a29146b88b0f10de3fa45838b0b094a488a771c99113fa2ccc443838301f62bec03180610d3e22f44378b070c263b647258468825f03ec57d812f079e3ac26e1ccc10c5504be4c88ee31d6204bc4fe8b331b86221c1c1806300c222f47df846906764a34988c255071904be07d8afb00c24b9c07a812f016e4bde12e8390a5db006407a4ee381f62bec05192ec93233dac59389fd1666221c1c18991117222f458787dd08423b8c57f80fb15f60f6c05280a125ee0d8c14952f7814603ec57d83db25db0284349814ca08b0f6c1748b1f014619b43388f7901d62c5a771c2e9163e03ec57d89fd16660eec77188790ce221bc58b9045160d3b8e1898a4b149e3b5449c8e6c9cd30ba458f8b2b1ed62c9c4fe8b33110e0e0c2f9867b11721f747348aff1dc62c0c4c88b0f0776359465c8a849dc727f45998dc504462a145228a230f2539a64fe8b33110e0e0c59588bd0842018c7b588b90fba0ba458f867b164e17cc07d8afb010a020c030808725ee2c5c73490e11b8a2a145228a4b144635c476a884510261e4427f8ee308d24bb44cc864a9cd34bdc58b80fb15f6028c05083db1cd14bde7b589fd1666221c1c188b90fba0ba458f867b164e17cc28792f71452288c6488a350aa63d2442252f793fa2ccc443838311721f746e34c8399062c9a748c9fd16661f7c7488b26a5b30ba458f80850106021c37586dd25ee2c5a8f1c2e9163e077419a833316162c1c21483a308ee4a8c4504317898a132c16f83169ffb12544704f6b93fa37645994e8f80323a3a4c8c88711de2642771c9fd1666221c4778f6a9d331f7c44f4e8f840e30fa72fc61f0c3a267a6a6c82d1b1103ee4fe8b33105a03ec6c48b12990325bc3594a2f8a7e1e9a07dce5f0f160e0c4fe8b3300c6019498c931b164e03ec5878c8115fe28bc4088d4c9b9f143c37592a69a9b0214031808700ca223c41687d30fa21ea43d384f904ae42ac4cf858d0c3605c46a64a2f945e2cac4fe8b331a6323a443e882d1dae19543d34c8185d22c7c0ee85f30cfa025c53c83b9008a0c4c982827b132a34bc0d98d691922272c51b812920de15645609151109e21340c5850d057e0bac2e340fb945e2cac4fe8b331a62125407d8b0b1dc632045974d3193fa2ccc47a922281f728bc5958dcf15fe27f45998e99160e3a3c47a84bb26362c9c98c8e5f070602940518475092a2c2c6408b2f01f64c4458183d909d210844508a5b1da220b46984dcf93fa3fec5994d31961632043c580632636019440889fd16660ba458f8b270be64c6433e8085008a156429a87b121563c8a07dc2e9163e17cc55d809714f226ac4d289a918923b544d88a5b1c0221141bd889f22b20b8407d86ef1ffa1e4c3c8850300d532064fe8b33145e2cac74c8b071d1e4c6472f8383010a020c0438c811ff6438457f8045044634c49884a2f9b9e28bc98a8b0e9ed73b4c4704a2f93fa2ccc6e7888705d22c7c98d8b270be64c6433e838303ba0ef476d8a4d149e286c49c87690e4e28bc3ee882d11ce11d47b54a2f9d620ba458f931b164e17cc0ee867d26320ef476d8a4d143627f45258ed5108a204c427830b1aca2bfc3b58a4f1272279412e87b10a6a478c5174dcfa6362c9c59787df0f16018c032881105d22c7c2f993190cfa0e0c4fe8b33010e373c76d8a4b1daa279442288130f4e14d42a9850f162e223c3e987d109f216343a592d91b614c6e4fe8b3310464c5c595931b15fe0174758531ba632320c4fe8b33262e2cac47c8b0f077a3b6c5268d69149634bc5228d0319820ba458f81dd11d62cbc411867d1cbe01147198127025209e4055822316064c6c58b931f1a662c2c19a92ed1f1d4c7e1748b1f012e29e437786f1263b24b44ae80d8a637) (ReplayFast.packedGroup 6 0x3ec591866d1d552a4e0978b1705d22c7c375898b152539660978b1705d24c2458f4b039cb220b485845e7810e021404190e1025e2c5c1748b1f0dd603ec59186710bce2c2c7458a5b131626a4315901718e9179e0978b1705d22c7c3388087010a020c87086eb01f62c8c44f8a5b131621bc583886d209618ac5998afb09fe1294949810b1e3640ba1c3c5e716563a7404380850106179c5958eb121c22c0c57d812f162e0ba458f86710dd6226c07d8b2300c601841f9842f1d1611c452d898b13520e1c1a782151d5742cc3154387810e021404190e1014a028c0508061072e0e7c1d88b07161e0cfc26f80f5070e050a581ceab16063ac61998eb09d5704bc58b83b701a637fc74eceb3161537fe2178e788bcf04bc58b82e9163e1bac0428083010e179c00c801b016e0d0c05e8339067e2c2c8708b07085e229c52d89a91bfe2bec73dc0d3073a0d426ffc0fb1646028c0508063028605141f386a9047e31a22f3c2e9163e04bc58b86eb0bce0cd4585889f14c224e41998b071bfe2bfc73d8b271d222c3c1ec887f11ea3972748c42915a139ee6448b0f23c60fd457d45e79bfe0ba458f812f162e1bac07d8b23010a020c04390e11c76179c57d867301a61e7c27f90591bfe38ec07d8b2315fe179c57d812f162e021c042808321c21e7c899842f16160d0419d899f04ce3dea717c98b2095179e0438085010643840978b1705d22c7c3758de1161e100452d89a90bcd37861f28de08bcf04bc03080f51bfe021c042808321c22bfc58b82e9163e1bac032889b0e4a028c0508e7b160e0e6c6f083e5161e10e4200902320e60d3c1a88217019a179c34a81448bcf297c50d8b0701f62c8c1748b1f1576029c050809714f203e409b926308fe120423b8b0b0682267c2758921123a307c6e985e71c5e1d8c3378b130a3614f42b64e2f90ce21a41748b1f010a020c04387270e52198c58d84f90d9937fe0978b1705d22c7c3758061014a02840428083010e339487080f51c5e2c3c1f18293042a227c52d89a91d2237fc57d4e9181a639441aa839d085e2c1c19d8b0a9c5f021c042808319ca43840978b1705d22c7c21c8c2514b626a4717839707ce48f457d4e2f814a028c0508293052208541aa834f01a60e6457d8b070712050a6ffcce507ce378634a92e699cb03ec59180a501423782097c12f01f62c8c6ff8e2f0036148430b8ec51d222cac0308ce50c86192c34480ee9d230e0c8c94e8d88723a32717c12f1bfe3a444cf8613070638bc74e8b2a9c5f37646848ef511a238ba74ec12f1bfe3d2c12e8eb09d2303ec59180a5014208bc9364dff966604bc4368b2b1c3a37fa6f0c23b1bc13a2e21788a09bb33bd40598c6c99b31a847df4a258a8a4aba097c0fb16462bfc0978a2516561f049454a2595fe04bc07d8b23144a2c4c3e1928a992f225458d412f825e2cac57f8c970c26336475d8b2b15fe21ac44a8cd985d22c7c0428083010e2c6c36e889f14b6355497e8879077e0ed41dd886d15f62c0c5878ee31665325e0978eaa93fb083c1334999818e35a4094412f8d0e220c1cb82e9163e03ec5918a2516262bfc0978afb0cfa011404b8a7913322c9c2f989fd161e07741898d65146e28f451f81b31da2286c49c827b04fa41bc2ac876b0ed2132c26491bd05ce0aec2cc85c693fb27f447a887c93fb0f34745499981f62c8c05380a51e162664587890b192d26665998999259e2c0a4cccafb05d22c7c0ee839701f62c8c5128b130cfa2bfc0228383184a296c4b490cd025104be1c180850106021c74e86a121c204bc59389cf161e309421c83ad14b626a44cc9168939f242c7fc412f810e02140418e9d21c21a8407d8b23144a2c4c1748b1f0be604bc587899187ca220a1ffc8f5200104be6b28a351a06309207dc0850106021c4fe8b3301f62bec09789cf1bb223c45938e911d3a43844c88a5b19b204bc4fe8b331bb223a459788f1164e0ffc07d8afb1f7f0f9c4414991810e021404180fb15f604bc7488e9d21c227f45998dd911ea26445874e9193fa2ccc0978dd911d22cbc4788b2707fe03ec57d8e911ed70f7c4414e9193fa2ccc0978dd911d22cbc1748b1f162e1bac4788b2707fe23d458789cf01f62bec0428083010e4384973840107ce296c66cccd915fd376609789fd16664c5c043808501063a448708dd9165e273c097838301f62bec59383ff1ed640044409169161e0e5c063928e9ed737645978b27025e0ffc043808501063a4487089cf01f62bec1748b1f162e4b9c37583e507ce2c3c57f840104461edc45b43ff825e03ec57d82e9163e19b435086a9162e0ffc5894dd993fa2ccc6ec8087010a020c5938e9121c204bc4fe8b33110e0e0c45e8421139e03ec57d8f6b15fe088c3db8fbf072e0f948dd8b0f139228dc95f4fbf825e03ec8328afa9ed704bc07d922115f53a4609780fb14c62bea4e7c38313fa2ccc3ee8f6b1d22273a7b5c12f13fa2ccc47488f125562cba769c429259648d45684e6b89f23f1252bc6950299264647488f1165e309c593412f81f62bec4fe8b33165604bc4378b07021626444348ca90a9619ac46a87a6932303ec57d8b2b10de2c1c08592fd13fa2ccc0978a5711de2c3c4758b271322021404180871da60e5c1e283cf10f2438457f8a451496088c1898d711a5e376c13a8b0b0492))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44aa583c413010e021404180a121c20ba497c8b1e8827104c5958b0f160e0f345124b0788262cac0328e5516252aee3759054915f22bc58b4413961e104c55d8afe960708546fe4abb90de2c0c583441388262cbc031c0970fba028413480fb1646018c3ce823f040e2aea56ec065162603ec6918b22882733ac58740a188262b7459580a115fe2c6c1dd8b0e9637028458d8afe8143104c1cb80fb16460294050823b05252c6e56e8b2b0826019458983a9077e2c1c57d86931c952b760328b1308260e5c72a4abb80ca31dc5894413882628965838ea900ca3a1a4d3c3df1ca9104e209866d134e361c59549a785d22c7c33f8ee915f5104e20988af81f62c8c0328a251625104e4578b2f012e1f7458b8413165603ec591806516261e6c8e284ff15fe269c522887910da1f045998d8b164d269e1748b1f133f1bac6e148af88262cac1998065162621b459988870a8a21ac7078e5e8827019458983c71ca9100e00c8235187d0e0e21c811f87320d3a051cf7b0a55019603280fb023d01962098b2b08060e0c05182e9260e342403246c5915e245a201c0fb16462aec03285210806028c03180610d8a4ac445f879d0c2621ac4d3820b08d20d0c4cf476d868221aa362c0a305d20e0c48b8abb00ca104c3628b2b0c6a21f2362c383166603ec591806515761484438886b19522c1a209c3831c8d01961c18b3305d22c7c59385f315762c5c337806509fe0ba458f80850106021c44a86c5163501960418085010e0ba458f8abb09fe2c9c2f9838316662c5c337840300ca153c29584f50d8a2c6c27b801d00c61f64156886b08261db2362c72b0db240643b143838806223c55d854f010a018c0438065105a37bc3e887d30a56163430a83831f1d028e20180a2870708444cf83430559028e55d80650a9e389c2958dd101f62c8c362879d18822b741c188670146240445c4c4181f62c8c1c18061133e08d43438ef511060f940774add85d2374455d80650a9e389c29586c50706020c043861910d622543ab8dd88147029405180850106018c0308c411952082c11f899f07c60d0c2388adc9c4f03ec59186c515760294051808500c6007427a84031c4e219c3ec82ad14e60cd4205879d047e0f8c26f4e2785d22c7c07d8b231576148458b866f09ee374459986c509fe021404180871c4e242c4808b27165e17cc375886b112a2c6c80c8de09c4f007407d8b230d8a018c43f879d07b2349c11f4def89ea0074042806318361f5444b82ac9ba31b1455d8def003a13dc27a8f8f11ea219c6e884030fb137460428063055a29cc6e84def8d8a23d46938de91bde38ec70ec0fb164637f6201879c9bdf2aec032854f0a561b1447a887d0c6a3e3a6f4c8f519f9378639586dd0ec51b1659586c5165e33ae9898e46997332e443c46c596561b1404b87dd1576223c043806510de2c1c24d882d11ce1f4460d916499cb194443e4c97808a0ee413e4abb81f62c8c3cd840381f6100c5914a93867612941c64a798666042c1e2839094af006407745e781f64b72201c7dd012e49e21c3c6930ae904be55e87d2812f100c2f3838705d22c7c0978b170dd603ec5918abb0146028404b8a93165633941ec8aff1caa2c4c3378c9706d608d472f8e5914b6297452f8ed11daa286c6448b270f8617cc7008e290ed6211418782e10e4e4b140d68c1f14f2011452b8afa94f30ba458f866f012e29e42ac855b0a6a142c61a866303b2398a64bc12f162e0ba458f8a931656179c20183d91caa2c4c33783870dd602140418087018e396452d898b19d6497464b886a9527100c2f38387025e2c5c1748b1f0dd619c472c8a5b131635545498c51072e03ec59180a301420dac11d8aff077e0ea457d92b9160d33ae07d8b231cbe18b411a8dee95270ba458f8671014a028c43c886f10da2c1c59983c11d2e126c6758b268807179c0978b1705d22c7c37580fb1646029c0508a931cb2296c4c58d5508062cac33888790c5613fc7628aff0f8a37a458944039cb2298449c8a5f1436296c4b4898b15260ba458f85e7070e04bc58b86eb113603ec5918de1046a37f458383c719ca2bfc58782e9163e018c0308e5f1caa423c4358b130ce607740228129024e389c07c846f080634d26fec0fb1646179c44d812f05d22c7c58b86eb070e2c3c5498e5914b6262c52f8a1b14c224e46f0823519ca2bfc72f886b1cba0ba458f8893161611dc74890e5164e2bec34a8f0a9bc3339457f8b0f162e0ba458f8abb012e018c0308a791bc210842378dfd10d638741b583df15f619cc0ee8ac10c5a18ac3b58765098a0c1c18680d10b2630d44994e1d962e0ba458f8061018e0d7c05c862d01e219bc8958b129bfb100c4498b3310e22c1c1e38d351c820daa6f0cb1705d22c7c1b3836d07be031c57d86730c592a4e2f38b0f01f62c8c5498b2b07762bfc11d8dfc95272c3c6728aff07720e8484745e79526179a581c0a5014236aa549c087010a020c87080a501422a4c59583b5073e0ec457f8b071b562c3a549c087010a020c870812f162e0ba458f86eb16062bec549904a9607021c042808321c2378458783ad07322bfc70e8b068bcf021c042808321c204bc58b82e9163e1bac07d8b230bce2cac549904b15f6396452d89a91bc22c3c21c834f042a3a7497383d3160e21c45818b329d3b) (ReplayFast.packedGroup 6 0x41661269059044d4d1e43287db158a104a9a2c4c3268735b41a75341921633e299fc3d307a2013a99ec6871d853da644b84571ed109c64438270a3731a74617c3d111050eae1d58b3d074a2ce21d5c3bd07562e123bfc78923721dfa404cc2f10124ce299dc69d1e154ce645d88b90e2e3cba99bc88d10d54cd60f684ad020e0732999c22f0f3d4cc63fd87a70f52464410687daa65f340c65a532d86264542995c22d06cd4ca645e88b9101320247974f0192023c02993c7dd1c054c9611a879c854f0a9c00a532191de3c027e7cd7b071918e631c846508ce3f3a31cc86910ca0db499086391a5222fa991c41d038605d2990c86901da0db298fc44d089601ca98dc45908ae01ca7e7c0731a523f3a98cc5a71021435648190d4a62f0aac10953158bba1ec2989c48f07194ace15f92b2a3b70aec8ed52fd82ea01cc0e18457053e105a973caa5117d118e20791e280c301842314c3d80c230f289ac0612269466e030919aa37f01848df51ed80c247b2865c0612195435603090d4a19f018486751cf80c2473a04ac06101290036030800c9e5f01847974f2580c23c92789c0611e2534a60308d289e2301847884f0980c23c22780c0611e013a4e0308e92950701845414d3780c234da6fdc0611bf536be0308dae9b2f01846cb4d6f80c235ba6b1c0611ac535060308d409a1f01846874ccb80c2332a00ac0610029004e0308012802f018400b4fe380c23f8a62fc06118bd265e03089969e2b018478a4c5780c2315a622c0611889310e0308c429b2701846c94c2f80c230ba616c0611859093e030824e94b3018452c4ab980c22ae2633c06118cd2ab60308aac809f0184027405180c20142630c06118c101ce0308072955301845544aa580c22a9254cc0611531110e15f844293db107420b81c313d9390e1e78e42a5c31dbc38d52dd80c21c1c3818072a5b3184c967c6890c914b26075819b033a47444348646a587221c4458be684a321bc12852bf85a2091295cc06f01e14ac6030828918ee0142957c19502e94366030801721b14aae44a87d0a53716c42d9864aa527018411d91c50f3e16c48df5291862609ec0d989c91d211e1e3c187870b561832946c61f02294a2e4848cf8a3ab01848ea528785aa0b4c1b7527da1d649e691a92caa4db01842b7856b0d52013a931c15f0189496e0308aa50fa5436e030801721b535ee03083910f5a35ec3d44e638c361b5465b86cd032e398a929d24b0cca184c30f80f0a49702cc08a523d9126129c20b82f911cd3db60e58f6ca44b0184386871100e548063ec87d105f20ab24dec061002a004c00b89bca3c70bdc15651a780c2432c45c50c580c2149c862879b0f3e3e742d982d300e546661f191fea323175c27c858ca2d701842c180730e02058c367516982220e528b2c22f1f99398e0e08e6283eb06640fa51298e62307a874c2ff05ee1f4a870c1cb038633da858c169083942ae15187d2a11f098c046508d8b4216b43e8506587562daa82cc97f1301414e25684ab21c1411621d83110985408e0f987869fcf0c0c1484fd5821e02227d0c1c701893e7e2e790e89f3321c45c04f7d85860ca27bdc87116d53bf6287866f203238a2774c1d52259388e0228e229dc71ed49534ecf84ae0a3a766c68d0cc53aee5d1822316a93ace7d08b529d630e641d68b529d57071c2574ea98daa1b340cb81729d3b01b43924e97974a1f7c5d14e8781a637fa731c0bb02e5397e03088e31af6237a72ecb6f16d62cdc5b68e59874611dc8724e4b8fbe2de46e08bb49c8f1ed4287866f1d99390603080131e2538ee111811e9c4f3d6c5e886e317b938762e785a10c1d382e08486649bfb19cc9004def84b20e326ecc0d3075e46620fdc1f903f6066402681489ba307246544dcf9fd235b48af4d9989564792298c5710ae616a42984d8ba1522d326bdc1c718c1357e11190549a3b01341494ceb809a0a42654c2fd00c93106089866480cb01840324b339eb6227a3b0c3b30ec12cbe30992c89657219c7cf4b138cfe2c4a593c33f1f311c7e030819300e51c6e38d806f0e3d2a8604f8aa0964719dc8944b1f8f6a373a3b0c7bd0ec101ae013806a86b3009c1ac457d8afa492a4a4c09b12912c6e6c490b0962f185c7f34b13877a357a585c3ad20452c1e40291909607184c7054aff8cde414a57dc7c51fa91af635f86bc95bb209c8504a73912a4a1a512c89724b524ce04f8932943b224c77e48af911a4892327c8951ef9179e1e49252835f1a0c8b540af835e02ba209c2f521550dfe1088a7285d3082432740fb8176469a061c3ad1c9d029e4ff8b86814b018400a8013002e2872050cd1d010f01840098017002a31aa042c25d16c9020e0308d7a80cb00546cc40639d9e21e2030c413010e021404180a121c2289403083b1075e4234595406180ca2c4c96188af00c62cbc05380a500c22c9c2f3886311d6391a030c2e9163e19c40438085010602848708add144a01945898061069e35c452288790f82304c57f4061944a104c043808501060284870842316160cec0318b2f111a108470e806101f6082492480c281f728942098087010a020c05090e108462c2c19d8063165e2234435842101f62c8c970837f21e12b7607d8b031645025e4a68a0480c7289404b87dd15ba2c5c5838afb00c64a4c57f4b0f87a6)) (q (ReplayFast.packedGroup 6 0x198406c87b085bb21b445482630102018c5a7833316d202bc16e8bcd0d02011470785350a9a1954330865b072a0e440e5801505ee084c10a823506c22fe41de8a291922155c27f850f238d0ef63ca8c7109fe471a16ec263010215143d880d91e3609460e4939a81b317840e582ff002902be3e28e0f0a8a2f32040c86d1152018c4b693a70a9a15145e6841112fe2da43e288a910da4e9c2a28bcd00c62d3c4b6854d082225fc5b4804504c607fc9d18bbd077a1a0429a847516622adc199886f10f229145258a4f12b634bc4f2893901b2155c2ac84bf01f2164c4fc81a709462eac0408213052a0ff41fb80af03024992040c68110f2292c697804503fe21b457a8b31042a08d44a8827d17f20b74128850f131a2f6c0408ce70bd22fc24fccc610f5125fe13183c31afa08b40e38e4105e24ac206cc3bd0d0221e45278939149a35a452589e51a5e2bd45988ab7068e01146b585570ab2049c06384ff0b26075c0ee8bf1097e374c496895d01b2032c75b8bda81b3247428080d8897f476c186827c882321b403188a9169e25b49d3854d27462ef41de8545179a1a042a5853508ea2bd45988ab7066621bc43989f10152044430f8d7d0cca2da43e2804510f229145258a4d149e256c69789e51ad2286c49c85570ab213fc2c993a917b61aac28087590e4617dc07f8d6b024e031c062814f038610445038bab05b20fe421284bf1ba625fc81045f783ae42ea07fc04501fe130c13d8c970576491207fc313061a374c02f895f13f203fc03e85f6a753011430f8af516622adc34180e517e2192c0ee91510bd21b5c09381290eca13141868307036a062c61b53a792da21b445493a51c1e27c430e866b038e0e2c9cf53a58222187c33553a389324e8a673c61319cd4e8e04183330782125c7208390a73b0054503538f84c627c24b6c86d11520ccc4b6938f273a21ac08881130c3a27c49d0c263273f4e6c3d8539d9e3619ac9cbc61f0c3a27c29c7c54b271e3c6c4f8861f0e454e3e199865f10d525b6436806311522d3c46e8b69077e0ccc432938f272e4e742a6854b0a8a1e945e6839522d20e343e280451db64e6472089f10782292c5ff8fcd177a34bc10a896ca73b19ac9cdc831105e39029ccc825104e39029cbc86d1152018c3d48b4f271e09946d787a6a71f219446e8b690666044c67a83951e8219ac12485350a8a1e949c78bcca727218442c82cf06514e3e02287c50cda2ef41df887312a23b6c10a8a4b1a5e279413d85590aae0c0c18985e509fe2ffc430879f10ba2fe4455850f122a1a0c5ed48a9866622a42568113072a1d54447938e930708a44c18946a71f239c9c3c755022612b40478f1b0f4a4d6c335861f01114d664cb885ca43b208c47c88e4a1b7162c9004d0d90f2343465a508f86263e0e90e8a6091bb0ccc1e18f1e915323749c784ab26b21d044e88a0726b619ac30f88a899ab0c4c7954a078a961534009804093a3098c00a88371f0523769c784ab26b2237446b88d9010e15349ad866b0c3e423c3d848dda6b230e49c784ab08ea018c1999393072233541cb88dd272a318441b882326b6281c00980a521b600544e89387003d23769c784ab11ba1d4c0435395a0ea19ac2a68086a727020c41b875320ea4e329c7c33326b20e549c782652723019441b85dd0f4d4e3e1999359072a0994032883711ce21949c6c2651b5e19aa9c5c0ab01fd4e2665a86dd21ad3cd64488f34a70f19fc3e08d4b2659426e69983f90dae426a997c42921ca4cbc4e35385834203c29b1c291051e0b2c1965359a6be4d643d8854d0cc24d8a9c1c0730a52190a9bec06f03324df29c0c46f00de4dfe0cd81a326fb18343c0537b9c4e228a9acc11126b14de661f80f100da09029bbcd031e8d35ae1df804510f235ac0925375929a29824a8c3bf008a254443c53738f52099405052ef9a064bbc451537185960caa9b7c3c325254d8e72084ab111e46929aec3331f1d040e3718d3280c70ccc1e2806302064d74083935f26ca3c4c9b1808d26db098c3d4536b8d3648943235369846a0daa9b1d35d020e040c19983c500c64d94789854926c54d9e44788e6a6cb0994255838ca6c7018c9ae810726c31e9c9afc837107239029aec10300c60f141998391071e098c256803f26ae020a7f7ccc11fdd4d6e7f1861d0cd5352e6a5887882070f14199810307220e3c03184ad010612ac30f8daf0ea619aa031c063078a0ccc8128a790216099412e826323ba00fc30f80dd2146031401d81c30286365c25a935383de05da8eec10b0a96187433581cb01063f0e2f087a680c70f14199886d26b6409453c810b04ca097413184a30106365c6d7935316d22f9c67d8bdb23ba27c430e90a30cce19ac5e6866d0d1e3f0c3e28bf109fe1b6403151dd94f20f141999025094609946d7848f04ba042c30f80dd2146199c33580c500761a3c0b291dca6b70f1419984a515260e3c083810326b309941318065007a4d5e2a49355906e1e9a9a9c39716d240941dd848f177945ae3418b8ca0b3129444988e685c71cf48b542b184020b8c1589058a6a3083c105828ca69f0ce419b89f0a69b0f2c1bb534b81ce0da235cc6e30d71116e22e845b00e54d2677a9193033e16c40394d459a8a1b3a8fac6151b62351636681690b0601ca135c4391a8a130c1a791f504d6) (ReplayFast.packedGroup 6 0x15340d540f390da15145e687c500c62e041da854b214a14d412482651b5e3c1c5a786811db601144a88a4b042a088c4f28bf92166155a058c06310da2e045ff80b101e60064088833f162632644c68bcd16d21efc1da81e30a6a281c7838499169e0e543408edb008a0924525895113ca088c2ab903117f1078e031886d17022da41da8bff022232645e687bf0c4a2cc455b93a519f6199c3938b4f0cda1a0c76d804517e229145258a4d0be635c44f28a1b0ab61da43b184ff03b21b5c2cc84eb06a6031c32540f3816218944368bff1662018c5c08ab701e62d3c1db81e3067642945d5854b0c5222a464c86670cd6144c5e6866d0d061c9c12e87bf1db62fc45b48a45149629342f9804512a235c44f28a1b0ab6377c3b1859909d522a643690a50a96044c1c4939e8c53092428945e7808a3d82289c86d03c64294276c54b0f59078e031886d170202c40798b4f076e18945ff8af516622adc28981e31932199c335898d179a19b4341872716d21efc76d804517e229145258a4d0be635c469789e5143641bc2ac87690ec613b40ec859909d625441a7835315f6092415b80c9072a374c4b681ff123913ae10f82232279078e289806310da2e0405880f3169e0edc5ff8af516622adc07c81130bce27c427581e30492099412e806516d2013c2db84110f822f343408d6b1db601144a880cf0192292c10b821f123a24844f28dd313b617bc29c85588bcf044c9d0851380c621b45c080b101e62d3c1db8bff0a6a15342a5854513e22f3413186810f7e21e452589e5035636741ca8b6901f219640228d6b1cde155a0d5c499092e318404340f3821633ec1e58ce6816321b45ff806317022f6c05885e701e642942a581ab169e042c85183cb0cce19ac5e6866d0d1e1c9c4cc87bf17e22da401d85f3076a050c43c81cf149a0b7650d8768835721b45ed806317020edc069867903562da43e08879148a0aee6608d710c5e36d472884ff1d722fe20d5c86d1a2a4292079c4bb10da06ac0858113169e03cc5b4825d1b96125c789854d03c718a43d840f38f8203ca0d5c4bb10da26345b487c101e62d3c1e5839105ba4092079c06310da2e041da8b31156e034c33c8879148a29346608d711ad218b431791331b6a39442cc818f0576251c61a89d712f6144c5e68d6b1aba06ac07981e28a27153c2a285131c1e13ac4f845e790da2bd4598806317022adc0548111067e26345b483b50f82179c5a7804f01a619e443c8a45198235c4316862f1d6e44cc72890ed0b32063c27f8bf10576374c48e8501179a151434585708bcf044419f898d1626031400d801921460f2c9a68f07007622a40a18d9726a502c64368bdb17fe018c5c080c70bce2fc433880b102220cfc4c68b69076a1f0443c8a4519823ade31680f38dd61b64602924917cd02c6063886d17b6018c07980f50216428c1e5817d179a1efc2f980b10cd6339e2a590a5193e27c2058c86d02164d345d581170ce212ec57a8b3100c62e0455b872713322da41da8879148a29346608d71143618b431790ed08562bfc3b4905f0a02374c4bd891d03be06ac0d480b093330f2c085825d25ee347c19e90a507fa250e2a587b08bcf21b45ff80631332241c602894301e6042c851868f22ce1994333803b0e7e1d0c2f3939c92873c140638bdb1702044419f8943131a2d3c07b8b69076e19e40d087c110f229146608d7124ba44cc5f3842f0e6e3c0c367499993320064088833f1286263407b806d0332067c589832b09ca12640098a070e7e4e92589c33f04ca125c8b4499981e603d408590a30d1e07cc03781a10cca1e263c4873f0c1926361e492f692ff123c20c4943867e044485183cb22ce4bdc01d48a9a14a0e4408889f08d7745bc0924645a1f20e52314c1132735104673886850ba63eaa16ed1dd271d03fe178885e810308546348bf880c721b4199806311522d3c040872705ba4e5c20885350a9a1954330854b0a8a32346be8bcd16d21f1402283bf12fe11d40e593a3140e2ef4250862917e21cdc4368be7077e01143e2868101522bd45988ab710de3b6c5228a4b149a293c4b78d2f13ca35a449c85570ab212fc2c98645018a031c0728d6b02522f6c0eb850101fd19162c9814f02ee1aec0be84ef128518a634081dd16263b6c36b8a4b149a27946b48557025213fc06386290c8a2f6a4bfc6611afa2da41df8545179a01143e286810a964e5c32a8c8d06660e5467a82651e4a2ef46d78bf103ba071476d80c513322932208c86d11520b749cb80810e4e018c5a78333068e25fc46e8b69131a27c408891690cce33d412482651e4a19b45de8bf103ba104464c8bdb19ce004c0e2874d018a2f9c06386d919da18b24c6c081131a072475b8fc31c813ade132939e99cf17846c4498d90da22a416e939712fe23745b480810e4e018c5a78333068e0e543338cf5049209943368bbd1e4a2fc40ee87a70bc2005c3a68be7082232645ed86d916261d947e88a150a3625bc27e85770d6510465a78bf103ba19b41df8bcd0f8a011476d8951149a293c6b489390252049c6f280ab082125fe43688a901020b741fe87a692db0ff43d84411979a2d3c76d8a4d143635a43368b31156e21cc5f886ab03ba2c4c312812921fa063498e43fd8396178417f83bd8026005c4f842dd8102098c16e8d7d11ba))) (q (q (ReplayFast.packedGroup 6 0x227c45181d5057e061a0f2c875003e334c436886f172e208c3d48d89170e3b9c5ca81e50106239c79a88e511262e2c47b8b83171a10a433d8d0c83cb007c436886f172e208c3d3854b0f52362425d887319ce283c12b820f040e07945b591cf18d21e741f78e650c26201c3448d3706d9079600f886d10de2e5c4118d890f521e9c2a58ce7141e095c01d8207189a2e0c7738b9510ea2e1c25d8873068e0fac3ce8aad0fba30946ff8a5b018e355476d8b39021207940a14ce790de007c4368b971dce2e544118c4d170610a404788750f4e152c3d48d890032187c08782670cca19b46a5887916d629146738d71171a45ac1a8868f1712034c59c4875803e21b44378b9710461e9c2a58cd30f5236245c388750f8a2d4c56e82571fea283c3aa8c4d0c3e043c7738b830cca2e546a58b6b19ce2e348b588f70d1e2e2446f8b391122359c5c54d4b9d8a08ec19c8c69155a18fc9314ce790de007c4368b971046334c56e8ff5189a2e0c3aa8ee7172a10a43d3854b0f52095c5078ce71352296c4518d8514fa1b5c5c58b89112205b46d84ce790de007c4368b971046334c56e8ff5189a2e0c3aa8ee7172a10a43d3854b0f52095c507861f021e19946c4834f06a208540638d4b11ce339c4e38d030f3a1f746124d4b90ce498c5564ce788ea3e2c59c868918d1270e290902e8fdf03a445981a481030cfc19e8a8880c712b43a388e6803f020403187ef111e007a4b6cb4d17fa3ed45f7401f803e1d543a9896d11b2235404381338eaa1d4c4de826502660cf415787b0826709941ca81330cc23f2a4dec33f002609948b4496d803e1d4c3aa882d11c212ac043401f937a25b446f8823003d26f600c93a5137a12ac2568a06937b4e9419f88e70f4a45a24b6c96d11ce46940aa8f1b055e19ac9ad8869007e0e524b6c4ab095a235c4e88a07010e02344b680a587161ec200fccb325b6238c46f8ce71fda11d425284ab095a414c0aa8c61137a274400980a50cd2270c00f915f0cda1f046a54e6192aa0fe271cc33d0111367634290c486cb221c4158364862f077421c8c27062d345621787b9076e3b6c5228a231a0635c484f91b31bbe31d48d0927699cf12ac2568016962719247ce80ee961709641c94afb8a7e3042454c3cf115128b63a2925693bb184c43c87910cda39824ccc82d00b9263618e828892db005c2a3935a92a31b646fe48a9895a210e08383928fdf09747a580808d6320e43d4451381a62e648d78bba855f152c020415582264d7a099c0af072a45a49af8943007902c633c8675167d02be25681328103018c4368ab717022cc457a808110d2184c30d939717b62f9c0ff826301620e441ca839708ea144c2a281ab05762f345de8bab0cea108c0578b69079e2d3c0698351134a26b46b88ca312ae33444e383f707f218b431784c3055e1abc358850102a902be031886d170202049cb826310d202c41ca851303562ef415d8bab084615145e68391072e184c5ed861d015e393c5fc8bdb179a19d443c8a451ae213ac6ed451390da02047079396816321b4040939704c6044c32f939e8103020405881130a2609946d780651f86198a289c0b107fb044c0ebd39b0f5102c6040886d0cce19942a590a501620e541fe87a881e710e426240b190da02043338545179a152c852866500c62e040588bbd076221cc132825d04c636bc7928b6913e2072c0e28bf10f8a0e3c062867b10f20fc40638a4501be330475b8bda8103018c4368b8101622ef41d888730cda03cc2a585450cb242945e681d716d21f1443c8a451ae2144c13282631b5e27c43f7838f07e21a2471c816b01011fbe2a590a50576070c5d5903d0189144e3368b81177a0ec42a28bcd16d21f1443c8a451ae2152c852865910e60e441ca83f105761a24040cbab1fd202046ed44eb842a31a20ebc86d01e615145e6854b214a19643368063170202c45de83b116622adc134825d25ee0e541e78475169e0aec5d5842309d6130c88384c517e2075c3418bdb01a60d444d289ad1ae2328c6688a4507ee18bc43c82af05b6142c3df884289d7108c1d8886d1392271c4d4895b1bb60d441fc83f7042a031c0a78295018a084c4f842bb8a9a3c5425084a3010d03ce031886d170202c45de80f301f2042c0898657169e0aec5b4825d273d0aee33683b110da0aec5e687c5008a21e46b58a4d01a635a45ed81270d0607745f842bb8cda0ec44368e710d162f6c5f880d31bb20aec4b340f38cda018c4368b8101622ef41d880f317f213ac5e6869319322d3c5ed8c1116d23f444ee44eb90da03cc5fc866d09d630445b443fd81b20ff2275c06310da2e040588bbd07621ee443c8a451ae2288c439826904463fa42758c71175609245ed833b19f60fc41c840f390da19ac393866d00c62e040588bbd07622cc455b878b18222da407990a319f61a3c5e68bdb17e21f1443c8a45149629346b88ed514362c2c8398aff129628b42898d1117fd18a665487ac8a272bfc3e283131cea380437587ee81e721b43358063016221cc3d68e0f0f4e099412e8f2507fa0fc459389f1205e146c29086aa816302c40798d1089d7018c4368b8104460ed443c8951148a2d3c511810b19f631c45ed41e3822612641ca40f390da15342a590a50356372c5b480f3072a45a40898f1313e24e6418f91528357) (ReplayFast.packedGroup 6 0xc4c1d8837f171a27744368b9710ee2c145458f1326be28b48d587b1172a11d412486e325c610f482282751b82260a1d8c86f003e0dfc65c8b890cea061c5c887bf13ba21b45cb8b8d0e822e142878a4d145231246688a4b0c5e21e4063839707620eec1d58b6b16a61a3c33188690c3a0dac1168a0e9973007c436886f172e2e343a0916b1d85293600f886d10de2e5c3a081871722371c3ef882d24ae2e524eec01f10da21bc5cb837f171a1d0430f867b26c219aa33dc61f021e19aa1bfc86f003e21b45cb837f0b0b35345c3437f8eb221bc00f818717222e145658b05151621b45cb88730a9e1efc2f9867b06fe2e3c2c286130c3e186c30e8b89141e2e2c0ff86d9100e2d4c1dd8cb910f21f745228a4b149a293c6608ed51a5e286c49c862b0c5a470c3b58e7509fe061440981d50e4e172c3d089dd042a08d423a909716d64acc8874807845e31a22c2c01f10de0dfc5c7867b030e2e442f9875910ee21b45cb88730b0a15347fa8755100e246c7c84ddb89fe3b1265cc7bf07760c4c65c48078a9a3fd43aa854b0a6a2e443df854f170a221c43591b51706201c3328e651d6e21e45228a4b1ae227942a984ff1bb53ba619c8337055d376e3d4879f13fa085411d8ddb16d53ade75b8b849ccb152c29a87bf0a9e2e144098e65149621e475bc3b107760eac5b58b530d1208ec6344e659daa279442292bb0aa5201e3aa8b91170a21cc08481c7021e0eac02889dd055e21e440987a5066e082c52583ed051e3b548e18b528b0b1d6443993551fea1d5433581c7105a27721bfc01f10de2e1443b8187172221b45cb837f072e0ec41dd83ab100e2dac5a98e650dae290c5c48b1f0db22e545c588870c361d2c36786cd1cde19ac0848e4101764d7c2c287b104ae283a737c61b0a9a152c7fa91971f62283a732c01f10de2d4c33d818717221efc9538b951cca387c5c48c738c2631ca732c67b10de007c0c38b910be61efc5828a8b1402330462489e5142a1e442ad876b0fc21f8c6734c738d1218dc07586470b5e317c7978a11846e0dba1bfc67b10de007c0c38b910be61efc5c2887710da21e45258a4d1daa35a450d8c7309fe143c2868b890c260dfc73a876b0e4e077459c86890e6b198c332854d021239021bfc5f3172e1b5c1bf8e0106220c2c36b8acb160a2a2c321864b0d12031c59c81dd02461da40da92c5129e24bc6e98a110dbe1cd21bfc7dd0fbe2e54443882d0fa622fc1bf8f8e98e721bc00f818717221efc33d8879149627942f9886d172e154c29a8c7299cf076c0ee91469487184c344927493bb23944738887123521de00f887704b621b443786b1172d21de436886f003e2e5c41c89dd171a21dc5c290671cca2e5243bc86f003e21dc4368b97244621bc00f818717222d4c18983bb097627745c687c110da2e5c41c88771e6a2e2c439891b110e239c3938ce70fba22c465c8b870a8a4a1417a91790fb613d42bb913f171219c436c88790d66255c5214ce7910e20e467349dd90de007c43b886d172e20e44ee4e659b122e1c447801f10de21b45cb883910ee3cd45c586dd030e2e4447387271cea28546a5cd0312de4b7a68acee90991339e3e982f50f5132e633d8cb91c0127763a09366933f0bec3d44807970a0ec41d5880716d521de437801f10da2e5c17d86b090eb0eec815480789fe143c5c486378c2603ac96743658a8a1eaa0c3c86f003e21b45cb8187170a23e47c8886f003e21b45cb8187170a23e43aa87531fea1274911418790da21bc00f8b971046201c4cf8d4b030e1d043aa87530e96339c5c6808317160bd41b28b951b1221d45c386371e8d13c617d8266830f13c4437801f10da2e5c7738b951a96267c40388231b122e1c0c3826705f60bd447388e510ea224c47b8b83171a4b2c31bc67b0c6d061e437801f10da2e5c4118d89170e21dc7738b951a96267c4038187171e0984107820d002a21d42a689dd14b64b2c44f8b831126237c47b8b8d0dd626e45c449dd803e21bc2068d551b8e21e45c4866d1d8521de00f886f09e22d4c4368b971dce2e546a5899f100e061c5c78823011e31341338b83041a36245c388751cd24b2c5b58a5b081a35546e38edb17122ce407589dc90eb1f7479144f190de007c4368b971dce2e546a5899f100e061c5c7882315962c1454582571cca31345c184291cde187c087866b0cca14d42a288770cda2e1c5b5887910ea29145268b391a06345445085030fba13c444790f69cdf0abc3d34e65933e095c12d8a071a21352e00f886f030e2e3c3dc923b170d3436236856e99cf1d549c849e39ce232643aa87531c81267e437801f10da326c5cb4809910e23ac40448778672007c30f886f10da3e3c5cb48758f72007c30f886f020a199433686890d1e21e45c48b8d148a143c4cf480790da21bc00f8b9710461ea400f886f07762d4c12b825b07622dac25d83ab10ee061c5c7886d172e208c6c487a7170e281c1578755189a042430f80dd06723b9c5c18665018a2e5421486890d1e05b45c48e2726f6079628789e2830f21bc00f886d172e208c3d487a70a96061c1cb83b107762dac5a9929304ae0ce45074187803e334c436886f172e208c3d48d89170e2b2c5828a8b10ea079439387410eaa1d2c5c6808701062e2c33d82d906ca21e45ca8a45149a1b746818a1b0eca)) (q (ReplayFast.packedGroup 6 0x4f245c44fcba07a2d82635c0871f9631aa9e5c0b300794f2623b8baea78f0f541b553c58fa20be43ec53c3873e0edc59c53c190e22e3a3ebc8350fad4efe1298212a77b08ac10953bb974a3a545bd416d82da022271cc33f1c714ee63ef8e8aa76f20e49dac25b0f614ece11b8366a763219c1188213058e0db29d7cb9909062e0a9d6c42f07f54eae33380b319194ea61538f20a74f0a843ec53a182c605b49d08072a74b1b349ce86d2a74341e4044539f82960db29cec1c502954e465f68b4b0ce62f5a9c7d14d0a5a16bc366537b975211f45dd536784462dfa72ece5d16ed4d867148baca6b70f641b45355971e0e7c5bc535385461f629a6c86b06860d046465179866a45e29a5c1c71c814c7647a8d7282e718840b952df90d63ec419c808882e7225400d858b02e54b6e5f88bdb17022ef46fe8b4ea59f1c0403952c1866e0ce464652b18342068c1b6527787864292939c45b10e93c4e1998f12a04723ec8115265878a429284fc333213d498e0e381c301120cfc0625245885e3a544aa83f6a3bb10bc2148b6ea3b72e8c6998bb4a38f116c1b440ff85fe03fa8e1c9171a9105ce0b986d4a36b240403f5197920242120b9c197038605ca8bcd1d506d9425e30d90969973004c65c516f9dea1a1c0598666a2d719ac331869501f5457e00f90391805454e2d184f50a55451e00f8c00a27b0fe45d34d8b9b162dfa887c0e1018943e619992b7072143b69138556a177108c1fc50b3812612ba858c2af0ccd4296199836a9d773aec5b6509f87822b8284bc749002e004c6464c0f87b60da2603cc0717260e645dc4c07980e303a840c3331a4141de3a786cd20eb1884311808c829702d40a5505380de01c4237503d86262ed281cc01f1feb21c45c94fed86820bec7e8c2a504253ed625384a900293e4643382129e9712b425580148297064c0b940f58292052c0cc80f49e8b2e945db8b7b17d642a45a44f358c36198a791c8950da13c4e22d8f0787820d9a782c8910e9e1b4276dc3d723a13ade00f8c029ceb0f749954e6587ba0d9a6e3cc25113e2ebc3758bb29ad711640394d558b5214aa6a0c08b0112023465cc01f21b1312e8ea90b0949f071c0e0841e949b0bec25b4a4b8e0e3bd2522c06f00e211c2507c8971a81277611183ad04f121e644a8621258121de3118c4a90eb08ec1ea836e90df074c3b281b5024d0ef600a83bc9017119440588ba8ceb0cd493941878e0a420200fc01f10de061a2c2c5170ade168427e43b180e6116c9a5437f845a3b3a138c6972189061e43b886d172e09c41d8818706fe127c269418790ee21b45cb8271030e2e241d88b8d19de10f60e384d2876321b45cb887704e2061c5c48ff50a9a184c3358ec30d1214bc7c742718ea61d547fa41878c4a21b45cb8187172221dc1d885450a9a152c5c38ff50cea161423a84a9093e06f45c18b8506fe2e34138861f0c3619441578b8b0f0e23b45ca84290dc649bc4ff8a61171e24e4403887516a509c643b83b10a9a3fd44368b970b0a127c1bf8b8d030e2e445c284a91706070c1388545170e19d43df854b0c4a199434783ab10f229145118d031ae229345c7843d172a221c4c18c6920722daa4c1c86b066e0ce4020443d887a34ca2c2c86d172e134e4478f4484e321dc1d8854d1fea21b45cb81c709a62e54138906706fe2e32269c877076215347fa81091672043c2a586590cbe32340e080f90a8a2e1c33a818717221efc4368b97087a27fc5c784d31ad62d4c12b8f4a89a72ce431280d316d60eee11a8c68876321b45cb83b120ce2e541dd86630cd22194434861d0c3e186c01e8b8b0b0a04249af90750f62239c47d84d109a6095c1038495099a2e345c183670ce236245b58feb007646bc063814c8b0b21b45cb83b10776198c30f866910ca277408a43bb830e2e444368b970762419c5ca86250cda0eec5c787b30fbe260c59c8585196e19ac5c588690c3e1b8c44f8a5b081a355490c879310f2034c10a8397187e2daa4c1c68f0d262e3458f8b868b0b194c0c38b9110da2e5c1d89067172a0eec5c7866d01f610f44ff8584887b1b5c371907717150eee4368b9707621894439843d13064d8424f882d1b120eec472498390da2e5c0849360887b19b44368b970762189443b88730cd64d6c432861f141e10f43478693100e00ec4c18ff513bb127c7a249838cd6187c4368b9710ee4d6c507886910ca32dc5c583b120ce2e540c38873106e32cc8d587b11d4a134426684d3040e2e0c1b3814316d63fac06391ae887b19ac43286251e8a127c7fa8837196636241ddc8fb0d550ec6312886d172e061c5c8887710e62e141bf89dd171a0eec345868f170e2ce41d587bf07623b6c5c78a45149635c4697843d0cd64d6c4348a0f100e2d4c1f78313008a100c13d8b6b049244cc3d88423087220dc5c18b951fea12a4138443d830e2e441bf8b8d0d162e1c3df868f07562ce476d8a451a0621b45cb8653022a03ec0e38271172a10f45c58891153a238a21ecb8510da2e5c371926f1b822dac9208f8e8777198c334886510d2187430d8b8b077621b46a68b968777277401e81ff01f2061c5c8862510e62e1c3df867507622e3c4038b530776042459c83ef1ad6100c0698b6a8777061c5c88b870f7e2e1433a8b53077621e45278939149634bc5228d031982) (ReplayFast.packedGroup 6 0x2dc48848b3ea9df1fe4a6cc79b29b21e72a76c88b0ff251043ce4f4588fa3d12a75cb4f170242a45de54e997e62dec5a48bc70ec22d8aa73c8631efe182a875cd33246a43aaa72c61b0cca22543f8886b0f3a02f4105941889b7136c14953d184764f428e7c235239d538e11d92930f3e146c9a754e18d4e487aa6fc6a71d41537610a811ea9b753441d18b36a9b3454ca62d3c52989535e896876aa9ab42cc47354d3921a3fe63538ff8a57f1a3443e477d864e0a441498207257e091427482d30ef953461cc839d1679533e5e98b7317aa3d3c5ad54cd94c224e472c54cba5f22ceaa64cbbd29862e02a48d4c706d20dac8299490a98f02d40c980f0a98b0ba43ec54c3a5f22d3aa60c0d31b4552fe1d98b4ea97b16cc2d588629e8b3d145ea4dfb920237eaa5dcfb7175552e65f8932990e22e32405c88b11fa202c55c9328987f08b461f54b787360ecc59c54b597fa0c4c5f78b4d12da489c56054b397522f646028bef169a2eec5bf94b1a6f642a2a57c5b3102152b626f8916a957185437d86990c8552a62d0860c88070cdc20154a78a1e2f32a52c2cb059a0db2a51c215018e4292801c6a72005355e287836906ce031c10a8d56a943081c01f549f83ba04a2a4ec4231c9d526e00d8114a9330e6c5be51f1885247c4710549795721b0c40093a6a8e30354a385495893a127c86c4e6188524b2c23b8e60a9272e945aa8e21173142ce04890b2a9230b440ca8072a91f2e345c48b6b20962ce2a46c23727a1522e2ef85db09fa0232838c8fb20e13e0644888331f0152261628c32a877162c43c943b21b5521e2c48ac4a8fb3c44a3e54858b122bda237caa9058e11baa41d1db113e228c74b87df08522edaa40c3d5045a0dba8e3c3d5238d51fe1e48e390719513619084de8da301bc2d986d0a287224425480890c4651326d8c81d0fe251f20a5cdb12286070c0a5547da1d21f4c17487a0a86f22442c4947b286e30aa13ec58904f951ee621881ea13310a4681895b25960fdc3ee9098a84b1b04a12408b894e343c0455479a3ba2282944c58b25113e865e5942b1f4151de3b294729f6b22443a588de959b18845664a3189523ed400b8013146151d6082803ca8e72ecc6998ba0a8e303341ac546fa74a450aa36caa50e16222c33fca99117919e633f867917a151ae0b8808c84fb2b1413e498d8fba4842129c25313194b060cc819b06d13cde79b92c0a8d32cec59e8d331699519e48288c109d207bc616546586821072a31c795197a047a70cc2f708311b463668e190da1518600c80f0a8bf1854321545d813e026c3b55311867a4c42a2dc3c317254ea644f8e8b27a9208640f88210029436e44a801d21b5208641093a8a8b32e8474a8b76a8af08ac15082d6a8ab0f840f984e8a8a7162c5624fa1973634cc5d6427d912a09f21ebc34307ae3e840095451912a312c2c187d898970cd46258072a89f186c44a817106860f5c696841f0e9a0aa40094d0f8682343aa26c34307ad47d625184a121b109f696e91f48093012413e5447866a4754a23544b813602742644d6ba88e3da46b554499e5e22faa23c8950832105c0b49445854601caa21c89515723512963c30d258d2a161628a848d0314443f48790816302c45a08681177d4e8e9d1838ea883510411e8ab921e1510616887f9046a3cbc2c19200a87f21c45c8543d8dea1bcc6e9543b8daa065c7884cd588523352a1cc0e706dd50de0cb86d4989f35c46818e8b18ea1f74627543396e60e7c5c441b5836a50caa1ac42f07ed0efe1da83bf166d50ce0d68126a8634c7c4bf542f88960b2420b497f867625fa606cc0d180550b696e8db0a8572f2c5df86eb178550a622b8ab8a84f128c250801490ef26fc11e8ab887af05c443b91c908321b5496e92cf0346169439243b187ae0ec286cc01321b14b3e37e92ce903f162440f92aaa84b472496e4e9d80e23a72a11c2d108e55086310801702de1b52a0fcbb908722df2a0ecfb9214d506e5e885f3177d5066020803d0cd1505e5f785f3179550565b18bfd17e62e945bd8b4904460ecc0335413a63e106aa08c2f905ea1ec2a07d1c114b55026a048b7ea81b1d243a68016a8171ce439e8016a8132f2c5ec8b6717ee2fbc3b08b4ca80f2e343758b88a80b2254944539f978a2f4c33b8b46941328249cf540396e6088c5ad4c0d9726120c5dc43a9981a0e941d48b56a513188487f9289278a005aa00c8f114393cfe1a08f3e9d5f0d0475753ff8bba17843d84fd186823f449fec26100294d9e9b38b66a7f74fac5ea4edb866a112476d4fd19fa20052204c6d108121f629fcc4131e41030643380c0a7ef21c45ca53f584ca0e329f9c89527494fc65c88b5320222e129f7cc1d0f213b4e3ef8ed2a7db0c4c79853eb97fa1bac5f553e986da0d9c1ef80f0818321a436990ff01814f9e43492c0a7cb228c8ee8b6d1b822e629f1d1dd279a2db29f0c1071c814f7e30d87370d994f76040886aa7b70e340968394a7b32e6c23e8baca7af07d43c140bb817600f2853d0a7175533a630d8ce8a7ab2ea45d086eb17391dd63ba84e4832306440605289912a4a229e9c0e90c8d4a262c49288a7a30ccc1e18366a79f22542c487390d990ae642682b9108943765a08b5b203e2eba1fdc3fb21ba0fe29e6c43917313dce0ca8f72a7932edc23b8b90a07b)))) (q (q (q (ReplayFast.packedGroup 6 0xf742b255af894e4692acbcbd121ba2f52a5acbbb16ce52d45e5544f8a921e9a987cb1f171d350e6d0801498b72a1420e46c9a61e2264ad78c5b068221ac36495b298b7186ca2795972b5e4c3cad8816f0396022444c8c5b1a8556d65ff8bf90f6a2f32ad8d5972b61513ead7930f113256d443486c9289e56cead98015054a27e420f55b591321db4a2755b383963abaad8c2af2ac5513ead795b12ac627e4a2782aeab631d3498742f385e60bbc3d447718ee21dcc43e42f985ea0be43d455afa61e3f0e2ee8fc2ab5b2fcc5a48b63005a2f1aad5c54d1d99544ea898bd2ab530a8c3fb87d2ab4f20c463555a58aba1e027c4c06f1f11568e2ed85d71c21568614f841cab3f2ef48158b68ab3b124c4fc559b8c4256663118a8893f3558c04189f887af38641eb55978c460d0c99b55958a8649b2ac9c9011a4d5646a03948eaadb005c00a956caa6b2f6c5e68b8116d22d3c0168bf8a9f3005402086298c5231aaa74c53f29f135aea748bea8813102462dc70926362ae43858899154a0a8ca9a45659106159414844099132316c4348d6b0ffe160c20488be98b72264435944318b6200445f55638f5a32a43d3530f9132186c987876d10d60d0cab682af0b16558aac7c82f01412b3629f851b159956362ed85d70f4d177e3d485df0f59543ea2f950ea9c32424a704def87a237ba3bec9090efa5384028558b85523112ac4cbd917ee2f2c5bf8b67005a2d32ac3c32905860b3420b558585a60912ac1c2a31e221f62ac0c051052555feabd879b0b4e01caabec5a70f3535169678d44aaf71e7c169879aaaf30e64aa15421811e0244a105577892a238aabacf51277555ce0698354aae301bc0368810aadf2a9c5738b21186d55b6020803d0cd555ae1ce8e50aad30f8c643554782160f4caa39024a8ef1baca3481dd28ed386670c841caacf218c42c82f30651289647e8a24aacb044c7204f3d991a045479e55638c3645ac36a556191fa48aaaafd55f177e19cc59f555f8cde19f45a0555d8ae615c42d4860eaab72eac8538bdb29d62fc2aaccba117a22ecc5a28b77084636fa871d0e3166d4f661f3811ca0bb2ebc5a083a317113f1e9ec8b9a95ff108c33789c9142e41742618aff1f8e3d92aabcb9b240e2d52aaac06526c52a563398a94a12f1d243a68015212d37be19d84a11bdd554e1cc83a116a1554611c87a2aa9f1c2c55c8d292a9b08e43ce554ba9862ef2aa4c2f30521335e0858cd68a6716c4299554781060e42aa2c661028954d6a9a9352aa873894451512b87ca44aa732c23b1cc9289e513862caa8348d4560553f9ee22f6aa9ec335046a4c5aa9dc06d047a2ab2a9cc3dd252554de19a91d523da0da411e80e700e5312e3fd8c4a90ef22643fc88770f3954d6363841aa987530c60255338872407a185c47f06161322a98c5f31eca2132a97cbcd161e2e5aa96c4a911c551b627f9116a85307643b2514383aa1da270bc33b1c2d2896a368a24952b262c4b489a91529289644c88b9285222ea3a8c4a90ea1022e045834302e228923a8c16f1d5e023c3a89421228554ae3548fbea843162ca10408b913220d4154808b2a53162c3ed552791321d3c53985891066319483a90770daa3a74a57840f0fa928c62538a30aa4b3a74a5755239f322daaa90c6a31105547e47f90e8aa3b39fc714551b83ba435aa8cc24923612c2e1e78b0aaa2f0f8c442477d87c61df48cc5515977a36fc5a75513976a36fc5a355118ff247ec1748f2090c3218477fceff10b547fe1f286a923fd20ae24e88f110562382a87c3af167154362118dbf1fd22cd2a85c2cd10bd542647e9220aa0f1aa47855505803600741a255038b5a183aa80c6a503da1e0a2dec5cb0b7a212aa7fc47b217553f606a86ed0c59501606a862ca6933004a778bf4886710c421943d791320f5a97ec01925f94c1633e9304a12f1d3484b40238136008a099c4ab026530f61a08c3ca48f20e491f4c7387b631ca731c8911cc5469e2c59404a2d344d49a44d99911e3662874c889234d358e19f916888a7114c9234187830e358a7dac82d1f6a223c9118cb311be1d54874547f91be1cec3a288e1039643a604187b1010e0bdc3ed90e90b4e464254ac3af15290c5e1d7831695431e5c550477d921e1df21ebc17107ad41f61d7907ca5fb4bf40bc529187424a42752c8931d49339e34c91808047008c6734133907204ca9bec1a126f930f61558c3ca86f1d3ca1b5425893251fa35fc6bf2849510644a9440a8432264a10402d8cee00b2a7dc01d100d10462a084109a8b225c6a242e3912a0b8a6ecc6731bb153e600e920c9cc71d2c7314d9784ca365a79bc8691e6d521e44a9486811720d404550718e8e41c2a4bc889292d4d4e44b935298972264625516f8c3245ba83bc89120ed05ce0b988788faf223c3eb4e75866e39d299ac74726694d2616a9348800b222400254db911e32ca92dc88924b5491e19992469b5f09946d7541d87e65072a2fc4bb29b5495e39d9256a6d31c14a2f4f3f912e3cfa757c8971d5d301e1a38c06a1030f0484041879116061a90dc33726d126fe44689be8373190490d41918372064253dc4f514f544d616a91349a3b0f8468e54f78136027426554f583aa1d9240fc7f1103d53ce05683faa253417c89453d9a7b22f0c5d68b7121522cfaa78cbc3175a) (ReplayFast.packedGroup 6 0x2d3c06983e3177a0e5c5f38ebf17e2460460284390dc655e275fc87d1bcb2e045de8b4f17b62bd455b875903ba4be436c91cd0ce6301496d9055140a330447e872d135e24e450a8bff20e60c2c6f294d69d570f74a714ea99aa6220a752c33506d247b407682d300e5398e3648be69cbb10e41899261098530ae25d834727c92a764338687232645349d24a09973e3a2c5ba49f397063a2c5b5420f841e219c43485df0f5220c43e490ff002922465d38dff16f91cee33186670ea61d5405e803d1c8220d459546d19e221e8411e82352402169403944afa912436a219cbdb294e2fe20a5d5fb17ad022e0a58d07003e022c5048ba7029620cc92b8c0111221cec04988df11f62ee46158a611272239c04884af11ee2fec23a86d100ba521c5b292cf202210cc5be408b811622440a5873b1d79022e0a5873b13e6022a3a8c3a31695022eafc814b11da022c47d873b1122134c8f38eab0c362a7408d408b803e022c3a84d8b8fee3e5c42d4d45847a1e72615d2cb0fba3e02504c5891066052c39d889118ca41d46a286d528a651aa4f9c4d3095641da3a5c23915591c9625288e2886702440a5873b112253543918333278641d411a95a3141110263f28fc082e747745b6414b829622443a595f908121b2421984d3105a11d40b988df11ea27cc3d38f6f0e4a41dc8f38eab0c36449c58d89830d9e199429582150dae1a543cd87dd18562eec5cc8b8516de53440334c2b985632dc6c592cb213234e44e3950f1cb9362e5d094cb16d932de5ce905d00ce2dca615cbd917de362c5d447258a861c924f9c40911221d2c0a5882d11be23d42698c5908661b24afc86d123ce186c36789f30f5129cea678b9c93e73a74a9293f88da3134c4489077095a162432786d129091d3e2148e91246a2292392c14b26ae177c3928c6927865282392c6c911221d3c47a94d48cf34ac49f4443d88ee0e641bd443388121d2c75f44098e9610ccafc801f08121c9486c8679087a32da392c61b0296224404888330b1234b46158ea902ce1c9436887d0903f034caa14679803e2fb40a58bd7086630043758409174e1d2c44884d3105a3ed42a6854508ea52545e48bb9123619bc699842914b629544c58ca307ee0a543e987f11c3e2fd2219c409086616242a68e628867102400f8bed2bf21d2c86c8ee717f6052c5eb861b09a620b40e390e1086632dc33286d70f1614d42a2866d2bf62f247068e46881f4e1c0574409803e57e43a58409081e207c3a8440f8812007cafc814b0ea220cc2c48d2d14e6549c632816902e2103c33c89f28813007cafc874b0811207e419881f1d4919e66218c328ce319e45a086711689510e74e94af21b5302e6058ba4a87b004cab64433aa222fd2218c431287a10ca753c8e71d4e238a782c20d04cd28265048f04a4b32f445d78b73220e2d0283bc4d31a2b20b425680868813345486c84a908113456448883311be1624632907520ee510c45882a30fa9319e92c8d149153304412e805d1152319aafec1dd167d57a6011855a986f142c61b47bba3162fec3dd8bf2a3173ea48c58b648f731ecc5fd8bf30f722f1a3d9c7b32bd22f22afdcbc90a1e2fd2610cbd118422fa2afcc74b2be9426e214909a98172e745d08ba31c8e2e6a3dfcba1171a11dc5d947b38f661efa1d2c3a51815343670e8d0c88e3109461a4049862601220cdc4e109ce4c7c22d82d5033611c2afbc6eb27c9577e1e3833326c9506ea0d8bd48297577c0a555f5811e024c4fc84d2ab9b57340a25171960245c457e47bb8f762d8a6f3cba11676379c5cc53c391224432754c0910b123aa2604cc0718122df2832d3c320ca2cdaaf9c0b71511367e6cf80869f0f0f847c355f197fa2dec2178ba4abdf0cd435f45998b32164c3b155ed8a7e13f2a4fcb8d1672527c5c247518ea243629d0c8790d9a1b3c2c1816318864e82af5d02d10b957762189235208953960cf8db0a3071a6c8c14f7586423dd2a1bc323046e0a4a9c7c2330f3906460c881429b6334a403988bf05a21e7213ec3db2525052e448874b09a609f40b995dd029657ac6d8863d29c9052e7da95dd0c2a50dc47b874b09a609f40b9882d11224e3c0a5870725ba1c0c621860b1e420b0c42e414b89a622440a555dd8e9657ac37d95dcabd7134c30a889118561b3c0e189f884fb20b43a588912b5e09f46268086abcf281c3d355dd912220b446f84d32bba4b7438294872bce246c24f80868f7f1efc5e255e98f6a2fd2af3c839234a237c24e891aa02717b480955e586822a22af1c5212bc31db443583431511577e3a58e70abbb1d2c99e854d09a6576e25989f883b7076c26254d5906e5352aecc8f110fd575e5f48bc5209a2d1a200c4390801575612e93629b9f2eec5b38bf71752373c5bf55d3844657462119344ab9f0eb459a4e25887255e2200ce25080157360fc8199033a191aae5c7df171d57263db92a6aaab006c00e83451f5d5526aaa8ca92a914e9630a93a4ab8f1a847b553a5a74a191a69cca5b14c226a449c8d391cb957168a687da9a7310e41a7474f91221d3c69c55c390624282a42c895105e5212ae0cc69205e08fc038852aab7f09741e895bd9af63c7aaddcb9b174a1f0c5aa55b9ab1a13e4ab15379a6f22b82adbc8310fb556ce47a8495244556c65d78b5b177e2f4c9828b408acb)) (q (ReplayFast.packedGroup 6 0x47b49ec8d0911d21a1c44183d111fe24fc65f861323263bd471d84f30a5a01bc07780b724a14ce649c92e990e2457271dc6130cce198c0e48e3aa3db3424343861323da14a429092e91dea47ec11c822f00e6038c64652e998be22c4aa651ed9a12464c62f88b12aa14776211907b1bb945765c68b6b16722e148848b829fb71b5c8c94f8786825682756d3b300e538ee92581150c8e006c512c7170a5924fe7ee8c991ce202cc08791390eae3f842f0828506c91df645d88bd1002317a021c0431d6d011e3f092e88087153c2198bdb17f2262c5128043008e2fc449f82230ef924fe4c58bf917b6153c2198a250086011c5f8840d18e235d43becb690c5e18ac06986eb169e5424602453b91fa0012023c0430a9e0d1c7c38bbd0efa534ca9a4043944a153c2198bf9081a2ffcada804317e214ec7568c04808710345ed8ed10be6156c6388043081a0854111822516d2468c5cb87911352262c5988ab70fba1f7c602862b11121b5c82f88bf127e108473d80468a772f6c47f8095177a14ec7ed86a710f928962a7840d22ba2894ada8e3b180928965ed8677169e19bc5f8866d17f226a447f8a25210a14ec5de515d97b619dc5a7866f17e23e1ca698bbc9c772f6c33b8b4f0cda153c2198bf917fe1f7c8348fbf16d1289647f9003210a487c5cb8bbd1c762da229dcbf917b6007c601854f0866108421c8423180a2eac4468a252b6a375c3378bf111fe14ec86ac8bd1002315a6ebc42113161034317862b069a1b5c8ae908a944b108c5d58439180a153c2198bdb13163e1c5128bf117ce19bc6eb4f879f0e153c5ed8bf9097610347ed94e116d2088c6ba8c709fb726a4a8a4f878872108c60290d5175503d608580f49c833efc44d875910ca2ef448b90c5110600ec1e98e410dae191c32180df01d214a429089f11e9b265c793d38f00e539065cb843910ca55e46e080c714b6191c32489a90a42047c10a8aad033a0514082810919a6350c4f84d4190ca14a40398d41170208542938bcd0a421a64912864710fa220c06380e3121a24241cb89f1177a2ffc117843916d20d5c3e18313135634bc64b4d41a1b2343611e807299b70d0caf24a758a4e1a7432680c70f3e08541ab495184461edc3ef91ba8e3b26a46df8bda861b357418680cf1869181636f94288bf32f4c5ef86d917d116167138be517de1b645ec456faabe2f0c33b8b448acf2de45ef895117d1145e44685168a77223447f8517917622e422b8c56899f247421b8dd287c344d499c437f8a461932129c3332b7d07aea51862e82770174608849918c104062928f110f35010629f851b0add00fe0398d291e4d00561f0804d020201049fc837f04a601cc00a832719b6347409d806503d6050c06e803f0a7e528209dc605278620942d8885c802b005434f804104a601cc080804d07c24fe4352813b067203748f68013269e3d342a193c31a1a16c426782910a2e112420987d5009a0f849fc813b01ba47b441780128a2f0f8409d80dd09b30ce41b444cf89b20da209dc04104a601cc1f0804d06fe005435484cf027614fc6a044cf8a2e350209dc04104a601cc1f0804d06fe4fe400a86a90202350429d91dd002a04ec020825300e601342b785ad0d3e1a947628d0d099e0f849fc86a90a7616143d6856706c609fc26f84e9093e24422b3c25307c201341bf8c7d2401133e020825300e60f84026837f27f200542fc85670e3a0374267853f0a2e15ba52cc86909f91c7622f810107c201346908f4d29020ce40f5853b099d159e22f86a50ace158c70e85ab0b5a22fc4328a7509fa037426745f988be010400a869f0d4a0f841938a59185a519c7ed85ab0e3914ee28b80170a764d5a020c10107c2039c0f78f4c807f0f84026943700e60f8402683270c0a33ac2b78517007d005600a85f902023e1c0f59562802b040402683e1029203747c381eb0bf2005429f80408bf3390402685430ae617e40398253846e0c8468e4015845a094c00a4f798b661c72720c3e101ce07bc7bc41018d260f8402693f9020239042a185730baa3622080c3e1009a0dfc3498101038e07ac0448f790a7e039c2b985710b52116ca268072a7f3096c18e8290a7d309fc3d653c38a864d5e2fc856ea69f49cc2928ec49423116c5088072a59320bcab151ed820247760f58f4c8b0b219429f85849af7219c78f825d1af54386183847922a1436686c869d0a4e35847ce823524ad4366076806d179a43645a791dd177a43843438d87172e0e8c8f6836d1cca08d45b4804525921b5c62f9225032e2fc433e81dd24ae3e74290879913e221f4062891701f2049c4b48a170eca1dac39385e50cc6043c9cc8a0705e6217292bc61724ad4b2632686470a42495e30c89f0a3db03b40d18ef4a3bb0f647ec90e190d24d3c29086871f39436666c803b20ef03b41ef86a125920532839c32905da0bc420b4f7f8f363dfc431856720593f0622f890111753e5e3158bda9f031c4c7974f238cca0424a1e4ebf910626c61f383e307a20f7475f86c92ab60f441f18ebf0d92429c5de83dd17022e5c5ed83e7169e2eac2118dbf134a328c85d814f0c3626b46b48cd11362034c1cb8737023656ac61180f9179a10f433b82490c5a18bc09186d709fe10cc0e78f2310fa1ea43c0879b10a252a275fc3dd17022f6c1e88b9707ce) (ReplayFast.packedGroup 6 0x2eb48758b9a88e311c452f8a1b0eca21c40ee8b8488e3226c45188712461019629d8c7b021e322444195d91be219b467f80651fa63634646865707ea1a4402884710e562d0c5d88efb173d11c65de8b4f17560774a448d32884f109c2384efb821e37c467f853b1a66298449c8a5b131610a423e8c892bb23f4c63d88831b1a0fd434880511df619b40ee915b1cb2131c1818fa1171e387c5c34fa19b522d6470f8b609df72ebc5ed8bd9173a50f45a08d3308fa10a487581dd14c20ee449c8b5b098e09747f34d8d97de51cc52d898b07ea1a448674657980a1cac5f240659be233fc441866d0a7631ec644806517a22ebc5ec83f5168207743b28a151a0634cc7d08b9c80cb043c6f888830cda14ec63d8c890cae01945f48d8d1fa60794a3940659912043c29d88832bb233fc3368065177a0fd43488b4f086636860ee90190ec90196644810f18f614ec4418df10cae19b46d08cc11316285452d8763113e228c2f287dd1fa6476c1fa8d11103651dca34854b0a9a194442e87a905e6019443892df246235ec77d8b569fa7220c7d0cd11112e19447634da19912043c63d853b110637c467f86570cda0fd4348862b1b420cd43648fd30a1e2ed45a38fa117bd3f4e5d68b3f17823e860ee925d0eca031c9778a149b4336842878bad167e546c7d04da1976a2d1ca8d91da8caf19b45f78bbb17ee0fd43488b4d179607743b29057142d14ee29d93010cad365e7e98c048caf14ec6c3869518f614ec1e38df10b0a0ccc6c38da10cae1d346cb83909b4331ec36b853b078e0ccc6f885850d923224a48861b232902ce57080b326f114ee63d853b07ba32fc6f886870b0a323630d8d110a965132616c8f11a1114ee36b853b185a220c1ef8c89021e364477a8613232603946468fdd1b422a0429680710b520ca47704c2d8d0e14ea405ced120dd14ee36b8c7b0a76022c47880050b0914ee36b853b18b512fe62d926b0d2219b46f88397021e30b440583f518f6322494b84bf16be2d145f48d8d184201143de90f7219d4a5e59e8bb516ae52145d744bfa85212fca9f50f79402279494b44bf897e2f9c809c871171512fe0ee90a7097e1cac3b28a17131618ac43893c10a1e2e1a25fcab715ea2cc45b48bab1aea2f3421980450c5628045028cc11a5e27944a68939142a41bc2fb90e1097e21bc8094c5b87ea013c63d810f191243dca3385851562316c5de8bdb169e19cc0ee94891a66227c5d587dd112e206c76387d305564e5aa44cbdb14b6297c4c58a1b0c561dac21985e51cad316e63d8585021e0fd46448c5b167a2ed45ab8baf0ce652166888efb8a6a15145d680450f7a143c77d4c5b87ea3ef41fa8fa518f6161487581dd10e22e247608b8b170619cc3b28a151a0625bc44f86b30fba316aa35c8711809519e6c8861b289b344444a8982a87b2ebc5a08bdb20ba43ac5ce5297a52e155a87bcc7b2971433e5e88c210ade18aa62dc81b112e43da616c33511fa22348678455117630b4958819718b550de5c28871177950a659c8871169d4f9e40d885aa4632e149188b94a75f107420b81c324bd429e853941d275d4f3692e862f26b32f2c2878bf6a6732e2c2418bb0821f043c11a893a821f043c40d910f8a961e9a731cbbb0dc62eba6bfc2f31afd19ee0498328821f2a246698e63021e558c0098ca90a8a0bcc3f8867a914b10a4452467b90ba216c484902c821f187c66983392a7254ec644808f021e0ca433d9357221e362481693589cc72a2430f8c890f521eb44098823104e1514503810f18fe4d5c88789971cc64ce2887c33902be443a9abc7430d1a199299cc79b0a8a334c1fa83392a7254ec644902d2ace23f49ab933911054d5e08783390d0e21ec32a852b00de07f40e6816b2921398e087861f1d920fd419c953908ea12c425981cb038622343648665018a19b434693571cc64f0e4388bf09cc7031c4388bcd180a2ef47318bdb16d22d3c02281dd1f4a49749d9c09702514d5e2c28b89172e2e5476092cd119919ee08787a504ce19ec0e58d34a69f18d431f9262a6734f9c3ce8cd3046a0d8454491012ac6004c2a2882705e657aa880c61f021e440433249d593aa27644a7805f0b920ae28f6cdff279a39e281bc8711d832e343958b8a9c771a1c3098e3b018e191c36b93e526722982558d3f718090c5e3438613062e191c32485af0a5a006c2798b17022a25160e48662862f1a1c30983170e4e4cf463680b3162603bc279806f0a590c5e343888307c60e5c49f934f062e30145f78b4d172a2dfc5dd81dd090647b426243179d8226a452d89ad143624fc3438883072e0f8c9a78317156e2bd45988bbd17e22fe45e68b4f17022e5c21c867d03ba3e2c81b87690eca120423f85e90de2253c5588dd2862f1a1c44183e304d23dec9e092e9236621c46128dc115162c1459c8b8d0fd21bc44a283169d8324fc3438883072e0f8c0638ec125d224fc3438883072e0f8c0638ec11ef647b41a8534f818e27244d48ec11ef6031c4e489a91d820d448f692e990e22e128f6c43927ed3b065de8b812552301271dd2e9139221c44d48b6b170a3b045c1493f8d0e342447488ff11064f6465f83d1127e47b471d87170e0a22b4343861310d64d3c7e187570392199c2a5852d0c9202dc589534f8d0e184c99e8c6d0a9602f42968b129c77))) (q (q (ReplayFast.packedGroup 6 0x1dec6a7864c81471e743cd82810c7a16bc05150198ff2222445c879b0b5e2a0a724cdbf1cf62e12526c8ff22f527b644488bd0e2a3c224dfc34708460d3ca89950d280520362d8864289f7024c25b42c983ba4062162c50f167d022619a80890c3e4cda046c3c706d10226044833508aa223416289bf059202341b494c7083a1f2c1558a8910d613ec3d3408d811a203416486c9058a26fc474890101120cd422a888d07ba0f1c4f6836d298e107470c87cb0556455a4f6c33508aa22341698a85048222bc20e93af264600740e1806f096e1f6c049858c901b0b143fc89be85930b144df808d08aa0b24694880d01da3a9433a887b0f321932164c2c9058a26fc19a845513da2934724915b00e603b415586e0a2b702242d885ad29f2456a724c9bf154a1ffc0768e48949b023422a887b29c527b604682c5137e23a44808455111a22bca718335083a070c1e393af149a1ea233cc6430c8e16c438f42c9858a20044df42c5811a022419a8455111a22c436489ed058a0a8c62f42c58cf208241628a8928320b2495e879aa83303c403986e10b5e1e6a046d4190d920232a0cc455111a22f4a5c833500323c24164c06d03421b82046c455111a22ec45e85b329720cd44f682c918be01cc33c81a104121b82044c33508aa22341ef836706d21b2407380dd26460b140398089117616cc45e4089866a11541ef836901ba0d9c36480e72646082444688ff11d20cd41ef836901ba1b2434a9515011a02243ab9418aa2b0cd4a88c61d10d54c8e19a8455111a4c8aa87c4751199542655289bea6474c8c45754f988aa0f74a71c7ff1d49535634385451ce23f867f0955ca99f1b6482694cb924e3bdaa5cc455191d52a647a94a7a036536c843d08700253f064448fc0a9471f7c7a35093992e424c837549183ba19f43b5511588ca22ea86ac7f92229145e86a8516a9130b0c14654858db2415286aca9921a951de50b898b239951a634e8d76a8cf2424658544d92061c3c0024e4d944635c4726543d91e645ea00bc70f0c8d004e00b801329f138264018e08a85701b4151925a9c8b241472250ab8ffa42aa62dcc5b22530f7403242b7a1a2120c26284c9056e0c2c2f9876922521daaa14c6490b5e3bd26adcf0b156129063458d5a8837106c43384149477290451d828889ef1514298801d09ee1e9c3d68c2305fa3c929ccd55d0baa15ca955cbdb0dd63012935c333252542469ac862a9df7218477d9392820b04240828d4300793fc65d68b710c4a1d6459f8a27011623a45e08bcb285647344918dc09dff35fc17988271dfd3f1e33081c92ac5289e5e68b71175a1d6459f8fc70d922f0436c899b8e5637f229cc6d914c633e4aaf8e15107635445138bc517f22d1c5b085f30e5601148268a17142a3b444b7906f0ab21acc28585010b8214e44cd89da944f1b645318cf92abe289c287926b0c562d3c660872b2121289e41d8cf91aa21b64531955f167e2f3454b8ad716b21cac7f887650ec618140e981dd175a0f644388b8724f211d40d58a2714d2299c4c58d030c5a031c9554a27866623344098817107a38448968ae10442031c5138792a4f30ccc1ec91b119ea02ce13180b29fe32b5c58886d9142e285450f898b0366340c49c862b0c5a3fc428480c701a2032c0359279175a0f6495592ef90e22e1a955c33321020da45e59297884249ba93cc313077221c49968275170e11d4a8c526b8ce61b646c0850f0be618ac5008cc113ca28548378b69241f1cac71451db80ca14ec1e384be928b0ccc19b852f055e2512465c5f30f6e4c1483789e91da224e451b932d1196481a8b7c253171645bc4388be6a32b2f3c5ee8b1f17c945be1ee887f1caa2f040328be111061a34343866d11d245ba80cc5f30a1e40643b5516f979e2f942c289fea2cb49e47ef515b809e15d287bc0031b1204249cc4d639822152c12e85df00ba358c544833d1e364594ab250b3921a1a8ca8b49d3a26a068c2d784f513a601ca82bc6170a42192c89a87a08d732c640458b308b87002405686b90d6a170c2bc4fe7912655da7eec6131dea19242948720983b227c60e90689fa746ec9074e3d8f4e152c6c48b1b040e0a04ae0447198f611c471e8c8d17e138f67e987271c7a01941ee83c718f632244788f0b104631644728d13112642cc4fc808f2726158c4308efb8c1601c41944e3d9df63f4c3938471113601941ee83c7072e14ec0878c8918b62ef45b4861303ba36443438e711d8631b45e68d750a6a03e433e8045024e259c4b58d0313ca34cc2ab8bab09fe38f43244fd388e2226c032919b07ba0f1c29d8c891df6323462d8bbd0c2607747e98a151a0634cc9788baa9fa71d943b3867d0bca395c5e64fa1911e1f4277dc06507be11c45a78c8d9e1636b432a8d108bff01b439044719df601941ee83c71136230c62d84710d3a21f48cd83df072e31ec64486131cae39c42a28c991fba17fc42a87ab039245bc04187572bde323277dc065078e31ec994447180ca0f1c1ee889b1186316c2388df1912e36363098ec688e301941ee83c71136230c62d83df072e31ec64484710c2a4ca4646cd8d191a3eda6c6c53b113e1f74688881b289a13e49554c8d94c224e47de88c3214e4394974447180ca0f1c64483df072e14ec63d93291f7a323433e84710e562ec48758b9e991b) (ReplayFast.packedGroup 6 0x50bc0cb8072a9131a648588647218252060718a889bd7113c6f552d590f24b5454454658e3a296aa0bcbdb17a22f3ca0d8de0a7ff315495251bf8f3e1e742d891be99c7223ca5441f7a58207da3d7c67724ba18ac97180d101961eba310c62119c54f1e44b82ab28c94ef636e91871e8d4e4679091910fa94e169b1808f2a914cce30c86171512149c999422b845652249de53838a7e14642b5430180260984153883106014ae61308fcd0f51471e2a584158cc61cfc8b7429f80e20a7c8ea8414a2df199c7e38662a16348949c14fc580263e8e3a18f4103761e02764c6291d4b3c44370c79d0f3608f429480728c5303b438886468a6321ac7cd86e0818328e433680c1016219c400f861f0c3a2a24432862914823a942988403182e362470783ef20e24d7a298c5310f5a095c0274ea59806187c30e8a891d4a38447fa4ea58c5229049cd811322bd18a630f861d0e7e1d0c3144e93906243ea338c671272131f6009826727fd09061698240987f3f0cab14a398cda03044a2c6670cc607249cd87a68dc32514858453390d23e8a078c82d1c864a12060c545016302c45a58bd70cee2f2205cd43f17fd005600a81e700c20f540608e75050e0d7407888971d8e0cd479c8c7d06d20b4c05c92b910210d762d39191238d03c600a80c11cea0a1c1ea88830cda33f448688f503ce018407885b106ba21a419c8a8909b7152c27e435d8ff601c473a87dd0dc256fc063953f0b0a18b44c58a5b2b42227c9fb40f1802a030473a828719fa243447a95c303ce01841ea8ea501e20d9c74982d3102103c60638585110619b4ae187dd06660ce47e2835d151203c4409806d10223b1428d84ff00a20a4c18184db0c6628044c58ed514b65684a1f853310962f042f98bdc8a6750fc95294171095136e3368bd5179e2f646a9941b17a2378451c884a850f570c0f380610d922254acd8ec910d62a248f4858b21fe16cc9c28ea4818300540f3806107aa1f7422e845b226a112478885a7050e2254060886b0c4630fcacd428799fa133446e842107aa220c336890d11ea1614348805109b60854143922f22de4a6c2998d5326571cac5e8529b97861cac5e6522f97f22fa43958bde8a67143c3158a011316312452d908b11421ed45fe4287850e2ffc5a78be717b62f345f894cf17f10a1e2c28fbd050e228452d8a5f1316286c4388b8f170e433c3b18e1f28350a1e5fe8bcb17ee2f945ec94cf17dd00569ec84630842018400a81e7050e3c448a387dd0f72228452d840d003e2fd40a5879088c70f5423180dd0a662a2419b932a8a67152c2994a11a8361d8a299c53310eb20bc3d345338f4e118c030801503ce0a1c78885330f8e1f24418801307aa21d41b3886914b24b7a43ac0dd045a0d74a888a888927124c20b44d9905e12e6418801288c70f540f382871422169c7888061002a14cc1ea84d907aa52041b48a89055e2962143c06f00da117407388751021079e1ea845f03ce1ffc5528801111207bc07383b106de5204840833506722a2491788ef1162069414384df08c6070c25c817b0b1656da143c31d050e47a40e08142a45f13a4271831d050e48bc8f4427f855e1ec4778808283cf4a6c0f3845f00c20f5486585b3270a0dbca408a11055e06743d6827f09d14a6e1ea83391a42038455250b190d20cdc8584d0b97161b645c645bb8cd619942a286aa83cf22ac458845f07aa2a940f380e11a160d9c435822d0c3a16ea685c8ef1fae342a778c1cb1de1079eae18aa508be0f541b7836929020cd419c85bb055e47a43d681e704fe57928f4c0132b7247a27ebc90119f901860308ead0b6216cc94d8fd704ae08b410987cb0f510a2e193828aa537039430c864a9faf018475685b10b4e3f5c54444db87aa136c67e4fd78c2e0abc27e4ead87aa3f6422d8eac9a170ccc8af406180c20d7419b886901da03ac07283d51512342c7eb807306420a4c028853f2bda471e3e487a69a1716c428c807300a2342a7ebd5c310d2169c7eb84fd2bda1e94028828e80c3471cae1806125363a928e3c8690c32185c9e3822d15113a961ea928724e6471c408881b1fad01861ea928711121fe455280610ffe317c690836f29023a94434833915120ba4325851909e657143d6882f04fe32a40f395e5834a070c26f55b58c26192aad0c89f180955de8c88d109997206c03780710fea21742d08ccaaab722540b186d2a74322549d04ccb9996556c3ea556d8dae227aaadc413194d549e12e8ca6997b088c1cd8e51197a47aaa57c6a718f151ee5eb86e317c5209e4138825002534b6792866a8c9f34b42c488950e92186c3668197105e193c562947b154a52ba2cac5951ac9332e44b8ccaaa3723d4655551997be1edc5ae551797ee1edc5b355158ea61d542a29513a76a004a161c2c30655382e4328e0aaa1b0f14812516d91ee1d04472477fa2da1dfaa7cc20704cd390e20987da83f70f6c11d827d239e1e7c19c851b151106fe026903f0216390c0df81faa9c701746b1825d182231840e383910a9638e2a37c88f011651bc3e987d123c601c48c8546f911e022c3fd87fd2322478c3ed54198eaa1d4c0095323982256fc95ec33f067a0aba8add2dd28dd2c4e434852116253dde2f986dd126134ee69d80129a9f1f0c69789e51c623ddc2ab477b9592149c645919b0aea)) (q (ReplayFast.packedGroup 6 0x226c3ce821504d62da443e86131d522f341d9834f00ce26ac4d486d71a5e296c32388a101de01b44f880b71a8224d46cb4d41921224345ff92d1177903be3ce879b068e08fcb0c8d4101de337a135c613175618946178b971cb21e6c3ce85290a42085411c822f00e62a2407186470dae1c64602806704d6495a72ccbab0f161f7483687fd180a3a2c52d8a611272396292bc39d169d3aa634e90c49cb326a4602862519b23aa45a78bab085e0e5c1e883e306a22e5c5de80c71cb23bd49128bf099bf1e6c3ce94c5157a2c4e53d85db0fa50d0e1a38bf906861bdc30a9257104218d48368c048c6b0d1c37b861524ae20843fd82ab10d2225c1cb871f079a4c7caff8f3f092618d424880130f3e53e42ef482185561e6cb068a7b24211c7e5de84390fba1fc47888bff184a298449c959f08ea3cfc0ca8eae8687225c1a38bf90c4a3364309876d148e0d0c5448d5316251bde44b876d148e40bc1a18521151118ee00e801929421e72077c7dd003a006431f86d70c7601c4036938f0a5a03bc5fc87df17fe208430481ed0e7a1e0231dc63b0fba225436b86f717f21f7c5ff882105c643fa37bc63f0c761ab43ee88950eb2167400c86d70c4a2cc455b852913e21c7c0be8cdf0dee1cf43f3882117fd586644e86d71136365c44a87dd17e218ec31f80c72c3a586c0c9819f01d258645a783511ae2271c00f8c0310d639dc1058b970f3a39645fc8bbd0fbe35dc5ff561d8c7618fc1cb961d0da6587c0748b4f076e220c601561f8b061f7400c863b0c7e27c40398bf920f21f7c40d8bfeac3b1f7400c863b0c7e064c4f88bf90fbe2ffc41081c510364e82b0dc7dd003218ec31f89f117f21f7c5ff882121fe160c039881b20f158669e38baaac2f23fc801561591124352b09d60310d5461e8c3889eac231a8c48b44fb812213ea283c9210a0e30d2b07c33508395836432960b8fa6176c3ec4f8d9f1a225c19a960b10d6184cb0193c70556531c1b483c701f5582e44b833501260aa420b82ff10d6582630e861b2c0f1f4c3ed85a70b1903ee44b8417083a4b6c0e180fb00261d4c41994db10f619a42eb87da9f1b225c19a8f8d08920f645428369082e124c20e8491002602d40c9864f02e958160168bd0ac07187c30e8a88ac03237c4708a1d0396004a96bc43925ad57fe43e888309a2135c79f55f9a3aa0d7c32385af0c91447644b84a12239552607481a30c8d544e18987b704e93c9e2a68fc3267939065ed89918d422642135cbdb0d42264435090d9170221f47ce8527172e1c445f8819d03421e2c5de8e4108720e646e08a5b14c226a44da8939023e33645b4803b042e051407c95e31756429c135843c93e3190c86085291e223c9c4f84ccf87ca333aa88d20717794b0e36c8be717021b5c961861b10760f7465f8d7d04a60144a888cf722d6260e2a58982aa231d243a686552a92544aa6bc091012612d28b9cb8110761d648b98bcd1afa4e664d3930d8d22151402793990f4d45ce5c083f50cde17cc2a78625177a01445a79283142e285450c81b31da23b548b984331b8545ce5c08bbd1076424c5b491c507ba08ec4079212a1270c4c3e18d650fba424a8b1c6d917cd35f66be893f17b535f63128e550d2226c246ec3dd1ca9159603289a7066635f446e825d256e071c11b84b525020bfc2b287aaa0fb21ec4d84a1194222f427c0d0e91f0227b27f8ca17142a262c68193cd261a49ba717c34322c537965f0919517bd214e364871b0112214c4748de5170221c46f78b6a9bcb1b246f2871b10a623a45f893291bdf0cecadf4de59bde1b2438d885311d223f4a8880890dae4f646f28e2f1fe22edc6fe8b489fe31b2436b871b0112544442988fd116237bc9ec88e91bca38bc7f8904b167a41f4aaf95ef22e618aa83ec691185e41f27f8ccc1142a38a47f88691185e4ba483ec8712bf137965de8be717fe2d3c1d791cd1bca33045cb8a1507a24a0c72a8ff09c5f1cac5f08b4301a61cac5d883af03ba19cc56f8a9f0e6238bc5e08691185e3b0499c907d086e10d43168a05198224e450a830b29ad38be9418e2f142d57ae5e38ef717e537be9ec86c90e36214c4748bdb11fa54444388b8907a237bc72a80512ba94b6e20e8417038612da518c5a52321214e42995110d921c6c04486d714624b6c91095eb10fe0f445c295f996d637f459c55ef8ace57bc5134567968e159c5da55efabde57e45bd94cf16e957e628795ef19da2ec4a678bb6abdf3bf45a44ced81a607746768632abd74b6c9158b8ca6c3412c6608a151bfa4d8296dc6c90e3621fc1f388532a22022444686d72b7221c496d55e596ea2ec45ee8dfd168556e66598f5323cb12a4253801294631b2438d888d10fe0f445c4887117b632cc51888e323ca1d540095561906a5062429c6c90e362234393885317a22f3c3958bdb11c6536c51848538e4e1b2438d888d10a63b5c47182ff095220cc009503796f62cdc5bb8b6f25062dc2429c7272a221b2438d8089111a40dc5f38bf1170248845a791cd1982285450289af129a2fc45de8cf9179a1b5c5a780511bb203e49cb9561172e55ac73d82150842214c45d539797e22ef45ff92838be65242429ccf910fe334c429828304ae21849cb928290a70a3442987a8a06f1b249159036aa231b24ac9871aa953286c826542f8832) (ReplayFast.packedGroup 6 0x52145a74dcf973a2cec5cd8b55005a2e8a65bcd770ca23442196cb4517862d7cb028be88457557c825862b058a2d1a07dcd0101f505ce20f92af082d03ee07d873f0e86004c32d861f0c3a569a07dd60302e61a3444183e904ae184c43e8c6b20fa21a4028822b29f60e5c90a8c7b0c3e373c30d95c3065a0a3410a820926fe03ec2898cb727ed4dfe7c4937f284532de7b890130dc602e49f28cb714b658c420689a92c6a4f045b887b50fbe422aa1cc87116a5373e04894ee8f0f06f43c34173ac6e573cb0182630d1a31ac309861b0c3a219463d92151c1e177c3d4865f10263c6c23a89f905760bfc0de85131b9e05cc5a48b4116862cdc59a86e31cb905ceae784750a26373ca1c953514e635440b9843901a6550c8f68dbf0dc63a5c6b88be116ba4fb64e3912282e72dec0b98b5127da2de2a1cc4751b9e07fc6348cdf042a1f743fd94390dae55b452d8a61131626a449c944b2c722b1c5438b7b16ea2dcc5b890450f5d58e696b80671739373e5fe8b7f16ce373c5d4831318d2108c10a9344ac6f21a4adf4c478bee1b946238966ac6b10e46df55cfac662cf4ae78b36ac6758cc1d983af16ad58ce5b783b916a158c65a18b3716761b8c0334513975e2cf45d686770a25331e5d98b451742108c0698cc71b7d58be50b8a5b27ca58a2a3ec56f0c5a18ac06984ff058a51f45a3562d8b0a2dd45b9903716fe05cc73fce7f24dd58ae5d78bb320962cf2b14cbfd17762d345f792831795144e5d78b3d16de144c5d8562797fa2d345bf8bef26c22f62a2fd60310ca0a9cb044f53906620d40094c6b90ca517c7a991ab09a6187c30e865b0eaa2354635545fac063ed446b94d11dbe517aa68cf4b0a9a3842a2fcfb511ae5344a2f962587d2220aa77c54d022a19a2a68c6510f4d3396b018ce5182d517e47a886528be1d543a9901b0025517e47a886522c7238c24f849d29b6004a720d16317b51e263c48782944f289c5df435b8ff22224429921523f6390488986870c26220c928835b041657cc66d913919bd444e3fc879b23f62224a7791530112444a720c7f90f3647ec44485210a3e13d4a7780891c813cf630e801d00363954348853d07a2198c33381c91e79249e49392829c5f517ca688b6e98bb33e44748d7c90a724fcb128e2f10a62a24a7d825718ed214eb12893f242a214c30e854b0f4e586462e557d911a23a4adc4c5d98ba1fe428f8da72afa16d2b12c93f2c4a1e9c60b96032c32495a717c88d1c5d58962a2893f24ad588e5cf8b9d167647345b6433986660ce4157920cac43225c9a655f797762ebcafb8bb2a02b2cec33e8ba09e1f22ec7879014936f1a9c4db532ba6562f3ab0fc6d71add58765b58b5317122ce40168b868b5722242d554bd861a307a917cfe91ada44222d5c7f30b5545761119484a1c72cf45b7802d175d3b5e5d8847d173d2b565bb8b6d21c62dba062c0c5151123f68ae8b968acf23840e58ed6821b48bc2b38bd2807b043401e486396d62e3c5a98b8d21122e1c3b08b888eef2dac5c78ad516a516ae47e88b91176068c43e85ab00e60b34431877729ce158c68845ab91fa21fc0d18071297a1c4c38b85ab09aa559c4298e1508d1586e17e82ef10b538b65bb8e2d16dd58663488545224e57fe2f0916eabfb1a4467c8545122e2354441866902aa4d7c08483e89ffb224c47a8ffca85f10847c1926e926b186c49a44cf829e106a1abc5b3226a50ba018c0312172133c1ab42c5858a2d02a1ccf0d096a1e04048860ca5cf22249734937926e4a0a4f8c1dd074627c272cc3371cb13de61ed9438920f580c97948c188be241c4604a83917a3de445d47ff8ffe2a0a909c3dd0476471414982cf242556360d98ed11daa424aaaec88310fe1a3448b428787ea0eec14391c4a51b343cb0152138476484a7f0cfe12aba198c3348091251953963488e570a8a36242ea955c877700741dd54bfabfa2eb2a5cc51f00e54fa6a62958d14f522ce11d91c51a5222cca1c5257911253ba80ac8b9202a22ea7bfc79d0f3621f48bd855f1efe1eb49f482cb0c7608fa76ed6031db948d6194885c991f0cdc407c33915111546407846508ce34a42a8480f910e23b440746d181ce1b422a8cc570aa11b461e28368801b52e444487f921d2323c00681a30da1203e45d88bd101e315a070c0e11511481e4078d449aab15746aa47478e8a1d1a900d6030c3a0eec3488d890a8a20dcaae51e18f86481a86ac3df241541b6279920c93271f0c1dc8313085211f44c9929c9d53580c7634041808214fc30785d50f4d396643383350672480427a8a888657138c27482f106552a0e44487f9150504be72088890d924c6c2c690f10bb6214c0974e4191121f64a628abd2636214c8784c5d911253bc8fd87f901124c6c3cd88bf22a6214c88947ff91121ffc45c8c5d0b5e43524f8d1e125051d1e3a380129017202c50b48438bba0724009426b879e210a077d235099502de3098ea9179a2eac3c5862510fa09ac5b480b70fba41b43f88f110ffa30145ff8f9d085e3a2c3e184ff14b626a476880ef0c8e48945f889170be639045a7867d20dd03be06380e9297e0d4205bc26b068e1e6c29480b7180a222466f87052272539487840b78f3a08541358b690c262eac31280b7169e39045de83ad00ce1b5c32380e901be27c205bcbab085e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x31aa6ebce2f16722dac1d78b849b8f12c40e64db58c361a540848f949adf58646c44cc787a235ec72a8e7700a231ae8d18da90596091261dc6a300a10ce619b8338986f2edc5ff8f4517493076438961d171d0d8e0cf82d106c611a22fcc83b10ca186c309810d01ea08248cb88e90bf12a1e063924c8bf31d6448b9113150e3dc454385f9175a2ec45db8bb50db21cac77e45f9950e35443ac8c1d0dae1b642fc8be117822dd45ae93390cde143c758822306264d142108dd7117e28dc8234c1da87e1d644388b871d823bf45c74b23844619bc8f94a879aa22e047208b6917b62f342198bf914ff19bc8fb4a1190e22e1c5c8930f1729277e5ff8c05179a2fe433789fe92a3004c084866881eb0434b01886907a603d466b803a841304349ec8951242a043401d80f512a20cb434a82091a0a548a104c10d007603d41048b5324aa21c45b44209821a00ec07a86130c36187c30e960310d22194a5789df14222e245c28b8b172a1b8c1d6892524aa39745c78475214e29fc63494230412065420f4a11821a00ec07a94af13be21c450842b78f86143c15b4a7f98d2528410493af0f512846309861b0c3a49545ed8be7177a30143718439124a37045fc8a5b18d226a4a6e49df972249544388bfe81eb1a54309861f07a603d24a8c32d021a1a54309861b0c3a2ddc5af8bb312a20f4c5c689df0b0a2fbc5088a2797d621f447893c2942310e41d689251b822fa452d89a91e7631a24efc10d16be25441e98b7706b62ecc2d58beb06262e341d68be90446277c5088d3117e12846241934493bf2eccb0188650842108c5d0957d278e3cfc15581c324be13ee27d960892a304740864925984e254452d432d821a0c261f2811c856f1f7c60e410d8c26186c30f861d2c0621a443280fb021a0adc5a28bd117ba2f0c5bb80d30ade25d45af83b3005a2fa463494a104121eb4328887d1106240426b84d117de105c8d78ba085730c2461b906e856f184caaf8c6b056e2f6cb01861d0c3624941968be7169e47346608a151c822f345ff85f30ec6262c52d82b90cae56844ff8e950fba2fe44108baa85730434635861312020d6c6939534856f580c30d8613124a557c08680fb10d20adc15c881313be2f3c9958a11142a25bc359857718ca4d1c3d442b9a656557c4ef8a11142632ec466887108ea2e241e6826307190adeb01861d0c36184c6358925065a557c08680fb056e2d0c15c89df8dae1614497c9011add0ae630d8bc117c20ae44ba8b5c857317cc8258cc1142a1dac0ec87630e5e1cc450089e51daa2c6456f8a9f0f8641bc28582b913be2c8a15cc05f125e205c15c42b7ac06187430d861318d62494196810d097603ec43489750e561b64aaf81ff144e2a1c55f8af914fe2d2459a8e290be6285c50a8a19131625bc76a94fd0c5642f435985010a16002c48e89ef056e374a543c72b0db2034c8e68a051982253450a87631c522d8c1d98045024a03e44388b91201e327a513c6d90e56289c59f8b59076613ac82a4a278456281466089af142a56b471495d7167e36d45ac497587c6201eb018c170ca2220a196d55f03fe2c045638a8716f62cdc5ba8b7316e22e042f986d90e564134a678a17142a28645bc898b12de3b54315862d0d66140428580d10196002c48e89ef1ba60adc4038b50856f1f0c15c88150af1043649280fb18d6184cb0181ff0c3604345b78b7b166e2dd45bb8b7316e22e0471685f30ce61b6451d928310a6285c50c958d16a1043649280fb18d6184c30d9603065a557c5138cc712ea043461d82b710e258dc5c442b79476143c5f08a9f15be2c645d88b430be60ebc0ee80d30c5e2814660894d127228546ec9109056e1da407c8b9f1d82095470b49758c36184c63580fb124a0cb4513835b12e9331e5ed8be7169e3904a3b939692eb25d4aa58bda92eb1614aaf8cc71b8e1cac4ba86569b8f589c6e38b3d26c22eda6e3cdfd1b8254745a44cc78b0a2ebc9958bd91df2284261dca272abe54d40868c3b175e2d049958b5b260a2f5261dca3b168600b45ae4a3b8db21cacaf7432d81f631ac309861b17662d145e88bdd1786034c2b78cb717de0cb45af802d06b60432196c32d01f6186c309892518d62ecc5e88bdd17e22d14069856f196e2fbc5f58bc300a2580c43488530bf230843da862f140221c46248b8d0f2a0f4412a82151476084a196c0fb0c36184c4928c6b17662f445ee8bf1168a034c2b78cb717de2fac5e1960310d218b46638a0118920cb44388853171a043461082550f6a1e541558c3a865b184c07d8bd10ade2d14069861b17662f7465b8bef06b60cb265bce271be5249607d8c6b0c26580c0ff861b0c3a16ac2c28cb71c5a24945d98b4517a22f745f78dc101a615bc62a492583fe16ac71685852abe24945d78b4117b64cac7428bd8924b07fc2d58e2d0b0a552c4928bbb169a195c6fe498d9246412a492c1ff0b5638b4492872b12eb2ec497c8b42924b16ac513955f03fe38b42c295e5131a58ac11591cd217a18aca7e8c931b82201c6348abf0a02295452f95cf042a24944ab8a1b00ce25d435a876503aa056a4c6c5ab0b0a27ec4c5895714b61acc9f28dc70aee2632716c58516022b1c5438b6f166e2dd45bb8b7316e22e045bf86730e5638b450b8a151316340c3d7843b11454abe5f88bdb17ce) (ReplayFast.packedGroup 6 0x122eae1920285b71bac33785f31c5242f43b587310e5e351c40b848b10960b6ca1a4d47983e25246a3847d02ba42ea83ad3d916f9405680a8b9a964f2c9c9888a8882cf059c5444d9f81c20da2625c22f277d188e30a88950b1614848ad42e38ffa4b3c44a8f1105c6188c0b387370d9d0b8e3fe92cf112a0b8c54488790b16502c17c95b685c70b8c3fe92cf07ae22547888163041e21ac3658c4b105e4d1c2ef42e38c360b8a625c013054e56da171c7fd259e225436993cf05c61f246cf47cf816e2e021ebc6c907ae1cdc3f883d70e4e1f3c7888169112a1fec3ee90751896007c5fd8bed16fa2f5c98486eb14be286c7148bc9249a50c45dc92f921ce2d2a926c08b22bd312e7888169112a1ff462550758ff2451a625c61525ba1886369858b0afb336c52343d79e2205a444a83d7278e068c30d86ce87af225478881690c42336c3fe87f925aa15f454491350342188c1eb47cf9e2205a444a87fd0ff6475462593c70f9e41d436a86212b3141d678881690ff647549e38895066a38647b690750025312e6259450a0eb0cd483a8a468afb4b5444c90750b121b540cb817100e615f45445203ab1e004a8f9c5b309c613840ce82cf00e5468e56280f0a2030bc49b84ef380763bca823c0e90e0e191a807c61710ca1c5c62f8801274e0a84b06858c9fdf03ac9324e8da29a3e1454087d098630e84746417f8d6a1acc0bf84ef18613e9e446877d08ae2a6462f88b89f2b119c7d34ef98d421c1489c80e925cd3a3611189449b07224cadc433f80a61a5419f8b2b91d221f219fc0531f6a4f641fa8b7b01b22e445fe833f1ade014c0458be111ea2edc1cc88f317d61b7421c8d57042a55e4063869516c600ec1118bf314fe1e743cf8c690b623c9c77a8fdd033a05147c7882d165651d26abcd83069d145e44685169943152c8b74c378dae433253fc01d137b152c906433f8d2a184c30e93d9023a0e5c1ef83e5067e014c43e8bb716f62f5445588e911e631a45fe93eb12cb08544a2ce8d1b810cfe5f980531156354419f48ab99f2362468288e92bf90cfe5e3861317aa143c5b1861b17c208245bd86d914fd014e00f8bfb17fe21c45c8805301b30f4c08580d910d209fe64f960281b30f4c34a903f182a03640f2cb271379036634a8c150a9a40fc0e5954718c20cf419f827e80a703645ff887117223be400f8bfb00a60794086851f0cb2044c2519357186d19664fc85df1f86196228fc1ab09321eb461f865883cb2ffc4388b9100a6147c24c81ab003e2fec1e380d917aa3be45e38b490cee079420187ad187e580c32cc38b2719079600f8bfb17fe48a44388b9104a60ccc1e380d917aa3be45e38bf31aa2355c210845f17fa4fec0f286588a3f2ffc4388b9100a622ac28f826505fe1ea2455cbff10e22e4400f8bfb0d8b1a346c3465997fe21c45c8833301b22f54937893517c1147e5ff88711722007c5fd825316c62d245db83b91df22f1c022833300a603645ea867717d6077428f84b5022631fc13196031de2152c9318d3d10d6031c48b81291116259c7f78be08a3f2ffc4388b91003e2fec1e380890173245c43f405381b22f5477c8bc7169219dc5ff88711722007c5fd80530cb21a345f580b9078e0ccc1298d3523622c9c95b93f516c603e4329811304c62a249b88045002607dc9bc886b0f4e08f4a458d3d09fe147c03988ab176e1b141dc81dd06d2049c0638ca112cd22ae22e84de81732ffc00f8bfb0cb21a345f5805301b22f5477c8bc7169219dc4388b9116f6259406980b916c6383c02283b3205e13fc3178a05129a26bc0928d5d226603e40ee8bb7079a0ddc1ad95f08cb3014c5ff887117223be400f8bfb1b0e04344a2405397fe21c45c8801f17f619646c386591692014c06c8bd517fe3be400f8bfb16f6043406988ab12cb007c5fd8bff1df204345bd80d917aa21c45c88cc72b5922ae5bd88711722007c5fd8d63110621f4817879b072e0f3473b87dd11562edc9478bfc8cb32ffc2a580d917aa21c45c88ef9003e2fec346865917d63c6c69a8b7b01725704ad6405397fe152c06c887117223be400f8bfb09fe014c6b18c69042a259432c8f1b1a6a57024b2c0d917aa3be45e3867717fe21c45c8801f17f6220c6c3839716f6034c4b28e509e77088c1d99043131e09e24dec2af0cc23c6a06ccbff0c26007c5fd868710e22e4406c81110cce31b42ee833f11060f445b18ef9178e0f4c5a48045079a2edc1cb8d8716f621f47a289bd0e8644045f58917018e19f40ee93371e7604a27a2c1cb13f103665ff8613003e2fec343887117223c9c8b782af04c61ea47a28c6d01b23c6a7a2cbff10e22e44309801f17f61a1c793916f055e0ff613183fc9e772e944b489c922113be66a68ef917fd3bf63098d6e95b31b744b9c4391b8225cc56c4ef9803e2fec4388b911d6315147078dbdac0635ba51dc6d90a1e1ef46de40b9a7b202e41a38bd517fe1d645a480d3147633845fe93fb1d62014477c8be10d9257c49dd8a5b2a8626a41ce9573172208548d14ef9868e47344c58a5b277621c40348b909d6302e472a4a3b97aa2d24339834717fe1d645db8c3725f21b245fe8be110a6395451d40b987a202e2742c93f1c2d38be07592029c5b1a1c65f4e178d0e34244418df387c6245a122d585048a01c4a734c6b87a2)) (q (ReplayFast.packedGroup 6 0x1f36109928f07e640e44448c01112a2f5c4328d7b253a0f3c1e193e3169628e45be80d30a8109469c780de84272fec1288bc90f724a3c3e18b6510ce222444a8c0117c6084c336868317da3f9439585f3225e2df4949887128b5084e3e18b650426570c43287cd0cce3d0450381cb24aa3fd23e6c7cd2736579a3e6c865012232847ea421390ce08bc12b879d0f9a084a128cc991ce209446c452d5807a057e0af80c4a53b0f246bd528f912e2e9a932c60d0ba21cfc76152558f86358c5b251e98d1e40fa8eec8e9110e23828edc17510d5471e9d9862c9a732fbc2f98bfc857319dc15c417f804a05fa29cc6250a71311e6eb8d3881a303446234565a372159239dc08b0e7526fe25d89be99db19cc67651a3803a47a2696d6031a5944760ba94889cbb0eb472e50c18732477225fd129097d3f8e30e8fe29fdb05d47f65047905a468a00ad1290029403e1d792d69f43022c75f4cd7867a335a7a5d60327552b3619b8acc9cc718548234d258c32403a14fc341053d1b4619986d0997318748e34c55a252476a57dc33b22392bce199950c951320b47d049758c2e430230cd4972b3505e657d808082eb185c0ba40e581ca2a220b2c1651511057e0af8a8882d705ac544411182222a2206dc0db1511037e06f8a8881bb0374544417182e22a2205ec0bd151105d630c8a88816b02d454440bf817e2a22054c0a91511006e00d8174803300640bc465f803205d20bdc01902f5045600c81148cbb03641298975079a538c663401180224d72329cbfd16ce2eec94e8bca8c3f398c5d8454197c62f5c600827f98aa49ba0b9c5410d2619a2008c869002209fa091ce5501e9004600f86532c06184c08584031106197c32e811301f2187430f886910ca2d2c5eb8b7d02e6034c5d38123016219c40088bb9075e108c1a889a519462bcc23a838b1e960fdc2fe8295042608bc027857295e732e4473412381a6022c5f181231772349424d8c01262246bc1d98b6482e7022c1b884a515e605ca091c3af01a6022c5f184231ace0d4460089ad19a235a48e6862d02462fb436b81cf11da1e0a3a9c6690cce1d543a9945e88030e8c0698400997320d44198cb88f131b64a7a41998e22475c0cc8788a49b03a438885270c99458e5f38b9717b62ef43718399128918d631a8b4ea2b70d0c3e7504f867e2d2231acb3f168a138c82740b781c62f9c3fc8c050fba456c564869d0c6a02da8adcb0f169e30145ed86e322b62ef444f843928c9456e1e68e548adf557c2b78bd09fc73f8c331510da83254b40095101911e23d48b15083839e132a83acbef177607745a64d3b81d21a840a244ad911e36642568d3a9fdb1c44a444fa588ee4cba7cdcfa5167a2d5c1d38b84995f2ff45f58ba516922edc9e4932f17c12b3611a821294972f645e78b9d16822ebc9978bd0931b3e6c7d78a88901f1e0443d87848c470cd444b82ab046a3cfc7f692da89c72d143958b4287af35045a7434597c22d745f38b43173e2ec44c98bc082c713a488084e281c7038c1eb87fd02c5083e9558bf082c7186c44a81630b1650ec2a5940d282256da0b1c895126a3ec440740e3931a058c30a87fd07ae188c16d92dd112a3c44435820f068a038c525498d82c618543fe83d70c46493416dc895221a39dc54441638ff20b8c1eb87dd003e2b340b18c01174e2fb45be8bd7169610bc97c80d31cf22ee41d9839d16ca2e4c157c13b1ac5058e566808b0ff20b8c1eb88950ffa1f7483a816324aa443416d94b30c3624d428f83cd1cee32bc157943b0e9a558a16dc7dd0ff20f5c1718acd22b60b6c9ea8b9d16da2cec4c6889e85b71f741eb87f905c62b348ad903105b6296a818ce8b26122dca16dc98b0fba022c1eb87f90fe20b8c56681631d0e014c027915b0d5a3c440be8a5d14aa297c76a8ca3143640c459b8af9157e2d0416d94e5167d40c64c587dd01160f5c3fc82e3159a058c8ad9255112a420c5b986eb0ce6186c3158e772061420e530893914ba3b544d4898b01161fc417181630ff2014c44a87dd07ae2b348ad9255221a013c217926516b6565c1d9861b29ca24d41e6851f18ea39dca0d8caf2106204c88752658dd6412a92acab11d0e21c493289f29d0f2eac5ed8b4f16d22e041d98e8682c71f743fc83d705c6022c56687fd20ea225478895c30026058c92a861b126a1d34a1d86cf18d238e436b82151562227c52d89a9251e4b545ed8b4f2ad62e0296ac89f24cb296c4c59264a51f2e0c5b58b39171210bcab9526590e2564292ac7f10ff2022c17186911be7220c6f9887ca2b72e845bb8bef168a2f440698dff072e0ecc1ce8b5f29c62e32566c01f01161fe43f882e31a8e2b345f88bed21cf21c406c8b8c9a8f022c6a3907fa0fe36d689589169a8f022c873915e959b2b3400f808b0ff21fc41eb87dd1b6a30045fd8c03174e2df45eb8b6517921bac3e1866f1a8d36d656683d7112a1ff46da907513f2004c17c82f32b6e0c042c595c0a0eb22542c4882f1c86177a6a3c5f3126223148974acd803e1fe483a8acd27b23002566c08b159a4f646014acd85c62b349ec8bec959b2b349ec8bd6959b1f743fc83d705c61fc49d48a5f143629546518a5d1daa296c4c58269022e1ab4788817d27b22fec5768b29174e0b6c5e48acd009a21c45c983cf010a570c901942526c5) (ReplayFast.packedGroup 6 0x2e642c98ba918624f8c5d18d57042a35822c9c3ff19162e0c29dc8e924a90ffe5c1853b07fe495229dcb9b19b22d540fc8b6d17060e6c3508189173214ec5d08593175230c49f188711aae37045d18bab042a2974785879d1daa2e94add8dec8b273edc6988baa8a772e0c350824b90e234145d541f9ab8e092c0fc870f2a3d092e0fc8c7b19fe0f641ee839726022ea412584dd0ffa4c0467f839707ba0f640fc8c7b1752092c26e853b0f3e14a434c80730c2618a229dc69906c208f43cc92250c9913763ce86e1047a08d47f6424b96aa2e645d283130eb22cec5c18189151e2c245678ba31d2e1edca418a5b14ba298420681b31daa24e4a498d65237a16fc13884dd258e14ec5508c35008a307c1258e308a7706242c995c889bb16fc5cc8b8316122b3c241847f236d09c624081d1099107e667f83d917320f748cd839726022e0c0a48ba50b5611c45d4414996762e840ee8b55031220ec18994d5173656ec80a80452506285c50f8969036624e40938a771c61041e1e38ac906663364350900501d63fbc8e9803b02920b4483b8e35020e01cc26e81f911fe414a0c7c3b91c6106260c48773173a063c13886991b0d0ff69cd87d484e31dcc5ce81890d32063c6178b55001e2e6463c8ba50dae2db429d8ba9124a2e8c309919312ea09c42948f27082a020493283fd10d63e8c4fc86db9b5e0e5229dc773173a339c0c4418f83122e0c0c788f324a90d367d880e4831f1dcc5ce8cb1031306240c78b8283132e840c48ba50b562ea436e8b9f0a761dcc5ce86d70d0e0364863909704ca329a0c4cba10ee62e7436b88bd175606241a686ef0db62ea45cf86151116063c5c193dd0b161a1c9d2418f917a49520c4c773173a1b5c0be86f10dbe06240c7818d17522e7c30a8dfb11162e64552886b251202046478b83214e2db41cc907b0989450e3e18d64917b1dcc5ce8ba101162e7c36e8ba911d21b5c44388b922d222f244ec9012c3d0d361a68b991f6e1dcc7778b9c869b1dcc5ce834d173622744ea8b5523723eda4eac83b04d2013ca6a489d8ee62e749b18ac8869b1dcc5ce834d0d423a847db434da6d21dcc5ce92b51742153c25d883b1676014480a834d10e22e0c1e88447ab8657521a6c5f30a9e20ec5478b09159e2d54add95571aca011440b834d143e27a48a18559008e27547b0434d8772011418981dd129a0dcc49c812925a22b0497f834d113a111a9b4c773173a2e842f9854f10761b5c51b8a3d147e3b4450d893926fe4da459d81dd0ed21c9c3958b9f0d0e464c863933d09fe32fc29a95bb0aa54dfe2a784bb1742230c3b98b9d202a1d7c66c8b5501b2571c1898b83214e554c26452b58a9e20ec5d08815256a56ecaab8a3d143621c45c1937f0cda3a8480a537f90e22e0c86881dd26f3036459d536990e203645c152b5918620ec7424773951e2c245678625256a1d6436c86e90dda1bac9ea8b9f0b56022c6fd8ba517562e649ae8b9b0cde17cc92b8ba30ee628a45118a1b146a1ed48a1804721a220540ee955727b22cea8a1c7312285011e3da85f31eca54c44278817129e011a9b1c3d31f6d4d7630d8d6ea68f05e4adf532ba1e247eca7682d110a64caa99bc0812b7d4cae11f820b12694c3e6478934a5af323c4354d4f877201146978d4f202e4b4264ec27b0aae092464e40978c5e025c09252b597421a34683921519722eac5d486e3173e046c7db83fd87fa044294ec5450c361cdc331528f91fe406292ac871175501f633786d91c52285c50a898b1a0625bc03e518b842a24ea7c8c2152ad50cbe15082d71f220bbc19745718aea15c42e895031a453fd629391168efb4a0c5cd43e18efa0f8487444ad910e12b271dc68727b232fcab48dd718f638ea7a0cebb2ad5333e3548cce9e534f9444f948304763a6a234c6a11cc60f9c4458ef90e0a4da489c93a506c611a416691fb052601348a64c0b8c1a02442e993d6956b2e6c5b68ba9184a296c00f8ba714be286c76884390eb21e2c6168ba50be61ed479488130f4e017429a8b83181621c466c8bab1676022c55a9490985b2e6c52d801f174e262c3ac8f41173e1b746168ef7202a33645ce4f4181162eaca938fb6985b296c00f8ba714be286c4c586dd1dee2e7466c8b3b03ba1d943958c2d1755396e2a68662862319bc3da850f0fc60c446e18a351c011dce5cf8ba90dae2e6c5d187b50a1e396c444928901162eac30d82db1f6d170e647836c89ef1ed43f182212115062e3488cbf009e33e472b85451b0e15c47f084f70ee6184c766407d951e1b6431688a3031618ac44f859b16120afc6e98db312e21acc27786b50d66170c0ad807d0af118e631c823502e929063a18109148100f6131803c9b333a5c44f4ca18e624ad251cc20d0fa506fe1e78693037d25560668352895b23b42568d990e8e238a128c7930f22087428341b781d234a43cd85290a42094403941b1836206dc89e47cd9d162554a1a42138426223c601454180c24712109cbfb04261ee48c58c131fe90bf643285450d161052109c8c30f9a2fec5b287c31792084c2a0915f0a8a1eb46c482fd1c1e219c43292030f8e044c778879d0f3619ac1c783610a360714062454197ae4a3c4328b7d22be15146c490a30f5a383c17e8b4b205e034c28d81110cd634b461f867119d222242a0842f1801))) (q (q (ReplayFast.packedGroup 6 0x2d52319cb9f0c3614ee07182db095e1e72221c12124ad0106587920706660f1c935803f239e013c03784670082367a200c1d9170604845b680d91b9d0ffeadf934729be0cf4199805118d50a1606c930c83f305245d287b703b22e0c0908b9d0312143c2f9866f0c5628044f2906f26f1076614281f906e205240ec830d8d2233e42a2890d1fc2013c183c3e3110507660ec8ba3050a07e459d814902422e740c48b9b060e2db40698cbd1b462d544c583e314b633846cc8ba8860f05245d28121173a48a47eb8ba1163e2ea20ecc28503f22cec1b88149174a04845ce8d01174219cc1838b9b0be607645d48fd72b2629fc18641d9850a07641f1929924a907661428d01174205245d281f9060e2e6c2f98121173a2cec33984bb06e206245478b0916aa29fcadd8045061a0d1c1dd920d0a6a15644f089e51a06286420488a3113e1dac0ec8442861b0484634821503f22cec5cd8b55008a0524add8b9d16da5704ab5820713561eb44f290ee860f3954a7283e3009d0a1692a8149050a2ea45cc81f916762e940908b9d0312341c5d08673060e2e8c74b89ff08022e6c0c58b6c860f04845ce808b173e341c5d08149050a2ea45d28d4d111e20b45cd87a70f522c6c03e82070e4e51bc4734285860e07e41b88149242a0c3434885451fc2013c1428c76861b07e490a8ba1060e34c45cc8149174a2cec0c48b9b2506287c49c8a1713160dc40908b9d214e4cb45aa835b07ba2e8ca608b6c860f14ec43f41f983f20fd45b641f983f22ea434a853b10f9092e353918083f305245d2889b03f22e8c74b8309173224945aa83e717322e8c1a388071ade2ad45d08d0724a907e6184834702422e740c48b9927c60e644518d5714b608544c5879f0f3a13fc3ee81f90cda18aa0fcc121031205241a393e31146298449c8a5d1daa2e745cc8e2501aa0e646ab8ba5151e2b3c7df8b55043e21c412583131cba2eac5d08de308fe44b48a188ab173505260fc8307173231e4785814917562cec43881f91d422e0a183cd7703f30c1c09081f903121aa459d86a317422e740a48b9919122db48258a05135e4674ab48f4117050c1e09081f903121aa459d86a317422e740a48b9919122db4825898b14b6242c2d58ba91efe1f749d441f98d2a1a3459d8b9b0cda05245cc830714b604845ce8c8916da034c48585ab17524ea43ee830d1402281462489af03f22e8c40d922d23d62d520fccc8916da04845ce919d03f21e72186c121173a06243198da309fe1e6c5d1430782422e746448b6d01a606244c589a90c66368c27f8ba3233a1e7c0fccf91170505265d085ab175204845ce847125f22db2090c189151e2c2456781f916da0ffc59d877317320ebc3be8b55024216ac5d493e328ce2e840ee8c2b14b6297c5308969143624e46f38f8b060e0524336869d0ed61d945cd85ed061a24ca0a4c77317321df45aa83ff167607e45b683af0242519c5d085ab17524f8c0c48c2b14c224e46f383071f16297c50d8a5b12d207740278149151e2c245678f0b1756121c5508b9b202a524486885ed29792a8643e85271a46215c2ba412182920ffc59d81f916da1dcc5cc83af03122a845d08ce7175237049f18a5b135204842938a752af64892090c77d16aa1dcc5cc8ba5062605245508ba119ce0ffc59d81f916da0ebc5d493e30312370453089390996296c4d48a5d1736353c090835095432e941ff877d009e2d540a4877317322cec0c487591bda2e6c80a89d5a506353c50c477d8292214c3b98b9907fe2cec0fc8b6d03122ea49f189d5174230ac53089391f161df45d28687185e3c2c853477d975206243b98b9903f22db44ea8ba11856297c50d814907fe2cec3be928317360b7e99990c48293052416f89d58d32341461794ba85bf1dcc0fc89d517524f8c0a48b6d17460ffc59d8b99075e06245478acf174230ac52d8a5f14c226a450d89391bce3e2c16f8aa123722e0c62390a709023d74112933b174a44b47dd87271ce12a865d48ba3156a30b474b49d5927e05222c9cc6b2c6e35ec73b414987fe2cec0fc8b6d0ee62e641d78b55009e3aec2c98b8307d22a842d589d5174a287c3be8ccd02912a863b98b9907fe2cec0fc8b6d175238dc550459383f23aec1ff804f16aa2db45d18b3b0ee62e641d78593162e26bc4ea8ba927c60d3a58bc26302ea09240fc8ebb16aa2db45d183ff16761dcc5cc83af14c2287c55085ab174a1df4a89898f111235c49ee886b07120d4c0638b168b27164c5308a1f1542339c2d58ba50ee62e641ff8b3b03122e8494194d517351df63b98b9907fe2cec0c486990d3a1df45d04aa18ee62e640fc8b6d031230ac5d4459383f22db43b98b9913aa164c6538ba493ab0dcc1ff8b3b0ee62e642d58ba525a22e6c34e918113a91dce78088bd14ee1dcc67883ff009e37b47778aa09bdb1a742b8c5270ae133c634c8cf0954329dc3b98ba915422eac47a8d0895432e6c5d28ba10be60ffc80a8b3b16aa0114add81890c261a1c53f8f2722de14d42ac89e113ca340c50c889f1bc241343ee8b9f0e4e1e7449a8c6d041602f23b9c773174a29de4858d0891e7092465347738ee622f61f18cfe8ee72e8c5aa87b703f22db45d487df03121b7ea07889e87ff1a8475083fe8b2724945d443ff99b22d540fc8b6d03122e0c1cd83ff2256) (ReplayFast.packedGroup 6 0x2384253941886eb0dd474b4c6184924a121bac3e916d62dbcaa98b511f322cdc5b78e5516e201140458d072bb22dd45bb8b7b03ba19f43e188830d0e2dcc36c9037142e287c4b481b31272049c718837526591c465f0904f239a2dea386c23905190d7e3098fd10d1a0a7c684835f0ede1c343888c6d267a46348bf864886bf0a7c3098fd12326475c74984f30a5a01bc52b93cb26ae281cae191931d2613cc8eb8fd1053e14b40378a572796184c9ab8a071a1223fc68395f315024534486835f15ca2e021afc8ff06be2dfc4f9802f00810d7e48695cf0c264d5c8c984f323ae031c47f8d0718c23acc1af8ab09d67184c346962086bf01041af8dfe98c336bc1ca8c6105ee1f52749cfd123ae184c3468ecd0cce1cfc3a180131d26492a572cc05177a2fe45728bfe86c34c2c52b8f4a86bf379c43895ca853f0a7c684432fa496526c2968648853f1a343098fd1053e3b34333873f0e861dbc00991d724960f1c199826527ea3edc3d8429f8d1a220c3098cb90a9a323c14f919323ae14b41b080e50b524ae47e2886a853f1a3465c8c8f197e220c1cb8d8711fe184c31491fd1fa2341c37d876f0e1a4894636852d0c3219241af836101ca494c43584b3053e0104853832f0fba3b4c974943f1d6621c45ca923124cd3b4e7698bfe9fa30fd409844fb912e3b1cb0182ab09f6343a7d1cc0517f210cc5f38f418dc64a9a769cc05177a2fe45cb8ed316d13ace18994388a2f23fc28b4e0b83261862572c92516d104c6683868d0eb2082408d8d01242a220ca6f93d902620cc644b8cb9269904c61cb833f022e01048538ab127c604c4a3c87df17f221c4572413194b629844d489391d6621c4acf411b8eb2082419f868d1a0e3efc680921510fa537c20a8cb90a9a3d0408d81310dae1dbc9128665021251d4009938f046609843ee8fd10f5201044098331286e382ca1c8b689c17429c72e8ab086632dc45b78b5116fe1f0c8f84131a42a341c346888319721d6410484150a9a0e5ca6f8d011dea04c406380e901be1d0c858938f04661f747e8952323da2ac208dc68d11063efc65c8759041210542a68f41023621f490a8d012b8231a4119820704160cc43d4886b1c163e8c4fc8300901f067c20d41318d1a1994098880e9c1731a4105886b25c219947058fb70601046e3468737023604c4096880f22fa4b3c6ca957a8f0f02443c34fb785fe4d2a7bfc7df25953d468718bac9e83369c30647ff877240aa006c00d0ffd3c5ea5b8b37074e2daa75dcb5116ba2d6c6b38b349cb72f045b88bbf1ace2cfa3d7c6e30f5d38de5a180d3179d27ce5bc8b7b0fbe0fcc72d8e971c6e21c44f94e5b96f2296c4c58e5b0cda007c5be86870d221a345b98b71252a2dda72dce5b1d2f007c5be4e5b9ef6298449c83f316f62d4406c8e5b23124f8c5b795cf1e2d396e4618e7c9c6f03645bc87df008251e47a883cd0dae38d45bb86dd20622dd456490c70d0e2a743a49097092e4fd271ac68d2311379e4618052949f0cec76c8897005e05d490882ab2b46509c0098a4f1e35378e393933c9b9f288c6818791113e367e27f8fda9b332f145ac8bad1cd22dc2679d47519e531063a18c4099cf0f148e84ccda546228a664c8f12802224c91c910c862f38b49ec8316998f073c3b34c2da44a460a415c82b2472421a615c74711bd175e2ee85d70d992e8e708910f02222e8a5d2c25d0f552e8e3d582651a592e8604187aa973f1d343a48012973b0f1c0324b9b81a6471a5ccc54b16db15340898d4302212d5655a866696772ad43338b178cc6042461f4ab5982e580a082c54b0a9a041224bc4970932004a550c3332745266e3a388e48ee71ea4b0d94f88c3318640e0865e8c3302ec0e0801a88032e249528b8a83f31a0c72d41d98b5e14b20c4c68f182905266538d8b08250486193922d10ba243c7cf407d887249ba020c07d08022e7c0208ba10c323952020c12103f22ea40c4804102923a5c44f8a5b135207645c1807d161e2cec5ce86a322f624346178d8717322db475d900e880301f404584010d464a72200c1f9029207645c1840100f907e603e8a4d03f24d745cf41f9974207e430cc121173a07645c1807d161e2cec3568041072e0f1c1e88b6d1d76588c0698cc883f3395403e404180fa07645c1814902422e740c48b0f167607e43b988e911fe24045d58ba100822e645b6861913362e7a30cc1f903b22e0c99586190a751dce80c81f980fa07e45d5943d00fa07645c181f91756546c5cc808b173e2ea45878b3b02422e745d086730ee6361c5b68a8f81a632da3b9c69100f907e603e81d91706052446181f908031a4473e41f9975201f40ec8b83161e2cec0908b9d03121a8ca908d8723120e5c5b693e3103d01f60ec8b8302922e940908b9d03122e6c06c8b3b0cee01f43468c2f16aa07e468092151b0e2e645d48d4f14ba4f920fccb9b02922e945d187b502422e7428781d9170601f43468c2f03124a9c5d488ff1a92100203ec1d91706036403e81f92c6e18ce1298cc683f32e6c03e8ba3174207e45aa444387a2538a03ecba103b22e0c2218ba90c6605245d2877317562e6c0908b9d0e5601f23b9cd070ee51df66a78a5c8ee72e6c0ec8b8302922e940908b9d03122e843378d3117522c7c5d180d92a362cec5cc9283142a28646818d4f1e52)) (q (ReplayFast.packedGroup 6 0x2ef421c8883072e2da49458bff06262e5c05f8041214e45948649344817f4a2c3519181180a2da45cb839b068e45ec4868bbd15ca1e2c441834307d22f6c3648be722c61b8c10a8e250f3a1e7c063871f1e22146c90681f10afa158405f81448bb71f4c3ec85db0b1939ee19d88971db23ebc0ba9211055658342c68f891c79267e20b93af133e4b6a71ec4170946128400945278d5231e48ff86a91e162ef429389a71701149e7858bf10b560e6421c91171276149c10a92ab1aad36d66458db51c5f322c564891707c6013c6f6413d8a4e33fc09e92d89c1b363c51e45c18cee17026fbc893008100f61e6926d2b2a14fc24b808127ea0e341c7803d002537963d4869d218a149c0ba82070f3d0e066fa91dd11d212ac0e5887f00260e0498a4d8f877201143e181dd0cfa17cc6b48c91143604a483792831967031c6fb45b58f861e9c3d48535049216d2652c3d326052e863cf8207205d2b063d3854d0cca239c0e389f8952f38f43d44a0baa2a449a48fc31308ee0dec4da89c91fbe4cb45f745679656221c4748df523ba159c659865517411706069891e8b6b156464a8e308b33245c43e4515ac061e9c3d4854d27f9074619a88931a0e3e6443540f3890e0744079430f8f860c3c3f38e0083d7288c66081eb0f29142e36c95ea89df037c0a244e38dba227c39594a914bd10265d886dd17750ff61ef86a120ee38ba136c26d078e2dea1b5c8931d8d0b16346861d1d9a199c3a1949a817310bc73d40098d0e00245e7836b058a285c05c436b80121a1c5e78a5f143602e2162c66d00122f843488bc116ba1f0c1fe85f30d2a2d0c0228ed10ab613fc346889b0d0e37940b6851480130ff40b686870d1a1a54348866d0012202c27f836b169e138c1628b49168238a45a38a151a0614521b5c0530cda1a1c34886950d1a05b41fe8009101613fc2778bdb0866142c28784090e4e0dac52d8515994a227a1b5cb690f8601143438bdb0be61a54336898b03663b448e6925d0ab22e04063853506660f1c201808d06d6580c10a866b25a204445de84fd08ba55fa204d04d142e28544c58ed11a0625bc451889f057e1022277c5f30e56378450b8a1513163b44681896f1146227ca5182bf0fca102621080290d6a1acc0c084ef08122c5428a44098be6473492e80c7011a2c045a8805f008a1f0c4f785590b8215e2004c89b0e362f1c94d8bcd16b22efc59f80090812285c50a898b1a06473492e88a316e2031c560440986e21d9420481dd203910263b281dd175a1d8c2f284ff0812262c8e6925d16e2031c199808d06d6108422d821524de29544ab86b30aee16d43ee8409081a16643db87928813282c52d94a30b3100264058ad7178e4a6c54b8b11179a2efc59f862b13f633044c58cbb12ae285452d8f190d6a1acc3b18ca11146227c20485b9107a0afc6e988cd12e236cc80385790012056a405cd8f1682506c5ea8b5b282e1f0c4054d8f8c56280466089e5142a18d46c78b6922062ffa6c7c72b209a014a05cc16d0d2a1a3434886350cda0ff45ae8be117821f0c2f980b91c1a41ba05cc68d0d222f0444d86871bca13fc0b6879b0fba227c33686910d1a1a1c0b683fd14b6262c52f8a1b282e1a5431a8d8f078e226c316862b018e13fc0468f59017127ae9cb8bcc8b331cac3598de1209a166427785b913d5363e388904b17022dd45b885f31bc10ff63468beb202a1f7c6c783fd17ba40ae30d86c90a750ff63468b5f0d2a2d143438bd10d2219b41fe80f516ee314c76c83b3235e01021fec6870d1a2fac80a87df1b1e1f7444d86950d220f1c20196031db20f1c19991bf0f36557411e91530a3e46c469a841302260ff280ac68d0d0e2f440b6889b0d2a1a44336889f14b626a48158bdd27fe405462989171a7940ae5af8b4517a21b240208caf16ee314c21783b306a1405644f8a5b13162f449ff862b219e031c62984ff011a3d663cd845d1e2105b644d868d0d0e389c10786d71eb2186c0b68831173e21e416d416d912a186c3d4910f0f4e098c32a8daf02da1b3a802c89b1c4e083c30d85c71eb321c4a034eb380a20f748948e15122e4fe45cf8879261d32be19c893495831084046463390361f4a2e3c4430c65058e22f816306cd09be045805284db413c0208bb700a6341c5f592f917aa077421c834711362c94555833f072e2f846578cb50dba4cbc1e88a5b14be2984033954308f22d8ca0a86130d0e3b4450d8939042a087c06380cf15823584324826d04de2f1c27f867d2922155c8a485ed0b8d34de422823d1a6e19241b48521191d21161b58eb306dd035e422884f056a0b847ac400781ae001ca794f518ab213fc29a8f9d06c2192279dc34710e22e149918b570446036402795cf167a16ac5dd8f5112122ecc55d8baf0d0e220c2b98bad0f7a01144798f3a8ae732642a28573070a21543d54f5199f234247a84f7d85f23df442e4fdba05e1e7c3cd820710a21ea27ccc61324013d3666d8ea2811b0ccc0464eb3a0ae323a694cc5f08ca1c6462f8d29047a3acc1b68c8f1e9714843d04eb398be08f438c8d290c821e8274bcb53170e47845c24b179132107a001c0030d262c5a468c8932699046e6b7811b0d2a21f444186650eaa506446a88d10f5221ac71e82612be6573208dc69518f2046a749cb071a763d3406f48df91be) (ReplayFast.packedGroup 6 0x4144b286d71dea04e4749496588720b9c5438ccc901702ac1eb8bdb2b8e2e04309869510161e2c6a0480b8976226c34a8ae51b2258821ebc3d70c4a277c5de8b69015602dc06c8b970742202c1078c0514fe0fd463489651701277e18480aa90172da46ba8625016e0f5c107843317f22fc45e6866f015603644ef8c5b23ee2e022fbc04314b50f5e31280ab179a02dc5f88b69232e2ef406c8b9707420f5c72086c9195e010492b8b810846393c5fc43d786b616ac5ff80b717e202ac8cb8bcd17f218942198b690f8619bc8fb917281572f3405b8bf116d22d3c33e83d717b602ac2fb85ab1bf624045ff8e41001a1f0c2f98bf908663bdc661906e8bef0f5c40580b70bee2e5c5ed8b4f01a62da41d3820f180a0b9c40583470bee043453f857c901702ac5c08c8907ae2e046578be701560f642fb80b7041e30145ed8bf1179a2d3c33e880b13be13fc2018a7f0f360ce449bc7fb1e22116c070935a8bef0f5c05b820f180a02ac5ed8b69079a46742fb8b81195e1f3e00488828bef30145a783470766034c08684f79db20b9e02081b5885e550a055c3d7016e2da405585ab180a2fc45ed8c55299102ae5a78bbd07722fc40ee8bdb179a011433e8b31156e2bd45ff87c30be61f3c1ad8bf908664c1483789e113d23b445118cc1129a0dcc49c8a3709ee17dc4978129036a38c4968932d2a2202ac17382190b9642b23e7c3130f862fc433e8c05041e24dc3ef89d517f10f5e5b48bcd169e011405b8bf10cfa1a1c30983d70f9e199c99e80f90e4e3bbc5de81dd125e25a450b8d1117e229bc5ff49e79d2a2e02497c1dd0772049a3e7c3d70f9e13cc04084ff0a6a184c3438b69179a2d3c05b8bf10cfa153449785ab1aee2e745de8b81173207743328727180a2fc47a2839504ca425c6cb8e82925f02045e6804517e219f45ff87c305b621ac2ab888913ca365c50c8eed13d51f3e29a83d70c261a1c5b48bcd169e011405b8bf10cfa464c7ce854b010224bc5ff82db10d62f9c4448c050f861c846e185b30f9d24be30986870c92031c8c986d707ae2da45e68b4f008a02dc5f8867d0b5629dc5ce8c05177a573c5c081dd02524dd46e043d7925e1e2c34380b710fa220c1eb835b1a820f6448b43d79106043c1eb492f8c261a1c4f3892f267a199c0e4924b285124be4f38b691aea2fe45a78b97074e2f3402280b717e219f429a892f1b2a464c38b8703180a2f9c6e18bff14ee2ef461884711701370e2f98eeb2945365629a86130d0e2fc45e68b4f0cfa13fc2d785571dea27a44f280c7129a2864092812901f207743328bbd0e4e35dc8268bfe925f14d4309868717e22f345a7867d0dae464c77a84ff229a13cc063855713d2253409481dd177a58849f9892f1b2d279e19789e70dae45fc8c9432f8c261a1c99e866703920cba4f3cb691aea2d3c5cb83a70c261a1c5e68045016e2fc433e853513ce2ffc2f9855913d227944a68a190a9614b432480c7024a03e433287272099279e343827f19fe0f5e6bb83e884ff16ac2388c04816f02dc63d8bfe816f1a3495f890d177a279c5fc8c9d180a02dc5e68b690f8609fc00e83d71702370c6ca87dd0ff614ac5d0927110261ea26cacdc304fe279c5fc80b71b2a48446d3d1530f3536566e183d704fe00744f38bf9016e1e6c3ce8d9522a614ac55e8207298a1f546d385df10623f126e1c9e707ae35065c08bf922b6220a1ebc27f13ce2fe46a0932484ff279c5fc827f1a8213741eb86c9112a1e74acd84af25ad0f5e5f389e717f2327413f8c0517b61b8c5ed8d41257e20ec4f38bf9016e2f345b4879b0f3a13fc10a8fd1169e0f5c33b8dc3131d350695f890d177a279c5fc8c9d180a02dc5e68b690fba3c4417190d521b22f9c5a78bdb0cee1b8c6a7929e84ff2da495f890d177a0c4c4f38bf9193a301405b8bcd0f862e0421c827f0fba3c443fe8fed2b8240bc79584f31e8509fe41d827f016e3f423e7c79b17f109fe4f38bf9193a301495f890d177a2e0421c8b69075a02dc5e68b4f04fe1e8410a8d411b8a263a13fcb4f13ce2fe464e8c05257e24345de8b81087202dc5e687cf04fe05d4743c5210af909fe5ed86c901a619dc13f8be68f9f279c5fc8c9d180a4afc4868bbd170210e45b483ad016e2f3402087cf17b6454c0698677235e550c5f386d7112a4f7a3e7c9e70f9e2fe264ec8ff0019279e41d80b7179a2da44f38c0511fe145c04a8f8100822ef45c082231fd226ac69792d11fa22d3a4f3c7df0f163b1c4f3883b016e3f4405b843317b601045e68b690f862d3c74380450cee48a45de8313259633541dc8a5b102606cc7688c9c93cf3b1c020883b11361e2c34c89e715ca3b4c6c38b8093cf1a64763804116d247f48c489e7170252dc7a74ec7816e2f345b487c311361e2c7638bdb0d923e8a763c83b0f1602dc1af471f8386197a2b0c335131a0aac55493c6816f1a8c2b080b710f9158694586a32302158438f918915c91c7e2b0928b0d46460457294d3061915869458b810687269c0c540b796d24a2c5ff890d177a0c4c3519181180a220c1cb80b71702361c5cb83430fba1fec8b2804123aa225c19a8623133e1f2c17c915686871e7411a80bf8a8a483205bc90d177a1a8c8c08c05087202fc58780b7169e348c38e8bdb14b649bc9ae8be6817f1a8c8c08c05121a)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc45186d71de912fe0fe8b15003e2ca46b88d03085e0d440078b0507360e7457e8cd915f1003e217800f163a32d474588a316321f7436b861505cf22548d393dc85c741c4413827fa03630aa0fecd031d2a35c41a386eb0dc62c7458c808b003e2ca40fe80d315f21a9c1718b2110fa31e47df890d04fe04c2171c6a71ae2340c1a3828715fa2bac7f4839b161a46245824287a9c2534c19f87df28f107f62178351072e07f411ed20b15f107f621783b31b7e2bf49048b0c817b580c85140a3811602f405186fb1d0a02aa051c08b017a2ffc05580a317f22f6c7d081fd1bf630143468bf1163e1a445e641fd83fa022c0558fa10d922eac05e823d0dae429c3468bbd169e2f6c5ff80ab17e253ac8548e1522e6245a0fec08b27b202aa05ec08b047a2e5c05586d7017a12fc7d0869501162e042d58c050d922f6c5a780d3073a0b9a05ec08b015608f430a92dd0e0e1bec40d8d9119b222543fb9079158a521c35e945303fa570c43595a90d8e004c05e8dc6847b225404580ab04ba58dc27693dc81471b5c04580a31986301466780ab185e038c8e2879b0c7a35d2051c08b050e3adc04580ab01464b3c11c82e30f39028e0458bbd0156553c602823d170210e43bc86d717e21504051874b17b63e84a648d570d5235d410a8c6910a21e7c27987a68e974b74383874a8147022c11e80ab2a9e3014051887c8a83022c5f8823d0156553c60289171be6028e43f922101c6028ca64869d17b508f604580ab2a9e08f470a810f122d0a1e0458b69199e02ac7558541050d08f6967823d11712da60458b691d6e3646ab480aa96d3022c5b48d911b3e1c1496e8eb71c5e02ac1f180511ee9367e0458b8116d22d3c3bc86d717b6034c6ca8dfb1d6d36560458c051d6e1b241734d918116007c60192090155351e017801296d3022c5b480ab22bd2da69ec8cce8ef3038c045877917022da436b879d04722ae496e8c051aea351c6014d7581162f6c3ce821517021b24020842f126e296c4d4957327b22d3a5b4c0ab16d20ed46014779872e022c6a38c03015621fc65f877900ca4714aa78015122d351e4398ccf81163ada661c08b2a9e02ac75b4c5b8bd61ca43b149c190d24b4cb01494186663c1a45cc0e30f390f8644483e08f131cb43c4467f930a089a222c8970cfe22e2024c94b128e27044a08049088930c66cb88a31809068eacd81a3033e556c2c580c49627042c1ca8f1b04ca2c4c0094b99a7ea4f841c74b138d1e580c62049e781be192249bc9e7175521d600e85da895f22543ce84af0d0e1a0630a808b10d6082caf991390b310d0e31183428ac71fa4950868081c324348bd403d87b2473c5728883007a483429f855f126e1e6a01ecae507b246fc11e9229110603843cd803d0ac621d4a8140e187b2473c292851b08b601cc070808c8c473ac42008603a2560c32200c27f017e395475883e8817f09fc02794e502be2c4c13f8f9b0156180c85380bf046a1e743ee82e310e22e445ca8b8516a648c48478400817f057c58980be8c0709fc02786a30c06057c589889723aa188c75446038c0614942ba4b139a7a58446c3427f82be33e448b8d890a8a2904964415f82be4d7413f888d0dbf47ec3fc8abd0f360ba658987d884ff4d7405b415f811253b404480b6825f3f540af40b7911247ec3fc94c50f3629ec292851b01260ba42ed40ab816e02ac0e2827f0dbe1e6c3ce85250a362e64444812f134e022411e823528823cbc02794c5007e03848c8808d0d223f82097c27f015607145cc88890dbe1e743cd851b0a4a02dc293812f26ba337a5ccc1c5015609fc36f879d042a1e6c28d8525016e149c5b48c05041e2e645c08abd18622d3c1d9806700821b2444b85da9863149c602879d042a2c3c6a3912b22c52e6605589a7016e02ac0e2827f0a4e2f6c5f88b4f0ce61b7c3cd851b0a4a1e7411e8073046a03846478c05041e13fc315898b14b6228c210935b1577245c67c46df816e02ac0e2827f0ff241fc98645279b6a0a163fc8d2284ff071413f810f170109fe055827f26822ef213fc5ab180a0714055854f016e10e47fa820f1b82296c38e8b4f0a4e54ba0e2c0ab247602ac77e8bff04fe2e045b486df177a0eb40558bf9044602dc2a28691050a36249ae87ad241a20bc95782491952544c084898f0cd235c47a281c51fd23abc02046df81562da45fc827f170202dc55d91ff199e26445ff8c05041e1edc3ef86de95772da45fc827f1702088c05580b717e22d3c1d98b990b5651a46028abb17b52e665b4827f17022d3c1d98bf9044602dc5cc8f011bf64aba5cccbff16d209fc5c083b317f202ac6028f4f00822e6434e8ac91916134426b8f3f02ea225c05580b71cfa4834435853f19b52e663ef87b71b762f6a13fc0ab134e09fc0c54ae5866653a46474ab78c2657e47c64a87865201c49c84a6f8fbe088c514879293bf26544dec6131b1d0f5e364889501c6536209cc0eb1a6d02ae05580d901560f5c5ed8139180a2da48cb8bbd0b562ffc18995c717022e5c1cd86951a82088c405804112cb429cae8480b9112184c34a96210eda26f209cc0ab07ae2f6c09c8991177904e601d80ab07ae2f6cae38b81172e2da41cd80b70872202c09c8bf91aea088c4b98d9f28c504e625d90a71136184c34a8cff10fa29fc48b8f2722de) (ReplayFast.packedGroup 6 0xedc31286eb2ae6007c601947b17da2d2c244927b17250ede00f8d71085e256c68182b308ea228c36b834f072e0bbc0ae8c0317ae12245c983b716062d2a1dbc3b71a0605744ad82b305de300c2448b931ae210bc1a783b3087f549c5b2443182220312003cd031d1635c42178355114606342ce83b7004a0d3c177815d03fa256c511801f22be2fd4a93923b23662d945e4892d12960ecc3de895d133a31c400343b785ca0bbc02942e582ba07f44ad8d711a0610bc74588a3087e1674172862508621ab4373863d069e0d5401280c7125a252c4ae899d000e0edc3198fe48c7b340c0ae8e8b0fbe1f7410a801f0a831e745fa44319a0610bc0ae82ef11461b5c74587dd003e457c5f1861b05cd0b96681842f02ba0bbc45186d703fa256c6b88541003e2abc6018be317ae29f444a843117da261c81c861b0e6e49ec3678b4b029e0b94ab945419a0610bc0ae88a30d5a007ca3d42ef803e0bba172c42f07f24eb417290d285df19fc681842f0a82057431e88a31d161674557808b17c61b9c0fe8bfb087e30d45dc82ef08f62bb423c8c1f0b6e1f7c5fa87dd189e29ec544467f82ba18f45dc82ef08ee2e4c8b083af16ca22a45a542ef9a0615040ae863d01163a2c5fd87df17ea223c5dc87dd05de256ca1a8a71052a053c3e987d9106620d453d8013189e0ebc6039335169518f62eb82ee8c671b5c8eb947a8baf223c13fc8fb105a09fa2a0c2ef11ee223c40e947e89db1384522819a891b2f4c3718bde85c723dc44782e286f3007c5f142ef81160574681842f1146007c7f2415d87f605246818e8b06f2341c4ad82ef085e228c36b840902ba1f7c5f48d8517bd102644788f1267620744708475286a0a54ae2919287f70bbc1bc814900f6340c217889b17f23a2c61887df28ce2ffa177c37900f6340c21782ef17ce49bc5ed43bd93622212177c3791a06226c68382ee86f3052403d8d03011602ac1fd8fa106f2329c1de82572b350de61bc8bf8877b022c05588952b86028c40d8d110bae0ef432a93a087f701ec04580a31ae210bc30a84bf00f609ba1bcd3b917fd09be3128d52829309bc045814902da437a14cd22322020a1e7e18f4484df10bc03d814904de341c44d90df0d0e1612137cd0311361a34618415d97d636145f041499ae2340c44183971d16432463a407b829201ec34c8d711a0610bc45186d706f210bc866835080f709bc056807b1766242c684814880f709bc03d918b029210bc6b8854080f7340c21788a31d1616747af826f107602b40fe895b00f62ed4553890b0fda0acc2448cab171d01ee6818e8b085e228c2ce8f5f196a09bc0a480ad03fa46cc03d8a9f1762252c496890b133a25740ae8215044613b45ae415d8c4a256c6b8842f069e0d54003839d07662e2c9158b5c80f7340c21788a30dae09bc0a48d7100f643341aa407b912a340c74587dd085e228c36b91a7029218548d9859d1ebe32d405681fd12b608540138223043a252c496899d12ee0fec43882871cee02a40ae807b091a0a64a1a4287970a13b45a9426f9a0610bc14393b917d632d41378be0850f340c44d8e8b0fba10bc4518149015a0fcc1438bb3176a12bc20442879a0610bc45186d71d161f740a48287196a18cc5ef8615234e0b6c9e04633829210bc6b88d031d161f743ce82150a830d3c1cb8cfe850f340c74587dd1ae210bc5f4879d0f36264410a8521168a0d3c1d9839d16be4cdc5c641499ae2340c217834707e6150414386330c7a052453e8be91d161f7444a879b0f3a0854a62835522a644ac62941498c660a1c68193b90cfe242c68186332772052433fc89b27f63a520a4c5411a060fcc74587dd103622540a4463d850e15044618d0307e63a2c3ee863d27722f5440d8895121605260a48f208c7b340c21788a31d161f746b88bd30f3a085435446339a020a1e2a080ad1ae2340c217889b068e0fccafb8baf0c664ee45db89090d1a22141cb835115d6034c5ab8287167918ce6b88d03085e0fcc5da8e8b0fba1e6c3ce8895042a53141a79153072e54822a0c0ad1a06226c2a0861f1d29150668185411ae210bc486863329a619fc1cb83e3079a31d410a86bd0c7a1e7c8bd8c69003a41b235ec42f06a231d41a38aeb2092500a33fc90d10fd18f6681926f17a518ce4868d7129a610bc71b8d7906a1150644d82ef8b0a3a52056c95b1a06309423e8dc10fba50d414a82ef015912fe4418647072e3d52177c47d0976226c1f9881b194e34443ea9099272201c466585a105de216419489092a4e38ec2c24183912a18ca056cd031b82256c23e8a71030630942ce94350566230c0fe8d71085e12fc01280ad1296374c4c2899d12e2150433f8c270c7a1aa61a7839702da220a31ec2030c7a089a33fcbd51b7e413a31ecdc1030611f46f3901121a6271403d8817197605743578db68a83340c6128dc10b3a256c23e8a7103060acc0fe842f1ae250d461b84bf86a20d541d683af004e080c827894b184e19fa0fecd711a0610bc0fe8b15003e2ca425f8b0d184a37042a087dd0dae2c946138b211dea031c81a83548a8312fc58681fd162a007c594809b1ae2340c2178dc10dae150457e8ef5018e0d4486083af160a2be43508c2e8a833fa41d68b21231631d2276d19907c60c9c350869d2b0112fe25f80c703fa2c5400f8b291a06)) (q (ReplayFast.packedGroup 6 0x7f44e58b09112e31145548475089a2c341d684c084ef015c02c807500ee01e402a84332ade09bc59688671a22329c63184f90492336c1218b09000e263a139c05700b201d403b807900aa10ccab7881b160209bc5968ca70492090c4c781fd1612225c20e8c630fa6310c0b4835c8487088c04e809904e609dc1d683b507661ef45868b2915f247fc588400f960209a403c807700ea016402a8057157a003cab78243048e081c03882d309262c9440d93910f55124e1378b2d013a027c3ef87b70f52204c4248489a38228da007c21504de2cb4580809d0136003c5868439075a4d0c26544338fe20edc88b400f84d22af4580800f0866445c5924433960209a455e800f04de2cb404e809f003e2ca4817879b1742082c3ee87a90bbe204c41887c70026212c51a8d0302ba228458484210925003e10a879904de2cb41db801f165209a4219800f072e0e6c441929900122c12219c08b112a028c61987d908661854311915288670b6c174c8711609003e58c82e9111e225c0218b0918ea019c43889a90dc62c1452d800f16290ede40d8f210faa168cabb426f876e2c8480c8433161a2404477826f165110ce25d8432816f47ec24492070ff21e6c44494c5016e168c8a98c5f2891122643b9440886709a41db8b2105260f2680c87f923f622242d58c9d11d210cc36f8abd079230cc3408401222510ce3fc879b23f6222404494ed27d10f263fc91fb11121b7c55e87d3186620c41e4820729f2566c16d43c98ff21e6c3d6855f06b50ede444801f1652150458683b7072e0eb41d0920516022c14199886b0c3610ca1dbc01f165215045868489164a1edc444809d0136167404483b716122c7413d84c929ee11f421083c90d7109ee04e80991392272c0d98ed504f50f260448b09013a026c04f85a10fba213c51b8a3f036624e484e84c9042a11dc1e445a181122c2404d809f117e22ec36b88e900861cac23e8767228a512a2cec01f165215045868489164a1edc3c5888904d2027404f8b0122e2263c69781b31ae2272c51b8fe929ee213c8ba8b0908421f74409942b117e1e9c3e88ab9146115066708f01012a37ec7eb839707ca2c5458e8b191602457457c427ba2ea476413d44898b560a4a21fc81b11121fcc3e987d110b621646c582ed0b420ca41278e44886710cc58683b901b22be2219c88908be3c047e0890121022a0c0d090ca8793381458243bd963a19bc33e8b152b8e2be21dbc8ff1f010c8e1638c56862b23fc4f642ef8a321922159c54b0f6257fc3314293803e2ca2137c86d1661083e19992428157323c75640a39d6e010e02180a30d4609bc05590b3177a35f4602820f08722f6c7d08be724de296c38e829284df3bf4051420f8156028c02186a30645028e02180ab0146083c159826f20fa2424486955c84df010c051868d04dd0ace9478042841f028c02180ab041e1a344d8420f8146010c90282b317fe1a3410742b385de0acc5c042ef808602ac15ac68d197d0ace0518bdb179a30145fc87df05662d3c3da85c0856702ac0518bcd00861a9ca698cbf177a2e042fb8c2484df0ef4055420f808602ac48483bc82a31e6c3ce8529045e08e47f680728147010c107890d177a23fc602815117fe1a640558cbf11062e040518c2722b62fe2051c0ab00861a6444183d1172e32fc5c0820f121a2ef447f8c0502a2028c52d89a9070608543ce804302a20d7a107ccb100850546a3380428147028c3c5835f0085028e021869917f23c4486c8d40808702ac0518e850085035e15a80d7062a26846d9894f0af2054439686b68087010c75f80aa8147010c0558ebf0156010c8cc8bbd0b5630145f880a31b2e0acc1778b4f04de07745c083af2a4e10e466690a70c26083c32442ef99b202aa159c0c70b56365c055804323322ef4602826f1702549c7128b9684df38b405540a38156010c8cc8bbd17e2028c30a88950c8e031c1378bab274a160c2c582b3169e07741778323997e2e02177c0ab2a4e43045cb42b3a33216acae38e6301be11ac62180730646515a137c043015609bc149cfbf169d09be05180430c2a191c0558043022e22540518cbf21ea1882107cd1109e615f2021c26f0085048e62a89171c29010e3488695008602acac980510156010c5ed8c05041e048c5c08245802a4712107cc05179a2fc40558bf9041e2c7c5ff420f87c6242c1938cdd1c2a0a4c103824480872f6c3368bf101562ef40218b8105de0f7450b8a151316340c34a82b3180a083c69988a31756108419a86c91cca3fc45f342b397b602ac42985ab08662ffc9618f9680871a545de8bcd17b62fc405582b3142e010c42994c285df1a545c08bcd17b62fc40558b4f05de028c7598c5517fe4b0c4f542ef97022fc47208c55272d0ace0558347021a0acc2e38b9685672d3c5ed80d3068e2fc45de81dd299243046028bab0b561b2472089ea824719b40918b971136083c5ed93d9169e034c1ce8d9517ce4abc92e821513161e7452d87dd2b41048e44d820f17b619b41a383d1023a048c5a780d30c5a262c52d8ed9126d0636345929c800f007c0ae82e517f6340c1778e8b0fba001c8af818d087d0a2e8af83c904ba0a2a0c6c21504461502003cd71085e0d5401282e503fa340c74588a30b3a0634003878b0fda35c42178d0311460bbc0ae895b0566) (ReplayFast.packedGroup 6 0x19b472a8ad710fe00cc01c8443077a155c7ff84ff15d21e6c032885117421ea21dec443158633fc56d88830d1a2b8c36c86ad023a2afc3368033006a27844f48cc1129a4734316892f158e031c569810f1bd20ccc690800915e10dae39f91e885d30f3c66b42bf803e2bb213dc23b08ba2ab2139c08b1a0e2b7c36e8ae28303003c36e8f4711461acc35a82bf0b2206043f6426fa49a3c42121c5451b121eb42b5879f040e1754b01916e837b1a3c81140a7912e12a47b684d2813f0aac151816b02c21604039409d903624143f9922d087d026e5f085ab17c502668c88af680eb01d45ca407980f2187c613848c80f3392c44f4077a9462f1203ac0a7171d016641695c31ff601743d48257105a1e9c4478d070116159c8878d892c06506450384d318b22b04626847523ce06f425986952c264b7c38d85851bae57ccb16962f08d60694525898b28f9015ea0c873480ab21c4021400f813e007c594800f15fa015458e868d185e0ba202ac09f00aa2cb4461800f15fa007c594875900ae2c341f1865d19fe2c1458a805904861a543488a17142a2be458889a91a064c243ee9569164a2c7c59091c50f3a3e445804059803e2ca40078afd00ae0c1c5864057813e0154596800f15fa007c594809b00ae30bc65f8b051602120c1cc826f087227241de8ccd13522c6436b86eb0c3612fc58a405789761d64596809f1186007c594800f15fa1a543438af9162a048c97c8b0080ab027c0078afd003e2ca404e807900ee01d402c809b00aa015c2d58b2504e633844418b0d0cda09ec58a809916020224584847d10a6395412993d92ade2c445828af90a1e1ed41d1918f244e132204cc01f165216ac1398ce104f62c544418b0d01320ebc34a8af884f7027c0078afd003e2ca466c8ac900a221c42238b04813309cc0078afd003e2ca4441866d0b562c9404c807900ee01d402c809b00aa015c4298e5527b255bc5888af90a1e1ed4069918f20b604a2139c09f001e2bf400f8b2907a20ba204fc00f15fa007c5948b310d72341c58e809f165a23a49108e1510fe2be458083971a1209ea04fc549161a2cc400f8b291a0e2c7435c86dd04e6576404f4273803e2ca40078afd072e0f74580926104dd027e598882d04e61ae400f8b291662341c58e86dd164a20b42af8b150a922c34045800f15fa026c04f8b1f0cde2c843b587a9142a340c5998dc11e521f74580854106d5157e00f8cff16511526598801f1652003c7fd8afc8007580c2a280028a8318ecb0145279a52192c29485211e5e170a260c16500e512260bc95bc877b026c04f872b0dba452c45143b59cd60202156c33b26250a4e199845f1e0d09ee04c809b162a1b643398b9a84ef034c33b8d5c84df10e4a7b423d9dca132205fc5190c8500fe2a582c4807b039c903803e801f09a41378b2d001e02fc11e8293013a027c1ec8de908e248a44418b250cda090c50b8a191da23b5442787dd0fbe2c8401e879b09fe463a121c66d163a05b4a2e423d817e003c1218b29245208f2121c7c10f8a2c9491d8b10817f0a4c586826f001e2cb404e807900ee01d402c8055013e015c05f8b1d08e22c9411e82432ade1f7c4278a351a063dfca518b090d922c62121c0bf047a09bc596800f08e22c9458e8b0d04d2090c588803b077a09dc58a8ea507fa01bc57c83b913aa09eca7b944b0dba10a423a8b19288e2c2213bc26904de2cb400780bf04862c441de8471164a2c7458686eb13aa0fd457c424388e24e6211ec26f165a003c2388b2504d21f0c9cc8b1083fb37944168526817f003c58682691a0e31ec592823d03fa1edc3e18b21162202fc351877a847b0e5c1dc823c83fb003c63d8b251a0e2cc4586826f165a09eca7b944b084210a423a848316123cfc5829241112e263404694df298e3a22007c26f165a027403c807700ea016402a809f00ae090c592800f2ade1f7c3db884f04de2cb45808243164a015c02c807500ee01e402a800f2ade1edc3ef8488801f003c1378b2d1602027404d81fd0842007c59482770f3a0ab416387dd1e221ea4209844d161a22841d680ee83fb07f4149827784862c94007826f165a2c0404e809f04ee1e7440987dd01c62c644258a351a0630949528f47161a2c546788b1c84ef090c592800f160209bc596809d013e1e743ee80e306ba1f6c44b8b09000e28d442787c304e7362458841fd84862c940078b0104de2cb4134809d01360be415687a9041a09cc1338b0d08720eb426589c704f607f43e087c316122ca458882771bca016c20042ad801e2922139c2f9001e09a4106826704e6225c151897f04ee20bc3e58ca90f4605ac0b094b884ef1e9c13b8f1102ca05842a4801284ef225c3d187d109e6168c0b8919084e7083415687fd0f39090e007824312762c82121c27704e62c041378b2d04d2329c17c8249041a099c12184c1161a10e41da44c184de2cb465382490486263c0fe8b09112e123c4bf801f16521b241e6890b06ee124e7b98618876b34bc4e583ad29ed09de139800f160201e403b807500b2015402b893b2ade0b1c1348ca705f2104c106826704de2cb42108ca70492090c4c78d03003e2ca43648b19114249bc3ee8a4f162909ce40d8b0104de2cb403c807700ea016402a8057086655bc13b8273076a23cc12143b58842027404d898f1a5e))) (q (q (ReplayFast.packedGroup 6 0x219c43292d51b5d1d2e7f58b6529322e4a39ac2352359076e6da862281af10dc0ed40338abe12e2007c033001e035a38ec00f0fd91c6e0078ff28093003c02442b9801e00cc15c40478066003c0234251801e00cc128417f8066003c0bf4427801e109a283c00f0066141a018c00f006600c235ec00f0066430a35cc033001e1eba35bc00f006646da354c033001e47ba340c03318cd19fe019800f15fd18f60078a948c7700cc0078f648c67003c019947080d700cc007806a86b300cc00783588c4300cc499461f8066003c89045f7801e417a2eac00f006642522e1c00f0066401a2e0c03312911416019800f0a09168e019912c801700cc00545a1806624a22cec03312411646019891c8ad700cc0078c1e8acf00cc00789528abf003c019894e8aaf003c4964555801e252a02fc00f00bd1526007894689d3003c61a44b9801e374a234c813119910fe49c8ad4877b01046fd941d0b562dac47e846927e10e9e4848c6e85df1f542d2939081ff217c07f8328858748948eb42bf97162e3c5c68b5314762e1a13ec7db0bb2581a139d28d25e107162ef84b882c7124420d415d8c32199a09fd4750cc9049622f8163065604944339114824f0bb416140f1991e21a434f80f0824b13a4167832a81e303ac17740ad8e7e1d0c00940978c761eb201cc82726e500ce01982be806f15143498b3a806b0f7c4418a6321aa043c13e92131d8a471411d88b310ce0cd409f9153250e42bc0788916806700dc01980350072049457380ad19f22b5c0938abf02ba2b4c04b8ac30f7a0ee40e28adb0cee143c2ab89e9129a0dcc4978e3115c631ec57441c5815a342204bc15d024e2afc0568cf915ae04945738033006a385467285c7158e34246eb8adb0cee143c069809682bb02b46938127157e02b467c8ad7024a2b9c561815d0d1a1a1c5718adb0ec22b1c1ec806515d23ed4657853915bd05760568cf915ae049457387bd024e2afc6b98ac7021a0ecc8bb898f1446057456583cd1a3247ac56d415d824a02b467c8ad715ce1ef40938abf076645dc4c78223197a410c56d4127815a33e456b812515ce036434a8a6315962b1c90f8ac3024e0e6c3de917704462b4c4c79001144631c456d4127815a298c56380d915960e6467c8ad7024a2b9c56187bd22ee088c4c78d7110e20e0c7f481c515e255f402040ad815a23a457a83a7015a16ac574812515ce09cc56f935d15ae1ed430d890115a605745718033006a2afc33e81dd1ffe27a44a6892f024e2b0c1d185c7159509ce05688e915ea09cc56b88711d622b2a139c0ad11d22bd41398abf074f03641d34273815a23a457a815d15c61cac4808ad30b562ba40928ae7260a533c561893f15b502b60ae8ae3024a2b9c05686870d2a1a4455f8ad715e22b6c58f8ae9121611c456992f9158d02b657883bd15d223c457a80ad04e62b0a056c8f115ea242c569812515ce11c4563843f15be02b43de935d15ad02b64788af512162b4c0928ae708e22b1c21f8adf0c3600dc01989dd131e02b440d88950082443c9a6443f82ba2b8c0928ae7006e00cc36e872b1b8221c452d8a5f159606cc50d80d9185e2afc0278ac31f7627742f287bd1cae2b5a1dec15d10760ef4561843f15ae151472a8b3b156a2d5460b8f3d07c63f5448b935f141510fe578815d15c60494573883b163e2b6c02c8e16877b20ec0ae812515ce1edc21f8ad311ea2bd42468549157e036456588f50779152656b8af1024a2b9c3ef883b02ba2b8c271867d15be3ffc4f08ed11a0628dc44f93091c061b5c56d881323262254746448da25639f4186443f824a2b9c3db8af10fbe20ec0ae8ae309760c4c48b808b15be3d1c52e8ed51c4238044098d8915ad0576683890911fe24343468af515d22bc4569827302ba2b0a139cc2f074d05760928ae7124a2b1c6c383a6824b04941398eb1078e03d421f887b02ba2b8c223cc411972105432c8daf01021ea49cd839482bb049413983cd15a60f1c56380d9157e110c5618eb115ae00cc01a867d125e259c4b58d031a9e2ba42d58af11b82057436e80410d922b7a21fc12504e60f3456983c7158e036455f844315863ac456b803510fa3424336868d15b62b8c6ec896b1a9e4be457485ab15e109ce0928397006e00cc1398af10b56214c90a8ae9158629fc571843f19f221f46848ad70cda31a43e182151ffe325413c443f84e62bc456588e9077909ce56583bd159610fc092827311e2208c6848a9684e7338c1398acb087e2b1c0928037006a2b4c6e08a5b036626d421e80411b0621ec22380591585111e5698ae9024a0e5c01b803304d238c445587c315ad10fe44d8125072e00dc01a810f07be0f648cd83dd15d22afc5698ac310e22bd468381d1123e2b3a1dec87115e90e9e4388aca824b049456f86c901162bd430d88710a762b2a092c8830d1a2b8c08e8abf19fe2b6c3368e5515ae00cc01a83a7077a280450289e5129a10fc56380d3024a0e741d98acb08862b0a21fc0330072043c57487c30be62b0c6ed8554877b1b648e6862b158e13fc0878ec515d21f0c56143a799fe2b6c441868d15c61b6408e8abf0cda395401b8033077a2b2c21f89e113d233041b991cd0c562b1c27f8ec50f3e2b0c10a83a704f110fe57188830cda2b5c01980390aae3ffc27f911715d10ef6441868d15c6) (ReplayFast.packedGroup 6 0xa64ab48dc117610a661388bdf1d322f82138c271176210041f18e5504e22ec41a284011e720a6447a8043065a3b648094401853209c45d888f5121624045f2804310e22e2c1e687ce868b0a641388bb112022f9447a804312160d141ec824510e21f3c5c5434596ea0104200829904e22ec44808be5008224341a2858516ea3a5452d89a9085e2f3c47a804316ba44cc4389089023a2d0a200c29904e22ec44808be5121a0d142c28e9514b626a45e793d908862d0c05c8b8a868b1a1c14c8271176223d40218883079a404a138c29910e60d140218d0711e203bc5ba84011782269c240804f04e23b2c2b8427185320d1402188f1090203bc5ba84011782269c0278d0709ba21ec13884ff223d09c654f8299068a010c4748be51a0e2f744788be101de2dd42008bc1134e2d0c2408b5d0b0a2f3c33984dd078e2e2c31583b9062607745028cc11272285480f91bd04e20c2c3b5843b0b4513762008e55178112060778b7508022f041a28043053223c425d8cbf0476484c2b4879e88030d140218d0717ba03bc5ba840112922d0c33e854f00a20a644788be10be612ec9098b5d008a0ee42da847f919e14c2200c54f01de2dd414c8345008623c45f08d0717ba23a425d8bcf0b0a19bc01a8b5d080227545a14401868a010c0778b750a9e10043cd9153151110061ef888f0ffa1fec1ae882d0f5254dc7214035a42600d4028413d8dee05d430b882105560d7448e882d2c0d03be14c8345008623a45f2843911e22f84683840117160e6426e8b430d2a3efc5ae831301de1b1452d8a61135224e49548e910996223c0638041039e04f2077c0ef05320d1402188f117c213745a186951f7e2d74189840117160e644748be50872341c5ee8a9f179e16146e08d571c4a397452d8a5d14be085410b821f01aa033423f848113163b5450d85050b461d8c74d85bc81df0d140218d0717ba0a6447488f1068e13745a1840117162f945f083990d2a3efc5ae831301de38940638e5d08ee010478184391b82298449c84cb039e04f45e7866f178212ec455413d8d2a3efc309813d25b23f743b6803b0a4251d469d40ef8872341c2c2875f01de1b1226ec3450086341c5ee829911d22f942008b8b25f22f3c1cc843911e22f84309868709ba286c3628a5b13524aa408f80c7042a191c6b086d725062f02362c6870c2610e44518c250dae223c3ee86431dea25d44dc85290bb60844af944dd873210e452f89ad114630dc9544401868a010c6838bdd053223a45f280d91686100497c8bce88030d140218d0701b22d0c14c88f117c22f744748be50c261a1c6178b5d009e54cc6f689cd1b1e2f021a2c34510e203645c54345a0260a64461840113b224245f08345179e2f944c68b5d1686188c5e086771a9e297436287dd184a1372362c299118610044ec890917c20d145e78be5131a2d745a18623178219dc6a789ab0f3a085480784dd8d8a2dd21a2c29913b224244c6840117ca230c25d8699110627a43ce8d2309ba08541f48e7b068927a63ee901313b21a64441898d16ba0a644848be108022f941e38b75184a298449c9123008227763098ed893b3263420088c309760a6448b87f1138b043c3ce89b1957a10ca4c6c4bb131a26c45ba823b138a014449d9212938b26c45ba8cbf0476100446184bb05321a9c49d891693634f644d88bcf08022f9446184bb05322d0c97c887117ba2e2c48483d12ab926c680989a187a233fa4cec175148d263680988dd16ea54ac5a1840117ca0f448dc9521179e4be45ee440189762634461835b10a616ac20086131a5244624c6c85311121b7a4c3c05127090a667da804310e22e2c9158fb505322f942d5898706b50a665c5922b1f6a0a64004887c85333fdc69e8b4316ea0a644bbcc7b17b90a6614c8bb125f234245e74299853225da4c3cc8b0c4525de021887119562e2a4aeca5919b512f619a84bc8bb3223c2ec495391de221c2eccebd24461254a4a85d90bba411a302d105224a18124a7cd891ce232644128fc6825307741dc892f271604a212dcf2704ae096c79280131faa31b2329c65316990a9600984a121ea1b6ca40819f054a106a36dc86706c2463436d494b80be27622e9c5d32725252635083df0271251e9198756926f24fc2d58a4d1bda04f402749338c2644ea496c6130e4520a60498829246917fe03885fe92534c6c45f422d845a49da490c33319cd247e0728646827303ac09c921b02e914c6ae386130d0e14c248ec82f0fb52416684893f19fe24041f448f391624f4c55242d7917e0b5c62f48e198d646e402848b982ea4b5a459c68900ad21de43b8b56827b04f46f648458a96403233dc0eb07b608ec422460baace539c33d860a8e3b4acc38e46bf8a521afa442c66526fa463243bcbad0f862eda436cbc316be1f0c5f5470d859e1c32428c081070a03120fed22503f9212e30980eb078a1a2469b48499a1a3c4a255c4ab1a291fb666987c7904e48fc00947c5839214ba3e0c523227d1afe40287a28347068c30a88992842162c87f92dd05464d4c16a9232826f04dc0968648834705bc0d18899285a022c66d91c90946457c0b781a3113250b466d84b32391068e66d86151132072c0e486bf21fe22640b784192392160c75781a300e51ebe30a8e868ef723e424d88e4825f219c432812e8ef3)) (q (ReplayFast.packedGroup 6 0x2f74083890d008e2d741388bdf16ea11ac5f0802b135631241aa8bcf23d645ec5e0435581ae519c5ee402b833a2f942358be101fe01040238b5d04e22f7c11181070842035c5ee8c7506aa0e5c1d980c700563bcc5a1446b81fe01040238b5d04e22f7ca8c83a78fbe503c9dc419d820e035c04a8bdc820f145c21080ff008e09c4166846b033a041c8d882d125d50b3607f80431dae2ec402080d717ba011c5ae827117be21cc04d88ff2c2e0c4c5a183b9098627244d48fe91f022dd20cec0ff29ae108406b8bdd008e09c4235905306660f1c0838a8506c60b4457092eb003a31fc2c68fb7033a24243468d48833b09c440887d4820f0f1c5d8804317ca03fc76b80d717ba011c5ae827117be429463d8be10ad20ee45a180eb09ad03fe06b8bdd0086011c5ae827117be041c5f2850516ea124c1d38bb1202624945f08909033a39a43ee82cd0946128441380130c02542c07f42cd820e2f9402183a71762011c5ae827117be035c5ee850516ea24945f08909033a39a43ee849320264f9c19d8897059a561c239819515f50e9e2498421008e2d741388bdf0a0a2dd4111810717ca0e9c5f095190fbe3f4a1d3c493263e035c5ee850516ea15c426a804700562f045ae827117be0e9c6788b43005a2f3a2b8c7f5121a4f9a249c51701ae2f742b8819d1212011c5ae827117be14145ba8223112e041c5f2849317620eb421c8e690fba164c23a84a30942209c009860110be0c0c26189c92006467c5a145938676242444b8417054641cc9f345718a0a2dd444b810717ca035c5ee804716ba09c45ef8be1124a2ec4486851709270f341bb848f092625fa282c0430a0a0f1c80945698fbe49a228bd0130085141606b8bdd0d1a220a26bc0d717ba011c4db890906863f420cec04716ba09c45ef87bd25162f02083c0d70a2e2f7206bc043008e2d741388bdf09ae01040ce8b75020e2ec4809922f01ad135e08384d689bb11c45ba4107847a2f3c0838a7717c1135e021901310e6041c04d819d17c208f45e7923b008e2d745d88b7504e22f7c5f28bc10f7a39a43ee8a4e833b21cc083809b17ca11c45f04107847a2f3c3ac804716ba09c45ef883b020e2f9426b8bb1122e2494645819d16e9135e1388bdf020e2f943ef80472a322d742828b7509ae503c50444d7820e011c41d823d179e1d6426e869d19162b2473e84d109ae3cfc90681750a7e15f226ec04716ba09c45ef850516ea041c5f29519047a2f3c3ac8bc10be6225c2b4817523b615f42b88b4314de011433e8c910ab241bc29a84ff12ba160426e4571847a26445e74569847a2f3c44b85658c261db2282c23d179e0f64564819d9782010c0838be5047a2f3c1388bdf0fbe011ca8c8b5d153e571c5a18dcf0339100640a856a833b19f402285f313c2285451a85591c060c3c80485350b92378c30f4107847a2f3c7808271008e08f45e78bb100aa2e2c0ce8107067602244468a4f23b6200413182ab25f50a6618989df192d06760238b5d07720eb45a195c716e9041e02a8b8b00863b5c020804716ba2ec4189827117be041cae98b74820f08f45e7804716ba041c1e38b4315924cb45e089bd1399049644485ab12020f6422f812521d20674541423d8086404c11e8299079a321c5f280470f9d0a663ac8625047a2f9406c8b430ce61614023829916ea0cb61e380650012470a11ec043047a0fd41e385ab10e6026c1968ce117610cb65a1804716ba09c45ef831503162f0218ac6730a1e232a11ecb75047a3ac45e0423d808e2d741388bdf0ec2035e06c8b42808f011c5e093470629011e02c854f04e24f64028804707a2094c2c940478a0a2ec42b28bdd065a4f645a181dd008621cc04d8401179e035c37486ed04e22f7c54f8b8b26720e8c2b4872f0e6218ec11e80468ad3010c2829339176215945ee832d27b22d0c0ee8401179e19bc439809b0be609c45ef8769142e284c7688cbb1c8e3d244664565a42a0cb2282c32d113a035a196c40101ae16146838be502da100406b832d0b0910062008cd9168510062008e2d16e912064748054880309c408b8347062a0f8e1e896371af639dc4704315971621c41f140d781ae2f3c684848116ea035c5e783150b56242c478890917ca2ec40218bdd08723704530893919b22d0c7c589a126710c5606b8bcf062a24fc5f2431581ae2f3c2008bdd1a0e1a6418a440181ae2f3c20088bd176110063ac889b08011376309868723263e74390448181ae38b45e744018976016448b43e380b2010a06bc0d727b22d0a1a2c6a71f7d035e06b8b7507ba0f8c5f28345240a2f721a2c0d716ea0f8c5f2808910e6026c1a283dd04e22f7c70a8fd711d22ec402182c91782159480943e381ae2dd41f188dd17810f8e06b8b7507c644a45f043e384e22f7c1f1889b0c4a1a348ca43e381ae32fc5ba43458cda32fa06bc0d70cda19cc5ee832d9a0e0c560218871185e2e2a14cc0d31762486490b40d781a609c45ef887301ae2f046d18a05198226bc50a832d17620ebc14c8be501364a0c5ee911b06290cb61388bdf01a6035c5e08da32b260a645f240d7865a2f94ac9832d17ca034c1388bdf17620ebc6e48a05198226bc49c8a1521722ec41d7887301362a7c90a8c5d1caa2f7465083d103ba2e2c99c830b0ed6035c2d1432d81a618b414cc98b14b6) (ReplayFast.packedGroup 6 0x4f744e28f1b072a265ca4087788a2f012c60280d927ed075e0eb84bf88860c1a0ebc4bf0096075c34a811d10fa0f9448b41d797fa135c5e58b670f86075c5ec84bf17de19bc69c8b4d008a145c76a89e512da156c29a84ff0f4e1e6c40993268a2f2ff40eb84bf0096135c5e58a1909ba186c364847f0a762e5226ecbef17b2161432b8e28897f012c0eb8bd917fa135c5e58c051fa21a345a686771a022eec25f8b671a9e25ac26e8d8727ed13765a684d717961a346808cb918d212fc5b3804511060e5c5ec867716fe0434ae083e901a6310410582070cb2191225fc04b180a30bc9fb43858cee388c31741d783ae0a9667f83cd060d075e343804b0b32135c7e88bbb0c261a1c5fe804b180a33fc68484dd003a0c1c62083d1078e39dc5b38b7f03ae1dbc39f8ef5054a01049bd8423202227244d484be83af184c67f8687188231b41c281d68a0b33fc028873f0e86004c17c82f304c22b341f493511895137626b8fd11a1233fc028868709ba1dbc39f87431dea25d488e80132be60394a4082f323b60a1c36d83e90472096c14644dd99fe31b418383d1078e270c08844d78d22137402584d71caa301431183d127ed135e025869101362eec72a8c7b17de135c58783c7169a2dfc2828bd9222e13fc9ae85850cae33b2282c69109bb184c86244d78d22356a23fc04b28d50c1e0258ab083b71b24a588040813703846bb830703b5012e04d804b161e54ac045882d111e1ea43d385430a7e581c17ac2f51e09012e23f88f10136341c02584d59caa466ca72404b88fe23d46839075169a2eec4788bfd01362dfc3488493009622aa249c54511e2341c99e89e329aa23549da804e88ff33e404d43fd808a24ba04dc09b19c60a0e4788d071046576466987a91dfe21841418efa831f23c4411887d11ca1954689409b81361b5c24983fd08fe20b44478e8d2325026e24983fd08fe2d345e58d07013628646719628813701645b3804517fa2fdc3da8d0717de19f469c8d2f13ca156429a9285049212bc04d818f177512be5b38b7f26ce0ecc13c449397fa2f2c1fe847f17ee1ed46838bef169a19f469c808b0b0a2f6484893591402279483784d487fb0ff48d48bba87fb341c5fe84bb179634e42578cd909261a845b3803b17ee36041fe8b7f26ce20b44478e8d09ae35943ee8a890fa6464c447882d1a0e022c2d2872101323e743d8820d02e9135e5fe83ad146e06cc4d495131fd209245d4861312864d32257c4af09ab01645b344af9796341c5f78bd90cde022c2c28bfd1a7209a43e184af0ec61c9c06c84d521224d645008ed513ca35948f085530fba204c29a928509a6223c51c84f089ab2f2c6838d3917de2ff4045858517b219bc25787630e4e09a420444af97961f0c50b8a1913163b5431590912576359223fcbfd00b22d9c5e58d0717de022c5a6867d08fe2eec249858513a911fe257847f16fd12be5a6805916ce0ecc6838bef011600ac249951b17b229fc63482152909124e23f8b7f00b200ec6838d090d0e184c79388f522de2eec29a854b11a2010421184930236015ca3a82610d61124e5b38bcb17fa1f0c5f78b4d0cfa52d223fc05916ce2f2c6838bef1bd2043c5dd8bfd1a72124c4a48b4d008a19f41dc85b508fe3422249c10f17fa37a45dd805916ce2f2c6838bef011616145ec866f13aa0fd45a6404b875e09a42a78d0717de022c015858517b219cc6fe80d3239a1ca439691c7140a3954025893907a224f45ca830b0abd0cde19b92d288e758dc16d446ba88621e221dce9d21b51026447882d09a657d43d387a91ede46443e88ac50fb64cc48f1905904cd016e2108429011a0104252805b1c1634d21bcc8930e49038e07184ae833b0114870819d02510d569ee915e859b184c9908f0111121a248af82cd27b90bae44482a326a6176c8c88587128e3b0a166d15f0a963052165c5471e590a4673885450e9a30fa0f3c45f03ce22fa147c71718be1c14446931b25fa3e1a138c71718be1c1444482a110e906764b18566820f0a3c165829081ff208c6bf9392808f0de4015c02b008e34c45f240d7a376272451b8e6c808f00ac671804681371a1c98e404781ae2f840238b5d17620c4c1388bdf0fbe00ac683889b01362f7454f8107179e16145998a5d14be298476a8a1b127238846b285f101fe06745a140ff8772394c07f91bd22a210ec27482eb0c4106760158d0717ba035c5f0827117be041c5e78b1f1782011c5ae8bb1124a269c5ba4107808e2d741388bdf1762035c5f0892516ea571c0238b5d04e22f7c06b8be1124a2dd4189802b0fbe341c5ee8b4301fe10842148f8d008103feaa088a081af011c5ae80d716ea03fc5d8810704e22f7c2d58be5005623c46838bdd103a36b40ce8041143a174cb00419d875a088c5758067134a1b5c7ad8ca30811041e447802a81ff338c01540d78b5611c45f2409b808e09c4439951917c2026c5f284dd04e2011ca8c8be100562d745ef87bd1782541c5a195d9072e4cec6838873013616145e78d5f17b900ae0158be101ae25da015c0ff0082035c5ee804310e22e2c346802b16ea11ac5f291b5059a108c5d8402b808621c45c580d91686035c5ee868d107600ac07f8041008e2d7413892291a9238140c58bb111fe08545e0899317c900ae06b8bdd020e48a40ce8be501ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242c02195691036329c19287dd10e20afa192c85b0fa21f54192889708250e16485889f0fba55a440d8ca710b2586c7cf8267041a1f521bec0431136284203bc6eb14d2299c535898b1a06286c2858e2900ed0c26122889b0c4a0c241bcccaf112a1b2430d801510d6323c21d91a686130914312804b0172010c44d8a11008655a4643887110c50b967bd8042848b012c02182e5048a4f02172d2ef0085091605c86eb0096091411e82e514b6262c77b424580861bac9e092ef1dee262c52d80430c4a1baca5188711722315412242e58c4a228c36493e318aa520a122cb6b1b822e12077c20d2c0d012e348889b2476012a05cc0b90d2203bc05c889b1a9a012a091c691009503be05c935d01721a449a080ef185e2d7c72a83c716ee0f4c6298b45267e2ecc43e86250056389c03e8a5b131626a4318900f09fe0854111857517d2215c3d140ef81721a447859329008502e607781231216421405c412381de2fac09182e50055048e05c808b070502e631283090056048c5f580b916ee15bc5e1824517d227fc0459005195d0916184802b01de02e45bb8245195d0c260918beb01de0b961848ce317e1048e07780b919122dda05cc0ef024602e40218871233a2e3205cc0ef0246242c5a280d30c4a15bc045802b24ba28148ce89af171a20ac05c8df682470d1c1be8122855b3ff447a83cd06f20ab41bb85e11ba1048e5f58b4501de2f0c0218871171a19745af802d07fe2fa2077c6251766048c5bb80ef0ade314c1c286c92ab226b466882e507c7308431743858c4a32dc01540ef85ca048c5bb80ef17d60e0c4788bb3087248845f48b7717662d7c1d68e4f17850b9609180ef17d60b941418383a1ce010a172c1230c4a15bc5a28b771766189417286c9151e00aa172cb7717662d141d78c530c4a0104aac8dff135a1f7466890630f35048e091808b00560f8c1418bea8247189444d8c5502462fac1f18caf005503be5d98bc30c4a2ddc0778be918421ed461387df27dd03be5bb8bb31076226c1c180ef01161b240218917008221fc17289c722462d7c1e8932887070c245f88bb307c62ddc03e8a5b080626a44c583850dc60e0c5af8e5d0d2a082406c8a7f11a21efa1c1cfbf115219b43158b8d09fe3ae41c1440397d2249402c8b5e87c70fd41c2c30917e21b8c5e18625168a15bc028837d07c627fc5af8be9176620ec0e8877d28e50c26356862506122ecc1c28b7721ce2d142b78a8e870b226c461883b0612245c43f83c726510c26371862508060e1452d898b0612433c1ff932888070c245bb86e3178618945a2856f18a627fc31693ff17d228144c587dd135e296c3cd879d28b2454c10a921126a655ac11f8def17190e16371889f0fbe2fa43ee88a30842230c356883b178618948e283d916be21b42218b450806220c3cd8d45001213fc72c920d26b614d4063838488870f6408e43ff87fe110c5af43ff978618942b78b45107609a41fe8bb31a9e29741ff808b06fa389c02d88a287ff226c48b887d1a7a00240b686c927c90ff61e6951b110640ac004437d8c4a15bc1be43e381162f743128e27178627fc5f4883b003e2fb47fd8bb3006a2a3c5bb437d968a022c5ee862516ee2a3c6718bb286e72cd472e835b00610c1e5bb8b7b166e2dc45b98b790db2249c77b42a58efe16a46054299a42a00c2087cd07008621c471a8b888097123455d4031809630149fb8eb1006102a60b5841880630c1c06c8031060e043c02880a92b1207aeadf833d18d502a65e5803117b22d3433b804b05320c1c087935917ee0ccc1e38b9d2b7e02a46a882a5042a38d432981eb131d0a9618383332b7e2d9c0878b9d1aa2012c5fb803117960a6405483c717b22d349ac8e05214a43e495b80c7033e518413283850a6a34b214cc10f17ee2f2c0258031060e0a945b387bd05324d9c364804116fe2f649ac8c0506e62eec9bd84231fd242d44d589bb139231241fb912320d20a545fe87dd03050dce1b9890d0096043c0188307054a0a64801958886e700c4025810f060e0a9414c80d928110a9636483d108e6097443f95272b7e0ffcae1846b2346245c0e482871a3d0a6618381d7866656fc65740a997fa2f645f7858529961372018c1d70152013c0878bf716ce00c43de8bcb05321a746ad8c8b0ae62b22054c29903ae043c89483e3060d00c614c946717de075c5a6810f17ee2acc134804f08fe2e548ce8b9d177641d45bf963326ce1a1c3098d0919fe15cc5e5867d054a0df43ca84ff0a1a19247ce80c72616295c6ae80a912ce35c401842a583ae2d3414c946717de11fc5ca868719fe09a40278d090ae62f2c33e80450c262e745bf810f17ee012c602919d177648bc5d4833b145228ac6b4837307fa12bc07c82490cca0a1c1ca4299821e012c14c8e171dfa0d7a14cc1d70096013c15284bf05322ac225fd4d51ce21dc472b429997762ff4087951716ce1a1c0eb8b4d17ee012c5e5835f17de245c14c8d4926cd076e2ee83910396020a0ebcca5060d043e0258c0503ae043c8ce93f6821f135c0eb810f0a2e04345a68b7f18f62fbc25f81db0d0e356c7d987ec83b72eec0258c0503b62f6225fc04b03ae31ec5dd8517169a043c5bf8bef0cae12fc5ec85851bf912fe26b81d7021e145c0868cd3097e1a1c6ad916f0fda152c08984b31c72) (ReplayFast.packedGroup 6 0x2edc0f589fe831b026c03c80750012341c02186e3197e35440128759031a2cfc5e38b590fbe0c4c1dc8f1d1aca46f440b88151e8214442fa89f513ee157c27484872089063637180790a1e06343158677169108263718075013601e40048fd1006a49bca41842125e23e3473a9602831b143c3718ee2806b00d403c82fc806b01d404d82090c4a01e401a83bb241a42bc10a800921aa341c021868d2c060cc402088710319082603a83c7113601e40048d072ab907ae59e8677175906365c38b3916a6264c5c240e189f21f6a03fc73f2b5501d603a807998f6002203ac075013600243ac80790d1a082439b8f350a960b6a03cc0e1013607ac6a8818d00ea00240158079178e0df45e287df1b324ffc486866d00fd01e601586e303d60634070809b0c4a01e49cf8677166e2cd415b904e80f300ac37181eb031a01d4070809b0012094c71a807884a71b8c5bc89ff16f501e6312889b2b5a01e44ff8a5b168e262c6e441eb81360634028807501c207aa0c6c09b001201d480189091fa101d60048075121a3fe40048075121a349c00480e1013618946838c1d008501d60048c7b031a038404d80091fa2002468380530086375c03a86c910e22e3c59c87df01a647b203ac09b11360024683804300561b8c4388b87167219dc03a422b9a0e01520c6c0091a0e0b92070c0090d1a18940c68883013653ec3ac82091972105407087a5038a3f549ab418d813600243468c791fa206346809624831b063401586e30136002468380430eb2226c71a868d041231ecaae8c2f072e08ac5a88b6f16f60c4c76c804127ca4f8c23e8f828457002463d8e351136341caae83970d1a537c371809b0c4a08ac06984f684572cf421c8cb909d6355a0c6c09b0c4a0f5a070c7a90f4e0a04857409b8012026c0c6802a8137226c00486a31a0e038404d8c790c4a0afc311952b0d5a1b8c79e822b0012341c021889b0c4a03843518c790c46026c61782bf2a563dec52d89a910e22e1459c84391c9108ae9f2889f0afa1f7411540e184fa002407080090c4a06340158d070d460afc129804100864f8c9378a6112720c241a188711d623ee49f8434384a60c240048625031a00ac68386a3057e4f8c9378a5b13521a8c6838043006e30bc7248fbc86130024312889b1a0e1a8c15f8253008601044f98c2f1ef50bf60048d0700a50afe65f834284fb4a2c00442538012094c351854519720bf455a95e084a7189400482450a8a03847588e551b121eb41f4882f148232a2122c6a31a0e32fc9458342804b00a40128630847b531c9e3422b9042580a10bc5b90b8a24c2106c06d08a21c7c7c3418f92ae1ad2099ccf90d22151455a866311aa545208ac8f51046063c415849f093a236c6898a07022a4e52025ccf90d2215144788fe08013002444780090096022c41684d3221e506417c827c817323c468d404b8012016400480b911b2235c469804b2bea1e9c3d484f113fa21ac106854d2c1102e67da80088097036400480b3015e012c0eb88f511c902ce099941880971894004801126460dc4045802b017202bc82c80411b12557c02540af906e20e40aa84ab00263c6c9c39603015e4af43354011abbe506400884ab106e075a008c3c706664c8c69a91b1002202ca0ebc4ab030353442a69603014a19aa0bfc82d1f1e134ca68960280d701ac3c941238dd639fc714408da09e394c5db404bab9e189475d8e5b1136144c9f186eb27ca296c52f8a61131625a450d89390096324c31592e30f121ca4280819d166e019c85e94fd0d79012e375804b216e3a02025c6eb0c4a01f421c8dfd196e296c52a8d57166a2cfc066898b12ae087c10b92e302fe18aa004c123011a02e43758043009600248ce862501b2573c75881d703021c9c3958d93047a31a4364821500824f949f18067087e29820ebc04b01b2023405c86eb0012467431280f52abe075c52d898b0c5a08ac1be8e1f16f1075e76c93e48303012c06c80090246023405c86eb0086467431287ed19a63ac404781132abe4b340c084ff0c5627ec4c5895714b6227c45193e50fba108436484a30f3a00ac55e84cf0d6906067ed902f1df63c6c409950e8247012ca938008811b012c5ce800880ef1ef45914009809606041e383330172010c44d86250dd6094c06c81230ade09140eb802b00120c246a480771fe2245c3b1927908ea1334466808d00a620f406393fe83af075c02542458096060412980b900861cac657823c8303012c05c80430dd6189444d8245057e296c52f898b14360364091856f03021b240208de70c5a0df471488c906e627cc1fe903686e7012c06c86251136048c2b780b90dd618b411580d306e60ff459e437d96e2034c59f41818302010a15fc245009602e444d86eb024603d415f800906123b64aba80408613226c1fe8598857f1894364804107ae55d2122c04b07a2395407a85c701b2012a0c0c02b0e2218d439591cd1c522dc2025c0b90c4a012c122818107ae08f20c0c0b9009609140c082450172010c395804b0dd618944388b870cde18ac27f879b0fba3d1c52f8a1b1c522e4462a948f27b21a547ed887c8303010c395878b0dd627ec660898b12ae285452d887115162e1c7148180848b02e4021830900561cac122804b0dd60df41c28a5512ae1acc2bb82be864b2e1c77b8b8e857f)) (q (ReplayFast.packedGroup 6 0x2e545c68b85001a2ce45c393050d0e184c39386650a5e4942098c0e3171e01d403f8b95171a2e145c8804916a6003459c811d170e0c546988b96823b480c4188d8881c701d406bc04900fe0f245ca407f971a01240068f9b170a2e440278b53167200245c4807f1bda2e1c022867d0be627542da86dd102600ac74b86151c1901fe0048b8911362e345c8800d171e0afc15b8917191501d6024800d0b562e540048b8908e229dc1f48cfe8093012402c8b968093230c01f8b8d001a2ce40248b910b5644a4ab48b9516d62e14004843903ba2e243438e3b00ea0b7c5c386c90cfa2e2c760938880eb16ac5ca8009171200fc91d83168093230c01f883b1d0a2e240048b950092564c5c24049918600fc41d8e85171200245ca8853171e2e340068b390ce601245b583dd0316201c5c382c90dae342c44595c3173e39bc8b58cf6809300fc5c6800d1672077425d883b1d0a2e240048b9510a62e3c33980d300922e1c2f9850f1256342c3648b83214e42a2024c34709762e240048b9510a62e3c01f8b8d04d2003459c8a8b0a9e1a442a2863d156a198c4e48a170e4e23f472986c91a1500fe14c80091712519c01f8efd053200241af8b88807f0a640048b890d3232fc6789467001a0b7c0288151007e184c03f825b0e1a4894161911d0a0a221201ac0091711003600686a1006a220a006c11d171200245ca83e7009223a403a800d171d01d65c48009172a012444388e900ea0f945c285ab17220f9c5a9831305320f7c5b5839704461edc0718b830846035c3ee8f0e81c72e240048b952afa01265c480751716002414c8d0b07ca2e145ca85ab17220f9c5a9831307be2dac1cb8b8d022e2a2c5cb8ec1064a2e1c0af8b8f04461edc071813107e6255409e8435086e0d4c0c186270a2212e40248971131e26544b78a1b0d6a1e240ad4183971200245ca85ab07ce0a641f2839707be01d45cb8ec1064a2e1c0af8b8f170a2e445a9831316d6088c0718131027a10843db879517162e5c5c4800905323b046858a2112ae1ad40a793c71b7904f65c48009172a057c3bb41319712002414c80751d82342c1f38b5307ca0f7c5b5839706122e52071cb8516d625945c1407587ca2e145c48009172a16ac5c883e716a60c4c1ef8b6b072e022c3648b83214e186c6b783d7068500d61f38b5307ca2e141ef8b6b0d4221f40718b950262022c01a891703061b5c03a8b8f04fa0b1a03ac3df16d61a84731861507ce0e5c4cb80750dee010203ad03500cd00d60458b9712122e444928b8f00ea00d4020413181c62e5435083e716a60f945c283df16d60b945c88925171e04f4682813104de0cc2098c3df05ca04c409ec3e716a60f7c5b583e5170a038c5ca82e5172224945c78b8b08721a8443e8397171a245c36e88a314b629744d48ed5027a29d42ff81fc827b2e145a98b9106262e1c3e18e010fba223c09e8cde81c71a8443e824b01c60dc417540e38e0a038a175c6a110fa2e3c1b982eb0d4221f445a85ab17220f9c5a987b707be2dac1118b2b172e0f945c2919309fe42d44e4912305fa0102175c3df111222fc13881750e2e317c3508b2b049635bc43582eb2a0a14b44f343738d42184c47943718ff21a8459582e5172221f41f383df066217e4350887d07ce0f7c0db88ad0dbd06de0db864683071a8443e83e50116398c071891707ce310c0c140e38d421854323808b07ce0f941ef83970b56222c77c88f30842469c06f876d077a038c6b68776864b2e142d58b9116a60c4c5b5854f11360a6431283251a161b241eb8b83214e0d0eae98b8e864b18942a785ab1722226c14c8b8d1c52285c4c5911306490cc6691862286132e342d58b91135634bc4d68a1b170a35c44e39123008209a417e8b891c522e1c0af8b8f2a26092463b42fd84d2202a172c5ab172a00245c48cd916a61a845c589cf260621f45c2839707be24245b58b8d0dba25148c58223171d0b1e2d58b9500122e2435089cf170a4c0c1ef8b6b087221f44848b8d072e33645a98223058e2e2c36e8d56858f16ac5ca800917121a8498189cf170a0f7c5b58439170e33645a987bd04463f4c3ee8183994e0bd40c142bf970e1ed43ef883b0eb22e140048b89057e00ac0458615058e2ce41728e8516a50b962f98d8f147a3592163c00917123364ae38b53124a2daa15fc5f30fbe2e140048b890dba528c52e8a5f1daa286c8a1928316a6336459c42b780122e24140c493191509f60048b8922562e1434e8fbf16a6045c5c7888307be25cc577425398be0b1c38c881d24b5082677388231a362e942ee84aa83d71e744118772831b1a2c0c641e78866206c7be41bf95e62dca0dcc7e50b2906362a28e0f1972580c0888666802b08ec8e2926b25261e7c3ee85b110d2219c64792730a36148427a84f3018e531c0dc86d303ce1e9c4168015156254fc0588eb727fe404a0a4c5ed0eba109c262409b837e01e6174960280eb05249f640358f5e52aa012c8972b05002603a8009245201d4004868d004a00ac65f8cae804b01d404d807900123f4434680351136189468380430dc6082452d8a5d14c2262c0d98ed5127206345e2939f168e18ac9e68501019632fc5f98bb5178a1b8c0128d5116c23f2c1dc804525a238c410086b90b3a4b948228989102e120c810418d8dc601e404d818d175a) (ReplayFast.packedGroup 6 0x5760ad86130d0e04ac0968897080e3ebcb10412d8546225c20b841b19b64d4c61984f902b904ae44b86130eda1a1c04c815b055a1f2c3e4916923b64bc42be841b03ee01cc5528c431e220b3c095812d048f152c4ae412d8d0e184c28c84f306be198c36085fe82571a1c30986431dea146427990f506be199c331812d02565584a56888083ef01b454886788133056c44b805b1a1e05d404c82a3055207dc66d8687048e0ab40398f9d09e63f8c186c0fb00850ab62d9880c848f1f4460d85811f3a01ca0fbc15b1a1e267204cc15b1a1e225c04c81f72a52336a0fbc8971f5e05c458b409982b6343c44b81f7013202d67d780b5083d026604c81f702b6343c0ba8897066a336c3ed84f50c861a8498590f5101d02660fb815b112e2a4415680731f260b545528c431e22105c20d83350c3243d404c8cfa83ef091c0fb82ad8b6616943ea41f782b6225c1238a9103ed091e0ad8d0f02ea225c323864b0d3a3a1cae241f782b6343c0ba889700e615f492d95a91f0a192c32486990e41056e44b85651be21b2444b805b02ea07dc1238faf08161a1c259815b0fb613d427c858723263e74324933d0cce0d848f287570ede04b4440424782ea15f20fbc05b001a125402a41bf8d0e50a20adcf5324bd0436021805b01f721c400640b9911a0aac3ec815b1002091a044c613148d016e4ee808900620024364805b175e123c93f8eb103ee043476c405b80b61a3419d88971b0e036475880fb10d5016e25d8089006237bc0048b5b0d92161402d8b73075a37045308939128a0c5c10a940317aa24ec5e9405b811200c402d8def0d920cb202dc897011200c400486c91bde341c15684a50b0a2ebc05c8bd5061a298449c831716e606fc02d9596862f00245d78bd10872036486e430d80123704451805b16e502e625280b881133ac404480f525e50c2e0ea8487098900ce31d839909960c2c21a8032861301045d342fd88ee377487990ba8577010c60140ab98be02aa0b5c64b0a4e14a43cc94488283042c0a096031e360aec708414182160cec81f866b0a960aec81283951e360504428816b1b5d0bae1318ae12c06345c06e42e58d0a44c201ec86b007a270216fc49509a506160c28350859309742ef84971b96347c04081132736250a163c88911de529a15fc5f1226d0af6b0182ab2c190a3e38c828e84e31fe41388235289214a483042b788aa223414fc33325e2580c13182ab0bbe38f213ecee90cc5064e0c9867480f301e48f44139822619aa05fc69b078a04e2055c175017e02aa07fc60911ee03fa137c175017e01fa12dc2232a25093617f81cb0bc2004a04fc2a90546027c009857f0b0e1302125c90f0c02181c009845b1a7e127418f8774845f1fa427440a59c22029469641f799ea114c30c8c2883770f04199849709be07dc0dd8aa0841705d4695807e83fb00ec8b341a78e8e246a0d1d2f5049900d68a080348333213442382bd0b2e13a20c1c5a112f9057e045804682b70d0498b4151ac0619aa098c82d09161ea43d384a904ae51ba094c6131b39049641387a8802b0f5400a40e3845e3b3a06bc06f0d060662055c1750c86191c291948100e501fe0ba891e80eb18e4293863f0f410126193881b199628bc05540358b461da2015c00d003e2e4a006c075006a04940718b890d0e184c0068b8d1d920a7a006c0e31712184c3438131024a00d45c3804916a601d45c8802b170a003459c87591b1e01fc06b89cd172a4cb455b8b2b214d038e0928075172201245a9800d167200d45c3804500562e1407181a71516002433b8b95053202245c68b8302a225ac4e58a190252407c9418961084a17da0a8c035170e01d45c8800905322e342f9800d167219dc0158b8500922d4c18987c3008a3b5469789e51a9e3804968855b0f1e2e3a098c12500ea2e4401a8b8700562e140248b53001a2ce467f887f11062e24336868d00122e345ca88e901122e5c8538315265a2e3c6a789ca824b01d45c8804916a6003459c8035170e01140158f9b170a2dac1f48cff11062e24336868d01a62e34a4f876112d6353c5c74035805601240068e5507d200d42d58471172900d6006802b009239541f4813109a900ae006802b26820c32015c0e31a022e340248b53001a2ce45c380450cfa00d448088f512162e545cb8b9100121f0c2f98b890d0e184c09e8b6b00563d442ad402b93c227941fd8a19008237840d1802a806b04942d58b951a1200d2092c049001a04945c78a7f1a1233f46348b89021a5704004820b24a22e52092cd010092054409e8b8900122e546fd812482a3038c6808b8d170e01245a9800d16722dac3b08b891e2e2e442f987c30cfa056c7a78a6f0082286c0d18d83171637845cb40e380ea2e440068b3901c605445c48009172a0a644808dfb171a342c3398cf920ce2e1c5cb85f31d821d8c50b898b19fa523a0a8c0e300ea0034186807501c62e1c0a8815b16d62e440248b530f86003459c80451a022e3433e85f30d0e184c6848f2722de23d429a8b970ab227844f28007143201046f086c90055056e7808b9482a3038c09ec3d919fd038e03a8049001a038c14c800917121a64098861306be220c76483e882630a640048b89001a012402784be81c701d4024800d009e04c45c484bf02622e2403a8b9100922d4c0718b8f00fe))) (q (q (ReplayFast.packedGroup 6 0x3be211898b135218ac4df9017069d02de646803f008616ac0188009002201540208871001a02dc5b98baf000e11f406c89c724b102de0218871001a08342d580310022012c02a8041194a013cae78d090d0e33fc2b980ef016e2dbc59b847d265e43ac02386d7153a24d205bc011041a010c438800d00aa010402585ab0062329407786871a12013c67f85730c2600fc00389c729e202dc79d8bb4816f001c4e39109016e2cd2077cd090c263f6c3f6815b0a42044c9ee8f1b025e310c4e240b7968e2b646dc8973008e1f7436b82e68133323c79b853d0f8a3212046c06d01ce3e52008c011011a204c4448f43221e1ea42a68c8f249203bcb09408d8022015405b801102da00442d58099067e02341ee8e15100e171c095408d802216ac5f9833f03162f1c5ea850f00962edc6a881d116c632bc02386d90a16413c022804b0cfa2aac5db8055008228045028cc113ca253449c8a1520de21bc870808d0bd215ac0ce847702910266008809914c60364095409981320f7440385c7037301641864099802216ac0c581b90096557c02a8041195e011c10088e900861cacad886d90132284c65d8db7167a2eb4a678bb4840332bc02380110b56062c0258fb5008614e439595b083af198c3e28666837300440b6c93f0c26222419c886a8023091c0188009009600fc02a804107ea00440b683dd1c2a33fc48b8baf168240f482e808b265e011a008c3f5048e00fc1e38d3d19fe004448b416d87ea091c7cd816d011606e430983391f1d06e60188009007e0154020903d149505b60188009009600fc02a80410086245c43e8d0902da2ebc8758b4080f7022c7d28046809706e403d8117009600fc5bb8b5f176609145f580550082075c02191231392271c4d480071fd255640188be9126e0d6a0ebc201037201ec08b804b07d2057605980af03ae134a025c87302ba0aec10083c7001a00fc1228beb00f6045c0dc804f16be2ecc02a804100962f0c436804504e61a1c140824916564a4401842818d0e14c443e88cf0f5109ce01f887302ba0aec5e88009045505760ae8200848b0154020803f176606e42d5803100122f44122804308fa080403d8b5f0772045c1398b7707d2001c5338281119a1c9c6c9933d16da31b2140c5ab006200245e8861300aa01042148813221e020414089a91fd20d4463a8be9018e08543d487a710d62ab4131877885030154020847d0b5600c40048bd1085226ec52d83f7184a370414a87dd0dae0edc8c942738b56091e2388030848b4cec1414201807e06e41008e5519fe2f4400491130061080601f8be900aa01045d98245008611f403d81b916be0ee41238b770846088c9a2831317d616ac1004247848a010c07d803f00f6045c0dc8333048e2f440048031111224d439196030c3a14cc7478a850bbe46c463f8fb72c0d091e01f8065048a346430993070e45091667f803f17a200248ef8030845734c40184229911e0aea0dcc1b9041b010c99180fa837306e48ef81b9007e0806018800919fe2f420dcc1b900f6045c01f805507ba0804018893f17a2556462989ad19a208344618c5d0ade0f8a106c3d10619080601f83d100aa00245e8868704023c2c71d8042840300fc0048bd100aa01041ee8b7707a200341cb81b917d201ec08b887317d61f7c4388dff0576031c14080b4837309a403d8117007e2ecc02a804110e61e2c4298031001210a45e8868719fe30bc65f8397001a1efc5bb80071366271c4388ddd0576022c3628a5b14aa311c4d48ca306a20fdc08c82b1087901ee03d8d31007e0e0c5a2407b807e2d145d9803100122f4435081b900f6271c1008ea1001908065af800917a21a8402a80411d22289a0dcc03f168a00c40048cd917a101ee01f8b4500122f4435080550082001c7b58b76807f0a64004820d037200fc15a8b72807f06e414c8009041a2ebc01f8345168100fe14c80550082341c021807b138e10a423e8117075e130c1818871007e30bc61d8e1a83730a64004820d00aa01045d78b5b03722dcc683804300f6271c8918c7b17a906e6106829900122d6c02a8041175e10a4683804308fa2a6c1a38245177e08ac5a083b9008a31ec5ea8569062657743e1899317a6130c4e489c7139606cc6818ed51c6234cc0dc820104520f5c4c280470dce1552115cfd1121226da106cd07008603ec3098699088d07de44a804683a3413c1dc8b6282bb0f1c07d415b9e4e576a097d481025d02d63438613037e192429684f3065d02663b187650be652fa02dccf91216180a02ac0b50132016c00695b300a904de3d48f6f05ea46443ed410d912e0aa4017835d2b6d026609b86c9112e0434664809925e201644168d8904e6580c01d8c8318ca08340e893188133026409b8031001204345d786c90b0a016c0068b7308720e646ab821500b220b4a018b1b17a504deabe810c825b0bd4278841a8257120400640b580b608ac00640998132225c02d8613025602d42be86130d0e3e74036806f0a32148427a84f3065e4f1433386631cc603a49b58fe3021217843ab40b58c2615f444b80b500e63ebc28e8581048d02d609588970c261db4343815b054604b43218ef5016a336c27a9352825b056c3098687025604b422b82a300e2225c02d815d2392336c9a98c3313a613e439086670cc60b1409b876f1101) (ReplayFast.packedGroup 6 0x40e2100c00122bd07660008c0683ab000489e4085800202120e8c00122c106fe0008fa8837300047d641b78002366a0d3c00107dd067600083f083170004489416d80022d920adc00117d905260008aae827b00045dc413780022462099c00107d904ae00083ea823700045c9411580022fea087c00112210436000891481fb000460040fb8002246a07ac001179103be00086aa81b700045eb40d980022df205bc001169502a60008bf4811700045f68bd7011619bc91d8bc8811700045f68c0117ae016c25d89150152022a057c113193d02a6000805b05761cac023861b112a1c9c375915f119248ec5e480a913f6262c6518a5b21363704451830916fa108414f40a98002387c315946d17e9022e0008bd70dd6206c91d8bc90116228c52d8a5f1316286c70f876317ea17948e5408b8002016c8af84bb0842507c2148309112e0a7a03fc7e926ee4ef450a858f0ec501960ba80e500fe0764324405b903a022c02d80651512207444787d30116326c20980712aed0196447808b0fee01941ae8ca70826318a043c6470c961a14540407b80022fb46008ba7265e2d2a032c81d0116016e6268cd3021a021a02cc88f283223647ab4055911e022c75e81cb0e8e020c17b92852b6e13e4b03405380020eac5c987511771012e66d80a880871f4c04f87d08083036c062403f8002381c0d388e68063000491181a709a5003600091468013000448982a480030004006813d001100468a787d4801300241fa800c8013003400080af000200341ec8065000221cc0048ce305750026006800100f60024461804b0a9e506c5ea8b4117a22a6c2b7800d00aa01040088047282e138c50b8a150fbe1f9c3f28ed11a062f4c8ac8f710a920ccca9c89d716b61f0c2f34011913600240008379001b016c0068009853200240878000801b00040088043006221c4656800c8063004402180010062197407d403180a6016c018800917aa2dcc00880430096000402a804116b621c43e1800d074e0ff45e9401180a6016c025854f00020154020808b1ff600440068d31006216140048b7316b60e6c02c803f00cd014e0008c87233a0f9408a80011216010c43f8053000102d64a58f6080b7000468488f5008633fc029c3cd01f5012e029804b177e0024018805b0086000448084bb10e2407443f40af801201ee7eb803080b7338c000405980aa00c40048a7280a70004758805a80973bf40008ce3008633fc00084bb10e24072008d51b0003014c00080110116011c7da88e90062002406c8bae807f29fc2754001800206e2008c0b7007e004402c8e848023012c05b8bb700222dbc000800d00aa01045ab839b00a6022c07780311e9e2ed4204888f105a1d5409b8c3e809702d403d878b0c261a1c0578001002200fc43e8f2722de152c07a8047009600c449f8905154606dc01d864118be1c64458938f19e5012e02a8041000200341cc842308ee02dc02580070dba3e9466689b3138e38946ab9245209e0754568904504060ac4113843d1302257c07e40f5815e02dc01f808b06b6245a05ac07b016a02bc1ad40b5802202d40008375015e00ec34386131e4e45bc2a5815b10fa02dc01f891700ae046c04782f3060251d205ac0af00222dc405b8b7b0002003402a804108ee012c01f893f27b23a140188b370116011c9f186dd13e101ee000800d016e0044025803f00aa010405a80f5127e4f640188e851bae01ec59b40f580222de405b8b7b00020034aa98b5101ea00c4077c001001a21cc07740f58002003402a804108ee00449f18568816b0154000800d0082108c1cc80f5025602d45b0814906a2031c09941498002003402a804110e626a452d88711efe08ac15d41338c261a1c0578001001a004402a8873037e1924296801d2a0a476c4388228816b012c000800d015e21cc49f803110e20aec04580470dba38940638cd9016904ae0578001001a02dc02580550256010207ac0af0002003405b804b00aa010407a812b867e413c05a81dd018e430207ac001001a0154020847710e640444e38007006203be4388d31057502be77e8053015e2ebc00480ee815f02bc029808b008e0364077c03111d233e206cc001001a01540208477016e004402580090dba2f545b98e5d16b502be0998053861a000602986251d624c8c06c80b70022012c01f8873015e35ac0008b6f16e22d445bc8b37060e0c54023808b0575000602a80410022014c06c93231d6202bcae78001167a2d1c59a949d167d000605780111d6203d4000804705b6193c2a59563022633a2000c03f002202dc02980d926463ac40578d6b001200c402588730db200049b088130e560e0415d40af80a63ac4004803100aa189492b400180961b6400895cf0c4a557c05b803f00aa01044398001015e2cf4b158bad16ae21dc069948526c228042f98cc5043e1ca43968ed513ca213421682b8815f1894aaf842301de331451b80d306fa478459a4053816e0044025803f00aa010402980af16e62ebc21180d926463ac45a0955f2b9e43745ad8bbf283627244e581b313523b4476a9093137d02be05780b3267a31b42a581130222491c4e840af807e1a1c05b85990c261a1c444886b27ba152c15983890ccd014e05b8bd500a602dc02a808b016602bc99e8c6d1bea15342a581130062004c040826d26c9)) (q (ReplayFast.packedGroup 6 0xab4408419b806e0ae2049c381008d013600f820100020a940008093044e0ae41cb804d064e201447c819a809b03f40008093044e057c01580d9073a02dc3ee82b9072e0454182815b2a061b747a38a5f14360c841a4872728321d5446a831d069603d468e879900990d2e2f98e290ece1d8c06d81cf0cda3c44a2f954909bd0d260008093044e134a197c83921410136026838686431f7408a839700020ae4049802b01b20e7405b8227060a056c07e832f06423f9c18184ec865f03f43ee815f1e8e297c50d86dd044e1c9ca0c8755063a1384273819b039e29143b383070be632a467580f48643057c7a38a5d1daa04544728813108e084c471430583e623ec273832f063a004c3a395010f0a06f62d6860c81271f7401582b900021fc4100815f074a0e7c1ce80b7054a03f4049874511f60c1461682db0dc620cc4728475092a0c2421788a714aa328c1fb8295037a173c44787da860b0c8416a9454812700ac1d2839f01fa0e7405b8115029200040af85b7012612ec0ad84f501ea0a5c06d82c18c2622ca14bc5f30dba3d1c52f8a1b14b6262c52e866f1c5253f492e862b217a4b8c3b5872d06960d2428085c103be1c6c4bc83050b220a5c16044f58126024441b80a089d70e143e844e380e605a41ef44dd870a0eac1f140e9a16203a4161444d8896113485844d78d1e32e226ad1b3044a22da267c37d07c513360b4804689830ee41d9813d118203620a8cf1b02a10e3e9fa9565071d12fe013817107bd12ce3a186510f0112be009882721f5127e00e854b2c0613f2249c399074601ca246c01b0175121e013816f077a106443483de883f0e7405b43f98ed21abc1fc440382b6394c09e41978d6644943b240418c6e148464786130d1218dc93a85af07d24ac40cb82350081094e70482531d690bf60c0840285bb077488389f105fa273435782dc880f47143ce8c9b10461e6c11a84f104ce1e9c20382f310ba15748164331a41a558c0898330812f036c0ad82810cde025c07a42f999b6009c0098d4305f2107a241ca7f1b260f1c3f64481840204ee09d825d0fda044c68f42c5904e0b1450341e58a421e6a0d5c2010796399c82081ab03c911fe309903a812f000c2a28096883f05c420f447386ea21aa238c66d207d11ae22a88af14a6531c1b4836d07862a1221fc43f040103e6312815b016e0a6407c8dd8888f0f1c1c1801288871b647e48e5285d70ccc1e28af305f629e40858f0d05d510fe0c4816d00ee0fd407a443d82b604f48548fe9087702dc0c4816c887301dc07a428b842a088c145816c884f0ecc05b442587c64e74023440f8d3e3562205c8710235102606c81d903a201740b64407906e1e9c2ee85d1243a101a0c0c4ab106e02cc0c04407a38a54ec4144403816646ac47391a5081e004a0bfc3a5066605fa1ffc01f02290ff6ae1803087f71d040fc8c4d05d2004a02ac82d11da28b402a922287eb151470780bc857b580c15e91e51e7d0fce3718d4a874b007c06c43a1874a046c1d0816c824b020c09243f186663f3a1f7c2631f9d0bee53c82fb15e501e6056807887db0e141f1400f801e213a1f5c8970ac10d86131836081331a1404c4043862a010a0b5c63902d50826475820883f31cfc0fc402580da00921f4c6ad0e410066356801887cf1ab432f417b8d5a05ea00dc6ad00350f96356858c82ef1ab40bb40478da6011a1f1c6cd008d0f7e367804682e305c4023416782ce011a1eec703008d0f66383804687af1c2c02343d58d8e011a0b4c169008d05be0b7804687a71b2c02343d18d86011a1e6c705008d0f263848046878f1d3402343bd8e7a011a1d5c739008d0e9e39b804687471c04023439b8dfe011a1ccc6fd008d0e4e37d8046870b162402343838e92011a1c0c58b008d0df62c1804686f3566c02343758c36011a1b9c615008d0dc64458046804f2264023400f804e003a03fc6ef00fd079e3f881e68333009c0cc43618a961de21afc7bd23f109463cb825086bb21a439d435b81263bfa1aac7b7074d02660788098868b0e8c7d24291852240ca079c3af01e50d0e9328610848b223c1224041ac060102021c897008505ae694816a8413221c104417f816605fa1a0c08125a90ace30e82b28397072c3c340298052141a19ec0290d5102be19e80ae867f0cec71e41f98c2607e2198c3c115410cbe89a91f2865b223c823432590ca582218fc6d91ded0c5e44b95a883130f3c0c44315912e320a172c61305c9027e155809e861b1c5c3e0428f86820a3a183c89311bd0bfe692817485ef007c0a442e9912656ba173d35501510b6ea1980da859f13cc6aa4259803e05b2126c82700b9062608582e92c060622083c04d020d062612e92f7072602042a58943049a19aa0bcc6d5008d041e12e81791b52041c9408f1e81c3042c174960323d20624056825916160b3c17b82ff10ce038404042cf82160f3c1c842c590ba216418f810c808351d402040018002302215cc0010e950ad600087ba856300041aa42a58002254a14fc0010bb10a2e000828a853300042dd41b1800206c2109c00104250a0e00087b88183000406040b1800202c2140c0010ce109ce0008890829700040a5426d800257ea123c0010f6509160008ea6845700049a44229800247d2113c0012929087e0008c0c841b0004a0f42038002) (ReplayFast.packedGroup 6 0x1d604d8887035e014c1d2801f03360c2409e84231ae20d44063895b00a6026c1d2801f027a066c1848423023611dc1fb8295110e3ed441695550fa622c403a41af8c2605520cfd2d9144a24ca0aac2fd0166060404088e70a960554335419b8c26026c7c7882d221e336a0b5c33b05f9041e1d2839700020eb40428a9281e31f846fc409b8146184c08380f1002e014c00f813d01b202a4184815b08fa05ac395819b14d229b44d489391fd244240b680b7013608020cdc8cd102636220b5c0f104064944040838105b5041e07880171f4e48ec09b40f18c26028c0b580f1003e02a4029801702b6080418480d9027a041c5348a6d135224e47f491090875041e0298017027a0c240ad82010e5611f406c88cd10260c24444819b033e05b4132922f020e399c05b419b911209740cf41079cee0ed443540f182d6014c00b862511360dc41e680f10e4e066c0dc801f016e052409e80d901520c240ad83af03ba108c88489c9139a26a450d8ddf069e0894083419f92864f720cdc3cd06e224cc23f914d084905ae76c8200820f1d9487e82d481e303c41ef83e30d1243d48a695b481bf16043e840c586fa011c043c19b02de209a00bc0c5095a513406280170e1e1a0c3098643182a13cc0408c4106d6004c0d780df04be27e49ed40178e1e1a0c30980c5002e25d40409250802f06bc06286830c2631040fa80530e1e190c27f80c7002e021c0838727003e04f415d811501b202a405b8309075e108c23e8351135626946b88c491976271c46684c3107e21043c84107ab4a198a043c053018a06bc3418613188207d400b870f0c8613fc063808705061e04393801f027a0aec08a80d9015202dc18483af084611f41a889ab134a35c46248cbb138e2334261883f0f21005e0d790f50e1e1a0c3098643002e021c3c08afb015902ae1e78106802f1c3c34b801702d602aa062c201110e23b430986830e8203120b5cfa71112103c479892881e30dcc8a783e2815743d4078819f08ae295c05540f1a5ce4f1c03680aa81d7582c1f24099ab462472029c01f00a5021e2d4834280a7014c444892c80eb184c043405387c2014c476820080a703ac1f08075026e014c5218c5f0e2e0bfc458809901e23e3a04cc6370d12453429684f30fae3f8a029c0eb07c204dc0ad8889027a014c0b586d718be0bfc45a88b1038e02644dc41c7823602dc08a92f1061211dc0ee888901ea4a0c50f8939265a13240b68303046e0b5c14e9419038e323c2698a650a963bc20e3cfaf069a0db20b5c0eb07c204dc4448075027a014c0b581c70c261a147d8826e838f057c184811b08ee056c05b81dd022a03d40dc85f3038e108426289f1138e27344ad8a1b07f1071e44492e7117e03b4ada8a81229a13cc196416b91123632075c809040103163328e5f0cc501d6694888921e21fe40b5827108aa3cbc1b180750415014e00f813d00a603140e3816d077202dc7f780eb12421a7c1688f2f18be0dfa0e3c39700a6031412a8c5f0666184c0e380ed061a01ca0e3c3690c96148c79740c580a60ccc06286131c55031602983330c2603141b8886a818b014c09e80c501da03ac05b8051077205b412a8c5f2a12071a12ac4652919071e09e8053018a03b4973813d00a6031407580b7077205b4199839706c6071c07288891f5d071e12a931107220a240e382f1096903163098333072e42941b482d108aa3cbc2338c5f1266191c32580b70a3a0ee40b6822d164e04449a781770189014e0298c7307430e841d4813c87ab1e6caa6852918be093c45f439f9ce2278c41c9514873b01cc62f8647033e22fa16dc5192bd90b5637c855714190ae600e8a0f18ca01bc1f24297897a112420d83e7004d06c60138449064200bcace801302de3a220cdc1690336283c0b8412182421f42000c2ad0001066e0fb83810fa100ae1ba84ce80030ae401580370001045e15193532b3a0f54a0940018402066c000404d91260aa441a87d280030004100804d092a0ae4197941909a5013610080010bae007c08a80fd04020b540548001060a06c43f382b9065e03641848007142a057c07a8149009a00ac08b84bb02b61b7416082db012e316c14b430581fa0364184842f02be32d418241b1803e0e7415c832f00020c1400f815f01ea00ac08b800109760b0416d86dd0be629546518a5b1352262c06c8309000e285421781490cde42fc97181230ed606c438d439d809a40d216ac01f01fa04543ef80f50f6a08040af800105aa3ddc18242d5803e0804026802b057200041cb881301b20c2407e81150fbe3a2c52d898b01ea1ed40038a35142a057c44785d715121f4c0ad82950be61b7418f8e010f9a036c18184750d12184c16a91ab00ae29149db84f907c90e1e34782e6827f1a3c056960309ae04fa1a5d31f00950d2640b8400864320bc275431d863a1f4218bc1f70fa20c5c18ec37d00e50b9e0568f2285c70b8c100404d80560134156c05b040100ae0159065083e036212bc73f0a9a177c33182572c050136026820083370b1c000404d809a066c141801f01ea0b9c0008397055a0b6c163811501fa175c58f815a855b0ab4182c5d702b50ab63098689054a223c07e815f022a1f742f994a30dba3ddc52e8a5f10263b5450d8e0106060ab416a849d00ad0b5647384df0e4e331a156c61305aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c2ef9603040e064c9e3406f800a00664768f80800b005c002801900de0804077801f027a036c09b80a92216549c4d8413781b20aec0ad872b0db237f421f80b681df00640028017003e056c06d80ef0cde055a077c201066600643f980ef24a2150465340ef80de007c07782008187580c928406f803201bc10080c306ea4942061c1370fe622240408381298a47ea037c019002e007c09e80db0152080403780d9029e04dc18484230186055e91d80f4829f0744a93816c8187549c727816c80df006410087f31112206c39187d107a22224a24806f018504de3f98889010e04dc1e4837d018a48441bc413795f60cec444931b278e106420e837909460a8c0098073070a0f5c26640ef800a056c15d872b002e0ccc05c80b7031229e41758263120d02e60ad80db0db204f40ee8443080636840cb80c7142a13fc0a5857712de127c2a286b51c1e053cb018430814703bc331407991120f242674019800a04dc80c807902ca299c4b78a69135206cc4c5801f00320364054801701b60454002815b027a028c0ab86d9063e473435980f5016e15dc0568037056a05b4189887104463fa408d8275061202f412480b882af059453489a9003e0064054801701b6001409b815701b204f4051830908fa10f41004165803e006406c817b015204f400281370146005c03c88cd1b6e11d410f830901b6056c0ab86d91bfa02dc0c4810b02da3c6c03b80bd01e901e600c801f0152001409e81370146005c03c8005003e056c051872b027a04dc23e8157061101e60ad872b06ea036c101815701b20c2485480b70312428c03c80f4803305ec00f80a9002e036c002815b026e028c87480190dae1cac0c38a6914d6262c50d831f080603d405b8165006e0bac1014187800a007c0ad80a3026e0064395813d1b6e0594184417b803e02a40bd818701b2069609e800103a20ebc21d41878146007c06c88c5003e045405188151026231c00f813d000a028c438811b002e036c0ad81870db237f405b818902da10e40cec5451c2202f20c3c017003e036c08a800502b604f40a4813702ae0dd418490a9087a02dc4d490a30cfe03d20bdc01f0146204c444887102361c8c0b3d36d2c05055e22283d707924c6c7844019a1d20f5c1e48f2f1e110016002801882831b94a0240f7808a4552002c8890fe6206c3e98903000a0c8c4f640eb82de0ef41ef40e78a8a383cb0940198032063410040e1833a0e3a06fc25d0911030e4448aa5030e01c4a2440ad827a0ebc0ec81d1016e02ac0b6401d86ea308a00cc019002e495c00b80ad22a60072056c7f911121f64012921118ae584c20290f0803b1fe43cd4019802e007c15d813d003211d410f847d06120cec7b48c57035e03da00cc01f0152005c06d826d01ea04f40a0830900320364211801d00f30c2406c8423018605b200ec01d01620384100401d81b2080407080b701a60ebc50140198282222400b8157015a19b405880e7003a3cbc23384650e2603ac06f8019106212c403c82ea81d71cfc417857f0bf63d9a00ec157111222ec45f8c570e261dbc0b0886b2c0600749d382a101d50586434827c81cf055c4008aa518ae119c36880e703e206940b0803b14fe05140e0817b017505866078cb9191d02b600f801701b609b4141811501ea04f4444816104021c8cb01826314f202dc05684211e5e119c3899461045a05b470783130982011429a90ed098502b6b0188bf18ae1c541188b2e8033037c41880ad00260b9c0f681092c0600640e640df8fa6037c8468413191e1ec4435945f03da12ca0b0c88910022a9462b82010e46580c13185df0f5a1ea40de865b0ca207140f4878082af22241cd837502ae0e9c0ea8fb107be0e040b38aa48283007c0b2820101ef222400b833b014a05840e3802f062a010c05696030832050498d845901ee037c21840a5894208a4417854d014a177a0b2c889066a115415b92f109f6580c15593ae82c30cec4448aa515323cfc20c841702c205943e582a9289e004a049c869012602020eac8890736055c1be9448838f20c4417838f00262c4c0ce81131ba906be19d845508d61b449734195877a004a0c3c889154a0c7203ad6131ac6098c03a8f1a82af0e9c1cd837507c501d61c6810b0339014e1bc84be802f01d4094801f002e01d40ab8253022a04f4029819502be0c243fc888701b220b43e9861302aa21ac108811b2aaa061caf986891266015c14e8c5e832b1fe4026c04d105a313418a95e6830f11dc211815b01ea17cc05b81b905b9055e03a8285003e0aec00b815b00a601d40c38137032a0c240ab872b0ff2222415d80d9027a206c88584090fa208547cf81ae82af065400b8075030e055c09b4195802e01d40c38195026d06be23e8423069e4d144d28303197611a442e4185885a06120cac07510060794583888d2636336c45f828f2c25055e401879b22162c1c1b883cd06e622fc6d882d1032a0e741db881b07be195420987aa8137055ca7f407580a6026c1d2801f027a01d400083ad033f26640b640758136016c00f809b110e04540d78074833711e48c24075802e007c0ad805301360e9409e819b061201d44e38423110e046c23b8ad11bba3e2c0e780b71f6a20b4aaa819f134a328c0ea83f7029e0a543e9925b11621fba0cfc0b702da0d440638037033d) (ReplayFast.packedGroup 6 0x3d48e0803702d900b60618001072e006401682b501be0a0a016c0c3003e02b401688fb053d00b6002802d000102b6002801f015203f400c81150fbe036409e80ad184e052c9f740c3800a007c05480fd003204543ef80db01b202640af86e3113e296c4c589a901aa0ad4141821304fe04f40618037016d0356002801f015203f400c81150fbe036c04c815f0dc6227c52d840d01b24a9c3c9863304e639e4449827f0419026600c801f022a026414181bf0402021463b40c38dc6034c807878d0c6102661008005005b007c05480d901b6006408a802d14b6103407e87df015238fc3c8816d1826052a016c00501fa1f7c9528201000a03f43ef93b911420c2421080271db20de479f82ab0132509a00cc005003e00b400c808b0279006602d802d003e036c91d814b01520804002815b01ea19bc07e86eb01b200640b682230f7a3a7a00cc01900a20974126849904d502f63798562813b110437a80d52a85021e0b48c43010d00b602d801f01b60364054802d009e027410040ab8492177a04ec0050d1e03f40c4810b02da00ec02c91670dc625cc09e4059874e0dd4332404f948243dc4138514805b016c00f80db016e0aec205923b01ea03640549527005a05b2019c3e30702014a00ec3a7003900661938daa800b0014019805904020ccc1498019046a030a00cc019013a00cc02c8201009e0014149845f111202aa019c0590065028e36c920e8067027400c8032813b027400240958f7a253c07a409393460c6203bc66d050211c460a810b0796076c8134059803e0a94002404f800a0b1c0574033803e056c002889b11120504027878b040204d402c8033079602541154033809e080400f814102b6016406d87f911120aec05b807706ea0ac42a5838100664f1428d8447014501de00f80d9022a1cac36c8137239a03d46608a152099016600f82bb026a1fe44448115000a184c166810701f239dc92880b7047e5314395808100da11842bb930b25ce0b9436b80f5209a320450a404f8282007c06c8201009e007c06d816d0152088c15a888902b6001402c83cb021649fc04a80f504da00ec337807720a21b5c36c8a2906ea334428f862f204e031c0c88092812b02f404a819c80b3007c06d82230576056c08a8149016e0a046dd80d307661d84a428e5120aa1f843f18059135626944d689af0dda17dc25c830918923b5465d8cd11436276c6d987950a1214dc2bd81510e621cbc3ad90090ba905460a888cd0b8617ac2e64151907a384c1a4404f84020504444801f01b2001430982cd009e21ac9ee854b02ae05543d6851f0e4e0e240a841578a961a1418684110c1e3eaa0aac16d016e0ecc0548223056a056c08a80f5037217cc02287ad049209e44c78995144635c450d879506a632cc3b14141800a02be164820081570f0419980ab015d03e61e6800501f243c4127852906fa585209bc7f9111244443cd91fb105e149428d8abd07ca1f6209ac889000a113c2478f3f1db9047e24b838e820f1fe400290611e9614a4040824f24a20bfc87840f98ff222241ea8004815702ac24b8b98815f0f0419980ab092e06ec9fa937081572a14b0580990481027eb018167012b02bc26c40798f4a054202cc005089e123c528833b1e7e3da46f582a9013e22240b7816906f2004c55280730fa2178403c405586ea111c1f683df02de004a019c3750702136a011d62110d6152c0eb4019812a001200bc1f90d06184c7388884800b006400280170ff220b45448d891b4d00660028019002e015400f802300b6056c06d8281074a045433780f5015204f405680370a8a05b415a8223062600cc4c78c6104e900ce1118e4c8047001400b801f01b601540ad813d00320e940198107000207441d78259016e082405580228067001402a801f002e00641d2888700b6036c02c8967131e271c4f08a15146a00cc046c15510d20bf2019c11502be056c06d86d9027a02340198247056a06dc01b8ab5016e03e43938402811b035421b8cc48067046c0ad811502be036c36c8c5b0f1202a4461882d006617c43f0906b109e01be17086b68067052401981dd016e01bc07a8365006e092412d816c80df143c1af85f3062257a202cc15f02b61b64054813d198235c40a091cd063e42f431580b701ea0164055816d1fd205ac184405981520d646b88a23023600f408f833d0842108c0ff830900b21e4c15a882d09161e9c254853f009501663ee882d0fa60a544ac820480ab0154002403d844a10d408f4019800a221c00b801f01b604dc33680190aa20a040ad866f007a03d200cc137002e007c06d8005003201bc140815b02162bcc17d866f095650640b980f48033007c09b801701b6001400c815b0cde03d4140805b0cda01644168545006e0d94196875305ea3874236925b0ada04d40464137800a221c0ab8137000a221c3fc80a6826f0014443813702af0ccc17e4137803e001400b80db00de056c09e888700b220b409b814f86721e9c3d4886b0a9a0bd41924137905a09a46c4802380b604540af86d9015203d41368283063e17cc1888a011982262c4f28a151c8e156c3b5853500460cb43f085770b3d00f60fd82430a4a2b94797803c81df0ccc9b740a7905a47143e982f50f51016622a8335014e3d4c1838059247a004c7c780ef154a0af2077c33508aa)) (q (ReplayFast.packedGroup 6 0x1bcc3f3801d09d203d4058897b008a1aec13b4017806a0804034812d03f2184c3418c410026099424b804f09b20acc87d8081072a04443308301002e0c6c1614069840200d4027801f022a036407e8019015206ac341861303f21f7c6208497002602d4184806902da0ad41118e3f1fa631242108a5d113e1b5c15480de816b02a408a80fd06aa01e6164816c80e3225c855402380f2078a00dc0fd0036036c371812d091e02dc0588d0f01a64ffc31687dd1316010c52d92970095006e44b89dd0d06184c00d8022804b0e9c0158071004a1ff41c083852b3a0352015c89706ea0e9c249802b09c500d6027801f022a036407e815b006a043c10082af016a0c2493f80b713ba02ec06d40b584020abc0ad80fd000e10bc50a80b501b61bac91b81b5016e031c1e5810b07ea03d401d85f30cde3d8c0a140b581fa001c51a8a1513c20804157816d0f16056c15d81490c4a06ac09480b7037203d406285f30f860114187900901920afc05a40c9918a205430f404b80960aa40b140bba46e108444b80c8806f00dca7d813e80371a3c0f9812903f2184c074844d00765674173806d0536023c20d83e7003602ec277412d855e0fd40fe41279e8e227c3718bd0824b126c814808c8007000c6c485450d26369441b941912a1045e151849281ab009c22581171e7e014a057c0d5015e004a082c6e3113e063c52a40ff877e109c06c404f809e03fc00f881b081103fe02d80ff009e000409d812c81ff007c02780010276096406c83b3016e06ac00c404f80b6013a02cc82311ee03fc30481311afe266a027c12702ae007c10080fd01b20aec3f6811302f604f4106805902de036c02786e3103e02da02cc14901fa1e2c41d812500b20414184866d0d0602dc003847d01b6034c4e3809d1bfe280c2cd871c81e3036405b8d6701b500862518020809f1d0c047804f0d1e07b4084813f0cd253ec857803b040e05143d492ed034203c43c1416f99a604a43098683197205bc047874318820e1c332805102663f54071812c82df334c0098add025904961ba8cd302de120c09280d50746206c3f88316824b049417c416f830e334c1ba83a7003a009c56e801302de03540bc83a30926454c4cb9550830f0dd401383930d06578c321410586ea1a3c20a810500b1055e093801f01fa03640ad81570dba05ec106918b1aad05ee09384810259055e10087ed02260dd41e3866b0a9602041ba81f710d504b62198abd1275049e02d800f00320804309868303f231043e340f190aa1e0206fc41b21ea475a067c48f1ce502be0fb84dc801f00d400c800f00b60ad404cc39f0505003e01a800f00b6025607d8fb4801f007c0ad80350152006425d80fd02be036402d81150fbe528c52d8a5d081a3b5471f816d010a003c1cf80f4801f1f7ca518a5b081a1e4c52a895714ba3b5436e92a71c063804170800e810b1b7496282172779011ea6d830723ca55840ab400f8be603c4281800e806b007c0ad80d9015203f40a480190576011c09e820d010a04543ef8c27124a296c52f8a6102da26a450d89390616080473c834f0312184c0638225016e07747c580cf119212142d180351f7619b436b8646810b007c15d80a9003202646538095010a102a049c7dd2476024a04cc047021a007c06c82012a4e04f40ad80a901fa05b456c80c31cd1024e44b881b01bd011e00c804701260a441414093803e02a402380d9003202bc07e81150fbe05b40ad80930612184ca0780988193123c19d927f12fe105c799812709c9026644b8f4701320aa4adb83810af902be0548093061201a41004099912e227c7a386d700a9024e07e81151e9e02bc0b64047803e006405480930576026406483091036344444b804719a60254887959d057205b419395c319960d2c50340c9803e036405480fd1d16296c4d48aeb02da04ec2054099815248ec04a809902d9024e00f80190152056c06c80fd0126011c0648f4714b6103414587928193056c07e86dd103648ec05487dd01320c54017804302da088c02584211aad012e44b897f025a1ec42ef8943140e56740254093803e02a491d80d901fa0c24217809305163f4a049c01f01fa03641848007131e03d400c80a9107612ec0ad87eb013205b411181ab016e03240494099864e0262002c00505890106002804082e70014182416b800a0fa2045c005011501ee002807a807f001401f4031800a00c2004c0050011059e002957082cb00147464157800a09120aac0052a490546002846e801b00140064141800a4e0209ac0050315043e002810e821b001408640fd800a03f207dc00501f5021e0028810808f184c0fb8047010e56741c181348193001407e80d9061210bc0a480c5026e22841398fd314b60324112840d04a104de3f5822e818b10bc37880cf2a85011e44b80c5010e4c7ca0984190546336c039838107b2011a062c02707ba1fd40624135870a05e2049c0450125041e002848b09520ff207cc7411ce103ae01383211a8d037e42c8f9f0fa1035601380ea81871f740fb881b0fa6362c42d82ed065102b61c087da81331f74770881b1996402c3d3402d8c123df200cc005003e00b40ad80db015203f400c81150fbe1bac44f8a5b1316036404c815f239a02dc58f80f5015a00dc15a40ad800a03f405b87df02b61bac44f8a5b163e) (ReplayFast.packedGroup 6 0x15141ba83c70271000e00180010fba05fc8e2840711ee07aa038c10d0c1500560008f1108ba118c00a40658002223c053403b8002019c47c8c9b00760192034c00100ce580c4c1833080cf00048e28015047609ec7bc899680cb099c047835b049635fa030c823030245b202ec92d0001002600086130d06290c8eb80090c850046000861310361a0c0fc86291882310c257854b00ca0a9c177801080af00041e083ef013e147c67a838f022220bc887405180020c9c0288ccb10ce3ab2029c00115e629e4131808301ba498a028c00110360184090404f80020dd440d81f71f62443c45c4019800200641bc8263046a1ea45248acc809b0dcc00c403f80020f04199803f023d011e64c8113023900fe0fb8320807b54ec000402d8c12206c7708d11005a0bcc5434039800209741e183f0801f0004304869727060ccc653803904c6003c0ba80e50682489462194a51dc100ee000833310460f0461c877b26ca07244218c3e806f00046698330806b11ec956402986ea0062011c00107820ccc036845d25824f44195401983ee005e3918000801f000434b826e800f0e142f14003868e000600f80d90002069401a801f0032036c06c804f0002008c08d80fd027a005c15d815f0dc6389406980b7018e08349378a611272001c00781150e82000c34782e9006e05b4095803b0626420c0a64019800e007c00b82bb0032056c44986130d061d049a6854b0cc5006600f800f025203d400b82bb000e224c011811b02be013c08a8001027a036407e86dd0be637047128a5f018e286ca4880b70c261a2496c85212699001e007801f0046046c00b82bb02be013c08a8001027a036407e8309000e11dc4e3901102da0cbc00c80db0dc6389406980b7006e00d200cc01f0612000409e80d901fa001c4e3804f022a008c08d8477202205b401a800f0252007c00b82bb065e008c0008cef0d0607e41608cb9002604cc02880e31fa9003e00f80290612000409e80d9009e045407e80a9124a05b400780190046005c15d861319de03e4341874103f20fec9af866302121e9409989868053007c07e8001027a03640278115015224940b68019002e0aec04c801f002e0aec0af80fd009e045405487df000204f4011811b1cc2056406c8c2714b626a453089391bba0614106819b14aa328c04d8477007a26d42068e79124a003c3ac825112f626240f081a302320dea011c01f002e0aec02780230052084c0464029803e005c15d815f009e045407e8001041a04f406c81490612001c4e38a35033600a406d926f0dc6027452d8a55036a019c4d48ca301a6026c05b88a902da0c4c21584cb006a1d640f0897912f6157c0cc84e90b8a172c3f291868053007c0148017057600d4000808d016606040fc88672082358c0704035803e005c15d8001009e0252014c001003e04f4027811501b203f40548017057624940cf401b86f202ba00bc203003e013c00b8213022a006c01a816d0f8600fc07a83090676039a00dc04f056a304c14140178406013c00f811501fa000409e80d9005200d40b68313007e0c2400b89c7249e11d400d403f809e007c08a8001027a036407e800727d900d60278001118604d400f813d01b203f412e818900ba30446b18035182602dc26c8475050e0c2402881c3000e271c872924f02b60c0c0e5828d0cda1a0c328823901e207dc24983de8037000419d889700e9005e19d8001003e04f406c80fd1a06006c6e080db002e1bac0ad4029809e007c08a80fd0002083409e80d90032003c05486130d0607e43ef8925184e3f4c26a8c411cf205b452d8a61043a004c0638189081a26a449c82d9016e1e440798f5d234213fc014864d0ad61b5c1c98733042e461a011c33b094a20b4011403580ba304478a8d62804b03ec0234023911e0004027958b007d005e06d80fd000204f406c8dc100fa1b5c01383a706ea005c1c083e28037036407e800713ba0c2200bc897074e00ac02a805300e208cc7e64001804a005c000801f004604b4157801a804b009400f82bb0046056c02780170002045406c80fd09760abc0b680ff07660fd493f81ab01ea0c2406d85f30cde1f0c0038a7d0dd6285451a8a5b225e1dac804898b0e621cbca7e85c08047008c012c0170002007c092808d01fe219c6e6816c8047007c00c8017000206ac07f8078803703fc0b64017802e175c00b815f003e03f40ad86dd009e0454416888f0036036c01182df0e4e0fcc50a8e290049008e00f80fd009e036400d80db013a005c416815f02b61b7408a814909760c240b98007085e019c0da8a5b142a48dc066898b004600966c480f480471b742f9866f1c524b8c3b5862b0e5a1c6c0ef85010436060a00dc017105a057c00f80fd02b61b74007801b092a0b7c687804d0e4e05d43ee8f4d230e15dc422401b803e056c0278115001e04a407a85f3002e223c0af80fd0dba03641848007036a26cc50a80c7011a046caaa801b016e06e4826876b0e4e04642698475044e02ac1bd401b911e26e4309812902be1a2496c893300ae14a4197849d234a05ac1ae803b03de551200bc01f01b200d41008069002e123c19d82af004a063400d84d902261d0c0114017803e00d41008069025a02dc157816d0eb2013c08a80d9029203f425d8309000e259c00b80db013a034c0da82730dc6))) (q (q (ReplayFast.packedGroup 6 0xc00a82b5004e007400b8004803b007c15d8027006e007418482010006007c007800d01b602a43ef92a514b6262c20686e3002a0ad40b680c901a6063404f90a302b601dc05b872b27fe18ac03f86050196142403540378006003c00f800d06120aec05487df002a0ad40b6813d08fa10a466a856910260e841dc819d016d007600f80270576007c00e840b00060dd40fb80d3007e02040aa838307d9009e001800d001e007c18482bb01521f7c00a82b502da009c07a8037027a11f47bf8429062629742b48ed507420ee470080b70022056a01bc079040100b600a812b1371009e0238200802b000c07f888f105a009c08580d9065e3dbc3d38edf002a00c4279946f020e0564295402780060034007801f01fe057c05480270112036c371803701ea2c7c4ff815b0cda095c3a091e509a5009e006800f003e000c05480ff105a223c0af8027005a036c371889f14b610344c5803701ea0a0c0a58b1f13fe422c318815b0cda030410a80c70bae095c04d8741017605440368140806f353407f402d81fe223c016874113721a0c0b0402d8006007c006800f01fe20b4447839f02ca0a0c07a80a902be230c013815b294617cc7bb86dd01da297452f80b703723b5450d876b1c02316c0e9806e804f003c006801f0fba1f7c08580a88043007c00787ff0279005e00f800d001e02a406d814b1e81003e1ff80038006005c010800f005a208c64d80590f4e045485780a7004e13c48b6402d8402009e00180170042039a007c01f001e008602882e3003e003400180db02b61bac00b806702560084013930914b6262c0714027802e019c01e87dd0866206c65380430825008600f8017007a000c04b80c1100a03a200bc2ad001a007c00180a9000a014400b802101ea009c0a580db0dc6018444f8a5b131618ac00880c0804f007c00680db02b6049c491831e8043007c02880390192001400183f5031a151405b80c11c1e02e4b0187270532364c0884017803e014409e800302ba549c045816d005a03d40a58011003e003417b80a90f7a000c04587590fd2036c00286e3107602dc06083b9008a18ac0688a01026e27945464011803e027409080a500a500160148004801f04f4001808a800b057c1004003801e00f4047800d003e001409e800f160e00f403980cd02b600440af88230006326c36e87a7002e046c0138613008204ac7518020804f003400f800f019a2c1c01e8073000a04f4008815f0006326c41187a7002e046c0ad86dd02ae02cc010c0b701aa0c2200bc61306c2005a008c01f0576102c002800f007a2c1c09480ef0fe201c2002c00f007a023c0078129019a2c1c078813f0076050c033803d00e6334c53f803700d240b409787f10009003e02d8201001e0044010400f801e0086100801f001a056c07d80b70092008409e81dd021a0aec4a780930372053c7a386dd0e56435a010c13b019e00840134049803e0aec1018049001e0042024c01f001a0c2415d80fb016e056c024816d009e04f4086847d077249f403d80c2809f080402480d3019203840408613104a153470880fd01ca310c16585870a3a1f5454280f28093003400f815b061203ec05b8049027a549c08d8345009d03ee02d804b040203ec0b180ff803e0aec01c820281f7016c0d540d5801a533445240cf81fe02c4247897f01aa033a066c0cd132e0462057c82d00b602d404840ab816a3a8c0ba80ab02e61fec0578f1081cf03bc40d81e7222e0b3c3d340df81ce225c05a80df082e05a4a2240e3a8da18aa047c6130d06047c04740b3814e042c35f8997015f033407d4091ab1600c2015c897016a00ac05982a301220cfc4cf4083828a225c05a808302d602bc1ab849301225672044c89302be02d40b9882d23b6059c687812d09520f9a041c0b1112e0de415593c71e7e0f4c48e959c804302d405880e301a604c4247837700422a1420d816f0919012e05a8088808702c402183150095014606980828093012402840cf8162033c5428130828b225c24882a90289009602d802481ab3ccc06a4173912602d4416831523b5053e05a802706e621aa019c027006500060a7800081df03bc000416f852e00020b5c1b1000105860b0800082c70bac0004041808200020acc8b9000102fe05f800082af19ec000414d8e6a00020a4c8490001051625e80008287083c000413f866e000209cc84b000104ce4e0800082632504000412d87d60002095c33900010496752800081cb039400040dd81ba0002090caf30001047e3148000823b14cc00041198dc2000208ac3bb0001030606080008227583c000410ba38a0002084d53d000103fe76d800081fb427c00040fba2f2000207cd3b1000103ce789800081e3116c00040ed8c6e0002074c3b10001039e8ea800081c7114c00040e19fb2000206fce8900010366762800081ab306400040d387820002066c0ed000103261998000818b0d9c00040bb86de000205ac335000102ce22880008163112400040ab846a0002053c23b000102761e2800081370f6c000409983c206b40d486b4805b1f74016405380020ccc02940958ff600fa048c82f03ee0e14562408f8c261a0c858404980920002029d02505f629e4a6b8f0d04c6580c0858d1700a5020e04080910fd902060008333023d01f61d5819480f30004199805680eb) (ReplayFast.packedGroup 5 0xc240ad810f000e03d4005813d0852004c06d80290e56048a009c01f0576007c006815b009a1b74002801502da04e405b83b921d5002e001801f001a003c07a815b000a008c0a48f11012a1b74395800b01b6025c0518123142e10844c58c510285002e0928004800f000c006801f021e056c15d80050252006406d872b000e04f40818a551b1232ec4098db6800f000c002802302020522002c005000e004c8f285df001a003c00f80030152001400585d7027a00540b6801308ea001c25283a10ad2108425484a7105a223c0af82f504ce1f4c089816707cd004e00180050016175c00380b5105a0242005c005000e223c0468025000e02d4002888f002a02c40a2849505be3db479f8c7c800f003c006801f000a223c054801502da0c24003800b0bae04f47bf8a6112723a44046811a8017003c006801f01ea001444780a902b62c7c01680da800f000c006801f001e0c2400288c301521f7c00a82b502da001c2eb813d1efe10a466a8a5d14c23b5449c8d651d2217942df811b001602dc1dc803503361ada005c00f003e000c416888f00c6032400a816d0bae04f418986a5013a4d940188747002611d42a185e30b0e131c9428e11039e0e2c06e8146800f003c0068003003e001405487df02be056c36e8309002a05b40ae811b0e9e04f414f882d111e15141b2832d05ea15dc3e993bd02ce169c39380731552134c169849d09a227f406240058402003c006801f002e002c0ad800701ea001405a80a90096036c37189ff0182015c0084017800a005c041802a802f007c007800d000e03d400280a902b62c7c0a780da800f007c15d80070016056c0c6840a8017000c00f800f001a0bdc00282bb01521f7c00a82b502da528c36e872b26ee296c51a840d0096036c08293bd010a572405e87930a1215e410c822113de002c0a9805e800f007c007800d000a225c05a80a9002a05b400b8027027a007400d8475000e0e842b48421005e01f496d8037150a0a8c15581a7023a124c019402f906200ba01bc007112e02d496d8117006d00be0018897016a00bc1548e19015a1f6c0b8837d187a021a01bc003026a01f4a8084b6800f007c250822900fa150c41785fd000d006e001801f001e003400a816d06260ad405480df0732006c40984d91e621084243401b81be0e6405a8c451a1e0aa400d401d8006003400f82f7001e00540b68017004e04f418980db000a0aec05487df056a056c9848a5b14ba29840d98ed512723c746b28813102e0d94124801d043e0e847198680803b000c2a2889700ea43ec00e80ea804f000c0028897010605140b5801d82aa015200bc14f000b)) (q (ReplayFast.packedGroup 3 0x25ec40c80f7013100260ae8007801e007c006801502da000c09e83130002225c05a800508e6584c4dc81090556036c131826125b6087c1d0942e800700040588897016a0014b09886b137204cc0a6823c8003000c00a882d111e023400040038402003400f82bb061200540b68007001604f423e84290052000c06d810314c224e40108011016d000e006800f003e000c0038309031a002c09a82bb027a11f42148029002a05b407a87c30192001405f80b7008a0ee401089c9036638c4124808f00ba0024341861301ae55ec32082b3188205dc07c84308017001c0698081105e15345d140078006007c006800f0576) (ReplayFast.packedGroup 2 0x6801f001e0bdc00a816d000a000400388c302be20b405580db0dc6002403287dd1e22227c0be8a5b14ba295453081b31daa255c49c8003027a02bc1d0831308ea129c8f284a909924b1c2db80a101ea1f0c8a18e011c4217bc02f84e91466)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471394 : (runProg 6 (evenMask 217) (s2471394,get4 s2471394 0) p2471394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h107 h115 h116 h117 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u117 (R u115 Z2525 115) 117) 121)
  have good : Claims4 f s2471394 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u117 Z2788 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3712,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1456,Z4165,Z1456,Z1456⟩,Z2045⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z3904,Z979,Z979⟩,Z1540,Z2243⟩,⟨⟨Z501,Z3303,Z501,Z501⟩,⟨Z1158,Z3983,Z1158,Z1158⟩,Z1695,Z2359⟩,⟨⟨(R u6 Z641 6),Z3488,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1353,Z4062,Z1353,Z1353⟩,(R u117 Z1884 117),Z2483⟩⟩,⟨⟨⟨Z35,(R u117 Z2836 117),Z35,Z35⟩,⟨Z858,Z3775,Z858,Z858⟩,Z1481,(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1037 117),Z3922,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1571,Z2265⟩,⟨⟨Z540,Z3319,Z540,Z540⟩,⟨Z1200,Z4001,Z1200,Z1200⟩,Z1727,Z2379⟩,⟨⟨(R u70 Z677 70),Z3545,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1380,Z4082,Z1380,Z1380⟩,(R u70 Z1935 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3854,Z894,Z894⟩,Z1500,Z2161⟩,⟨⟨(R u65 Z411 65),(R Z3210 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1079,Z3944,Z1079,Z1079⟩,Z1608,Z2306⟩,⟨⟨Z569,Z3353,Z569,Z569⟩,⟨(R u121 Z1260 121),Z4021,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u107 Z1777 107),(R u107 Z2414 107)⟩,⟨⟨(R u71 Z723 71),Z3603,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1402,Z4104,Z1402,Z1402⟩,(R u7 Z1971 7),Z2665⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2910 u116 116),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u115 Z937 115),Z3879,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1522,(R u107 Z2214 107)⟩,⟨⟨Z453,(R Z3259 u123 123),Z453,Z453⟩,⟨(R u7 Z1120 7),Z3962,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1635,Z2334⟩,⟨⟨Z609,Z3424,Z609,Z609⟩,⟨Z1309,Z4041,Z1309,Z1309⟩,Z1829,Z2450⟩,⟨⟨Z761,Z3653,Z761,Z761⟩,⟨Z1418,Z4136,Z1418,Z1418⟩,(R u71 Z2004 71),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2793,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3735,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,Z2054⟩,⟨⟨(R u71 Z308 71),(R u121 (R u117 Z3136 117) 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3908,Z998,Z998⟩,Z1547,(R u107 Z2253 107)⟩,⟨⟨(R u107 Z507 107),Z3307,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1170,Z3987,Z1170,Z1170⟩,Z1701,Z2363⟩,⟨⟨(R u6 Z648 6),Z3500,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1362,Z4066,Z1362,Z1362⟩,(R u117 Z1892 117),Z2487⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2840,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z870,Z3782,Z870,Z870⟩,Z1485,Z2135⟩,⟨⟨Z368,(R (R Z3184 u58 58) u64 64),Z368,Z368⟩,⟨(R u117 Z1045 117),Z3926,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1576,Z2269⟩,⟨⟨Z553,Z3323,Z553,Z553⟩,⟨Z1210,Z4009,Z1210,Z1210⟩,Z1736,Z2384⟩,⟨⟨(R u7 Z688 7),Z3566,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1384,Z4088,Z1384,Z1384⟩,(R u70 Z1944 70),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123)⟩⟩,⟨⟨⟨Z163,Z2882,Z163,Z163⟩,⟨Z898,Z3861,Z898,Z898⟩,Z1508,(R Z2167 u122 122)⟩,⟨⟨Z424,(R u59 Z3230 59),Z424,Z424⟩,⟨(R u70 Z1093 70),Z3948,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1612 u64 64),Z2315⟩,⟨⟨Z577,Z3376,Z577,Z577⟩,⟨Z1281,Z4028,Z1281,Z1281⟩,(R u115 Z1784 115),(R u107 Z2419 107)⟩,⟨⟨(R u71 Z730 71),Z3616,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1406,Z4110,Z1406,Z1406⟩,(R u7 Z1977 7),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2944 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3883,Z951,Z951⟩,Z1528,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨Z460,Z3291,Z460,Z460⟩,⟨(R u7 Z1129 7),Z3971,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1639,Z2340⟩,⟨⟨Z616,Z3434,Z616,Z616⟩,⟨(R Z1318 u122 122),Z4047,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1840,(R Z2460 u64 64)⟩,⟨⟨Z769,Z3660,Z769,Z769⟩,⟨Z1422,Z4140,Z1422,Z1422⟩,Z2016,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),Z3757,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1470,Z2063⟩,⟨⟨(R u71 Z312 71),(R u121 Z3143 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1002 u116 116),Z3912,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1562,(R u107 Z2257 107)⟩,⟨⟨(R u107 Z516 107),Z3311,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1178,Z3991,Z1178,Z1178⟩,Z1710,Z2368⟩,⟨⟨(R u70 Z661 70),Z3510,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1372 u123 123),Z4073,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1915 6),(R (R Z2562 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u117 (R u115 Z2845 115) 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3823,Z876,Z876⟩,Z1490,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3198,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1063 6),Z3934,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1582,Z2285⟩,⟨⟨Z559,Z3331,Z559,Z559⟩,⟨Z1215,Z4013,Z1215,Z1215⟩,Z1744,Z2392⟩,⟨⟨(R u7 Z701 7),Z3572,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1388,Z4093,Z1388,Z1388⟩,(R u70 Z1950 70),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨Z189,Z2887,Z189,Z189⟩,⟨(R Z924 u51 51),Z3866,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1512,(R u107 Z2198 107)⟩,⟨⟨Z434,Z3240,Z434,Z434⟩,⟨(R u70 Z1100 70),Z3952,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1620,Z2326⟩,⟨⟨Z584,Z3384,Z584,Z584⟩,⟨(R (R Z1292 u25 25) u58 58),Z4032,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1818,Z2424⟩,⟨⟨Z745,Z3620,Z745,Z745⟩,⟨Z1410,Z4115,Z1410,Z1410⟩,(R u71 Z1991 71),(R u117 (R Z2747 u113 113) 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u59 (R u57 Z3012 57) 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z970,Z3896,Z970,Z970⟩,Z1532,Z2235⟩,⟨⟨Z469,Z3295,Z469,Z469⟩,⟨(R u71 Z1144 71),Z3975,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1661 u41 41) u49 49),Z2345⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨Z1322,Z4051,Z1322,Z1322⟩,(R Z1849 u116 116),Z2466⟩,⟨⟨Z778,Z3674,Z778,Z778⟩,⟨Z1427,Z4146,Z1427,Z1427⟩,Z2025,(R u117 Z2780 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2832 u51 51) u53 53),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3761,Z849,Z849⟩,Z1477,(R u121 Z2100 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3150 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3916,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1566,Z2261⟩,⟨⟨Z528,Z3315,Z528,Z528⟩,⟨Z1187,Z3997,Z1187,Z1187⟩,Z1721,Z2374⟩,⟨⟨(R u70 Z670 70),Z3517,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1376,Z4077,Z1376,Z1376⟩,(R u6 Z1923 6),Z2586⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u115 Z2850 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3829,Z884,Z884⟩,Z1494,Z2150⟩,⟨⟨(R u65 Z403 65),(R Z3205 u122 122),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z3938,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1586,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z565,Z3339,Z565,Z565⟩,⟨(R u121 Z1252 121),Z4017,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R Z1772 u43 43) u51 51),Z2410⟩,⟨⟨(R u71 Z714 71),Z3591,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4099,Z1392,Z1392⟩,(R u7 Z1962 7),Z2661⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2906 u116 116),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z929,Z3875,Z929,Z929⟩,Z1517,(R u107 Z2205 107)⟩,⟨⟨Z446,Z3247,Z446,Z446⟩,⟨Z1110,Z3956,Z1110,Z1110⟩,Z1627,Z2330⟩,⟨⟨Z599,Z3390,Z599,Z599⟩,⟨Z1296,Z4036,Z1296,Z1296⟩,Z1824,Z2435⟩,⟨⟨Z752,Z3641,Z752,Z752⟩,⟨Z1414,Z4121,Z1414,Z1414⟩,(R u71 Z1999 71),(R u117 (R Z2751 u113 113) 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3078 u58 58) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z975,Z3900,Z975,Z975⟩,Z1536,Z2239⟩,⟨⟨Z474,Z3299,Z474,Z474⟩,⟨(R u71 Z1152 71),Z3979,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1679 65),Z2354⟩,⟨⟨(R Z631 u69 69),Z3469,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u59 Z1342 59),Z4056,(R u59 Z1342 59),(R u59 Z1342 59)⟩,(R (R Z1875 u5 5) u53 53),Z2473⟩,⟨⟨Z789,Z3696,Z789,Z789⟩,⟨(R (R Z1451 u25 25) u61 61),Z4152,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2038,(R u117 Z2784 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2790,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3713,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1458,Z4166,Z1458,Z1458⟩,Z2048⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z982,Z3905,Z982,Z982⟩,Z1541,(R u107 Z2250 107)⟩,⟨⟨Z503,Z3304,Z503,Z503⟩,⟨Z1163,Z3984,Z1163,Z1163⟩,Z1696,Z2360⟩,⟨⟨(R u6 Z642 6),Z3491,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1354,Z4063,Z1354,Z1354⟩,(R u117 Z1886 117),Z2484⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u115 Z2837 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3776,Z860,Z860⟩,Z1482,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1039 117),Z3923,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1572,Z2266⟩,⟨⟨Z550,Z3320,Z550,Z550⟩,⟨Z1202,Z4002,Z1202,Z1202⟩,Z1730,Z2380⟩,⟨⟨(R u70 Z679 70),Z3546,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1381,Z4083,Z1381,Z1381⟩,(R u70 Z1938 70),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨Z141,Z2875,Z141,Z141⟩,⟨Z895,Z3858,Z895,Z895⟩,Z1502,(R Z2164 u122 122)⟩,⟨⟨(R u65 Z412 65),Z3211,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),Z3945,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1609 u64 64),Z2307⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,⟨(R u121 Z1261 121),Z4023,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u115 Z1778 115),(R u107 Z2415 107)⟩,⟨⟨(R u71 Z726 71),Z3613,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1403,Z4105,Z1403,Z1403⟩,(R u7 Z1973 7),Z2666⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2911 u116 116),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u115 Z939 115),Z3880,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1523,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨Z454,(R Z3260 u123 123),Z454,Z454⟩,⟨(R u7 Z1122 7),Z3963,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1636,Z2335⟩,⟨⟨Z610,Z3425,Z610,Z610⟩,⟨Z1312,Z4044,Z1312,Z1312⟩,Z1830,(R Z2456 u64 64)⟩,⟨⟨Z763,Z3654,Z763,Z763⟩,⟨Z1419,Z4137,Z1419,Z1419⟩,Z2005,Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2794,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3737,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,Z2059⟩,⟨⟨(R u71 Z309 71),(R u121 Z3137 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z999 u116 116),Z3909,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1549,(R u107 Z2254 107)⟩,⟨⟨(R u107 Z510 107),Z3308,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1172,Z3988,Z1172,Z1172⟩,Z1704,Z2365⟩,⟨⟨(R u6 Z650 6),Z3503,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1365,Z4068,Z1365,Z1365⟩,(R u117 Z1895 117),Z2541⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2841,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3783,Z872,Z872⟩,Z1486,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3186,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1048 117),Z3931,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1578,Z2275⟩,⟨⟨Z554,Z3324,Z554,Z554⟩,⟨Z1212,Z4010,Z1212,Z1212⟩,Z1741,Z2385⟩,⟨⟨(R u7 Z691 7),Z3568,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1385,Z4089,Z1385,Z1385⟩,(R u70 Z1946 70),(R (R u115 (R Z2643 u113 113) 115) u116 116)⟩⟩,⟨⟨⟨Z164,(R Z2883 u64 64),Z164,Z164⟩,⟨Z903,Z3862,Z903,Z903⟩,Z1509,(R Z2168 u122 122)⟩,⟨⟨Z425,Z3231,Z425,Z425⟩,⟨(R u70 Z1095 70),Z3949,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1613 u64 64),Z2320⟩,⟨⟨Z578,Z3378,Z578,Z578⟩,⟨Z1283,Z4029,Z1283,Z1283⟩,(R u115 (R u107 Z1786 107) 115),(R u107 Z2420 107)⟩,⟨⟨(R u71 Z732 71),Z3617,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1407,Z4111,Z1407,Z1407⟩,(R u7 Z1978 7),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z3885,Z952,Z952⟩,Z1529,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨Z463,Z3292,Z463,Z463⟩,⟨(R u7 Z1130 7),Z3972,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1640,Z2341⟩,⟨⟨Z618,Z3436,Z618,Z618⟩,⟨(R Z1319 u122 122),Z4048,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1846 u116 116),(R Z2461 u64 64)⟩,⟨⟨Z771,Z3661,Z771,Z771⟩,⟨Z1423,Z4143,Z1423,Z1423⟩,Z2019,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z840 u113 113),Z3758,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1471,(R u121 (R u107 Z2093 107) 121)⟩,⟨⟨(R u71 Z313 71),(R u121 Z3144 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1003 u116 116),Z3913,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1563,(R u107 Z2258 107)⟩,⟨⟨(R u107 Z519 107),Z3312,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1181,Z3992,Z1181,Z1181⟩,Z1716,Z2369⟩,⟨⟨(R u70 Z664 70),Z3512,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),Z4074,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1918 6),(R (R Z2563 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u117 Z2846 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3825,Z878,Z878⟩,Z1491,(R Z2143 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3199,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z3935,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1583,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z560,Z3333,Z560,Z560⟩,⟨(R u121 Z1246 121),Z4014,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1745,Z2396⟩,⟨⟨(R u7 Z703 7),Z3574,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,Z4094,Z1389,Z1389⟩,(R u70 Z1951 70),Z2658⟩⟩,⟨⟨⟨Z190,Z2889,Z190,Z190⟩,⟨Z925,Z3868,Z925,Z925⟩,Z1513,(R u107 Z2200 107)⟩,⟨⟨Z437,Z3241,Z437,Z437⟩,⟨(R u70 Z1102 70),Z3953,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1623,Z2327⟩,⟨⟨Z587,Z3385,Z587,Z587⟩,⟨(R (R Z1293 u25 25) u58 58),Z4033,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1820,(R u107 Z2425 107)⟩,⟨⟨Z746,Z3629,Z746,Z746⟩,⟨Z1411,Z4116,Z1411,Z1411⟩,(R u71 Z1993 71),(R u117 (R Z2748 u113 113) 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3052,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3897,Z972,Z972⟩,Z1533,Z2236⟩,⟨⟨Z471,Z3296,Z471,Z471⟩,⟨(R u71 Z1146 71),Z3976,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨(R Z627 u69 69),Z3443,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u59 Z1332 59),Z4052,(R u59 Z1332 59),(R u59 Z1332 59)⟩,(R Z1850 u116 116),Z2469⟩,⟨⟨Z784,Z3688,Z784,Z784⟩,⟨Z1428,Z4149,Z1428,Z1428⟩,Z2028,(R u117 Z2781 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 (R u115 Z2833 115) 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z850,Z3762,Z850,Z850⟩,Z1478,(R u121 (R u107 Z2102 107) 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3158,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z3917,Z1032,Z1032⟩,Z1567,Z2262⟩,⟨⟨Z533,Z3316,Z533,Z533⟩,⟨Z1191,Z3998,Z1191,Z1191⟩,Z1722,Z2376⟩,⟨⟨(R u70 Z673 70),Z3519,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1377,Z4078,Z1377,Z1377⟩,(R u6 Z1924 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3830,Z886,Z886⟩,Z1496,Z2152⟩,⟨⟨(R u65 Z405 65),(R Z3206 u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3940,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1587,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z566,Z3341,Z566,Z566⟩,⟨(R u121 Z1255 121),Z4018,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1773,Z2411⟩,⟨⟨(R u71 Z717 71),Z3593,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1393,Z4100,Z1393,Z1393⟩,(R u7 Z1965 7),Z2662⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2907 u116 116),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u115 Z931 115),Z3876,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1518,(R u107 Z2207 107)⟩,⟨⟨Z448,Z3253,Z448,Z448⟩,⟨(R u7 Z1113 7),Z3957,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1628,Z2331⟩,⟨⟨(R Z601 u5 5),Z3403,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1297,Z4037,Z1297,Z1297⟩,Z1825,Z2437⟩,⟨⟨Z755,Z3644,Z755,Z755⟩,⟨Z1415,Z4122,Z1415,Z1415⟩,(R u71 Z2000 71),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3097,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z976,Z3901,Z976,Z976⟩,Z1537,Z2240⟩,⟨⟨Z477,Z3300,Z477,Z477⟩,⟨(R u71 Z1153 71),Z3980,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1681 65),Z2356⟩,⟨⟨(R Z632 u69 69),Z3470,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1343 u25 25),Z4059,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R (R Z1877 u5 5) u53 53),Z2475⟩,⟨⟨Z790,Z3707,Z790,Z790⟩,⟨(R (R Z1453 u25 25) u61 61),Z4162,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2039,(R u117 Z2785 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2791,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z814 u25 25) u49 49),Z3715,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1459,Z4167,Z1459,Z1459⟩,Z2049⟩,⟨⟨(R u71 Z302 71),(R (R Z3103 u116 116) u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z985,Z3906,Z985,Z985⟩,Z1543,(R u107 Z2251 107)⟩,⟨⟨(R u107 Z504 107),Z3305,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1167,Z3985,Z1167,Z1167⟩,Z1698,Z2361⟩,⟨⟨(R u6 Z644 6),Z3495,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1356,Z4064,Z1356,Z1356⟩,Z1889,Z2485⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u115 Z2838 115),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3778,Z863,Z863⟩,Z1483,Z2117⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3182 u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z3924,Z1041,Z1041⟩,Z1573,Z2267⟩,⟨⟨Z551,Z3321,Z551,Z551⟩,⟨Z1204,Z4007,Z1204,Z1204⟩,Z1731,Z2381⟩,⟨⟨Z682,Z3563,Z682,Z682⟩,⟨Z1382,Z4086,Z1382,Z1382⟩,(R u70 Z1940 70),(R u115 Z2639 115)⟩⟩,⟨⟨⟨Z161,(R Z2880 u64 64),Z161,Z161⟩,⟨Z896,Z3859,Z896,Z896⟩,Z1505,Z2165⟩,⟨⟨Z417,(R u59 Z3228 59),Z417,Z417⟩,⟨(R u70 Z1089 70),Z3946,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1610 u64 64),Z2309⟩,⟨⟨Z575,Z3373,Z575,Z575⟩,⟨Z1263,Z4024,Z1263,Z1263⟩,(R u115 (R u107 Z1780 107) 115),Z2416⟩,⟨⟨(R u71 Z727 71),Z3614,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1404,Z4106,Z1404,Z1404⟩,(R u7 Z1974 7),Z2667⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2940 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u115 Z942 115),Z3881,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1525,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨Z457,(R Z3262 u123 123),Z457,Z457⟩,⟨(R u7 Z1124 7),Z3964,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1637,Z2336⟩,⟨⟨Z612,Z3427,Z612,Z612⟩,⟨Z1316,Z4045,Z1316,Z1316⟩,Z1834,(R Z2458 u64 64)⟩,⟨⟨Z766,Z3656,Z766,Z766⟩,⟨Z1420,Z4138,Z1420,Z1420⟩,Z2011,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2796,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3746,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1466,Z2060⟩,⟨⟨(R u71 Z310 71),(R u121 Z3138 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1000 u116 116),Z3910,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1550,(R u107 Z2255 107)⟩,⟨⟨Z512,Z3309,Z512,Z512⟩,⟨Z1174,Z3989,Z1174,Z1174⟩,Z1705,Z2366⟩,⟨⟨(R u6 Z651 6),Z3505,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1370 u123 123),Z4069,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z1900 u69 69),Z2557⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u117 (R u115 Z2843 115) 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3816,Z873,Z873⟩,Z1487,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3187,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3932,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1579,Z2276⟩,⟨⟨Z556,Z3327,Z556,Z556⟩,⟨Z1213,Z4011,Z1213,Z1213⟩,Z1742,Z2386⟩,⟨⟨(R u7 Z695 7),Z3569,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1386,Z4090,Z1386,Z1386⟩,(R u70 Z1947 70),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123)⟩⟩,⟨⟨⟨Z187,(R Z2884 u64 64),Z187,Z187⟩,⟨(R Z921 u51 51),Z3863,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1510,(R Z2169 u122 122)⟩,⟨⟨Z431,(R (R Z3235 u61 61) u64 64),Z431,Z431⟩,⟨(R u70 Z1097 70),Z3950,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1617,Z2323⟩,⟨⟨Z579,Z3380,Z579,Z579⟩,⟨Z1286,Z4030,Z1286,Z1286⟩,(R u115 (R u107 Z1789 107) 115),(R u107 Z2421 107)⟩,⟨⟨Z735,Z3618,Z735,Z735⟩,⟨Z1408,Z4112,Z1408,Z1408⟩,Z1979,(R u117 Z2735 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u59 (R u57 Z3000 57) 59),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,Z3886,Z963,Z963⟩,Z1530,Z2223⟩,⟨⟨Z466,Z3293,Z466,Z466⟩,⟨(R u71 Z1139 71),Z3973,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1644 1),Z2342⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨(R Z1320 u122 122),Z4049,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1847,Z2462⟩,⟨⟨Z772,Z3663,Z772,Z772⟩,⟨Z1424,Z4144,Z1424,Z1424⟩,Z2022,(R Z2776 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2814,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3759,Z845,Z845⟩,Z1475,(R u121 Z2096 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 (R u117 Z3148 117) 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3914,Z1004,Z1004⟩,Z1564,(R u107 Z2259 107)⟩,⟨⟨Z521,Z3313,Z521,Z521⟩,⟨Z1184,Z3993,Z1184,Z1184⟩,Z1718,Z2371⟩,⟨⟨(R u70 Z667 70),Z3514,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1374 u123 123),Z4075,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1920 6),(R (R Z2565 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2847 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z3827,Z880,Z880⟩,Z1492,Z2145⟩,⟨⟨(R u65 Z399 65),Z3200,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z3936,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1584,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z561,Z3335,Z561,Z561⟩,⟨(R u121 Z1249 121),Z4015,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1746,(R Z2408 u43 43)⟩,⟨⟨(R u7 Z704 7),Z3575,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1390,Z4095,Z1390,Z1390⟩,Z1952,Z2659⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2893,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z926,Z3873,Z926,Z926⟩,Z1514,(R u107 Z2201 107)⟩,⟨⟨Z440,Z3245,Z440,Z440⟩,⟨(R u70 Z1103 70),Z3954,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1624,Z2328⟩,⟨⟨Z590,Z3386,Z590,Z590⟩,⟨(R (R Z1294 u25 25) u58 58),Z4034,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1821,(R u107 Z2427 107)⟩,⟨⟨Z749,Z3632,Z749,Z749⟩,⟨Z1412,Z4119,Z1412,Z1412⟩,(R u71 Z1994 71),(R u117 (R Z2749 u113 113) 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u59 Z3060 59),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z973,Z3898,Z973,Z973⟩,Z1534,Z2237⟩,⟨⟨Z472,Z3297,Z472,Z472⟩,⟨(R u71 Z1148 71),Z3977,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1339,Z4054,Z1339,Z1339⟩,(R Z1851 u116 116),Z2470⟩,⟨⟨Z786,Z3689,Z786,Z786⟩,⟨Z1431,Z4150,Z1431,Z1431⟩,Z2033,(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u117 Z2834 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3763,Z854,Z854⟩,Z1479,(R u121 (R u107 Z2104 107) 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3178,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1034 117),Z3918,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1569,Z2263⟩,⟨⟨Z534,Z3317,Z534,Z534⟩,⟨Z1194,Z3999,Z1194,Z1194⟩,Z1724,Z2377⟩,⟨⟨(R u70 Z674 70),Z3524,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1378,Z4079,Z1378,Z1378⟩,(R u6 Z1925 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3831,Z889,Z889⟩,Z1497,Z2154⟩,⟨⟨(R u65 Z408 65),(R Z3207 u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z3942,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1589,Z2304⟩,⟨⟨Z567,Z3351,Z567,Z567⟩,⟨(R u121 Z1257 121),Z4019,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u107 Z1774 107),Z2412⟩,⟨⟨(R u71 Z720 71),Z3596,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1394,Z4101,Z1394,Z1394⟩,(R u7 Z1967 7),Z2663⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2908 u116 116),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u115 Z933 115),Z3877,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1519,(R u107 Z2209 107)⟩,⟨⟨Z450,Z3257,Z450,Z450⟩,⟨(R u7 Z1116 7),Z3958,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1629,Z2332⟩,⟨⟨(R Z602 u5 5),Z3417,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1303,Z4039,Z1303,Z1303⟩,Z1826,Z2444⟩,⟨⟨Z758,Z3647,Z758,Z758⟩,⟨Z1416,Z4132,Z1416,Z1416⟩,(R u71 Z2002 71),Z2753⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z977,Z3902,Z977,Z977⟩,Z1538,Z2241⟩,⟨⟨(R Z496 u43 43),Z3301,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1155 71),Z3981,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1687 u113 113),Z2357⟩,⟨⟨Z633,Z3472,Z633,Z633⟩,⟨Z1349,Z4060,Z1349,Z1349⟩,Z1879,Z2479⟩,⟨⟨Z791,Z3708,Z791,Z791⟩,⟨(R (R Z1454 u25 25) u61 61),Z4163,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2042,(R u117 Z2786 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2792,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3733,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1460,Z2051⟩,⟨⟨(R u71 Z303 71),(R u121 Z3132 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z989,Z3907,Z989,Z989⟩,Z1544,(R u107 Z2252 107)⟩,⟨⟨Z506,Z3306,Z506,Z506⟩,⟨Z1168,Z3986,Z1168,Z1168⟩,Z1699,Z2362⟩,⟨⟨(R u6 Z647 6),Z3498,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1360,Z4065,Z1360,Z1360⟩,(R u117 Z1890 117),Z2486⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u115 Z2839 115),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3780,Z868,Z868⟩,Z1484,Z2132⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1043 117),Z3925,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1575,Z2268⟩,⟨⟨Z552,Z3322,Z552,Z552⟩,⟨Z1207,Z4008,Z1207,Z1207⟩,Z1733,Z2382⟩,⟨⟨Z686,Z3564,Z686,Z686⟩,⟨Z1383,Z4087,Z1383,Z1383⟩,(R u70 Z1941 70),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123)⟩⟩,⟨⟨⟨Z162,(R Z2881 u64 64),Z162,Z162⟩,⟨Z897,Z3860,Z897,Z897⟩,Z1506,(R Z2166 u122 122)⟩,⟨⟨Z421,(R u59 Z3229 59),Z421,Z421⟩,⟨(R u70 Z1091 70),Z3947,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1611 u64 64),Z2311⟩,⟨⟨Z576,Z3375,Z576,Z576⟩,⟨Z1269,Z4025,Z1269,Z1269⟩,(R u107 Z1783 107),Z2418⟩,⟨⟨(R u71 Z729 71),Z3615,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1405,Z4109,Z1405,Z1405⟩,(R u7 Z1976 7),(R u117 Z2728 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2941 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z3882,Z945,Z945⟩,Z1526,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨Z459,(R Z3263 u123 123),Z459,Z459⟩,⟨(R u7 Z1127 7),Z3965,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1638,Z2339⟩,⟨⟨Z613,Z3433,Z613,Z613⟩,⟨(R Z1317 u122 122),Z4046,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1836,(R Z2459 u64 64)⟩,⟨⟨Z768,Z3658,Z768,Z768⟩,⟨Z1421,Z4139,Z1421,Z1421⟩,Z2013,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3756,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1468,Z2061⟩,⟨⟨(R u71 Z311 71),(R u121 (R u117 Z3142 117) 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1001 u116 116),Z3911,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1561,(R u107 Z2256 107)⟩,⟨⟨(R u107 Z513 107),Z3310,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1176,Z3990,Z1176,Z1176⟩,Z1707,Z2367⟩,⟨⟨(R u6 Z653 6),Z3509,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1371 u123 123),Z4070,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1909 6),Z2560⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 (R u115 Z2844 115) 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3820,Z875,Z875⟩,Z1488,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u1 Z379 1),Z3188,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z3933,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1581,Z2280⟩,⟨⟨Z557,Z3328,Z557,Z557⟩,⟨Z1214,Z4012,Z1214,Z1214⟩,Z1743,Z2390⟩,⟨⟨(R u7 Z697 7),Z3570,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1387,Z4091,Z1387,Z1387⟩,(R u70 Z1949 70),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩⟩,⟨⟨⟨Z188,(R Z2885 u64 64),Z188,Z188⟩,⟨(R Z922 u51 51),Z3864,(R Z922 u51 51),(R Z922 u51 51)⟩,Z1511,(R u107 Z2197 107)⟩,⟨⟨Z433,Z3239,Z433,Z433⟩,⟨(R u70 Z1099 70),Z3951,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1619,Z2325⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨(R (R Z1291 u25 25) u58 58),Z4031,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1799,Z2422⟩,⟨⟨Z739,Z3619,Z739,Z739⟩,⟨Z1409,Z4114,Z1409,Z1409⟩,(R u71 Z1988 71),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u59 (R u57 Z3003 57) 59),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z964,Z3895,Z964,Z964⟩,Z1531,Z2234⟩,⟨⟨Z468,Z3294,Z468,Z468⟩,⟨(R u71 Z1142 71),Z3974,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1647 1),Z2343⟩,⟨⟨Z622,Z3439,Z622,Z622⟩,⟨(R Z1321 u122 122),Z4050,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1848 u116 116),Z2464⟩,⟨⟨Z777,Z3670,Z777,Z777⟩,⟨Z1426,Z4145,Z1426,Z1426⟩,Z2023,(R Z2778 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2815,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3760,Z847,Z847⟩,Z1476,(R u121 Z2098 121)⟩,⟨⟨Z315,(R u121 (R u117 Z3149 117) 121),Z315,Z315⟩,⟨Z1005,Z3915,Z1005,Z1005⟩,Z1565,Z2260⟩,⟨⟨Z527,Z3314,Z527,Z527⟩,⟨Z1186,Z3994,Z1186,Z1186⟩,Z1720,Z2372⟩,⟨⟨(R u70 Z668 70),Z3515,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4076,Z1375,Z1375⟩,(R u6 Z1921 6),(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u115 Z2849 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3828,Z882,Z882⟩,Z1493,Z2148⟩,⟨⟨(R u65 Z402 65),Z3204,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z3937,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1585,(R Z2300 u61 61)⟩,⟨⟨Z563,Z3337,Z563,Z563⟩,⟨(R u121 Z1251 121),Z4016,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R Z1770 u43 43) u51 51),(R u107 Z2409 107)⟩,⟨⟨(R u7 Z706 7),Z3589,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,Z4098,Z1391,Z1391⟩,Z1958,Z2660⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2899,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u115 Z928 115),Z3874,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1516,(R u107 Z2203 107)⟩,⟨⟨Z443,Z3246,Z443,Z443⟩,⟨Z1105,Z3955,Z1105,Z1105⟩,Z1626,Z2329⟩,⟨⟨Z596,Z3388,Z596,Z596⟩,⟨(R Z1295 u58 58),Z4035,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1823,Z2432⟩,⟨⟨Z751,Z3635,Z751,Z751⟩,⟨Z1413,Z4120,Z1413,Z1413⟩,(R u71 Z1997 71),(R u117 Z2750 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u59 Z3062 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z974,Z3899,Z974,Z974⟩,Z1535,Z2238⟩,⟨⟨Z473,Z3298,Z473,Z473⟩,⟨(R u71 Z1150 71),Z3978,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1675 65),Z2351⟩,⟨⟨(R Z630 u69 69),Z3446,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u59 Z1341 59),Z4055,(R u59 Z1341 59),(R u59 Z1341 59)⟩,Z1852,Z2472⟩,⟨⟨Z787,Z3690,Z787,Z787⟩,⟨(R (R Z1450 u25 25) u61 61),Z4151,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2035,(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u117 Z2835 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3764,Z856,Z856⟩,Z1480,(R u121 (R u107 Z2106 107) 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z3921,Z1035,Z1035⟩,Z1570,Z2264⟩,⟨⟨Z537,Z3318,Z537,Z537⟩,⟨Z1198,Z4000,Z1198,Z1198⟩,Z1725,Z2378⟩,⟨⟨(R u70 Z676 70),Z3531,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1379,Z4081,Z1379,Z1379⟩,Z1926,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3832,Z892,Z892⟩,Z1499,Z2158⟩,⟨⟨(R u65 Z409 65),(R Z3209 u122 122),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1077 6),Z3943,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1601,Z2305⟩,⟨⟨Z568,Z3352,Z568,Z568⟩,⟨(R u121 Z1258 121),Z4020,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u115 Z1775 115),(R u107 Z2413 107)⟩,⟨⟨(R u71 Z721 71),Z3602,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1395,Z4102,Z1395,Z1395⟩,(R u7 Z1968 7),Z2664⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2909,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z3878,Z935,Z935⟩,Z1520,(R u107 Z2211 107)⟩,⟨⟨Z451,(R Z3258 u123 123),Z451,Z451⟩,⟨(R u7 Z1118 7),Z3961,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1634,Z2333⟩,⟨⟨Z607,Z3422,Z607,Z607⟩,⟨Z1307,Z4040,Z1307,Z1307⟩,Z1827,Z2448⟩,⟨⟨Z760,Z3651,Z760,Z760⟩,⟨Z1417,Z4133,Z1417,Z1417⟩,(R u71 Z2003 71),Z2764⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z3903,Z978,Z978⟩,Z1539,Z2242⟩,⟨⟨(R Z500 u43 43),Z3302,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1156 71),Z3982,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1693,Z2358⟩,⟨⟨(R u6 Z638 6),Z3479,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1351,Z4061,Z1351,Z1351⟩,(R u117 Z1881 117),Z2482⟩,⟨⟨Z792,Z3710,Z792,Z792⟩,⟨Z1455,Z4164,Z1455,Z1455⟩,Z2043,(R u117 Z2787 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471394 ok2471394)
