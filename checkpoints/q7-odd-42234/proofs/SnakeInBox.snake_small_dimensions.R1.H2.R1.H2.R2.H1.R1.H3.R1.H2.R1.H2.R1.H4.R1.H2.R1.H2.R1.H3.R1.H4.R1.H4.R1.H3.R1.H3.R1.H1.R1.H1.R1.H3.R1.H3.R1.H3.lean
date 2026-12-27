import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 141304358756543) (lf 548869) (lf 548869)) (node (lf 1044936280432214152) (lf 136352864600136) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 55530236715075) (lf 59930430971973)) (node (node (lf 139273) (lf 3277119) (lf 139273) (lf 139273)) (lf 3691421747) (lf 58829979639883) (lf 16712081641)) (node (node (lf 119307817394327) (lf 12885426183) (lf 119307817394327) (lf 119307817394327)) (lf 12953526455) (lf 48933972369429) (lf 69826438291535)) (node (node (lf 106113677910169) (lf 125354526933016) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956079) (lf 68725718556701) (lf 8389566565))) (node (node (node (lf 303109) (lf 141304224751857) (lf 303109) (lf 303109)) (node (lf 4094009387) (lf 131955757547606) (lf 4094009387) (lf 4094009387)) (lf 56629748359235) (lf 129757741613220)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (lf 31339638464533) (lf 13758980293) (lf 68727060930667)) (node (node (lf 50031738740763) (lf 16107044871) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 4353854988144777773078) (lf 140203773452495)) (node (node (lf 55528894341157) (lf 128654940913716) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 69825364418591) (lf 2039929))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 139653278580836) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 47830836387863) (lf 13422362629) (lf 47830836387863) (lf 47830836387863)) (lf 34638441930791) (lf 14027448519) (lf 139104396091627)) (node (node (lf 10805813403) (lf 12885426193) (lf 10805813403) (lf 10805813403)) (lf 35738221977629) (lf 66526426882121) (lf 141303419363565)) (node (node (lf 10847144907794593103878) (lf 138550679928886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 292768064398032928) (lf 14967087313) (lf 1153058409375531192))) (node (node (node (lf 918828892453732484) (lf 3211543) (lf 918828892453732484) (lf 918828892453732484)) (lf 8781505959783715651750) (lf 128106595147973) (lf 136904835916005)) (node (node (lf 6715326495144419672198) (lf 16643981317) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515577) (lf 132505178595529) (lf 9298240007368016167084)) (node (node (lf 6375858207) (lf 16107044881) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 16711884953) (lf 9445818463007429755056)) (node (node (lf 12416589991) (lf 117660629778496) (lf 12416589991) (lf 12416589991)) (lf 106115288670369) (lf 1153043565163249872) (lf 68727262117948)))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 14630469716) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 4280131071041755430948)) (node (node (lf 1187977) (lf 3342667) (lf 1187977) (lf 1187977)) (lf 3959873587) (lf 120410282221763) (lf 1925227)) (node (node (lf 119309428007061) (lf 688135) (lf 119309428007061) (lf 119309428007061)) (lf 16711622839) (lf 4280059004650550607940) (lf 132507192090831)) (node (node (lf 10805813401) (lf 136349643374616) (lf 10805813401) (lf 10805813401)) (lf 69823216705567) (lf 14832853149) (lf 7852564533))) (node (node (node (lf 1351813) (lf 141304224686273) (lf 1351813) (lf 1351813)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 57731273252903)) (node (node (lf 46732801155093) (lf 1187845) (lf 46732801155093) (lf 46732801155093)) (lf 4279896855820162596884) (lf 15906513101) (lf 59930565189709)) (node (node (lf 102814874558611) (lf 16912449543) (lf 102814874558611) (lf 102814874558611)) (lf 279255615845777434) (lf 122610110881991) (lf 8855513644349823500462)) (node (node (lf 15369281699) (lf 139650057355316) (lf 15369281699) (lf 15369281699)) (lf 140200551866527) (lf 17114587355) (lf 545000433883217976))) (node (node (node (lf 368657) (lf 3178765) (lf 368657) (lf 368657)) (node (lf 4228243495) (lf 138553901154406) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 1908841)) (node (node (lf 84022336846697872777953286) (lf 14362001413) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4353710855362368127014) (lf 16040714443) (lf 130307900350669)) (node (node (lf 10805813397) (lf 688145) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 48933972287513) (lf 132507191877809)) (node (node (lf 12282355879) (lf 12482936890) (lf 12282355879) (lf 12282355879)) (lf 106115691421857) (lf 17248805081) (lf 2072795))) (node (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215908654132681342992) (lf 128107132035269) (lf 132506789404873)) (node (node (lf 7896026205551422750854) (lf 17046683653) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558553) (lf 16174948557) (lf 9298240007367613317292)) (node (node (lf 12819112095) (lf 16912449553) (lf 12819112095) (lf 12819112095)) (lf 139100905971885) (lf 52233044189267) (lf 958515)) (node (node (lf 15637880999) (lf 128655746220096) (lf 15637880999) (lf 15637880999)) (lf 9445602264933595545760) (lf 1153043564894748832) (lf 16980484285)))) (node (node (node (node (lf 1597575) (lf 17249067261) (lf 1597575) (lf 1597575)) (node (lf 129204361715875) (lf 16107044948) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 4280131071041755185188)) (node (node (lf 1543675923) (lf 3178841) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 1053955576194228418) (lf 495455339820105802)) (node (node (lf 7969714099905612644488) (lf 14630469639) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184565) (lf 4280059003001081724948) (lf 132507192058031)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 1135028616763637916) (lf 8121147479))) (node (node (node (lf 319495) (lf 17249018049) (lf 319495) (lf 319495)) (node (lf 12685025453) (lf 136354072559706) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 4353900032388126785574)) (node (node (lf 99516071190675) (lf 12080021509) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 837756402579759250) (lf 10200743953) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 122060287959190) (lf 1974385)) (node (node (lf 15369347237) (lf 12214501430) (lf 15369347237) (lf 15369347237)) (lf 9371810785588751548590) (lf 14967038111) (lf 141303956185305))) (node (node (node (lf 1417361) (lf 3293453) (lf 1417361) (lf 1417361)) (node (lf 11879702695) (lf 138554169589866) (lf 11879702695) (lf 11879702695)) (lf 48933703852101) (lf 66528037642343)) (node (node (lf 118207768879251) (lf 15301640197) (lf 118207768879251) (lf 118207768879251)) (lf 4353710854812276670486) (lf 8781650092566125297862) (lf 139104396091621)) (node (node (lf 14832345237) (lf 14630469649) (lf 14832345237) (lf 14832345237)) (lf 106115557187741) (lf 14564384969) (lf 132507057660081)) (node (node (lf 127005338427555) (lf 126456320278586) (lf 127005338427555) (lf 127005338427555)) (lf 106115691323553) (lf 17248805025) (lf 2089147))) (node (node (node (lf 1302663) (lf 3162407) (lf 1302663) (lf 1302663)) (lf 12953460911) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 48932092846103) (lf 10200743943) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023605) (lf 6107603027) (lf 69826572574823)) (node (node (lf 12819095703) (lf 98966247473176) (lf 12819095703) (lf 12819095703)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 811091)) (node (node (lf 15637717129) (lf 139650862661696) (lf 15637717129) (lf 15637717129)) (lf 1597507) (lf 6778806339) (lf 69826438225983)))) (node (node (node (node (lf 873787397950718084) (lf 141304358969537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053944579064430763) (lf 119861129461846) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026932878448541828) (lf 130307497435301)) (node (node (lf 10403094675) (lf 3342687) (lf 10403094675) (lf 10403094675)) (lf 33538661834789) (lf 5436448837) (lf 15906726059)) (node (node (lf 7969822190145161560200) (lf 15435874311) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526425) (lf 52232775721031) (lf 131407411994831)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 52232909938719) (lf 8523800631))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 15906349229) (lf 128658162139236) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 810733704834072708) (lf 12482723845) (lf 810733704834072708) (lf 810733704834072708)) (lf 103366241058964) (lf 7449747535) (lf 68726792429613)) (node (node (lf 4093878299) (lf 12214255633) (lf 4093878299) (lf 4093878299)) (lf 68723570860085) (lf 1777753) (lf 508967238281003088)) (node (node (lf 1368103) (lf 126456051843126) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 140202699579599) (lf 140754200363224))) (node (node (node (lf 1679493) (lf 3244303) (lf 1679493) (lf 1679493)) (node (lf 16040452267) (lf 139654083887216) (lf 16040452267) (lf 16040452267)) (lf 3837319128084159971336) (lf 62129454227529)) (node (node (lf 100615985488019) (lf 15704342533) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168982) (lf 12396716465226540220432) (lf 139104396091565)) (node (node (lf 4228128799) (lf 15435874321) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 119311441666201) (lf 9445818464107210014896)) (node (node (lf 11879637157) (lf 138550948364346) (lf 11879637157) (lf 11879637157)) (lf 141300197728441) (lf 14832771233) (lf 1144052859522465978))) (node (node (node (lf 1695903) (lf 3178801) (lf 1695903) (lf 1695903)) (lf 16174686381) (lf 8560262142083443769480) (lf 136904835899593)) (node (node (lf 3246879176145877778440) (lf 12214255623) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106115288719541) (lf 5839151171) (lf 69826438324327)) (node (node (lf 1318945) (lf 109961363914776) (lf 1318945) (lf 1318945)) (lf 35738356244511) (lf 51133398294557) (lf 8389599349)) (node (node (lf 1044936280432230564) (lf 125357748158536) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 13624729795) (lf 7181459523) (lf 572022031244836926))))) (node (node (node (node (node (lf 286739) (lf 17114718431) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 59930430971941)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (lf 3959857203) (lf 12175256455500821782594) (lf 16175145161)) (node (node (lf 119307280507017) (lf 12886007872) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719513) (lf 51133264076869) (lf 69826438291503)) (node (node (lf 10805829785) (lf 126454038577176) (lf 10805829785) (lf 10805829785)) (lf 69823350956063) (lf 12839352759550854397980) (lf 8389566549))) (node (node (node (lf 565253) (lf 17249050873) (lf 565253) (lf 565253)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 1062977070777794724)) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (lf 2213861519564692815892) (lf 15906480331) (lf 62129722712141)) (node (node (lf 50031738707987) (lf 16107233392) (lf 50031738707987) (lf 50031738707987)) (lf 279256166205636650) (lf 4353827965996922093590) (lf 140203773452463)) (node (node (lf 10773132750418740527108) (lf 131953475846196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 105015911309487) (lf 12913148743045081579550) (lf 66527500640313))) (node (node (node (lf 13490135177) (lf 3178761) (lf 13490135177) (lf 13490135177)) (node (lf 7449485359) (lf 128658296356966) (lf 7449485359) (lf 7449485359)) (lf 7896134315035445444742) (lf 127558852591782)) (node (node (lf 47832447000599) (lf 13422862408) (lf 47832447000599) (lf 47832447000599)) (lf 34638441930775) (lf 14966989007) (lf 132507057873101)) (node (node (lf 10537361557) (lf 12886089792) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 48934106505241) (lf 132507192107217)) (node (node (lf 11745419427) (lf 139650191573046) (lf 11745419427) (lf 11745419427)) (lf 292766964886405152) (lf 17248805085) (lf 1153058409375531192))) (node (node (node (lf 253969) (lf 3227927) (lf 253969) (lf 253969)) (lf 1450033) (lf 128107132035271) (lf 128108608659657)) (node (node (lf 7895918115861830975622) (lf 16644087928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558581) (lf 16174948559) (lf 8855504637150434525356)) (node (node (lf 3468267126628559306774) (lf 16107315312) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 139101174472885) (lf 136903761928345) (lf 974965)) (node (node (lf 11879637129) (lf 119859653066816) (lf 11879637129) (lf 11879637129)) (lf 141300197695649) (lf 999920078052524192) (lf 563013732344234044)))) (node (node (node (node (lf 1597573) (lf 1153061708313116862) (lf 1597573) (lf 1597573)) (node (lf 10994520702001000833058) (lf 15301640276) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 3984965149814424109092)) (node (node (lf 1319057) (lf 3178833) (lf 1319057) (lf 1319057)) (lf 3691405347) (lf 129206375243971) (lf 61030211084387)) (node (node (lf 101715631349897) (lf 1106004) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297241) (lf 3394597273064513765396) (lf 132507192090799)) (node (node (lf 12953329821) (lf 138548666662936) (lf 12953329821) (lf 12953329821)) (lf 69823216672815) (lf 139103053766813) (lf 7852433461))) (node (node (node (lf 1613957) (lf 17249050817) (lf 1613957) (lf 1613957)) (node (lf 11611234469) (lf 126458467762266) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 61029808365607)) (node (node (lf 46732801187861) (lf 1187973) (lf 46732801187861) (lf 46732801187861)) (lf 4279914870218672078868) (lf 14832738501) (lf 59930565189677)) (node (node (lf 120407060603027) (lf 16912539772) (lf 120407060603027) (lf 120407060603027)) (lf 12819341499) (lf 119311441649815) (lf 9372026984762365821102)) (node (node (lf 125905692565667) (lf 102266795671606) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 14967070879) (lf 4464643554372395663416))) (node (node (node (lf 630801) (lf 3195149) (lf 630801) (lf 630801)) (node (lf 7449468967) (lf 139653412798566) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 62129454243941)) (node (node (lf 84023517438318590189256710) (lf 14362386518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4353710855362368126998) (lf 14966972615) (lf 130307900350637)) (node (node (lf 12684894365) (lf 1187924) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 66526426865689) (lf 132507057856721)) (node (node (lf 15503581351) (lf 117660227125306) (lf 15503581351) (lf 15503581351)) (lf 141300197744829) (lf 14967054497) (lf 2072763))) (node (node (node (lf 1302673) (lf 3178789) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 128107668906181) (lf 16175145191)) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 16174948553) (lf 1957999)) (node (node (lf 14966595743) (lf 16912621692) (lf 14966595743) (lf 14966595743)) (lf 139100905971869) (lf 52233044189259) (lf 974947)) (node (node (lf 12416589989) (lf 131954281152576) (lf 12416589989) (lf 12416589989)) (lf 9445602264933595480224) (lf 1153042465383121056) (lf 16980353213)))) (node (node (node (node (lf 1335443) (lf 141304359002305) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 16643981396) (lf 129205167055019) (lf 129205167055019)) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 3422740499) (lf 3277145) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 1053962173398221003) (lf 495455339820105770)) (node (node (lf 7969822190145161576596) (lf 14630838362) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622745) (lf 4280059004650550493204) (lf 140203907735759)) (node (node (lf 3422871587) (lf 105565196386356) (lf 3422871587) (lf 3422871587)) (lf 106115691405487) (lf 1826911) (lf 8121147447))) (node (node (node (lf 581639) (lf 17248952513) (lf 581639) (lf 581639)) (node (lf 15906250925) (lf 138553095848026) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 4353927054535982366758)) (node (node (lf 99516339626131) (lf 12080685108) (lf 99516339626131) (lf 99516339626131)) (lf 103366442524836) (lf 1695823) (lf 68727060930637)) (node (node (lf 981886983952629915) (lf 10201735192) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026797) (lf 118761685827734) (lf 62129856946281)) (node (node (lf 15369412773) (lf 117659958689846) (lf 15369412773) (lf 15369412773)) (lf 9371810785588751548574) (lf 17114587343) (lf 141303956185273))) (node (node (node (lf 1679505) (lf 3326221) (lf 1679505) (lf 1679505)) (node (lf 12819243183) (lf 139653681234026) (lf 12819243183) (lf 12819243183)) (lf 3837319128084159971396) (lf 62129454243913)) (node (node (lf 100615985504407) (lf 15301910628) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091735) (lf 1712209) (lf 132507057823949)) (node (node (lf 14832607389) (lf 14630920282) (lf 14832607389) (lf 14832607389)) (lf 139101174472891) (lf 16711885015) (lf 141303419314385)) (node (node (lf 127005875298467) (lf 128655343566906) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744817) (lf 14832836817) (lf 1925339))) (node (node (node (lf 1433735) (lf 3227943) (lf 1433735) (lf 1433735)) (lf 16174686383) (lf 7969930299079227113608) (lf 136905372803301)) (node (node (lf 48930482233365) (lf 10201653272) (lf 48930482233365) (lf 48930482233365)) (lf 66524279119897) (lf 5704933443) (lf 62129856897103)) (node (node (lf 14966579351) (lf 100065759117336) (lf 14966579351) (lf 14966579351)) (lf 9298023808193998979228) (lf 1810525) (lf 811059)) (node (node (lf 12416589961) (lf 13422461000) (lf 12416589961) (lf 12416589961)) (lf 4765294659) (lf 6778806307) (lf 69826908110942)))) (node (node (node (node (lf 1089541) (lf 17249067249) (lf 1089541) (lf 1089541)) (node (lf 1053944578930204834) (lf 125358687682646) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1026932878649892996) (lf 129757943210180)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (lf 16711688377) (lf 52232775720983) (lf 131407411994799)) (node (node (lf 93469629776035) (lf 119858847760436) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372703) (lf 69825364451407) (lf 7986798679))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 131956697071716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 131407143297191)) (node (node (lf 810733705035423876) (lf 12483338298) (lf 810733705035423876) (lf 810733705035423876)) (lf 846777897163456660) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 2214830101) (lf 12215001142) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 48934106603593) (lf 508967238281003056)) (node (node (lf 56628540137507) (lf 128655075131446) (lf 56628540137507) (lf 56628540137507)) (lf 1581121) (lf 140202699579551) (lf 140754200363192))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 12819226791) (lf 138555109113976) (lf 12819226791) (lf 12819226791)) (lf 3837319128084159954952) (lf 66527500738633)) (node (node (lf 118208171532435) (lf 15704563818) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 114912858317001) (lf 139104127590605)) (node (node (lf 6375612447) (lf 15436226662) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 136903762043033) (lf 8892402629997261095088)) (node (node (lf 12416508069) (lf 139650460008506) (lf 12416508069) (lf 12416508069)) (lf 106115557105825) (lf 17248755921) (lf 2072701))) (node (node (node (lf 1695919) (lf 3211569) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 8560262142083443753096) (lf 16712016101)) (node (node (lf 3246879176145877762056) (lf 12214919222) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12416639157) (lf 5839151123) (lf 61030076833871)) (node (node (lf 35736342749209) (lf 10201235480) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956091) (lf 68725718605901) (lf 8121131109)) (node (node (lf 1044931881714614408) (lf 126457259802696) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 111063963566275) (lf 7181459491) (lf 572022031244836926))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17114718399) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 139651399532616) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 59930162274341)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (lf 3557187619) (lf 113813212455107) (lf 16712016073)) (node (node (lf 119309428007063) (lf 13422362631) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184567) (lf 51133264076821) (lf 132507192090855)) (node (node (lf 12953329823) (lf 128653061865496) (lf 12953329823) (lf 12953329823)) (lf 69823216705591) (lf 14832853197) (lf 8389566517))) (node (node (node (lf 1122437) (lf 141304224751809) (lf 1122437) (lf 1122437)) (node (lf 7315267629) (lf 138552827412566) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 1892455)) (node (node (lf 46732801122323) (lf 1105925) (lf 46732801122323) (lf 46732801122323)) (lf 4279914871868140961828) (lf 14027432133) (lf 62129722712109)) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (lf 279256166205636634) (lf 4353854988144777674774) (lf 9372026984762366017742)) (node (node (lf 10773348923200854310916) (lf 136351522422836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 105015911309471) (lf 14967070935) (lf 545000433883349080))) (node (node (node (lf 7379382255801213173892) (lf 3211529) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 131956831289446) (lf 3154468903) (lf 3154468903)) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 47832446984211) (lf 688133) (lf 47832446984211) (lf 47832446984211)) (lf 31339772698647) (lf 16040730831) (lf 132507057873069)) (node (node (lf 12684861595) (lf 13422362641) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 66526426882073) (lf 132507192107185)) (node (node (lf 12282290339) (lf 105565599039546) (lf 12282290339) (lf 12282290339)) (lf 106115691421881) (lf 14967087265) (lf 2089213))) (node (node (node (lf 385041) (lf 3277079) (lf 385041) (lf 385041)) (lf 62126769446959) (lf 114912455614601) (lf 15638257893)) (node (node (lf 7896026202252887867526) (lf 16912449541) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772813337) (lf 14027432137) (lf 9298240007368015970476)) (node (node (lf 10805829787) (lf 16643981329) (lf 10805829787) (lf 10805829787)) (lf 139101174472877) (lf 1117012018962432152) (lf 958563)) (node (node (lf 15637815463) (lf 125357211287616) (lf 15637815463) (lf 15637815463)) (lf 7121298999747529801888) (lf 1153043565163249824) (lf 17249050845)))) (node (node (node (node (lf 1204359) (lf 141304359002361) (lf 1204359) (lf 1204359)) (node (lf 96218878664867) (lf 15435874388) (lf 96218878664867) (lf 96218878664867)) (lf 112713432342723) (lf 4280113054993776934948)) (node (node (lf 1450129) (lf 3211601) (lf 1450129) (lf 1450129)) (lf 3691405331) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 119309428072601) (lf 14362001415) (lf 119309428072601) (lf 119309428072601)) (lf 12953526453) (lf 4280059004650550607892) (lf 140203907735783)) (node (node (lf 12953329817) (lf 139648178307096) (lf 12953329817) (lf 12953329817)) (lf 69823216672799) (lf 16980353229) (lf 8523817079))) (node (node (node (lf 73735) (lf 17249018097) (lf 73735) (lf 73735)) (node (lf 12684992683) (lf 128657491050586) (lf 12684992683) (lf 12684992683)) (lf 98530627489893313900199942) (lf 4353927054535982596166)) (node (node (lf 83417800140907063963435012) (lf 10200743941) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4279914871868140847124) (lf 15906480325) (lf 68726792478797)) (node (node (lf 102815008776339) (lf 17046683655) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 122609976533143) (lf 9372026984762097385646)) (node (node (lf 125906229436579) (lf 105565330604086) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 14967038159) (lf 545000433077911608))) (node (node (node (lf 9887797121271134814212) (lf 3244301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449600047) (lf 131957099724906) (lf 7449600047) (lf 7449600047)) (lf 57729259987013) (lf 66527500755045)) (node (node (lf 87421443301523) (lf 14630469637) (lf 87421443301523) (lf 87421443301523)) (lf 4353683833214512447510) (lf 16040714439) (lf 139104127639757)) (node (node (lf 14832378013) (lf 14362001425) (lf 14832378013) (lf 14832378013)) (lf 106115557187765) (lf 66526426767385) (lf 141303419347153)) (node (node (lf 15503646887) (lf 119859250413626) (lf 15503646887) (lf 15503646887)) (lf 106115691389089) (lf 17248805073) (lf 2089195))) (node (node (node (lf 1433745) (lf 3195173) (lf 1433745) (lf 1433745)) (lf 11216124835161333661712) (lf 119310502109321) (lf 136904835915977)) (node (node (lf 18143619768341) (lf 1187847) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136281) (lf 8855378520966094717072) (lf 62129856929895)) (node (node (lf 10671579287) (lf 17046683665) (lf 10671579287) (lf 10671579287)) (lf 7084401006900703232156) (lf 14967087323) (lf 974931)) (node (node (lf 15637815461) (lf 136352327729216) (lf 15637815461) (lf 15637815461)) (lf 9445602264933327044768) (lf 6913040483) (lf 1153060608667254972)))) (node (node (node (node (lf 1597587) (lf 141304358969585) (lf 1597587) (lf 1597587)) (node (lf 837765199746654370) (lf 16912449620) (lf 837765199746654370) (lf 837765199746654370)) (lf 918844288368394372) (lf 130307766132901)) (node (node (lf 3025491222364862709779) (lf 3277149) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 31339638579237) (lf 1053962173263995074) (lf 495454789460115498)) (node (node (lf 7969822186296669536392) (lf 15301640199) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622837) (lf 1761367) (lf 140203907735727)) (node (node (lf 6644097059) (lf 109963242962996) (lf 6644097059) (lf 6644097059)) (lf 106115691405471) (lf 52232909938767) (lf 8523800679))) (node (node (node (lf 1122439) (lf 9482770506747171700928) (lf 1122439) (lf 1122439)) (node (lf 12684992677) (lf 139652607492186) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 4353927053985891008550)) (node (node (lf 99516339658901) (lf 12214255621) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 5436465223) (lf 68727060930605)) (node (node (lf 981886983818403986) (lf 12080021521) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026781) (lf 999917878962077846) (lf 62129856946257)) (node (node (lf 125906229502117) (lf 119858981978166) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588751483038) (lf 17114587295) (lf 141303956054201))) (node (node (node (lf 1286277) (lf 3162383) (lf 1286277) (lf 1286277)) (node (lf 16040468655) (lf 136355548954736) (lf 16040468655) (lf 16040468655)) (lf 3246987285079943315464) (lf 66527500755017)) (node (node (lf 118208171548823) (lf 15435874309) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 62127843434569) (lf 132507057823917)) (node (node (lf 8117414157133615939732) (lf 15301640209) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 14564384921) (lf 132506789224625)) (node (node (lf 127005875364007) (lf 131953878499386) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744801) (lf 17248788697) (lf 1925307))) (node (node (node (lf 1695879) (lf 3309863) (lf 1695879) (lf 1695879)) (lf 132504104607919) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 3246771085906328846344) (lf 12080021511) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 66524816023577) (lf 5704933395) (lf 69826572574799)) (node (node (lf 14966841503) (lf 102264782405656) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 51133398294605) (lf 679987)) (node (node (lf 15637881009) (lf 117661166649416) (lf 15637881009) (lf 15637881009)) (lf 13356277955) (lf 7181492323) (lf 69826908110910)))) (node (node (node (node (lf 73733) (lf 141304358904001) (lf 73733) (lf 73733)) (node (lf 1053944579064422562) (lf 126458199326806) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 129757943210148)) (node (node (lf 84672462880915) (lf 3285391) (lf 84672462880915) (lf 84672462880915)) (lf 29140480991253) (lf 7315497029) (lf 1941613)) (node (node (lf 32437539397651) (lf 15704342535) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184537) (lf 65426915254295) (lf 140203773485263)) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (lf 140200686117047) (lf 69825364451359) (lf 7986798647))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 130857454854342)) (node (node (lf 1237015) (lf 12885426181) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 7449862223) (lf 110016824881924623227781164)) (node (node (lf 4093911069) (lf 12482723857) (lf 4093911069) (lf 4093911069)) (lf 68723570860061) (lf 66526426882133) (lf 508967238280806448)) (node (node (lf 56628540203047) (lf 131953610063926) (lf 56628540203047) (lf 56628540203047)) (lf 292768064666533936) (lf 9371950412022486253726) (lf 140754200232120))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 16040452263) (lf 139654620758136) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 66528037642313)) (node (node (lf 118209782145171) (lf 16107044869) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 14027448525) (lf 139104127590573)) (node (node (lf 4228112407) (lf 15704342545) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 16711885001) (lf 9445818464107209818288)) (node (node (lf 11208532105) (lf 109964048269376) (lf 11208532105) (lf 11208532105)) (lf 141300197728433) (lf 14564335777) (lf 68727262249052))) (node (node (node (lf 927837191354318982) (lf 3178809) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174817457) (lf 1663051) (lf 15638241481)) (node (node (lf 88520954929301) (lf 12482723847) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974297) (lf 6107586627) (lf 69826438324303)) (node (node (lf 10625473221738958618640) (lf 117657945423896) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738356211743) (lf 68725718605853) (lf 8121131093)) (node (node (lf 1044936279761125512) (lf 128656283091016) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1613893) (lf 1876069) (lf 17249067247))))) (node (node (node (node (node (lf 1204357) (lf 17114587327) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 14362001492) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 4280131071041755430980)) (node (node (lf 663569) (lf 3227975) (lf 663569) (lf 663569)) (lf 3557187603) (lf 120410416455883) (lf 9150666052579048063176)) (node (node (lf 119307280490633) (lf 13422878792) (lf 119307280490633) (lf 119307280490633)) (lf 12416639129) (lf 48933972254741) (lf 140203907735787)) (node (node (lf 106113677893785) (lf 131951596797976) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705583) (lf 16980353243) (lf 7852564565))) (node (node (node (lf 1220741) (lf 17249050865) (lf 1220741) (lf 1220741)) (node (lf 4094009381) (lf 139652339056726) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 61029942616103)) (node (node (lf 46731190542357) (lf 1106053) (lf 46731190542357) (lf 46731190542357)) (lf 4279914871868140961812) (lf 14832771277) (lf 68726792478821)) (node (node (lf 120407194837147) (lf 16644104312) (lf 120407194837147) (lf 120407194837147)) (lf 279256166205571098) (lf 4353854987594686316566) (lf 9372026984762366017710)) (node (node (lf 12148056227) (lf 138550545711156) (lf 12148056227) (lf 12148056227)) (lf 140200551866551) (lf 14967070927) (lf 545000433883349048))) (node (node (node (lf 237585) (lf 3227913) (lf 237585) (lf 237585)) (node (lf 4228243499) (lf 136354877866086) (lf 4228243499) (lf 4228243499)) (lf 8486466157489704943750) (lf 130857387475110)) (node (node (lf 47832447049751) (lf 1089620) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 13893198023) (lf 139104127639781)) (node (node (lf 14832345243) (lf 13422960712) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 66526426865737) (lf 132507192074449)) (node (node (lf 15503515811) (lf 109963645616186) (lf 15503515811) (lf 15503515811)) (lf 106115691421873) (lf 14967054545) (lf 2072811))) (node (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 119311039013061) (lf 136905372803303)) (node (node (lf 7896026205551489900678) (lf 16912523388) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136309) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 10805829783) (lf 16644186232) (lf 10805829783) (lf 10805829783)) (lf 139101174472861) (lf 1794139) (lf 958547)) (node (node (lf 12416508041) (lf 126456722931776) (lf 12416508041) (lf 12416508041)) (lf 9445602264933595545776) (lf 1153043565163184288) (lf 16980484317)))) (node (node (node (node (lf 1335431) (lf 141304359002353) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 15704342612) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 4280131069392286416932)) (node (node (lf 1712273) (lf 3342673) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 6789122479188201341064) (lf 14362402902) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 4280040988602572242964) (lf 132507192058063)) (node (node (lf 7084274890716363292816) (lf 100067638165556) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 96111964126363120197550110) (lf 16980353181) (lf 8121147495))) (node (node (node (lf 188423) (lf 141303956250817) (lf 188423) (lf 188423)) (node (lf 11879686309) (lf 131956025983066) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 4353927054535982596134)) (node (node (lf 86321931657363) (lf 10201636888) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447589) (lf 15906611405) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 17046757502) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 122060287959238) (lf 9372022478413690945710)) (node (node (lf 12148121765) (lf 109963377180726) (lf 12148121765) (lf 12148121765)) (lf 7084410014100092207262) (lf 17114587351) (lf 544999333566283832))) (node (node (node (lf 1286289) (lf 3260685) (lf 1286289) (lf 1286289)) (node (lf 11879702699) (lf 136355146301546) (lf 11879702699) (lf 11879702699)) (lf 48933703852103) (lf 57731273498697)) (node (node (lf 100615582834835) (lf 14630821978) (lf 100615582834835) (lf 100615582834835)) (lf 4353710855362368028694) (lf 16040845519) (lf 139104127639725)) (node (node (lf 12684861589) (lf 14362484822) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 12691760790363645214744) (lf 141303419347121)) (node (node (lf 100617059360931) (lf 125356808634426) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744825) (lf 14966988961) (lf 2089179))) (node (node (node (lf 1695889) (lf 3227941) (lf 1695889) (lf 1695889)) (lf 132503030849709) (lf 128106595131529) (lf 16712016103)) (node (node (lf 48930482233367) (lf 1187975) (lf 48930482233367) (lf 48930482233367)) (lf 35737953542169) (lf 5839167571) (lf 69826572574827)) (node (node (lf 12819095707) (lf 17046839422) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401632412) (lf 14967070875) (lf 974899)) (node (node (lf 15637880997) (lf 138551351017536) (lf 15637880997) (lf 15637880997)) (lf 9445602263833815416992) (lf 7181475939) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 17249067257) (lf 1597603) (lf 1597603)) (node (lf 1053937981860438178) (lf 17046683732) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026930679425286276) (lf 128108474179749)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (lf 31339638579221) (lf 6241755211) (lf 16040960235)) (node (node (lf 7969822190145161576584) (lf 15301927012) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 52232775721043) (lf 140203773485287)) (node (node (lf 11208532131) (lf 12080283700) (lf 11208532131) (lf 11208532131)) (lf 140200686117051) (lf 69825364451415) (lf 8523800663))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 15906218149) (lf 126459138850916) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 131407277777063)) (node (node (lf 702645114753925252) (lf 12214902838) (lf 702645114753925252) (lf 702645114753925252)) (lf 101167217803412) (lf 6376005711) (lf 68726792429645)) (node (node (lf 1286173) (lf 12080783412) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 122060220711062) (lf 62129856913457)) (node (node (lf 8412526040113556504708) (lf 125356540198966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9371810785588483047582) (lf 122610245099679) (lf 136904835801273))) (node (node (node (lf 1417349) (lf 3211535) (lf 1417349) (lf 1417349)) (node (lf 12819226795) (lf 138554572243056) (lf 12819226795) (lf 12819226795)) (lf 3837319124235667931144) (lf 66528037642341)) (node (node (lf 118209782161559) (lf 15436128358) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168998) (lf 12396576851988690042896) (lf 139104396091597)) (node (node (lf 1302559) (lf 15302008932) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 136903762043081) (lf 9445818464107210014928)) (node (node (lf 8486322024707295297670) (lf 136351925076026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557171377) (lf 14832836769) (lf 1794235))) (node (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (lf 12953460909) (lf 8560262138234951729288) (lf 16175145189)) (node (node (lf 3246879172297385738248) (lf 12080701492) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 11511308769138242404376) (lf 6107619411) (lf 69826572574767)) (node (node (lf 8191210140627843104918) (lf 105563317338136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 68725718605909) (lf 531488534281470002)) (node (node (lf 828759099600830600) (lf 119860189937736) (lf 828759099600830600) (lf 828759099600830600)) (lf 13624713411) (lf 6913024035) (lf 69826907979838)))) (node (node (node (node (lf 172037) (lf 17249067201) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 128657222615126) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 127558718357668)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 33538930286629) (lf 14027432139) (lf 62129722712165)) (node (node (lf 50031738724379) (lf 15704580202) (lf 50031738724379) (lf 50031738724379)) (lf 16711622809) (lf 4353854988144777773126) (lf 140203773485231)) (node (node (lf 55528894275619) (lf 126455917625396) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117039) (lf 69825364418639) (lf 7986667575))) (node (node (node (lf 9739988966106397196292) (lf 3227907) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 138553766936676) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 130857454854310)) (node (node (lf 30238650343447) (lf 12885991488) (lf 30238650343447) (lf 30238650343447)) (lf 34638441930803) (lf 14027448523) (lf 132507057873125)) (node (node (lf 6241624093) (lf 12483436602) (lf 6241624093) (lf 6241624093)) (lf 35738221977645) (lf 48934106603545) (lf 508967238012370992)) (node (node (lf 10846928735012479320070) (lf 136351656640566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 292768064666533920) (lf 14967087321) (lf 136904768684216))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 16040583343) (lf 139654889193596) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 132506789404901)) (node (node (lf 118209782210711) (lf 16107217008) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 14027448521) (lf 9298240007368016167116)) (node (node (lf 6375596055) (lf 15704662122) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 14564270233) (lf 9445818464106941382832)) (node (node (lf 15637733541) (lf 12885590080) (lf 15637733541) (lf 15637733541)) (lf 141300197728417) (lf 17248755873) (lf 68727262249020))) (node (node (node (lf 1187857) (lf 3211577) (lf 1187857) (lf 1187857)) (lf 8855301943827497320592) (lf 58829979623499) (lf 136905372803273)) (node (node (lf 101715631349911) (lf 12483354682) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297269) (lf 6107586579) (lf 69826438324271)) (node (node (lf 10805829789) (lf 119856968712216) (lf 10805829789) (lf 10805829789)) (lf 69823350956087) (lf 68725718556749) (lf 8121131061)) (node (node (lf 1044936280432230536) (lf 131954818023496) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 46734143692867) (lf 57731139264549) (lf 17249067199))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45a5e3c55f0bd12f161b182b4978710dc31e4abb8e222aea5e0c6690c7d2c962a08b24977f09f41f34bbd8ec209543ab4bbb838607f25dcc1c505b52ede32a87a4976b16b421a853497671c3c31e4bb18d3a186a5d7c63f175b19243d34bab8dd61fca5d4c7930f4d2e9e0dc82c8974b236435388d0974714e43d44ba186fe1fd25c4c3170f752d060dc82da963f156c3df48818f322202589c4270c612c0e18b87be95f30c5c3de488186fe1fda1c7c069071e216c44e8880917b06cc33b861c916b165c458c37b0fed14761b58369168103c63c885f50ca2109c316401b81e21474470801b05e61dfc4528021003e2be2452c2f31699006e28e88e1160614744708b1f116a2c4c45e80bd11622c641ce88e90f1a22a4452839b073201f417c82db01e2073446a8b8900361e343d24b9f836619dc35f861c97130f2c5c44b138a3a2384581851d11c20bd40788023003e2314589876d0a1d2e763c687a8897312dc25c4b9b861a2d1a5ccc36317292e5e21c8478972b0c3458a4b418dae018259dc34d05652c7e28e88e101e22c0c58f4b398cba1eb258fc2ed11331e4c3d4485d91322106034884110b9232619c83248a3b232406188b501e22c7c462851d11621e2c59d4b1f96822ce2568c78515a12bee46a8afb11a123264648553163d2d4e3ba850e963f02f407888c916a623143de8b1f0f160c544584b9387ea11125b0c79516c12d4e4648553119203c405e88c5104623943c18b1e8a370bfc3df40f18a3603c45a94b698da601825b1c78d0fed2d8638087f296b71e343d340f181e222f429c8b5790622db259ec7950c731bc43f940f196b622d40788539170903c65ad88b5119203c405e863906ea0c2416c46398c722d5c4744639967a14e456d82ff0f7e2da43ca88d50c7214ca5adcb5b01e22d8c1bf8b6096c72d8c5b04b9186860efa5b1cb63167b22c44118b3d11c92d8e5b18b698a722c14340866f16d12bee011802115f52e3e36b8760964b1e443d2401b9152006c32486550ca2193459288c111ba23441af8361078e13840308b8d8da61d825b7c6d716dd2e2e1ce8b1897132c943d24b878de22e0e2f6862c8c2317b4318460b8c161d943084b4387220b6259ac1cd0c7d14765a18b388a37030c45a80bd0042007c29c851d0a8a146c07888e1170a20c44118b83117a23941ba8b3116692e1618487bc9707205c3fb88e8970310e431e4b7f8e061fd2592c64d16492df60e68b0896f7096c03e4b798cce1ee25bbc2ff0f7912e625c87f296eb0c443de4b738b261fca58fcb1f119a2dc62d2853096a72d4c4704b6f8db201825b6c31b0f792dae3bc8a7e96d3237446a8b678de21fd25b2c67f0f712d8e3c9879911c22d8640b88e896bf1be431a4b5d85120b225adc539118a15244608b598d0a1ee25abcb53102e23825aac68516092d4e2a588c496a31e4c5a745138fee12f43fa450b8a161d9c2894b4f8ef21ea25a6c77f0f512d2e37a87f296930d8c17c83e8968f09f41f64b458f221ea25a1c2ff0f7623143c3867b11a12d0641188e50f06231259acb3511612cfe2cb87f6967b008400f8b349677008c00f8b329673008c00f8b3311892cde33e861c966b0d0c1514b3389de143a598c2ff05b12cbe19b87e0965b1b740304b2b8cde2ca618d87ba964f066410b4b2596022342591c553164320c43dc4b1f8046007c5714b1d86221eea58dc5930a612c6617c82d8962f16bc29845b78b6e14da58ac27d07dd2c4e58187a896230c6c587c27d03fd2c362c987fa96170d940304b0985f60b6a583c8250f792c1618a87be96071df44624b0183660aca57fc40f00312bf6212862c95f717b43064873913e21ca156c3050f750a8e151876905592be63b782a895ef1c343224af5904a2bce18287bc95e319843dc4aef8856147c25e862c95db0c4441787ba95d7154c3dc4ae98872190a443c89f110d2b9e3cd84f70b2a10ac28f4ae585f22b72571c4f10a1d2b86386875e95bf207c2a885af0bd12b761b183ee95b70bfc16d4ad98aa62b5e3338ad5905a1ee2569c77f0f552b46141833905492b3e3c384090c192b362f686089597205c564c5610f792b1e2788776958b187c30e84ad0daa0182561c61f0c3a12b420a4ab7899a2ada560c723099a01f255fc77d0f492af60e3866f0c852aee387807c95731e343fa4ab784be01f2547c785151d2ad634f86069567031c0628ab1837606f4544ca8900092abe17587a6955b030c1654aab81861482554c53b0a112a8600281a11541215e42b884b809a20f641e884a954f1bb43174837906e0012552c0a501562a8e0028aa1809a20dc4508848953f195c3044a9d8a721e9254dc6cf0d9a018254cc77f05492a5e32887a4952b1e64549c3850fe92a463588a8f86861f7a546c4390a5d2a2e3cd862c891b12341fd4a8980d220ec4518856950f215c0344a858236027c04e4a8385121dda3d7c307022d1eb63d787630f592a0606b853294ff19443c787a694fb07343214a7b8ef6195c3d34a798efa1ea253bc77d13bd29d60d9861e94e7267c32889a294d729ac5344a7185e226b2537ca0d0ca22842535c1b314d529b64d78541136529ae17082b314d3299c4d682f1131d299e17382eb132529965318a3d148e192c52a4a6394c628dc3288a3a94c7193432b8a4494c31e943bd877d1415) (q (ReplayFast.packedGroup 6 0x2a415445bf92de31644a585930ae616fc2e185a512a62b744b387bd0f720c5449b8c7712ae0c7c3428933128e02a463ec5490812142a63cc2810eed31de3c584f10cf2251c63c893b061631da63cc78b09e222044a1831d18ef24cc05485490a1931ae440893a980710243054add8ae6252c4b78c590b4a254c2788add126e16fc635894318ee24ec1738c0312661e343be8b9d0a8e251c63c87a698f717b43bb4c79811e022432484790a5a2f22601c77d180531de3be857318ee24cc601c54b180531de045808918e3035c181811698df1df463b4c6b8f1a31642d28953129613c42df857305e231ba56ecc590b4a254c4a585c30b7e31ac2b9896f09e231c456e893a98ef152c3d54add95ba1e34637c77d18ee31ba56ec08d01160b841758add128531de3be808f011602243d387a90c92151c4a3847908f614b41fe811118eb027c2884c718f1a022c0448ae5128631c4639893301ae045a639c77d0a9620e2638c77d05c20bf4637c7a90a9624ca636c04f1156035c06e80b695cb02340458ae498d73164029804f0b4a16425fec79b17f931a62778c4a8f6b19243da4c6787fa142262ec79b09de2ff262cc5bf18b1316e045808905c20bd408b893298b3252c4a78c5d12ce316c2b98c591266253c29e87910efa02340448abf0f52192417082f3126e301c100895b036630cc4ab4bfb811a022c17082ed17f5316629e877d0116022462c4c5d8b8631743de4c65955624ea631c34d077131764a7894b0b2615cc2e18c5d063e24ca630c679128e14ec6234c5d98ba315c49b4aab8f3e2aaa62ec4ef16ee317418b893b1266030c29f852098b702f44a5894f09de164c62d894b0ae6164c2e18c61126e1e2c4a78c63126614fc6024c638116022402788ab18c6033c18580b90231318e045808900d623bc0748097063e0462630c08b011201ac4778c6318c2259c5bb80e7062e0462630c0bd18c2253a631c0bd129e01ac477809701d22ddc4b38c618a7a13bc3c8852098b331640884c5f813e02a415a893698bb1e443cf896705fe24ea62bc53f18ad316e4b387910a7a148262cc09f188d315e3c58c04989710242844b1392be1ed458985ef17f2258c625860898ab1a9c30447b59626257c2f786090d3e258c33f87b5128d314e277850898a31bac3164c4f811a0224611c30917cd303637787f297f317bc34f86088f6b2c4c4af85ef0f6a18244af808f011a01bc036869d18961ec4333872f0eb91ed63da85fd18462c4c4af808f011a20543dd866712b6109c566869d0eba1bac60647b59626257c2f787b50f6e2fe43044c4d86120b6a625c6a717f220844b54c49862a1eea623c4ef0a19301e046808905c20bb46034c458cae1eb2621c4ef0eed31060e98646987b074c3214c2189e2143254fc77b153d30063bd8c0098371be43164b1392be17bc0ce8b1312ce306c61e8c20987f13bc204850e987b2c4c4b38c1b187a250c61f8315126d30fe3db82e1033a0234044830903f624ec0dc828105920ddc1bf893f0fa225ba61ecb1312ce0c6c60d8b1312ce06744af85ef184130ee14482ca9843023404481f7040206e432486810cde258c553895a9837306c5898967033a257c2f78c3b12c61a7c61e8c20984b0bfc1594c218ec6309449d879f129e30843034c3d8cde256c3cd8c3498772c4c4b385fd184630d62a9894e984b023404483090401306e5898967033a17f404680890c9230944b18c23129e155c4a3864f12b6080460d830912de1e6449d4c258c9202340448659128e08042ab8309184a253a619c77b184f1e3c32687a4962714e461a89430ef606744af85ef011a02246138c3312b619343d582e105ea24cc0fb85550abe06e44a78b13128d30ce3bd8c330f560b841758c3b127530ce3bd808d011230ca613c5fd0f1a1e3c4b7895b187a1eb43248657184d30f63c9893b0f1e256c1708c3b811a02240e681f698731be43174c3785f20fba61ac19d011a022461a878f0f26256c49d81cd060207da61ac77b011a02243d28c338c92080417087a898631dec6144c2f880e181a616c377059530ae3e485bc98531a9c3ef4bf9811e023434e869f17f1309e60d8962984b1e7c49d4c238f2e1e6c4b7895b0cce306a610c557128e10244a54c1f8ef617bc34f86570c0d20ee451883a90af215c0344c1d883a148a60dc08f011a014c028870d101e1b9c3ad4c1981860b3260bc2810595305637c837f15712cce0548b3298270cc41df4c118f1e1eaa570c2f105060cc454c480f811e02344078ae0981f073416f484990920132606c5ef011e023434e869f12c61d8438686490c5a256a605c32f0fc1302619c87e0980f07fc0e6893a980b13bc601c0a90a19300632d8bf097ff1eb43c6865d12de206c4b1483985ea1ea241bc839106d2ff6213851e97f72fdc49d4bf98ec2258a5fbc39d07d92fd605482a697e71a843ee4bf18812181a5f7c6a70c0d2fb61fb84a108312fae2f685ef148e1c145274b8d89d22e325f4c30117cf07340ff4b0b86ce2c2a5f2c4a9094a186a5f1c71103a218fa5f0c30105ad2f7e0c5858f0bc92ece2208bb297bb12bc030858f0dcd2f6e255841497b3154c50d4bd7895610625eac7110ebd2f4e045808f129e154c2f44bd18c3e234a5e7c16702e20faa5e6c39f0e2a202a5e5c71309c21d7a5e4c319031a) (ReplayFast.packedGroup 6 0x13dc5044d65906613ac3af4d619296231c1f683e510520cbc1a8834f142a1f7c030869d09ce1d6a671c3011abe0b5c0e68a0d0f1e07140e48b431216252c4638ce30c9229bc3268655141627cc6b08997114a25ec06780431a5a006403e842f081e138423a4d638daa1d826b0c3011ab1357e3bd877f1abb282c6adc9971ab306cc59d4b698826186a370c2e105ce265c1a683e48dab1b545b446df8dbe017c3704d5785e20b9c4ef8391136135562f687950de218ba6a9c1cd05ad354654a87f51a9f0dec4d64d4d9a9a1e643cf8a269a9b26cc3cb89c29a971e443c989b29a93292c3cb8a1c9a8f074c16f4d4580ba016c3714d43886e190a1d9c7670ec634f21d8c3b300ee0ec26a0c38d1a7f16843fb4d3d8186150c2914d3b874a2ada69cc32d0faa096410b4d378b1a163c0304d3580ba017c1b64d3382ea0ed2698c78f0ef63212697c2b70566053c05b4d2d8736034c16c4d2b8f9e1f5c4ed4d29946a1f444e64d278f3a34962fa87769a47274c19b89e895872b0c015861e9a4317b45f84d1f8bea18ba68ec2891a370ddc1644d198d02312268bc1a90c3934563c385089a2713c46304d11962627ea5bdc03916f5343e13987150ebd2d962ab8b649a1b08c41b64d0b85060a044d54d098f161e245054d078c9e181a682c4f70eed340e2f685ef1485215645088549a030a0c3bb4cff87ee124228ec8d30a3a267267ec791129633ee29e8abe90cb1dec3d240c980d2032442d889d10c933de14182a499e702f429147e58f36147a029c7e50b0e014a677c2811559339e40a87b880a725ac5e9805312b61e6c3f285bf011e022c2b9894b19ce17a429c85610aba24cc4a3842719e6258c3298cf70c5a17d46774cf78dda33ba679c95b0f3613bc2138cf312ae19cc3dd852301860c2449d4cf38f06312a673c82d12c61e0c3f28573194d014e02987d30fc9325e3c18c9880a7257c02986490cc2199c336895712c6251c2f7869f12962c4e3c38bf080a7014c3dc882d1296257c66d896b12c61a842b987b58f061f72029cbd319b625ac029866112ae1e043da40538baa336c3f28c970f9e014c0288cdb0dca258c4b5806d00de1cac31e8bd30a2a23bc037855d1296251c221878307ea186c4ab86591625325e4b5857312961e0c64b4c358dda1a425e9c7e50b0e2f4c6738c3512cd33c635387dc97a716fc67389670fca2f4c49d808f011617a44168817106225bc4a1879906fe1fd44b186ef19df1f4c4af4bd3929e339c4b387e50b7e15cc2a98bd30a6220c4636894312d601440278c91126e0bfc15a87d706dd339e4a78cef12de1e3466d896b0ef233cc67b87a50c9233bc4b7878d0b7e023c046808b0112252c67385e90aa215544a389330caa31cc4ad8be91285339e4a58cef12de1e3467389630b7e175441985311286035c6784cf98ef22e7267bc5bf0a7214c406b89330a96252a679ccef12de25ac3bc878d0b7e023c0458cf319ee1ea429c85e899ef33cc49d85bf011e022c17689330aaa17a2679c96b0ef21f942b98cf312862cbc67ac7d7127d33ce673883312c533c6639893299df1f3c3f24ced8f1e195455f4ceb9266035c49d4ce9836607da673c7e50b0e252c3be87e50ae625ac653c7d3194d339600a843f01c214da671c78f0f4933862f68cdf8d622fc266ec31907c9336e2c387e499b310244ab4cd78c961e545c34cb5838e18fa3f2c7e5196933562a687a499a71bac3fa4cd186ea0b5a667c6610c7d33362a687ac901f1e443cb8967102e25ba3f2c7e5101d31fe04780890c92194463f8478901f203c2df8cb1811e022c2f44c9390461ee262fc65d0a8e2afa407c5bf009e014c2ea8c5f129e2f4c4b385910baa14e42a889470aaa24cc6588ae51926203c3d64cbb836632de332861e99272b945ce896e98cb0dec3fa4c5f8a72254c2b984f7196e259c2ae894b128e317c4ab8c618f0e312a62fccb712ce014c02785910ac224cc4a585d50a72254c62f87630f1624dc63087c512dd318627b8597155624ec17f87bb0ce61984649896298bf32dc4b38053009e16442b089331296254c27b85d50a7215cc65d896f0b2e301449b8c65126615cc17f87bb18c21fac62f4cbb80a6013c3e2859099730a0c1534cb792a6175429c804f00a61e446588cbb0b2e25bc2c88cb715ca32e2665c6750ec133262f78608998f24cc32e855f128d3316332861a90b321640344cc3884e148a660c65d0f4932fe5db895a997732c429c8cbb168932f632f861a997732c42ea853912a615cc65a894b15ca24cc2af894709ee1e44284851f089a2afa572c2f505da0bcc4a1893b15ca24da5fdcbfb128532e6499855f128e203c3d24cb78a722d1265ac04f00a61642659c39d101532c63be894a995f1bac3ae4cad8df21fca655c3850fed203e32486550cba256c407896299531de45f94ca797e6257a652c19d0c11328e40c808d01160e7418283ec99432fa44ad4b5185d62d4264fc3390fc532763bc8c9b8a8a2d12383c70d0e0e256c2fa895e992f023c0468c9699331ac43ee4c978ec2325634e87dc992718e44ad4c918686323e3c287e0991b022c04480d70616045a645c6ed191317d43164c8785020a92628c41d18a1321632687a698b30ff423945bf98b216bc2df4c83926e06cc1004c818d3a181a63fc43912b531de2ab87be95bb))) (q (q (ReplayFast.packedGroup 6 0x362c57f827d142209dc44b86491062284c32b8a0b0faa1f2c31f81d90c3e187420986e49b172bfc13e889714de35e257fc8971062284c57f89f31ac319746d64d5b85c20b9c6ad4aff9062284c44b864915fe0cbc1a983d907be28546af8d6114221f546c54ddb8c92252c4638a0d14de19342738a0b0daa1d6a57fcd8d112e192467189b11bb60c64186897b1b5e265a094c0610dca04a430d8aff0c39376e6c688970c92242c4a583e50c7e18f40e584371bb3061403e4dd78b2e28226eac1b10c3936364188a13112e20cc5374d8b9b92283a096c12d04fa3634508473382820fa2096c8971bae1bac324812d06a2252c463834f00c2371450887331ba91f065038d750f82362a096cdd719c626c41f382e106360c641868a1312f6265c3c9877f025a27cc2a687a89b5f18fc31e81b9087236bc503412d912e1924375812d1aca2842096c8971bae0f9c18d8a1306321f4450b830d132e1dfc4bd82e10c9204b464d8a069baf36346d64dd5865e0d341a98997142a37463c287de9b97104c3114d8d8fa2372c50b4d7189ee281a66ac4e90bcd2e1e36186c500c1215642a8068912f338c4d88b8714261e4c6b889f31ba2338c4d88b8714261e4c6af88971b1932262138c88912f2e1c5098d5f112e338c4d887931ae227cc1a68cd507d1225e44b8dac9ba7093412582c8912f338c4d88b8714261e4c6b889f3112e374618c830d12f6265c2a688a49b7714bc298844101aa01f2096c90b1296231c37586f1141a18f431f8441087e072c0e3807d003216c40c2812d01b605da44bcdbb10562852428c04d112e21426e7c59709ee147a6ddcb87103e285c5098d5f19c635c44f98dcb0faa283c3508dbb0faa283c3508da713621e4c1f28cd5831a33544bd4dcd82a2178a6e5c6ef0faa283a6e4c6a10fbd371e2ee87609b8b1d64254875e9abb1e043c28d5c970f2e1c6e1c83116512e1e67189b11b86281c3cf8d7113e619ec33786811416283450884270fa22e1c50b4daf85021e7c0618dae9b8720c46e0c31b1b7f154c3de4dbd883a14ba6ddc2630e7536e633d87be9b4b1ac439c4d99965628326c3c94b118e36626c1c18b07d520ee41d80049ae3338c4d88d71061a265c18d8a130efe1e4c43dc2e10f4d20f6134804d107a21ea6b6c0431ada360a6b8cce31362361c3cf8db912f635c45098d5f0a8a0bb43d54d719ae2368634287ba9b17338c4d8897b07ce0d344cb82e51a120fb40bc832f01861a146d08d8b1b4936e66c18d710086231c6b6c55f031a04646b683e88f831a142b187c09b6f06341f64db58132050c05c4db3833206da6c8c043021d35c66b88ce31362361c3cf8515106236426d8c41d0c7936be17282cc9b4b0a041008d9f833a0a926c8ca131afe36426c5c03d01f135ee021847a9ae3338c4d88d711ab2265c6c3879f0f9628543c288311b1535c66bd827104ee0f744858d870a2a338c6d780e902da36c44cb80e51416367c6b889b10f3e36946c5cd8b142536c619687d5164e2cea6d7c01301360cb46d5c7d5042d35ee5058d711b0e14546d58d7a9b5b20cc5084d7b9426338c6c38d9f13621e7c4638d7b0086157c0c6811907ca35b604b8d6c9b57282c6cf8ce3121620bc4128a11142a1ac46d280e702ce36a61f28da7865e1f7a6d2c5630f7d368629c87be9b3f1dec3c08a13104a28526c8cd5f0f4935c667189b11b0e1e7c33886850d0628345098a111abe35c440f8a169ae3284c28a8d709b1f1bac31e4d87940e361c50684390ce2338c4d88d8f18ee284c6af8793153a14ca6c7cd8f04e2281c6c38a0d0ce210e467189b11b42284c6af87931b3e36426d1c1b90599367e485894b0ab2010c06a847900fa130c2974d8f940e361c506867119c626c4485894b0fa2285c3cc8d9f12f631dc6c74da18ce231da6cfc6710872156402181ff08f2072c299852f01aa130c03e45f78f3a06ec2fb862e9b3b252c463832f06a60d441a782a5142a01840ce84130fbe366e34e86229b330cbc1a98351069e285403084e70fbe1a743b04d898d0a155c3e04d879b0e25ec67189b10f3a36246c7ca131abe363a6c3cd871b05365e34287be9b0f338c4d8879d140e361c33e8d59132e31dc6cb4a99833a2a626cbca131abe362a6cac40f0c35361e67189b11b12284c6af879d1b22282c6c48a131abe17b4503890b118e156402180d11b0e284413e8683040207fc0ce8197003210c423b83fd0c19361e50587d119c626c450b8a070ab21e746c34d9385ce29ea6c8c97b1b1f0bb43d34d8d932e362e17387a69b1335bc5034d878de21fcc2c9852f083a2e1a6c2c4eb0316358a6c1c043031a36062af81169aff284c50385390a8a25ec6bec04317912ede2a08bb69af725ec2a287a495ff06a457f4d718f4a1bc45038b870a321fca671c30105ae07345068ce3142635c43248d7b1aea1f04505864f0aba27ca6bdcce31af320c45094d718602338c50988311aea35c45088d778d021eea6bac67b0f7535c618082d70372073450687d11ae2285a6b9c6b10fbd35c66aa8a0a9adf1a1463b4d6b8d0a1f02671c30105ae07140e48b431216252c4638ce30a7235ac50385410a8a27cc4bd80cf008634b40c68019023201f421784df08f207941f28d6d869a0d4405c4d6b8a72242c4a588c701be037403e8019087635a62d6852e9acf) (ReplayFast.packedGroup 6 0x110a222c03b0889105e015841689db023c27640b7804e02da05cc0270171063e045818e808b00d40224ab780762ada070c03701c1038e01b80e281cb00dc07240e9806e03a220ac02b082902ee01380ba84ff023413f41d78072075a20cc02b0831106e015841a836f00a40db4d43804e36d267fc4a119fd34a66958d2897db00ac5f64c1d859e0b2c0dc8775183a1912671c54515552eb602f83729577010c08b48978cae1e92094c4db08e5039e073890b12960e4c1ca807d0252350c44b827d157619ac271875e912f284409480e7072226c41cb8a170f32242c4a58393072a01f41ba889705c20c6c18c83cd061a284c4bd899705021dfc6bf87a709be19744f94897942235dc44b4ba78882191a44bca1301ce0e5c50b83751572039c1cb8a171426357c6a1839113621e641ba8897132e0a041738bad174d225e6a180e7072e285c5098d5f072226c43cc890b12960e4c1ca807d06ea3564505889719c627ca6c2c5e70bc206342b24d779a8604a45954d57884e165c27b87e49a87350c506812901ce0e444d88397142e1e64485894b07260e5403e837509c635b45098d571aee0c641e6830d12f6265c140877f1aff0b2c3d480c30a72281c2d685e89aef355c485894b01ce0e4c1ca807d04fa0e444d88397142e1e646af8d770f4e252c46386490c9a357436a8a0a9aaf039c1c889b11aae0bb44cb897b069a06345ca4d7786a2062c1f74d6d863635da6b1c18707dd358626784c30ebd35763ac84c50ec1350e5068d431421356e3bf8a7e9a87039c1cb8a170de20e444d887991a730dd43fa41299066039c1e78831142604a41cb8a17072226c41ba8d390cca35646ad899705022ae45d3c7990dd62e9c31f4d399422039c1ba83911362242c4a58393072a01f41cb8a17025220c450983cf1abe282c44b89f30f32338e32b890b129629ec3d282ed0a7215044bd8a070b5a36ea44bc4370ce2363c55c4129906604a23e0c04308f104a650681291426039c1cb8a1706ea28443788ab88bbf0dd455c4129941a039c1c889b1072e285c3cc8375105e2d9c50840e7912e039c4f9812904fa284432e86591426282c1ebc31b106235d2096c3f50c8504a607389f3112e338c4d885df14261e4c32d8a0b1ab604a418c830d12f6265c2a68b4c825304b407389f30252283444b85df14261974508894b12162aec1eb818507d9177e1eb80e713e604a46cc43d781ce27cc44b88311ac2284a094c8970ca619543278a111426282c18d882f1ae9039e2ef80e707ae09c413e834d132e0d4c50a878519c626c4140834f1296231c1a88061065e04a46b1812d112e19243e08a0b1aea104c50987d105ce34e4266872b0d92367c3114d398826190c0f181d91a711f06073827d1422177c1eb8129112e192432b8ddf1425039e2ef834d132e0d4c50a87850252225c32487c11426039c50586571b0e2842073c1291ac61f042ef834f1296231c1a8806106a628541a68997112e1924671841301ce0c644bd89b114260b9c3c987851a8610e46c54d438826190c0ed81e71a73188c254847481cf04a43e083ed0bbe0d4c50a834d132e338c4d88a1305ce1e141a7894b118e0d4403081291ac6225c3248d6d030a13940738bcf8872154423845df9ac604b444b86490bbe2f3c13e827103c21f446a187d50e552f3e0968d6302520fac3e888970c922cac5098ce31362177c170830d132e2f3c3bf87d51b092f3e509877f1216252c55d8bcf02d635fc370c4390a6d177e4a588970c92358c0948b2b1426338c4d8890b118e0f9c1f48d5f04fa09c413b8a110cae282c6ad8d6d03160614030807d0826139421b84710aa2039a094c129112e04b46b1832f07b20f741a98a151aba20c467189b114260f7c37085df14160d344cb82810c9236722efca130cae28443828d88825320cc4188a131ac604b444b864919c626c4485894b118e284432b8a0b1ab61f543fe87cb142a1de46c285df04e209dc39584df086e350c0e381e31a7211d420981289b0b0c646c2872b00f210dc26780e70aa214ba6c2c31900ee097457480e68bbf20c450987cb142a1de467189b1112e284432b8a0b1ab6358c1f285d10bbe06140c68a8d01cf26c448580e71aff284c3c98d7f0f5135e602181189ac7225c324894b118e28346c68d79065e0d341a98351069e265c50a80611b0a284c537864d04fa139c6b18a0a9b0b1e14324831b1b0a284413e84e70ec21b4c3618a0b1b1330a45074d858c9635d45054d799b1a283444b86491296231c6bc8a1314de193413e8a0b1b0a0faa6bcc31b07ce09f46ee4aff83620802096c8970c92252c4638aff025a27cc6bc8a0d1656284c32e865b1422282c13e87590daa0d446c14d79912e19244a588c70ca619543278a111426282c13e875906361b541a883e6825b2bfc09688970c92338c4d8894b118e1f5c3e88a09142e1e645948a131af20d441a780611b122e045038daf8b2e1fca6c4ca6f04fa376a6bcc8970c922bfc5948a131216252c6bc827d04e229bc31f863d03c210dc6ec83e89af3338c4d88aff112e19241f3831b06320c34509897b132e36bc6bc47c1863636243e04de18636377e2ae87c29bbb284444b8a0d14de192c5098a0b1b5b0c6c6ba4d8b940e15143d44d798c9235945374aff912e2bfc13e8a111b1627cc32e8d789b17)) (q (ReplayFast.packedGroup 6 0x39864178e609dab19f40218476954f17d45534ed3801e004401b4ed1831a0462767c64912153b362cd8b609d9715344f94ec98e0a18fa763ca37195a28e2762c54d0a86288a761c54d169d30fe4658c3f11853b062788d249d7f021c040845b12893af62cd87f29d77165c50d4eb989d217aa75bc18d0606046275ac3f508293ace13d875c9d6306341f44eaf8a962292756c6f11d3d03de05480f69d5720c42f0401d831a00742f24af390622bca710c18d06063882754c2ef17e921761c28b668b4721742d14ea78bca17ac26184ec987f02a461f4ea59062383e2ae8e0e9d47080c1914ea18b6216b47174e9f810e021439f4e9d8116023c5e985e69d370e1c7454b2d8db62cb274cc7c70f9228b2658cc0d149d16fe658808b011e16fc2f54c71831a15546384c1b8bea306a467c7c9119d3a5e019802f0a453a56026888e9d2717bc55a4e918aea1422747c53d14213a36054850e951b15445464e8b8dee1fd2744c33b0d6b1ad43ef4e878dd62ae2742c8b113253a0e2ac8e1c9d03109c2294e7b89e2142220fc41f1cf5024604880ca9cff158c4974e7d8c3a188433c84149cf713e428f4e798cc21efa442c88508592d7e2b18b5e9cef1afc30d4e758cbe1b4430e4e73949e17bc51e4e71817a0b2a737c1d50c8d39b60e782d69cd7198c5c04e6986620c92733c389070e2a1a705c2891c153996579898e912b24dc0068011001e228241fc2891635160e2c1883f1129398e00788f681f302f407c4e618ce60ab272fc6f9148d00762b98d768037007c00e801b01ed397606b81149cb713d4052850c9cb3167c5b04e5793461bc44cf4e5593421bbc4d14e538dd62a52728c6ef0fe9393e20484569c9b19a45c04e4b8be617c441d4e499c0e10fc5614b1b85961fdc05e8b1a9c8f13bc5134e4593e20ddc4e14e438ab210e42994e4183a611047174df58596374c6fa80ca9c7f24ec4998c8d129d38f62ab8dfa9c771bc44f34e3994761bbc51c4e3793d21bbc4f54e358bde287a719c1b9187117e627985f90eed38c605582a682d705ac1f54e2f8022003401c4e2d8cbe1872715c8b113bd38a6382863c9c4f1bbc54a4e258de22a52711c4f309ea20da6f9c55b1be5388606b81129c3f256448c88569c3b035c2984e1b833a2b8270cc6d10ead385e06b82d89c2b143c1548e1387fa067430f4e1189de147a707c6790f71383618e87c29c170e141654e09899a110a703c6610c7938161c4838710ad380e33387ba9c030c2c3de4dff817a0b626fec123154537ee33687b892a7254c008800d001e21c26fcca170f2e281a6fbca410f2e286a6fac86310b137ce18e87bc9be3102c2844d99943e1c5c50e4d4f9a9e36626f7c5b90b7600426f6c4c3099611e26f5c377066e0ef26f4c9bb0d4e26da6f3c7a50f1a1e4c4e14de584b209740cd41d183a2191a6f1c6690c79377e6a587a49bbb00ec01b85329bb7150c5554dd98996111a61cc5f50f2a30e26ddcd991a9e362c3ca89b89b6b0dec1c289ac9a9f1fdc6c58d4e9b3b36746d9ca530d4e29026cfcd8b137a30344dd4d9d94a636345204bef9a062fba6ccc9c5110226aa6c7c8ef110636362f786069b0f361c52686a71475362e3cc8caa9b1300a401382b69b0f1a843588a389abf25fc06189b49a43037416c4ce180ba04c25dbc03b0072191a5afc66d0f7d24be33c87be92571e1c6c349278f1e2eda491c7871a41247e32887ac9237205c6df49178f063382489c53b18b9243e3ca8b5e92171de45ad401991be0062483c8cb1215240e463890691ff22fc48148fb916e23ea473c8e711fd23de47188f691e723ac47948ef91b623ba451c8c31145228645988a0913f22bc44f489d91ae2272441c8d3110521de45d887690e3233c438407d915601f2437c8ab10dd00d60128034914f00a46af4045804a011201fc081007d01060408040807f00b401f4041805a010203ec8a700f90046008807c801f003c03e400d801a01f200cc9230031242e4878018920f242c00c49039206006247dc8fb003123fe495801891ef249c00c48f3925e0062477c91f0031228e4838018914323dc00c489f91e6006244ec91b0031220e48b801890ef23fc00c487192260062437c8ef003101ce039801880e301c400c403b8076006201cc039003100d601a801880eb01d400c4037806e0062026c883009901a644e8068907f227441f4005913e0012436c89f10dd218e44f886290bf227c42f4847913e211a42dc8a310ed214e451886c909f2284438406990b601a2026c85300992136426804c907f213c0264005907e00126c3c5ef158d34863278d2095df1e6c5774ab3805e2aca558c031156135fe3b787f499c3194c6704c6f85e631ba672c01119c92a463c08a909a831e646a04d3d8f3e34f228ec6d10a3930a63c08c2881e31bb40784b5f8bea2d7a6aac64b1aa934ee01d8d3a9a5b0c0c6964d778f0a30225e6c81d17992f7e4158bde958300ec56040cb805e032a135c08504d509b6042826c82fb020c0be4269810a09a20d1c0210345069601081a4838300c40e041bf806206fa216c0330859135e04384d6807f007401f44d9810e1362020c01d008102b600f80ac9abf08ac6d94b3b86222cea6acc30d1ab132362ad8c8c972700ec5c94bdb80562f6a627c66f189d2f5e0158bd6888f00ec22344438076) (ReplayFast.packedGroup 6 0x1a0479e4bbf826a009c0148bbf11660d3415c4ec38dfa21526cdc799071a0b2c0af87f6977f03944758bbf116e0b9c3cc8f671b36230c17387990016002400388131d86227a35ac3490d6902fe3cc838d017e0b2a6cdc799001600240038f6500323da4409889f1b3619c433e8f169b370b9c3cc802b004a002c0048007005211ec23b84d31ed6241c21c889d08961bc432888d31b361ce27b5c545169d204e18c88129ed30b9c7b3c539169d3d961738683005600945a785391e893d8e32d890a99c700ac0148f5e977f04d40058009000e22ee3e588e6900f20a45df4135916e039445d8135100e338c45788eb0016002400388f711ce0634004800700163d8445082e7070a0a243cc8027004a0b2c05e8319021d338e0058009000e240c00380090016239c7b08ce29ebf19dc3114ce38016002400388f7114223ac2a587991149201e0038009001604d447380e511d6201c45b48cf85123bf2403c009000e002c7b088a111760e141448799100e233c6718009000e002c7b088a11da21e2c3cc87770012001c00588251ebe1f1c4774f5f8bde17d44698af111ad3d5e18e88129e3b002c00480070aa615842ae88cb1e3a227a467ced109e2233a768c00b0012001c48141359176039445b8ed111663d5c09a88e29eaf22dc0728ed1116623ac7af87790f323d5c3d44f5d8afe1f727abc027001600240038029056e0c3c79ccf57118d3b4647582890016002400387850672201c76888f71e720a9c6bb800b0012001c28289029e731e143cc87a89da3201c475838505121e640058009000e2d5c671c5530ac23ce44654813804e00947684807804e009417082e505ce22bc47185611da10396072880710250f1615b83c50571204e003800900161f1447380e5116e204c47b87931ebe1de4671881d1eba0062671c8b70016002400380e5102623dc2c9802700521f3c4388f6311660adc187889f0b5e232c27b8ce29ec71f4402b80550f8a0a4c1b880070012002c47388b70f9e21c43e688db01ca204c47b85930b6616bc2da807d1196231c2bb8f0f115e06341f582751ed1204e00380090016164c2d78f631196227c787890281cb039445b800b0012001c4098f598f8a239a409c009000e002c7ac88a11eca204c46385770f9e21c27b2c2e705ca238c7b188ae90271f6c409880b073e0e8403e839711760024003800b1eb22284140805500b21f343e788db1ece23dc7b288af031a16440058009000e179c2718f69995200627b2c2811ec93d9e003800b00120e5c45d8f63113e3d9638f88c69ec70c7456548138012001c0058f591142204c40c881d11ce23dc00c87850f263d7c7aecbd10f4d3d660138029056e0ae47ac83c510153d660138029056e0f6415c4bd18c9200ac014865717a11ff63bf82e70f261eaa38fc0a91dc104d601380291eb903963e78055000e1f4409a88030ffa1f1438f83a100f201640c281771eb203942c885e70bca157c08284ed0e920fb27acc007001600243e787cd11b61f1447388030ffa015401580590052231c2c885e70bca154c2a888f7118613b43868743113a18842fa865511a61a9c589471f916e1c7c7ac4f5b8ef21e9a7abc54b113d1c7e005800700121c8c44e871f11b61c5402b802b00b200a43e286e50c423d5a7acc05700560164014807d0e261c747ac87c51eb53d86013802906c60ae27afc2e105ce36244594f5d86220ada7adc6e50c413d6603e871d11b60024390800b000e227445b8f5791a63d5c3ce85f50016002400387c50fa2239c45d878115053d5e0058009000e1f3c43884f11205311e3be8c46827b0f0409e83bc9eab15642984b4b8b3e2d2a7a9c1cb1ea309c41304f4f8a96240a7a6c1c907320b726e9c38b1ba62ae2077c179017a009c012853901de04444574f4b88f6231c2a388c29e931dfc3bb4f478e0a393279ec02500523cf27a2c4eb08f53d0e72e89069e8305e41df4f3f8efa226617588989e7b09f41004f3b8ae61f8279ccaad113d3cde2a98f3590622dd2799c79916353cc62f885f3106d3cbe02b802500523cb60fe820104a209fa795c31f0f793ca634288a29e4f1bc439d4e5d804e009472e4f159e2a0062792c5530f7d3c8e1a182a69e43156c78fc31f0f7d3c7646184091ddd3c6e2f387b10bc53c664188b2a9e2f234c78ac44b11393c4e0548f118f160a9a77dc4270bea3bea787c4ef1e1b14fc5554f0b8b2e2aaa784c55d16b13c1e3278f058bda2a2e2138a8a9cb7396c0d0819f01563c0e205840315453c06069810e9dff0ba477ec79f15593bee3768a8a9993068466446cb8d961b240304ef980ba016c3734ef78f36148a77ac67f08f53bce2138d3c9de310a42158a8886d70da41b580608767109c1d94eef89de14fc7464eed89d611e2775c3f5088d3ba61a182a49db306cc30e437d85963b641be88549dcf1824772c77305493b8e2f982850eed2a860cf8aa099a31e546aa87f50372334276ec78106921ae43ef444b8bda192c3ca86f1089618b2445c2ff05ad135e0198edc88971bc43ca87f30976112c01987f51dc6058432585ed0d621e0474f873910aa222c30384bb0932135a76ec84b1db9112e378864b0bda1ac43c087390896181a771c2491aa93b863c58339054d3b7e0b680e09dbb12ec76dc161150d3b66165824905993b5e0e6830903f9)))) (q (q (ReplayFast.packedGroup 6 0x9601380e511a6002c004800700ae23dc0128c450031009600480070016015c47b8f7f114600944658009000e002c02b88f701ca234c4638787004e3e0403e8054804b33440058009000e015c47b80e511a6231c3c38027005600942708475086a3d2a7c3c5970a413e1627187569f032e744754f7f80160024003805711ee3dee07288d3004e246a794c4b909b133460058009000e015c47b8c3f804e306632487ac917f210c01f405781ca234c4638787001600240038d891142015c47388230f7a15842ae8553187e227a02bc009000e002c6c488a1117e015c4168c190031015e45f88c70012001c0058d891142039446987871e3a0024003800b1b1222843e180571833039454888d29237196c3d648cb81ca234c02a8c331aa6235a013c00b0012001c013890280530394469800b0012001c412881911ce112c475402785c203944698055001600240038f7b11c63624450802911d6009c44f82ef11fe3df478b889d00321bc46684027805223ac7bd88e311963064170802691970024003800b05c2015407288d305b20b5c05e80d70372232c7be889d1f02355402bc68111bd00a6004800700160b847bd88e31b12228448d88bf05de22bc7be889d004e3dfc7c38f28804f015401380251f0a015c012802903ee07f43408f3c9f0f015416c80bd01ae232c27784271ded246e7bd88e318320154170839d05ae0b6440c80071efe07941f681671236038a7c2c2d50ac204527c1c8250f753e062778795005600940058009000e148c20e84271146157423b4f7f85c21eec45bc815116d3df602a802500523b5e3378ed69ef70b8407288d300aa015c01280291866235c7be81cd03ee07f412986490cd609fc7bd8abe9efb015407288d31866235c1708d529ef701543c7878d11ae23ac7a7c39d1aa5056e277852282b305640ad87f69e9732dc4654f3d84a609fa79cc3390fbd363e18180d71685338e06b855516e132de29e8b4480fb0eac1d6807c91b7152407b40e581ca238c33d88da983b1a745474bd186121eea46dc02b0052187a45bc8191e5d204e29e890281cb002c004800701ca227445b878f11421dfc46d88ff1026307400c8bd10f4930b60c285e2983b015418086771e79204e02a83010016002400385391026397479c48138a72232c2a28813115d236e0048007001622dc450877f01ca22743c7805505e21ea446d83071e9e227a46dc009000e002c45b88a10efe039444e878f05e21ea429c802b004a00a446d8ce30cee08043a88f4a91b70024003800b116e22843bf80e5113a0bc453f8018916f0154013802911570bec15b451d849214720c8c19303220a9228ec23f077903960158029196d01564558027001600240038029116e01544598f7b01ca14e461688f70f26236c46f8c1d11a60ae4671851d169e239a60ec00b0012001c61688f70ef622dc3c980e50a723dec3d44b79896a1362551c3ff1545236e0058009000e30b447b80e50a723dec5e887ac81df1e7c60e40e581ca1d8c45b879311c61e7446b879911d6231c0058009000e205c3dc8b791bf62bc43e686490032230c46988db08121a7c6c740e580aa22cc013802905720cbc45b80070012002c072828910ee03bc47387690fc2015445988b7000e002400580e5051221dc07788e7118e15dc438800b000e002445b82890fae21da077c02700520d6415c40e581de001c0058009116e039445f837710ee0dfc3e888ea81df03bc7bdc05511660b846c44f778efa240a7b6c7830a3f15dc3f040ef81de30b447140ef916e0b2c16480551166039445f802700520ae419783bf077a03bc28f87ac9ce313c42bb850c985b0154459802700520c5415b433f867e0a94111c223077922ee335863e81ff0a041718c2c80b312ec316405580aa3ddc7bd88eb000e002c0048f6d120e16bc45d88af1efe155445b80591efa39c43c988e3102e1f3c565859101fe17927bfc0e5117e22dc0058009000e0ddc3e888769efb22ec4578007001600247b689071ef623ac7a0c5af1ee939c645b828101ca22fc17180070012002c7bb88e7117622bc7b689071ce20d0c2aa8027004a3d027bdc0e5117e001c004800b1eee239c1a188bb115e3db44838555116e0a041718027004a1e641bf82cb017a3d027bbc7c511d63ddc2c980e5117e220445b4f7781ca22fc45b87c511d60dfc3cc828105c639c47bb4f798a8e1ea27bbc8bb115e001c00580091eda241c7bac5550a613dbe18f8aca9edb22ec45785151ede158418f8f6c9ee71a043dc4f419e8204427b8c577192138c61a183bc86831e2c1a08e308a3f098c0dc8025005219240fd44238b3e108c28f4f6f801600240038f6f11ed304e171837718253dbe463853d0f1622dc07288bf05c62d127a2c02b004a1a0c7a24f6d804e009400381150232059c0744f6b8cde1efa7b4c40300093d9e3fb85130b453d961a1878517e922ee46380a90f1622dc14080e5117e0b8c45d82a6977f19ec3dc48bb8016002400383430662239c09ac7cb10ed03960058009000e04d445d8bbf11c603941eb88d29eaf15743dc40e5977e238c07288af183315847ab4b3b905e19fc3e140e5916e0024003800b005204d45df88e31676228407288eb1eca235c17282810f320094014831b0cde07f40dc88310f86154c60c88ca9ecb112c46f831b1e2f) (q (ReplayFast.packedGroup 6 0x3a7267cc54b129e2b944b58cf90a962f4c4a7808f0116178c2a8891b128d2ffe4998fcf1f92152c5e9894f15ca25ac047808b17fe154467c85e297ff251c4998fcf1f923f342a58ae512d62ffc2a58b4e99f316bc67c4fcd8a962b947e6896a9f9f2f4c4a78ae512d61e0c047808b00da01ac037832f1f9e24cc2a5894f15ca25ac7e88b4f15ca0144027878d12de207c3e8836e9fa324cc17082f305ea0bb449b8943127606cc1e58d211a5d3f3e2f385a50a3e254a7e6ce9d19f333e44b74fcb866e1f7a7e4c93305c20bcc58089369f8b12dc25e8738998f1bbc6324ae595ca208c4b38811104e331a556c37f1559336e3c68cc094fb199453e4c2b92b63c3c627893a95cb023c0458cdb0bce16fc035806f15ca259c2a987c518552b963e28cdb011e022c2f385bf0a7201ac037896f0f1a1f242de85551266252c5728a78998f252c0458cdb011e3f242c985e30a7220ac4a1896f0f1a258c7e28cc7157d3f264b7878d12c630343e3895e9f8f023c04585e30b4a33f44a74fc598e6252a675c65d1999316e1758c5b05ea33aa7e1c65b10c93f0615b80971a5d3efe11283bc9f7b0bcc3d341e985be07a416c4fa19f422f4a7ddc06d00d601bc2bb85a912a53ee654b895a9f6f15045fe47b58d421ed27dac5770fb93ece34e89229f631e546324faf8d62181a5f7c78117dd3eb63c386591ef93eae2a985be9d3b253c2d78e9c9f4f19543d54cfd9f4233f27d1c08d0112073418381fe99fb33f44ad8515011a022c044806b1f46252c3be8cb705c2301c49981ff0232045c0e68fa69f53046408b8fa7812e03a27d2c69d0eb53e8e3248791157e252a67ec51519fa1894047808900de192432a8b27128d3e8629e894a964f11e4775847a849f0e4417c805b1f3e050c0a4832d07ca1f541278b2705653e7e17c82b49f3b09f43ac4f9b8d022f427ccc7950fe93e5e0a88bdb1f2b005405b4f8d856e0acc0a78f8c9f270acc7c8c35506ae01827c7c2b70566187430f814f095a3e3611c80609f17195c6f3424184823a2a7c4c66f16093e1e3ee87e10d660cf44244f8184be0ee403c872a9efb1a7c5f84f7b895e054c0304f618ae21f5c0b2814102613d2e2758669127610e42a88bcf1ec23dec7a5841917da12b47be8f811e3a16c42f181670a693e063878f7f8b5a13427bec7110c8a09443ad4f7b9ec224ec33484390aa213ac5e78f4b17ad3d8649d8669087215442758f4b08f239ac5d986430e223c742d8853501b6071c01a4f4b802e18f429786430e223a827a2c54715a53b4e769860c9e8719ac797c1cb0c7d30be3c086b7185d3c7649d800f001a004447d4f1790523c5613e87609a3727bc4ec8d1b13813b9627588330bd51aee026889b0d75227e499800f0022003444f4edb85020b8c1644ed38eca3b921b5c26710ad001e003836a9d43001c7504e5b800e3b4a596c00716591b2e00386ca9c83001c7204e2f800e38ba039c00700e501c60038070806f001c01b4075800e01d201cc007007137760038ddc8077001c01d4bb7800e2eda36ac0070da934de0038d36970f001c5c34d2f800e34ba5eec00717b92dbe0038b6e9617001c5854ac5800e2b12030c00700c12a6e0038a9a988f1dec72d8c469da3194c77d4ce9846209fa47bc145026121be32b81b3110504d6415830d1da20d8c09a800710de0acc1178d36826b3b4467483630fda1f1c3e282b311e607b459481b311ee220c3bd81349da3001c01c8037061a0b6c0038ed100e201cc6fdc7c51bf536261b183cd1b113b461b18e5d861a0f9a674c30d19d137ee3e583b899d3001c0388039006e01cc13e882906c61f2c67483e69b13052415a4ce98f8a0b6c1dc4cd1861a33a2622c4b71db504d600c85fd0cae1b7c5ad800711de1bbc55c8375007200dc17082dd11f60e1409a4c3f85c22d6a550c7170c8d23ae2d083830ff1238e20584031541190638286408977148c25d852091bf0c041c88d528553067c14282a891af0e74459c30105b922be33f8f5680ab15746fd40298ac23802012c0df05b1002e18480098d021f0a003c00b0012001c01488f7004a3b442a588af00aa14e429e8907060e3972014ced1004a14e402a800b0012001c7be8309113a22cc4518f450d0a006479780290f8522ce29c80550016002400385490a763d0c45740278d022b52012c055004a009c17d88b2916b1e4445a4027800e002c00480271205234e0b680e29197165c60648c78e86179a450c66b166903964118f56804f03944698789001600240038055004a0c2447b88a111ae073401380e511a61eb465b87a90c92195c32d89070f1a237c451843915ee23aa450c02501ca234c02a800b0012001c18488a0916f02f416f48a1986623da015c0df05bd009601288a111d600ac46388e30d0a22dc59448c7804a015445088eb073a232a450c0e511a622843c08025004e002c0048007118e0394469800b0012001c7be8f171e292e7622580189187157459d48a1804a009c07288d30016002400388e71ec222843c487c511d6230c7c188c7973a23da461c02b187e1a14471405784a20fb2015c02700160024003802b0c92015c3d688f680fb13dc7c34057804a002c00380091b12228441888c701ca234c3c48f1d0f7900ae01588e3004a002c00480071efa3c5c44e801900521eea015cf7b1185) (ReplayFast.packedGroup 6 0x2dee0278b7a9877003c7174c2b86860bbc6534c07833a0ff43114c0585f20e7416b4bff9a720b5a5fdc38516b922de45b852297f3004c0d68d2e97a71e141a18bc185c6321a096c12d08292e5e1a1851e968b1bb439c4b3d874e0b5a576c0d705fa0b6a56ec78b15b92b962ac847a92df19cc576496b833a2b424b3c313056d258e3c28f3892bf06cc4adc30d0565255e3bc87dc929f0dfc76d494b813e0aea4a3c1c505ad250e00980b8927f0ddc61d493b85020b3249bc78119bd24ce17a8ccc91db0e745f0480f8cae1dec5fc45bf8e1a2f02202cef51dd611e2133c09f01f5023e2f6862e811708040ff8197036d02261fc8444809f013c4a5407f8ef21e92037c78500db0d0c14082a680d7165c5fe404f809e01fc047808b00da01ac03784ef09e2253c5e989530aaa16942f1404f880a013c4a1826712de01fc572896b0f0616fc2b0855f12ce251c3c680888e0f1fdc046c15d0a410226046808900da01ac03787a5169e192432a865b05c2256c4ab8be9040224ec0d982e7112916fe202804f128601fc572896b0f06022c044806d00d601bc2df883112ce33f45e98fc712a615dc286809f06320462202c04f12862b944b5826712de01fc3c1808f011601b4035806f0a7216fc418883312ce258c67e8fa10a8e253c2f18fc7128e254c63f857709e230fc047808b0112046408b809f0a5a316428843738f060d1c029c5810fc1013e03f804f0abe251c29c826712de014c4b3878d15ca25ac3c18707197d01463c1857f080a1422027c26712de014c4b3878d15ca0eec03f808f011602240368051009e33f44a78bd30bc6164c40788810fee24ec1ba837b01ae0bf449f811106e6350c05c832d002636aa407c59319fa253c04580890232045c6368c6a80a7099c4b7807f011e022c035806f00a615842f1880f06fe0dec49d893f191a1f5c2de480f84ce25bc03f80eb0ac216fc4768799101e38fa476c08b00fe1584133896f00a6023c2f188a98b261fda43ac30b0f7d1c1e133896f0f1a2b944b5807f0f061c1c4a7853d0f4a2d443248fa312751c1e133896f0f1a2b944b5807f0f06023c044855518b63de43d389470c922e5a133c07f15ca25ac3c1808f0116099c40d881712c6259c43a8707101e22a42b98fbb11da178a1b5c2eb059d0996132836a9153099c03f8707101e21d440b8967103e250c40d896315ca25ac3c188a91f722d4449d8fa30ce2199466c894691db157c66089468e0f253c2aa8706915321d4572896b0f06314a43ac267102e259c29c853d0e0f023c045894f17a616bc2f1426780fe16fc74e85610abe259c4a3879104ce317c4b1437d8c3607bc310426790ea3a7403f85bf0abe251c29c8ae512d61e0c133837d12b6197c634895686fb099c03f85bf0abe251c1be870690eb2b944b5808f011615cc7dd85e68e0f0234047875d0d3a248c33b895686fb01fc2df855f128e3a7421382670c9215844b387910dd61c1c31642679d3a01fc2df856112ce1e442af8947011e02343af86eb0e1a1c1c4ad84270caa18b203fcb3d12662b944b58783011e022c03f85bf04ce25bc1be87910f361e7c4b3895b1276014c2ae85e7128e3eec277853f10e90df6133896f00fe24cc59e853f15ca25ac3c1837d12ce31cc5fd8b4486fb099c4b7807f167a13bc499853f15ca25ac3c1808f0116014c2f385931f762aac290893b017a0df243ac509180a102449b895705fe135e33087ba86fb328c4a18c91165e24dc49f83a71661099e03f8b3d011e0234045879704ce258c26b85e70b261fcc375875f0d020df226bc05306fb01fc2df8b3d0a2a15944b3826712c62b944b58797126614fc3c1808d011631cc5a287a512860b8432483ed1aca0dd4743426795ca25ac59e8797126614fc3c1826712ce1e943248c0684cf2cf43cb807f1266023c04580530bce164c31c8c2a80ff2cf427789330a7e2b944b5806d00d601bc407895f0b0215dc2bf895306fa259c40b8831105a25bc4a1896309ae24ec03f833719e901fe1bf82e901860b3c1de8aab0a4612ec3fa851d04ce1bc403f485185d20a0455644d786fa259c26b8c4f12b5135e572896b06fa259c40b896f105a258c59e880f0de2112c4ab8b3d011a0224184867b1b7207fc2ae81b9128e109c329863286fb2cf440789330a7e2b944b5878306fa0bd41768943127620cc4b18bff0f490df6572896b167a24cc29f8783168901fe03f88ed115221241be828b10a221d426b81c1059d329e05482a2994303042d0852099070c046a94bff811a022432486511941257e59e880f1266257c4b1882d10662ffa603cb450f4a301c328895a92bf01ac036806f12be254c572896b0f06329a4afcb3d101e24cc4af896f103e205c5ffcbff1285257e572896b167a203c499853f0f060234044895f106220cc4b38963112e255c5a287a5114a0b843248c8292bf24cc59e89430b2e203c4af8bff98e6259a4afcb3d101e20b44b187f7181a0dec4af87d5127d2cf6572896b011e022c036806b00de253c5e98bff12ce154c7d585e3102e20c441685930b4a25bc4a1896312a615dc67c89571ee224dc7e48661167a256a7e4c7bf05fe31aa5d8c3fd176133e6572896b1f5620b464b896297ff24cc572896b0f06152c5ff895719f20bd44a18fc912de1e343d28c330c92301c4ad4fc9903e))) (q (q (ReplayFast.packedGroup 6 0x28dc64b85770f9e28aa833c57717e509fe0ff81fd045e09fa831c2fb1e9941861169069039a191c2208fab05f64122499c151016d08b63c8893313c208b43e28a2520c21e443b187d1165e272a830c5a9143215dc5034933845a1e443c78a1d05f241242d98faa845b1e443c78a1d20d224cc11689e1073a41aa499d0690c9241844fa8fe1126610dc7d550618c92196c50d85bf85f640b2116c13301c600541169061098e16fc22150618f221e3c50e8933a0d241b2116c7910f1e2874834822d13ea24cc2df84d11cde3eaa2dfc7910f1e28743e889cb0ec610dc7d581d50f8a1f342df8a25143e288419b8dc892671e4411689f50f1e28748348933086e118c7f08faa92671e4411689f50f1e28748348e6f09be3eaa116c791026624cc4be41338f220bf4830813320c6419c06980d720d2412472d906f00ea074c31f86470c9210dc4fa822d140e151c3d6506fa0ce034c09982fd20c2418c8248e5b20d210f4836c1cd0c8d41ae40f880aa0d31c843918faaa0cf418c17e9050a0cb06d47c686209bdf37bc29b50638f1e1e4450e906105fa385c1d683ab113a16e482fc5551c3904ce830905f05fa033c05882db05b20eb404e813303ba0ada099c10f02821f3c09950618f1e1e343c88a2714960734576505f85fa1e3c3c687910fa2289c5258e1715da0e940ea8e4120bb035c2aa8532a0b71c2c82cc2730eb5415e18c818d0225415627787970eed3b0e37f8ec2a0a702d415a5051839a0b6a427c36106be018228ec3430a3a1e14152833f0382213c0d2462b86fe1e6431587f4a09f1e3c3c989b8a09b0bec7c6504ba09625dc1758972a0970bd417689ac967b261417a89e8845b0b848248b3d05ae0b6c3e6839d01c627841168acb144508b617082f11332069c0cd82b3045a0862824c3ab208f075416b504583060eb406981769c1318fc7048642a08729fc50e4fbf8422003a3a9c7530bc90d3e1a8834f00c10d763318bc286b70d741ad80609073165c7db42298f1a20e2113c2291f7d088e11382229ef71e043c2899c809f013c7bd4f8d809e3e327c9c04f1f253e3e0278f8e800f013c0034ea1809e3a8272dc04f1cb52cb60278b2c8d97013c3654e41809e3902007c04f001d0036027800c8023013c0084def809e37ba36ac04f0da934ee0278d3a9a6f013c69b4b87809e2e1a5eec04f17b92dbe0278b6e9617013c5854ac1809e2b02562c04f158901160278044956f013c55b4061809e018254dc04f15354106334870f207f10dc322503d94662cfc52f503b856e069c01b50398a82330a81bc77f05e229fa81ac7c50f9228d262ac5ef18a940ce11a81b6a063013c0fb8ae9008940be1838e169cc7013c0088e62a05b013c0d98f8e9983151c660502b94b20dfc4f54ba985d62ea2814c5e50bd2129c2764ba98ef22ea2813c82d16c93e460278f90a04b054c1b750238a5e14dc2ac80e0918f1d044634eeb809e0b6c3218eeb0c7d2c5e29c85510aaa27ec4c1865d05ea1eb254bc78f152d21de2a98b168ff31e543fc411d809e003c006801110ed002618d882f0011028e337863e812b212c41d80a3023a0252574c67115d1408606e82de9bcb06a46f2501f80ee01ec221801501c53ebe0b68faea03b17943a685e2a03705240c750198d42268280bc65f0c7d4056326899ea02710d429750118a96265a771c6831dc5403e176898ea01b13ac2f1486b90663e72427c84f10d5402e3c98aaea01306342f4500798da2662802c6830ec1400e1d0839f1129400613d83ee9fff165c3fd4ffd82ea179a7fdc5ef18013fe602787590eae09ec2748d3716161fb27fbc0db00e13fd634e84d30ead3fce0c185e8880b07cc2024ff1870a0a241684fef819a01c27f6c4ed0bc13fae22589a29fd3013c2e7818b170e1d727f3c1c917c13f960e381fc9fc7154c2974fe183aa18fa7efc3850ff53f762658b7a9fb7109c7ecc6f917053f5e29d8bfc9fab164c6064fd397fa267a7e8c57718a53f3e2138b829f9b157418d8b3a9deb3bd423c83f517ad3f263278b829f8f2fcc4d04fc393220a244c74fbb82e20eba7dcc9d50d62273a7d7c09b02613eb6327864b13fd3eae027800d1cb53e8e06880b902313e8649189fe926f17b449b4f7981aa14c27a6c1c905ad3d0e0dc808e9e73013c0078011001a239a778c4471ddf11dc23c84a508313bae0b88ab69dcf010c1004ee3808607fa770c25d18753b7e06f85309d3b26b466f89729877013c61d48978f02225a6d5c79519592ab61748aac99eb1e346d54cef8cc233d25f7c68917dd33261728cee98371aac66447278f2a306a392c72500f61c9a738c7811f5d39263c88b4e91c700844714e3f80663bc2717c2831dc1387e2a38fc2955b1e5c5564dab8efa3de238fc2830e3d33f63c48ee699f31e2c7774cf59cd6392246ac8d51c3d33c63c687f299431e5c6504cef8f3e33ba66fc2ef1ec9108e3cb84228d6b1e1435a4cd98f123b8a664c789199132fe3c08cf0994f17bc7d64ca38df23e62646c7111e852cfe3cb8b3e990f1e0c7384c7f8f2e01f2636c77d196d0aa63c482a8988b021c6224c6b86023d32044c4c7011131a604d8ede913b013c007800d0022227262dc6b11f953166027800f001a004447f4bc397862eda469c09b11a52ede027800d0022003c5db4c4f82e60b7a61fc1cd148d) (ReplayFast.packedGroup 6 0x352c3c685af138530c62dd8c3098331e343c9802b138630643e289c10f9e26d42bb89b0983300ac3c68793138630644db87c50f9a270465f89ba986316e461d4c198f2600ac827865f18320b84178902d131d30660158d4b209e1e343c989c30e1a197c31e843f176618fc7358c8d038e3c7447d85bb0fa2036c3e289ab0a62270460c898f0aaa26c438f89729833197c542c1b315851e460ea82df183214b40e8478f81ae0c0c16e402b80561e3c5428a0c8a570eac1d680108267072416e402b950a14ac3c881330056281a59cc307212d00ae0e6802b167241cc1d587232092320c31f81ef0cca066c3e882110f8a277c50a8a0b141e27241988c30967307340158c19075641d432383ab20ea39043908011120504ce0998997150b14ac3c88133150a26643c7899f1efa0b840e69099132a151c45d8b3913453df60e6802b20a241247be907320ea191a542c52b0f222a1417082f105e6428c0e690a711da2782853c1cd214a25dc06b82daa14b073447650a3950a0bcc178852b0f1e1e4450e89e713060e748174a858f1e14ac5428791143a429406b8983214e428a854c27103ed429e3e2852aa14b1e3c542852b0f2228742d785310aaa260c3e290a38fa2292438f89d0a1431c7c4c1509d83920b7a6f7c011087637ba6ccc33117e92a162958791150a42640e68671207e42743918907075a1c34510878f1b322f844f0909b213f1f14512509d839a2a14338863ea1371a84547503f8e4240fa84cc1cd15d12a16542879113ea151c0e6852b11762ce45105097875a424e06982dc91771c3445d4aa18d42258a542ca85154138be05489c51c5e27ba834c43f00753df606f906895430734295876b0ec600ac60c83ab20ea29f45508e410c86191c324866b0e420044451888311de3df400c4e41a11616e40064c1980560b7c8109069212a00da542c1cd0a5600ac83983ab205e1c8c31f86490f5a23ce2a5854712f100ae1d6802a8a571e343c78a4b0f22289c29588f301be2a140ea8e411ad230ea542c8f30f1a1e3c5258791144e035c4c68c19140a10e454290318a96285a60cc8f30f1a1e3c5258791144e035c4c680df026626a481889f105e2153454284411f56323459c8a58950b1e343c78a4b026626a481889f105e23062479c7910f1a289c29585310f1e292c299843f21260b7c0ba8441026626a481889f105e2425c54288f2a12f003c1d1825713b6386c0cd4a8586ea1dbc3b1800d0746276c19882a7150a0c92849c78d0f1e292c3c88a270a5614c40ea81d31d4114ae3c6878f14961e4451390930a5604cc4d4903113e20bc43b78763039a414416f8307131a425c4ed833117ea285a84bc4411a760e8c1d28bb6a12714e4099878d135240c44f882f10f1e292c0e68c1892370bc448d50858cca190a840cea10a6d40c63c6878f1496073481890850f1a1e3c5258791144e424c84c908120fe1c4432350818f1a1e3c52590850f22289c8408303131a0b843879041212e191284cc6470e1e1c44007509381be0e6c16f50858f1a1e3c5258791144e320c220839b07324212818c78d14b2285c8499030a12f28143248ccca0631e343c78a4b0f22289c84b80df039a0c046418ae907323bac5028e5b0cca110452090310c8d425e3c6878f2122292a849c78d0f1e292c3c89093144d425621f8646a1270374848c30120a1420616d82d701be0e6484084411f5542360e683010cd64232847c0dd0a6142367758c82a107199483bc1a9158540c606f9077194e294a116c2530eb904ce3c7878d0f2208b45138a4b026640c42968b7ca0631e343c7822d14962c5c3c6822d0f22289c0998175206216b45bd50318f1a08b4099903121061e3c3238a4aa10705d4267825f20ff003400888f2a06304cc3c6878f045a292c3c88a2703a62df458b852d0c8e133c0ba825f001d04ce3c6878f045a292c3c88a27026641fc8418441211a074c17d8b7d034e05c47d58253206142363c6822d0f22289c3c78a4b210610fc47980dd16f9420e83f878d0f1e08b45258791144e04cc4c6908313e20bd429b852f05aa14e460ccc190c85422e06e8536a10708b43c68791144e1e3c525907f05f20e6c8418a59072242241cc8133039a2df406e8eeb0c8e199483b84c914a6422c03a81a72062066c13b8218a1171e3452083fb07fa307a844c39b16f60be41cc8fab05b5421e2209085801e41d2841c53721030b548308646a0ff1e34116878f162e292a83bc71b0e323eaa830c70f0e223eaa116c22d075a41dc06f9060a0fb21b4426507b9036202a83cc6d50eb541de11683ad0f221e3c58b8a1ca0db1c3440e880a962f0bec6a9422d8f1e1e441168b1716fa287258bd06d07560e9c1168b8b02662df458b5075887e1104006803aa0e7074c0078721174d2c5e2d7878f1306279c4e8889d141a0bd42a58b170a6d41c60a5818ea0df0cdc7b64b1786ea2adc260878f0b5e1f1452485310f1e0cdc1de87ad162e098c3248a4510361d7a483c011001a003c483506d845a418617d82d892671c4c7704485890a134425283fa845b08b406e81330b5e418440d906b0fa2202c1d5839d05a6396c2718fc10f8a24cc15a823506de052c0a985e69267406c49985e6a0d71c543898e5a96f3115c5bc845aa0c31e3c8308a45045a04cc06e87c51492283417d8d2f0366)) (q (ReplayFast.packedGroup 6 0x118629b84610cca11128b4c3b500f633fc0398f61081e10448b4867309da3c6a8b4c3b500f619dc41a84ed0bcd459e50b89f1144e26a452e916585e231b28b1ca5f0f2a29228b0ca1514b6262c75789a6a2bf364c3d2515d93d2328c4f3515b942e26a44c68eaf14b9453e03d83ae9ef73dec8a7515993a6273c4eb8c1f13a9455e4e089a7144a4556664898aa2a7270c17389a8a2a329045138a051f9e292a8a7ca3f0f12269a5a7c02b169d453606e843b0075452e2309146a29319a4323914787ea110a8a2c9d712c6269289fca510df2292288bced114353aae342841699c3003400c4a718056445a0e9c7d703a5299e53389bf05c627b2533ca6714e115be4ef82eb136111be67d854713e9074e0e9912d22462fb489f816f0ade44bc235846f19c213442b7852f0f9e05bc1da83b90d061c9431b83cd05b6026c7b08eaa99c300440068ce1083144fe0e98bed227e15c28a1c5a7002145061419054a27f1f3c0ba83b5077244b42d3801116f63eac20b82db08d60f3289ec8290eb944ee3c3877d147944e63fb91379482294c52c8c1f14b9444e015911314b9364e0158a470f2a29721e7ca5d1b2626a21e6c3cf0799440e04c9102a2271e5c51150e59436434e77e89809d57026c07191030231074e12d825f00ee448c1ba87cf0f92191c0e990d307323aaa1e6c3cd0bd5435e50b8a051496244c5134eaba23e43441fe8649226e44b45f68571225e11ac75550d38f9e0ec4891825b04be191c3e490d1225a2fb41ba83fd0c920f5486b846b21a615c42f085e30f663d8404d82daa1af19241fe87c921a20f543e7912304b6097c323807717da0dd4897857121a7164c87243d58f921f3c6ce41d38f924344891825b04be191c3e78253225a0dd41fe864922721a1c235846f03a60e6488f910f07aa067443d81f690cb112c52a43d586ea444c1ea41d384b6097c32387c90f9e094c1ba86490762443c015886503a6164c86b90d290cb192417d81f7033a444c2978864a273448c12d825f0c8e01dc1ba864907fa1f3c3e4910f005643445f68683225e15c489bc593222d44d650a8cfb144944ce4fe91318a8e283a897c41708360054670512d88d2129420d512b8d06106a894cf610bc5449e67d8a0ea24b017402f836ea24711841fa8416a1af1fdc86b512193ca0d0c4ce511fa22a270c3ce8a4aa23b44743bc8785134914a62948442a23b296c3bf89a6a237280c5288a49144a03c452b50e58b4a43926c9c02b148229646c989c2a21b361c8868a3ea23300ac3cc89be83a31f5c0e8420f841e066a88bc7f71b394436528869f14ad442e82587a69b3b367452f48658c9221920e9c8350bc107460e9910b0cfa0742883c7790f06284a0e8c1d32216118400b83fd08322fb4884805d220e004c09885710fa64434007825f06ea1f2434281d0a22b1e543cc89b883a3003c0e8819d0c92444e2d288659a064344432511190661d7285cd0b9142d443e86f8a5c90cb18346a48a0b14362904432853d21bd443600981310b5215c2868d0d1147e1e1c50a4ab5947e295c55a8a50a217005c20b84150c2e1284883d107221305d40b78570a20f003c5bd8257033544161d683ab001d440e0a18130a20300ac3d250ff85062322875c99f13322684768899483a7005c87581d3090e19f420a43d58bc20f542f150fd822a045c0a480b8a1f740dc4cc50ed805643b451150e9942213bc51041d38fae43ac03c807b0f9e0ee487485a703a543e642790f785f20aca87ac9cb09de272210cc017082a071410c41d383a601e400b80130fa615c4392813100ba1054230846909a143ce23584610a5d074e30b807b002e1f4c33181d3082a08660cd805f043143a63eb90eb002e19d420a8079002643a2878c41521df11ac23485e2a1db00ac3cd8a46a1d71f5c03c8bed0026005c20c90e980ba04c42d38570a1cf28e450d8a3713f2109c39350d79ef636726a4d0d71a92289a872cd490fed438e3d290e18ef21dec51f4c558f02315286fca4f1946291a432c7f521be219472fce5f149d437e51c86f9146d436e50190db14ad437618a82b29fb329645228a4d1476288486c8d491fb1436e5128a511da229223f2ca21148a1f9486cca45084e27fa6a4c7951a911fe637c87f89a07340c51c85f5146d435e3cd8d48a1ab0acc15c8313016d434e52b8a5b14a2307c51f50d18f021e0c50550cfa19e1e7c3ce8a1ca19f26cc3cd89b8a19b109c64550cb88d211ac2f050c9805626fc3cf8a22a18f119c862c4a50829430e55882c8973b2e7444150c182da026c0744ff18f323fc285fca490aee28aa85ec05d00be0dc285dc833201142e629e85a5144d42de0d9830d05753e9e01582f31f4d42d62d885ad20ff003c83f4eb990663ae2859c4a5095617aa858c271215f0e641f64c1184fa19ac0ff47938f0e181a3c6c77b182100ae01587930f1942b633b8756a157314c28484f11431414e030884f20a5429e0d38fe4a14712942764bc789d62f1a60cc67720591e364d88c19137a1e344e18763214627043e687cf1376419c4da50a38f1a1f144e15097838e4212839c6650c791ed62bb87b4a09f06bc15d4f7d8a5e14c422080d51f5539063e289c09bfb199431f4d4b823e37f260cc7930056352c3c689c3209e30644d68e4120da2f341d08f1d0cd62eca720c7930056) (ReplayFast.packedGroup 6 0x448c5f6912d221a450c1fe86492196178c29784d10ae244a441a818507c60f7c0988faf0132063463582b5079e466c86f83cf22be45e45058a11089628328e0c4c919fd46fe520877b14b946f64e2837f135546ee0c28ee4a37316ac86551b7a2060ae28daca2514922ff450151b386ee27027e1cd0b1f85073e16c82d7006e073c7d551b1870a26c28d7c97d0a8225e28d6c71104ea44428a4c9d71b1626fa72dd149001a396c61d82dea2931c440ea9148a35727641c289c09bcf379c8cd51a9a28636728d3c683082d46964e7837b13c9468e2b88faf03d146864ec837b13dd467e37c8c64a21f275c4f6837b221d46764e9837b13d1466e4eb89bf070a443a8ccc2750eb904c60068130a32f2f5c2f05195941633ec50d519186ee279204dc7d70135463e52289ff144226f48748ef3130d462e3fa9189a3121bc43778a42a313291437c8a4c84af095c129823aa2ff1e9c8bdc9b705ce267271ace3514352dd65278a5517e6296a538c1711f55026e3e9809a8b8b20645ba410393ae35dc4d2409b94e219ec8c58a7122fe103c081809b0c2e12ac8c791910b0e00540ba857306ea19248ca917b23120ec41dc830d109e094c2e185c507dd46560ba85a70b8617041168010a31315cc8c39188a3231694081518f8cca29c28c6c58900c1462e2d48102878b28542778a24820729c404d917f002a0fdc1fa840f232219ec08142d3941e462c50b41038f921f3c30b84ab0ae60dd432483c50cca45ec297853705a605c41d8916901c20ee45bd81030632094c0fb517b9b260f34887917b231e3f1e6bb8fc713450b4e3e787250f920f3429785370a7205c416982d501ae174c022915f09a207dc1298e62878b15cc8c3918d078a0ec28c6d193231a338c29b82d31a5d46368899195142a280c512918d14b546568838c0aa3270ae415982fd016d464633b8a70878b0f1442780b7061e0aca8b0c3cd0fc245828bdc9c9138e45ec29d89caa313364c88790f1231202dc17e82b31816463e50a8a03144a463629d8abea317328c5065189856e0b846c987a6a30f05440a982b8a2d301e48b4518597e6274a8c1c9cb018625d28c0c84f216d45fe538809b17b719f45ed517d8efe1df44cb517b957e27228bcc54b0a7a25f2804c81f201145de50a8a2519f6296a8aad155134d349e1448d2694e31f4c538517582e205bc04e8070a2e30ce419b89929ce317b4738516f939e2cbc4f2516d8956106a116c25f045945a603d83b8a287438451e878114b5345651e8a4f17de296a538c09b0b0e29c255ac27b227929c604d84ab08362f5c89683fd0f9e34540ba914321a215cc3248ab50b2643441ba864922d229c452d516984a6097c86885730b861d7488d4d1587fa026c2559123083611ac86885730c92345455ac67f0cda340c55a4d158a5e15cc8b48a3f142a289452d84ef0a7a34528b4d0d10d06446a8a5cc6d143d2ad655a911ba21a1f7286fc607147d026e3e9809a90cb28f452e8a5b10ca291a7dbc9b705da260204dc7d7013514760c8851c81371f2404d4cd193ae293c8b78a5a923f2edc52e91530f4d074e5298a0514b2292c0788a268137074c33d809a879b074450a878b134d07463c28783132d04ae4ed8a5f1352041673e896281371f3c48f8bb70136074c1ba8649020a164c095911d0cca169433e910f0fee437c3d2412b83a2074c04d87cf123e04ac1dc861719a211ac2348413109e0f341594cd184a6096c30b830d19a20acc022884f082201cc05883c498d313bc7db410582560ee403d8cff04a6096c30b83750c9215c488183c5223a199433b911b0c2e19f45c985370a5e31a4082810303ed2ede015911914b9247e0e9867b01360e643e7812b03a20dd4324891f0b4a444c8a5911d22da2edc88787a50b4e204e008800d1026241a5dbc5a70e562eda8a5c5a7211101fe015807e923f026c1cc87cf0256074c30b83750c92452c88e891f0cca45a488dc67d221e446c887911322e211bc8b9c9f30a82281a8b4c6751066361425284e3002210528a6c5410a7a27ca86fd0df142d395672a89a8923f074c30b812b013607448a583990f9e19948b690f30c9245a48a68539123d128625083f70829247e88e8ce322e2292452d8a57134e262c179891ea2e3364c3d29170a29b14c48a6852ea2e3275c527916f94aa2a844d2516d8cee074a8b5cfaf0ae145a67d59167972614da8a5d0f905f2128415b91030ae1026e3e4809a864b275c4d282830649026e0e9867b0135437e502853b144d026e04d85930f9e0dd486f914b22261fdc8b3514b8b4a026a884c02b0f4d437e3e7809b03a204ac1da825b04be01ec1d881d30c2e0dd432485a52296444c32390df05fa0adc0588073081e443c71590f18efa1de450a4e2b8b261e9485c846f1c56272286fc12b076a097c12d807b2296191c88983b10b26185c1ba8649115a0b8486f89d913de22c452f50dfa2263d6c88748ad9f820b6a04dc12b0f92026a00dc01b115939f652986a114b11ece5078a0713e628347688a1088c327844ee89e71da227aa095c07919fe442204dc7cf0762074c30b81d106ea0ed403d825f04b633fc2b8910322d2005404d812b05b611848a5864721be39f43db87b3094a178286fc2e10c2e192486f82b905fa44940c790f0a1bf352488e91670f4e437a734c2831cd1))))) (q (q (q (ReplayFast.packedGroup 6 0x302c8c382b9021202da851c32f22c13d868fd89d69e3700ac523879d137d396e2ec83ea9c57268464889e89bcf46cc4ec4ddf8d4e2792644c03b006e14d260fc79b191123de8868d030c0d15b668489970f0e2672235c9fb0a8e28321fbd13b2272284a0e9c56d017702ec00a83f703a61f242358f611e3619ec896446b8f9e11ac3e981d30b26169433d868521a244341fe86490cde435c68188f69757133c3954a9d8b4e16ac008446188c227a247bc60721cd16de13a83ea88d71a040e9446987aa27d42a4897c87ab14ec29f897883a702ec04d83d508d200541fb8f6121de0fdc2b887c90fa61f5c00a8f6107fa074c897807908d614e485185e288d719245d5910d2286438c89441d387ee1f4c3eb801507ea185c20886650f9241f43e785711ec2192423580791bce13b42db81e90bc6074c8cd85391bbd11ae6c9907d0c9223dc881846b153a47c42974a9d9b2641f432481d3183e20d48878a9d0bc9307e3248c1f2182466c6ef853920ae477260fc30123ae2f8243dc27d06020f92235c8f7236d11a605d801507ee0f547b0875308d60f5405d801507ee3d8433b87d30fae0fd460f8de70b6e19ac3a985390f921f3c1fe8649235221ec89684688ea71d4c2f14c1f8ae21f5c897487ba226450c32487a5221d0f563e487d70176026c1ea887a975744348a1876b0056181c51e487b9756450c2c985a70b4a16ac32483fd0fa61f3c889922d183e21ec0f44bab881e164c2d28665175531a650984ef14452eae3e791130fa60f3c0e943d58d061f3c2d291130b56169c3eb87d30cee450c2c9809b07fa19245d583d518d2396c715914898d3444c634910e975702ec2d385ab00221f3c2d291130cee164c3248275225a46b488886eb175645428c8d191139d086610c87f2a45b293c51e8a550d3e44a2914ca1119f628827edc9bf06fe27b2634d22918d23f6c915c46f21c53f6e50389f31fb62832634ca3713f2286c6348a0aa45327f45078a43143e44cc62e52278a822782912c4c3099e1d72911ccfb142d48864dd8a1f1e1e26125d5cbab2221466638a881d2331487e4dd837f13d1487681589bc9b0b20cc6c2521b93ce0dfc4dc521981e227ca90bc53d152d48563758b82a427279435389e882130ae408482b2a423297c3c18a16841f083c007520f93f6150450e40bb8fae02ea5cec07300ea01c45ce520d8896273a1eac7d31482297c3c083d49fb3112c7ec4eab870a3bf205dc0bb240e3aaa905c6f10c6548263788ba0a40f19ec05d516ba2d614c2902c5611e69480e4e389d113aa272c76889d2a4031f848b891ff932232444e251fd939233ec4e54bdb93be33ec4f04131a2e2476c4c840bb81762f6c09851fb965e27b28fcc0d31f5547de3f087dd1a461a844ea8b2f13d502ee3e480baa3eb31944f651e78de231928e7c8b11c761fca8d7cc65132502ee0988677017545e62c985e49d8b46bc762854513e9437e4e3837b13b9367e2fa8c4284331fdc10c919c94d730ec7d582dc84331be473e40bb81761f4c3e78131043229ac33e86170c9241f4250841500ba367c5db85a50ae2440c7d78531239e47c26cfc4a500ba128441a85a50ae217842aa90de94d729ac33e8bb70c9241f420a84a50cca074c8cd8ddf0a7245e40c685e30b26367c8fa89d294d719f4324866503a6466c5db907d082a449453587a6a38f164c6a742198fa61f3c09886170136471c33e84a1082a12948f383011a4247b47368218a3cf01742d28ce321be15c28e3c7cf0fa604c404d91e70cca471a8f8c5390f4a334243dcfab039221ea8e3c4a1082a01740e9918922261fcc8d1c593234546e60e482e105b921ee43d82d6a03340644d140bb826219dc05d4e459c8a276a234c83308d139f64e8837b13cd02ee3e987cf0262026c05d4de782e6471a616c9db14be27c473e8fca817701e467f907d0176199433e8415094a46e403c84450c9216ac61685710a7205b429b8de703a7074c52e51c782da15c2723ce47142d46e641a84698b5647c42b8412fa38e1fca05dc0770c2e46e42348415043201740388d2d025e036404e8b19017511a62358469185946e603c8cff00ee185c8dc821900e204bc2d58570a3eb30344ea51b9906a46e28f9ca5d0ef2297a8f8c1650bcd47be54a89be9f7f3efc0cd51ed806e00e445951eb93520bc44f84e3b9c7627aa8f4c2fb0565479e33e8130a3cb16942974c2d8b5630b28f1ca1d1556260a8f0caab1309477e4ff8987137a436469e42258e7e089439c51dda2f2288c509853f131145e68bc8a070a8a25ea8edc343138947663d28a5a8e67051439951d783ca0f925a6c02b1699441e4d78bfd137141f688390f114b504c63e48130834741f40d151d593d60ddc4de5137a26e26c28e9c289137d47463c482a6a2b3025c01b51398ef6282a89bc37713bd307e88991372272307c1c29158983f26dc4dd89bf183e26f2098c7d30261473e18682b6a39b0b9c1798972a397273c54a89b6a393362c4de51c7a38a1bc44de8d8b13a947164e88d8b13712e760068f39113a003c5ce907ea387070c0cd51a793aa35dc4d1515f8d62258a098d1a717ae04c2894ca3d1b1a293a86fc8350bce05940c74417936e112c4de43e3889627aa098c7cf082e19c46c9841900ba0ff40988593226e0f3e8c487f2826319c43928d0308d6) (q (ReplayFast.packedGroup 6 0x279c178899e81371f2404d41d38abe0c4c05a81891af1026e0e987a5013621948a18d930c921e9c34389a9123e0bcc4c68ce32446289a343cd930f4a026c43281d30c92438c343903113191a1e6c987a501361a1c8a1886503a619248718aaf0f4e42e4170853914b2290452f86b1031a1f747de8573035e178c2729052955f19243d389f1155e0bd44e1898d142e338c29e8a269f7b1f7c19782b283a7074c04d8d930f4a1a1c8a18865232a3ef450d8649248145868eb8a0a9f7b19248b0899d22fe3ef44c0517f99c645fa8ebc54b1301458618685510b4a28dc51d86f107762ae41ba87d7239614bc69084350862251c8b041d3a3ae364c04d87a510ca19240e9864921c628342a5898319c626e49238a950fae27428ebc7a5013621946c9864923ae438c89a92291316152c50a522994ae1bc467189c1152a1f5c4ec50a9838642a28ebc7a5247e112c04d88651b26192487192290a96261c67192470fae475a923c7d3231147661738c16a32b1e9404d88651b2619248ec85a503a646546c99247247d490e1788970a3b31e9404d88651b2647645228a37149228344f38a7b112e0bd4175853d130626e46718a1ca3b31e9441a809b10ca450c3438d930c921f5c8ec8a3f13ca273c59792410ae6490c50d524994ae27bc8f389d8a3b31e9491f809b10ca364c32491d9248f33ec91e52458292052c15a51d98f4a48fc3eb809b10ca364c32490e30a964762921c5510bc2118c29751d981361e944328d932486338c3e991d8a48725d44bb91e7130d490667d8a0aa47f28442258a14a47b28842258a24a47720a43f683ef030e2dba3d2c7c901361e9452e8d930c92438c3418a050a8e285a0b5c17502d548e61bd87fa9fd309d43858fe8a46f06745675235869e0e4c1f55233802602da918c30d035e07da8f6cc6513c91e963e487a49d7f25242048ebe9d8f0c044a38d2123d932b619882f1077930064e5828313311e966c987a50fa632b43e987a50d06026c3248d931d8e364c9198d03246227ec5218a0d0d4e3002919d13f0fe548c63f986f92266438a742ce85132148be0438081129a109c22c4c2f985e1dc4028522d84fa0c34419884f07cd1e9604d86830c921e9450087d31426293c51e8a5b245710245f751fb8e06023c12487f4a2e7268419c89d296f31ae419d87de832306440df47a581361f4c2c986831b2619245bc91430f4a45cc76591fb19c64524557918793ba43be2a389de96f32de42c991431b26461c13c805f0b26450c6c987a522e614e41be8ecb1c3a4524557838522ba20cc427920696f3364c2c9914321de461a446c845111a00fc5bc51878f4a45cc29c8ecb1c3a461a877c1af21dd252e0ce894aa43320cc5ca5207863206341f751f393a22cbc4f351a982a201828b9d22b22e61e92656ca47195a293a8d1c3a50746398a8cdc083010a0f0225ac4b50c5938165b08e050fed0d1635c83450fbd073e17c84350862422469081cea23b00cc018863080a70d2c029510388161adc303506598ca273a660c833196306345e343cf86a61fb20b2c1650282063a084c4eb0aa2178204dc7d30fae1f2404d8a5f23e6294c33b8a59025606cc6e48c2d065e256a04dc7c902121f4c33b87d70136334465881b30c42466c17d91e911564634826906506c2013c25185711f5e440c1cd81e882131f243eb87d30136364c32481090cee19f488e830d0366419431082b705661b94027814f094633043eb87d322720f3c1ba91a2998346246c9907d2352330288ec67d0cee1f246c98649223a461c3e4911d0fa61e948998ecb19c6483c2378a07243248a2765c8f31d9625ea8fed08905b1419602f9064a3f720cc29c90a30bca17840c584e900c10df64e38547139104263e487d70fa6026c6c9837d0cee46240d9862102124636826912523d10df63e487d70fa6364c324911d0cee19f48c49187231a0df434e8c651326258c4f7437d8cee026c310837d03be0b5c1ba9138a3e3272463289dea35f46bc4c851d9a31204228ebc9d5152a26f2084cd51021146de2c0857f109146ce0678036a24f449c50f51ad816a0aea8d4c7a5152a4522660c9d5138e33044e4518d938e27444ea89d3132203c44e587a705e6338c4ba51878f4a1e9c8c0854722ed46064ca82e7135d45de4cb82e71361458603888ff00e60be453544579082223c22b449986720a0c191445788ae116424c84d8a2a316843fd5149935e184e2a389b08137184c04d5139a3122ae2658c5931b2629546588a5c9fb73f6c52e512b8296179a894ca03084e2892887c7130eb943ce389880aa1df1e9c02f82e11f25435e21883fa87bf17841ef85e29cc7003473150a38b0a4632605c5552175106e1c985b68177328c527409b8176161c04d41d3941a33ec50e409b817612ac04d841b0d0a026c86880bb0956106c0e985730c921f3c3e990f31b26302c432910d0fba44d2605c0bb0956026c8954b7593da0d0c4d2409b8cf602ec2c3809a8c2f36d4722410993a6276c4e889c5182a26aa04dc7d7240e103c1fa80150c2e074c05d84ab0ae6026c324907d0f9e1f4c6c9867702122dd48bb858923fa2cbc0308bdb04ee1e948ee818d0632302c1f245d79a5a29aa084cd930a5e042425585730b12175c2ea855500c23e5c13b918121460faa084c5391b2641f48ec85732402) (ReplayFast.packedGroup 6 0x126c4188db5146e367415689f91476194c7944db58d8a34ac6f08a0d093636d44fd840915263a54706c8310ac2383274aca1d141a20c4549898319f22c744cf4de1893620c454982ad093620c436290d1152637847d68e950f860c748c78f298f9e3ca274ad0cf0bda15849424de1893636d64188a931bc136764188de089371b146ce8a371476286c3cd90d30aba27e43298db5136e126c40b8e949b6b15844c089e5139e0a248c882e91b69434e51b879b0d8a434c40b8a4124fe47b2869ca930f860c2417089cf136e0a248c8831f21a536763628d9d1a5727449068d2a9deb205c3dc4d9d8d8a43449468ef50d8a43947d6849b102e1f4c6ce449b8d8a4344549926f0f9e126a937c2ff0f7543962f68ef50d8a43448679291102e49cc872926ea5233bd436290d115264a44949c561251d4a4686785ed250b463c22587cf25094a3e18f87c29deb1b148688ef5251b291462d89e6a5170cdc944c2831d513bd62ae8a931dea48fe18487bea1cb43a42258e469deb1b148688ef51442316c4f04ef5a19e17b42ae8ef521a22a4c58290e4a4572a4c3dc50e589de49a277ac6c521a227245058a1118b6277a362d22b063620b45498aeb24560c2491586c521ea26ac18f89cb13a22a4c4ba8ef3138e15743e784048d8b48ac17086c513ce26e450e837705123bf418f89828d8b48ac36289e5136e0ddc144831f05c243926dac56121a51b16868922b25124a2c362831f13660a244f08337251a25f2362d289063e1b12085c82d09d62f1c2f0810b1de91b162f690cf05c220b45498ce7080a0f546da923e880b20b427585e90bc20534851818f00f201dc20287610ebe1b14397528ba19e43449159289105a2a4c29c855d0ac248fc94589e113660cdc144928d9d520c544cc528ba1a220b429c855d0ac248fc2f682e10f9e36d69428db525160c547e1528b9dfa050c4d75289863627244168a930f72154c2b08309226d4a1e41687c30ac2157402292869b8f09f40ff8201032e40cc0db83ef046e371a943c27d03fe08040cb81d704ba096c3af85dd07d94a167238a83138549d62048cf8a4572a4c9154eff86ee3bfa938c98f12e23a044cc525785c60b944bb523f92f2050c4be522b905a1eea89bc9df12f644dc4d88a071dff0a2477f4fb993a227244e789c71f72248a7fac6b11ba13f3e91f8a0a9d030a24556414581320ad415b91250289050e2f684090c9e3f3c74086070dd63fd204cc099028602da8e5c28319bd445e62b8974894f12bc25387609f433e845224a938f922a4a86cc9f30f1626527ecc23705653f268c48c649527026c33d809b152629243e98a43141a192451b8685245627ea7bdcfcb13cd3bde7d5800d21f92a4e04d867b152535fe6bf83751bff37fc77b4a938f9e3dec88f809b0d0a495c7ec8fe30fa610745498a3f2396280a549d11f24da3f244db8a4124fe2a4a7e4d0d9089649847e48a04a1b329644ff91891f913f6604d868524ae19243e990d89ef7026c3428fd91ef6495c32487d3221a43647f18553083a2bcc88b8a3f1406458c8e5d2811f91445e471926ca1b349f46cecd491b3a462486c8a391476445c4fc50d9a47a112c4ff90d91f913ca67948a4124fe472a794c5ed24e1126e6a4849b24e63a5693a8a40893735245108a5911ba25845088a3b13fe14ec2f684090c0e480474086b90936160474a8f28a50715745794fa194223e8451d4d9d9b3a2902940ca570de2297a93fca3b0de2290293eca57147e280c52f8a250de23c1293dc4af0dd149e650b8a2718ae263293bd1cb148149868c486ed14a533860078ce09fb3026c33d925701363f643e7926114be458c52b8a3f0de21a145018fc9083a3f8a930cfd90f9e026c28a925724da498451d8a410f2a1bc463289e517b23cd2930cfd924ae026c324926d0d0a1f4c930911f1e6e49cc4f58a4d233e2962930d27324c22962873c40914093f667ec8a250f9e28fc92b8a570136192452f86f11e0a1a145014fd9813619243e987cf1fb2290434290e69fb31f4c92b809b0c921a147ec8d9da1a2285c50284091b3949d637891eda3da273a939c44b142e245c50252718d62112c50b8bf1140949be54189bca4db48344ed526b9f9627c2906d20d13a949862259261149949a67e18776a4cf158457c52658a76150c4bd494b88122b3c4a5850ea46f48dc1595263832e00e2930cc39194606e41ba888aa36346c44e4525f944e1be450f525d8ae6315a92dc9fd0df2281292cca0f0df2285a92bc68101352ace117823507d5025614485ed09de181c20584030c5a18bc2fb842b037a2acc04a8a86a4ab0e7c1d08e62a4a743b4928cc431445493e2648490a49b06cc455524b93d20bac4dd524798da27828a7c079229d49068038996828b08d40a28060a45f19248844a6180562982914c9c9244731b44e551d7835e47a28d3c4cd09920fec03a519580f201dc39451858c92440261ac5f518693f1e7e39185234d2f6e0158bdaa2ff29ac06981e8a2df27945d489b6a28705a40b88116a26b45bc3ee87e11f721ac419b89eaa24f09dc1f250b9805644d204dc7cf0135414e50a853d144940c64ac922f12893ef6015912699c728345038fcf13e50ebe03c807b0e260ebc4054aaf8316179a48fc31907d9238e8b887de8f4f034401b47a58bda2b3447186068d0f))) (q (q (ReplayFast.packedGroup 6 0x16ac2d385a90b264a446da83cd1a924a6c46e8e05252e19ec50d4e0590623524706831b0f86172c2ae8045253e241c13883ed16f607fa46ecd7700a6258c76e857f0d62248446e89611c0a296294dc293252236d41e682831a924a7494d8c43144e286c7308d8b13654a6e340929aa53f0a0c621529b8bfa0a4c7e680451b8d36d650b8a0710624a6c7e7867b055a36d294dca072536282c73086731b6b38346da529b9f9a4a6c94ec6811c194a6e2fe80450d02371e18d8dc700114a4614983cd1a924a4494b8a271162278294cc9f11d52263294bc4ef050635243bb4bbd905a19fc2758bbca52b27947548980a49309cc924529193be22c450b528d8c722752945c91313f12cee18e85631675228e0068011001e228a942c2ef12e549f618f8d74a4d71bb4507526186623aa2928c681252549263408758980f09dc0d88ee685571e2c0548cf9180e0aaa918c55f03061792915c41300c140ae07f8a47205617d43e98a4e896f12f425b873ca41b160428647c18abe13ac3e0502b81fe284c3c590ed2056275a734c3791cd12e3e2738b8ea3db02ac28640958f0e0252623c53d188d3e1e7448f86a2ff418c8bf51718d7e42b2237c02b08dd1e461d587909f4f1dfc7d350c38e6245c2127c357049d031e3cd82cb018e031486140958f3e0252782c6591e09311e0118c468f4b1e243d24f4980563d220a1c7870285371e4198dc69e8b00ac7a251e78f2e18e28f1c795249145fe189917e9eb700ac7ad4b4b8f2e2d2a885c02b221511be2378abe8f231c8c3c84ed38f123b4a7c5c77b1f1521463cf885094f300ac53c4c5f8056317a754c78b1d513fa62e88fe896f31e045bc43458f020d12881c7812205014e3c28052a1c700ac8715083802e420a7d3c54d1f4d47663c18fb49ff320cc7fc5039805640e244bc02b112d387e0158e1e91d71e5c4754c6f805631ba8c8c02b23b1463e13b9230a2e318949304ab58db22ad2822c5b520893abe0158eaea1630c04858478d8c9a1e32710c5551c41445e2d7905e99f700ac67d4e0b8f32382a639c02b18e5229601588a4a1cb00ac56947ab80561eaa3d4c02b0f512afe0158abe94f700ac53d46178642185a73fc3bb1cfd3f9e1cc8fe694cf0a4c53350d385f22f12762c7a11d8914a62658528a16b16bc85a404f8472013a773c3191dcd426e0418085078540ae14192509f93478c4dc4fb1944e276c4c689f11bc33bfc4e140ff8f9203fa549c9cb222e2642082c3311d5103fe54980ff0aa61efc18a80ff1526154c3df830901fe154c54987b9105a2c8c3e787d3223e04146f08a48820b04147d889c51322275484d89d29f63462488f8d50820b26a408289da9f1f06b40d9820103fa09c40eb4f5793a6276c4e889ab06fe328a794c83116393c4e0d991e8835b06b47c74e138956186a085c831055903fe07f83d7021536d650b8997136246c4664897a976326a467c898c96670e1466440ff952603fc4ec8a49142a28944f7879b09de2ccc3e78a5f17624a046324bb1944a29244168db524de2e245018bb113812cce07f8a25166629243cd87cf1bc3492452f4b33905a03fc4d383cd142a2a4c4f789d906624a24949898a81ff042c59980fe978315745aa4b3395262c0e0d983151f1d03fe0858a93079a03fc43a8f13160625d44e489c513220bbc1a180a90a7e2ccc70982a296070f343e78d49152603fc43a8f131bc22c0c4f389eb06121efc2ae89dd084e194c64587d313d12c0e3e78de10fa62c0a43ac56110e92c0e6a483cd1f9230b207fcde10f9e35241e6810b1f863ca407f89d121ea27144ed8991135618ae1bf862a81ff352407f89f11c76354207fcd49152603fc5818a2123ce289a07fd1711f8628344cf89b925160b8c4c180ff0ac20c7c05e8bc1054e067404f861d022606243654b039a922c0c4d191e713512c0e5498d491f863d5c2778b0320560dec7d889730c571ddc3158edaa05726347d8c5611e3d3d5e50b91e714213ca67e187cf1a920f3479489d121ea34944e94f299bc21f3c79489ad13e238ec54a4f299bc21f3c6a483cd1e523f245254f299e5249846328c2c9e5329644de902b194629326f0c3cd105a3e6c6f04f13940e272c4f08999251625f26f0ca930f9e35244168fc31e2637844e88a0d13ce267c8b88ea92526260a789cfc3140e272c4f0899922e23aa4949897c9d2b0b947894e7fa4ae0ba44b84de19f8620b43dd87b905c215843e98de1138a277c4bb899322e23c4a6f0cfc31bc2276c4c889ab10a225d26f0d1711bc239fc4c78ea912e539fe2778eff1a4a26126f0c997136225ec06180fe9b6b20b47ab4d2b845e1d825d8cef3131525ae4b58ac2960733e45d8896292d706745e046c592d62b0a24dc31f1cfd101640a8d188217126c08587cf1fc610742a98a3f14922a4c56a8a5f19ae295a085c49b147e285452490d11526289408588310f9e3674501864f028649f2085c49b142a2894524879b21a22a4c3e78a5f2492289451f8a49105a042c50181438a761e6c0a1410b905a15743e1810b0809126e549849b16461f3c3628d2b160628dc4f28a4124fe3ec2581c6c521a24a3424d85530a6202f436290d1152636d440b923f223e2c0c22586b124d52c0e52c89eb137a37844c380ff1606268a6f0c2e91c1536d624d85532455126e36290d11526) (ReplayFast.packedGroup 6 0xce452453258cba27ea991d04b0f514c8632e89f8a63f196451e531d94ae195c51f4cdd8302337298dca4f147a1a9c52d5319839637f298bc1cb0c890fe61fc863ca62b073413f53138ca6322a943d28d1dc24a1a988c71b1e5d423e2a9908ea61f0734184930d9dd6354a97ad2d1086e137c97a530b932227144d5885112e94c2626383f925094c1e33781cd0612028c3218ab71aa54a4694889dea5cf4b9c4ce4b5f862e2d7a5f1cbe3001d4c1678c8056a60727bc1bf89c0a603132c267863ca5ff29645208659140944863f086b122414bf612a82510c7d4bee5208ca714094be65478e36a5ef071c96852e1a5c228427f1c4411fc50f561ea8c52a5eb157423c81e70f7d4bce307829d0eed4b9e50592e725294bc64ff86ef13f938e671c8a40a5df18ec3ad4bad80ba2eb2976d28516f62adc31f52eb84be1caa01cc0390076190a246c43d09194ba64128b2aa573004400792b8a5cf267414089b6a5cb190c31e825d0e554b8e33781cb0c854b863778a0ea5bf0c246a952858c863b8431e4abd8cde110c55e9284898f1324263863ca5a318fc2668642a50b110c01c864280af1f3c02b525b9cfe4a12565c31715953ec640b8bbe898313042f44e85823a313262ed25b13f531367d58c4c8b5320b4928411d86123d3207fc31f21f9015e02b85a50fae03fa02bc7a100ae1f5c08e8e8518ba20c418887c91f6229ac2d492d0a5bb4b1c4c552db8bea1a4a96ac55d1b2d4a464f092d51359487e674820080af1e8402b87d7023a03fc7428c5d0b2625bc2d489cb13a24a444e44dc7905a1a046e392930089377e6f4921f06fe377a96cc237036d4b5e0618cc2a5ab3c3c4bb52d384f23572966c82d2515015e3d087d7023a03fc74285a70b56317402b92cd0b521f24968c9cf13a2276c4ea844b13b14b363d0811d1d0a317496692cf808a4a6a966c67b1c1931361848c4d16f60b62965c831259315847954dff9bfe287274ac2811d294b1e4c18987089626021f1c3e313cd4b163298726a58705641df52c19386105c4dc52bf8ac24af618f8db89fd7267c4d489a71fd6267246cd2591419215e46c891d12ba215a468c8d1122a255442b52bb895e1b9295cc03b006e14da95bc9a713820a044d389c113162b761728adca4e7035c18592731c2d4ad613992b3839207fa951ca49147e17b495152b18d4e2682957c0df1f554ab613981fea5570a04954c37f254f0b8c79952a5836e4672951c64f159d4a864108f9aa53f0a0466f4b1f862e2c7a94ec9df12f60ba44d8529b8cf60c548f0529795b62dec598528d987609fa6cbc3091b2d4a2e1848d749e9b0e8c7a64c1785c6305a5acc55716b14a1e12a81fe9773035c5dc527396f60b6a924c03700720b6a86ec5ed0c9e48da6b6c82f1ad93da60d990dc851b1ddc284828d05163da26cfcd9f141948f63698b68a38b017402d86e49f9f016c0da8ac48c570a043154f578ac63c7e3428f1e988727846488a2494d7157433c87c28b5303fc2d585a700ae16a42c98a6b188647145254c438f923d5c6218dffa47a286a621c4170512367c8688d491bfe310a7e6c53b13fd105e20b89c09eaf1f248688d491c8e3d5a6cfcfcf142d29ae07f85ab0b4e367c02bc31110622bcc84482d70b96015c5354d9f8622367a7abca41138639862f68a829b3f1a049434c5d81fe16a46a48593135231746cf8e570fe5367e74287c9079a265c4cc899f01fe16a46a48e610fa63f0c6cf89a098bb03fc2d489a9133e3a142c9899d18ba268c22587c9134d31764cb8999133e4a747e683d518ba2652742c0ff0b5235242c98e8513a226444e289db251a03fc2d49249105a19cc93787d31ead492607f85a91392164c3e489d11396276493692911f6319fc9244e859d0a473c7d85249905a157418a87c2a39f0c5433d902c925f15744974fb19f62279c8e787c91491473e5068a370f0e03fc2d585a7113a3f2c34e86b10d4e2914521882d0e1649227d8ce850f9203fc2d48d490b263ec48e7927287c70f8c4f2527381fe16a452f8a4114b22f049394fb181fe16a46a48593105a3e6c30b87f7105a3ec43408b889d0b03fc2d48d4901fe16a44d485931d09488633e902ca3c306cc0d6919d840207f412881d6a05747844dd4fe99d0a26a26d0c3151b4136d64c08aab136d30760d98fc091bb20cc13a86bf0e161d62099c30702650476815811d11ba27442fa87d313a523763b285a90b4e16ac2c988dd0f92307452483391b6a29146e487d3148536d644e8a1d141a20c42c9929d04ea260c78789b9060a39841cc8d031fd20fb260ec7c9052617b42fa8db5183a383c8ce83d71bff17b46ff8a1aa33b4a748ce8e610fa648828ced28b1435383e418855d1ad70c6c6b54c1d85261f246da85ed1062289c5208e0f183937fe8f38a3a91bb16a46a4859311ba292c73e87f691bb164c2d48d490bea237260ec9131409237646e87d3233a1fda46ec7d314a5047681585a9023a283450e84ef1a921e2c68089d0823b40ac2d48d490b4e16ac2c988dd1396276c08e8c1d13921e2c08e90f513960a4c94b89c7084e14ec82a8fc3060a0e646ff52979f9a4a3260ec9db13921f2460e92919226271a60ed28d138a276460e8bbc91bb1f2446e4e0590463c2246ec283205616a46a4859305260f349488db511ba310c51248dd8526)) (q (ReplayFast.packedGroup 6 0x4f72074c319015e3642067c05d00be139c0db84130daa4bbc23a409b8abe026a066c31900864e5c0ff409b9afa157c06780d101ae035424f809b1de200dc21890230abe0334067849f01360344778803708620d8c06a80d7008603a47d582711056481a074c07b0986075c239918f081a018204dc1290136033c06a80d10abe127c06b8319008603a412b827104b607dc8c781a700c200dc206848b21ad095e3ea83b881d30e7c7d5843504ad026e094855f01d20334067867d01aa0344341831900861b7c04d803709b6069c896912317da42a47d583fb0b7240221fdc7251efd095e2dc852e8137157c24f80cf01ae03340748685013619f4021801708620fec239840d109e01840d7918f04ae075a24fc319016a124e0c38d7887f744b41fd849f097e124a094c0cf01aa03442af8319008604a426d843108e6139481d517f94aa291c5538a4ea077157c18c903b1af2061c827503b863202d407e93f289b700dc0d390a91f5610d423984db109e0aca094c0cf01aa035c06880cd0632010c09480fd030e40ec7d5904f081a00dc0d390a8a07701ec81d8017081a075c7c7d18f00c104a606780e90cfa448c06a855f0632010c6bc80b527e610348ac81a721523eac2d68f8e819f0c649f280d3256602d407e80cf09be13947d5839927e5033e02183190abe03a49f280cf256602d407e81290d0a1a0c33e8649019a4fbc804839d0b6645fa094c3631de2464c8ac81af03da01841f2840d211210bc09452b38abe0c6495953e58abe0c6402193e5031a3ea29f2c0e90d0a19f43418649019a157c18c804302e206040b98d79016a4fcc02f93e508c64fa469b900927dd4fa60b985e2a7cb05c49f993e522b210342728472a7cb05c49f981730cfa005c7c750d589e213bc50c4f8f89ca11cc5eb85e29de3069c1b190d481d303342af8319008603a403c80d501a63e3c9f280171de14f96074855f063206046bc8043019a02d403c80d5164e034c8ce81af09ca0182074c55f063203a4959c18d1af103a6066855f0632010c05880b501fa3bbc8ac93e908ee10bc2188fab01d209c49594eef802e069c0d68bbb001e4f9421a8eeea7d34564206884f00c209dc9f640cd8abe0c64021867127e203347d5843727d211e405884c5166a2e0407440cd8ce20c6402190a70abe03340b8818100e235e421980b508f211dc25293f3909e449c03053f1839609c40ff53efa7ce367c67d8864a7db4fac0ff83e505aa075a9f5c07b00ee09c40ff8b7b07c94fa618c80431af211e423b8187094a413e427904f00c14f9e6ff8a26a7cb00dc07493e3834e07140fe53e199f628826c8c0cd030236429efcd53039a3baa9eec6630c354f6e5208a1721ce1e4a9ecc4c5099e17a29ebc4f114694f565208a59146a19bc6498a5f27a715dc64b4f878a6203547c353d1a79e3dac02b53cf862a26a450b830913860a0418f898d063627c46498cdf14bd4f362bb8c56a797107469e53c99356258c4c753c785023d229e2c9e1278714f44ef52779c7249da873ca1721ce29029c7d38f14254e6e4d6897705124e6a5f8ca150c92198433690d1221a4d3451f8bf114054f061748988a77f06d430e4d7b89be35ea670c01119c14de67d58c3b26f14ef63288cfaa77731b451053b98cca3b629dbc2831d5118a606182cd0c52148a74ac9751d2a26429daca1114424eb44de53b38d5a1abc426504398da410a477c011001a003c47753b198da277a359c6b31eb932a665489eaa75f283c29e8a1ea75b14f45a853ab8a962afa95bd2b714294ea67578986a74f14f45a748998a7a22629d2ca1113d631cc4c353a3936229bc5d453a193c2402c4d9539f8302247a9b1d36314414e763378c48a7373bf44f05399a26e272295cc65f0c7946de4d88a0d13be282c1758d309eab03547aa4f87801a4ae2744ce89236e3e1a9cbcee7032e075a9cac9b305ce2662924c9bd05ce268a295c0b1249908ae1d6852b001a492210bc22b042d2ce60d9831305652b0653e81cd27262ce45605393839a37f299cc0d32671056e019802f02b624329c8d31f14aa4c8651d865b13fd4c7e990931f14014e3e500840914794e2600a9388a71b277c9c5d00b13614c8632b9320a71310c48115387808647829c2c2eb13c94e0e5629381836201829bfc64919f50cce199884aa6fb26f44db8657157d4dee3309284a6f32c2444a53778c922afa9bac2e718d94dce64b89e4a6e300bc064536f8cde4c429b6cfcb1391052e1f383ed069e213c11c814b06e14dae99789fb26d3196c51b536794262d3c50a5365955626229b1c79f13794c5e3389316a6c331b450a5335a66a27ec32e8a449df7281c50889f31df628329afcc33133940fe0e6903ea6bb30cc9adc8a513014d6602181faa6af0c1c02192b4a6ab010c593535394ce29a44d2500fa39a403c4b85351836207e255dc31915754d3e52b89a306722752993d32713a14d3652885ef147d4d2e4d1865713394d263bd93478cae44029a2c9a1134637244d353438a722d3a9a0c53922014cfe32d9100a67b1a7476c533b9726186a994d32913714ce617e82d8a66f197488053358ca219544ff53338caa442257fc27715fd4cc613c81af040106ae0d5861ca65f193432a89f8a64b1944992532d84f2080411b875aa6570c4c816532993ce2d445245327933e) (ReplayFast.packedGroup 6 0x30ec46b8f1d15961ff223ac27d10e241fc3e7895309ee3eac61d88d71e3a207c07f8e63001e0044006803b006a07fc0fd830d0632227c0618475114640e457b889c88eb13ac23a87610c324b62438c7ef01fe398c5658011001e00344418b0311ce04d43e388950efe21c444e872f11de2a5c00c48ef84fa1a0c6b24871801e004400688709107003c008800d110621c64778b1110e119063358640962303fc7318acb0022003c006886f0f92239a477c5970022003c0068b0311ce1f1c47780ff1cc600ac0078011001a00ec60694150cd63382581c0ff1cc62b2c437488381fe228c44e8e630caa0044007800d19f6240a07fc00f001a004458188951106239c411939d01fe476c83f48838fb62c0c44a80ff1622220c008800f001a00d418a928d0cf619bc5ce4b03989a3c74149800f001a004401a8fab1606227c18f856121f92c0e07f907f162231641bf8b031992241a07fcb03120e0044007800d0f9e254c07f85611206227c6ee93cd1eb1377607f855d1146158444f8b03120e1f3c4a984f7102e225458189071f564a5c78e939d283103fe40b80ff112a0de618a87bc81ff0044007800d006a3eac149837901fe227a1bccb03120e1f3c4a984f715961ef43dc83090d0a19bc78e90cf11464b5c44e4163824205ec1bc85990182058a588cb571bba2c4483f866f23b52c466ee87b71606241c0078011001a240c277855d1146158444f8fab18762c4478e866f28333bcc44e4ddd906237728edcb03120e003c008800d1106006444e805727fe254a6eec011001e003401a8c3b163a36b418d83fa9607154c5814b5f8b26362a588c39d05b92c0e0088ddc9107220c5af88a292d734f444f48838d0220b458189530022003c006896b1106240c204878709e22b2c68c88950f760c7c746889e9607003c008800d007630ec321805692d71124339896b160622524b5c00f0022003401d91db00ae254c339890316220a4c4b585730aee239c41086d10f961fb469a84150c3525ae0078011001a240c01d91db00ae254c2788673159625ac47386d10f1614241fe861a92d7003c008800d12061e2c6268f1d0ce62c4462c834312d52c4661d8011001e003401a868116212d7e0078011001a00ec01a8b5e9ddb19cc8c74b5f8aba3bb2036c78505c601b2565c8130a72003c008800d006a3eac4819419120e14ec29f88a3113e506c08b8ef7031a4a5c5af8c591e3a015c5658953283a41faa0dc00f001a004440989032832241c29f941aa83b165c4404eed8cfe3bb2a0dc31f113d506600885391bbb00340078ddc9027003c00680110a723774731800f10252c3e4168bbe90df1de45a7886f28323162437d1010c920b84008800f001a00d461d886f113a2a5c5878ce090df19241708011001e003401a8fab187630440fe801910de2254173905111f55066008800f001a2d3c5a882f1282f4de447d5415987636ac3f9889d0dd61912a09c4a50956179aa08c25d1d413bbe2ac8043062603540688eef0075503e32489e70c9a19544f2938713b9346e68d89d905122702a06c66b0e1a18f4a05c441087e14c45f1c0d501a22f8c01b5061a6024a140b98532a043029c28641418ab2010c30d861d081e06a40d88ddd00c20344057809d028204426f2ce431c9a0354830403994fa10fc0e6866525a24e4c81080391a8e37949575409964e01e46f694078bc217a4a02c14d031d500e2668478a8030c246dc53ff8b2e479a677c1db19dd4ff64b989ad131e26c429f91cb01524c2c64387d713694fee9bd87f486670cd419953f98fae28d29fbce1113bd4fd68208faaa7e74dec3fb53ed851224aa9f4ca1b0f0e281a723ce470f9e359a8dec409215543564c58e811449359e6b390d5140d39167228617237937a66f489c09b6736cc52f53e5945228cc3538a2c9abf357c50c53d5990e143c9cbca03081228fa9bdc9b506fe278a977c82d25dd359e86a8d66a5df199c62452b393de498e2bb89dea457185c5ae4bd5a5fa2f528edd2b90e1e4dea8c9c79906fe0b3a8c7c82d15d544b62d885530a61448e3cc87f4a1af1a04582503b932a258c4e350238b5e17827bfc1c911d936464b191db1ba130be6a891bd0fe92d4e1bf8c16954b27a439389e691d3290450b88e914ba151c3c4933e91d323a4224829316a6371c4f848e99b2211248738a1714821e244b6892d11d2296497f8f7f14be30bc35886070c161dc42f985f103422a942874f7f942e290465387c714a53bc62b08d7c9b2336447bf8ef114bd3dfe50b8549131a14e46be4d91942e15244c6844921ce29045a98d9113e2292c3338e0c9de3285c29c8a4114b2245c525866f27a24f526bec8231e552d4e6be844921ce285c5208789077616a44c69299015215245a94d91942e1e243128057146a13c42d4898d015215242874d7d86860cc452f87cb13b510b60da8060832f005c0cb8e08884b10842128a8887e70fcc2164bed85ce196c7a24b698cde1eea3a6c32f1ed9136e337930e897f1e1c4a5449f88be1052245c4c709211036603922a87f707fc0fe8277036d095e59a8a7d07362ada094c061165a2da2067c04306324fc413e8c111dce30ec0c080cf046a03a641983ee819f010c04d827d0632304477381c7019e060403081b701d2498c219840f08ea04a49cf83ef02e2053c08741298e9a)))) (q (q (q (ReplayFast.packedGroup 6 0x288c6c5c5971b15394e76291009c2f48ac4ed4de5944e31b450b46c38d8613a43ab4ddd869e0e541f54d09831a157c55d4ce18a8e1eaa65fc1cd0cd63b22654c56115ad3226509857714613216388870f0019318e2f385e509d6159262cc597146531367339151150d2ebe4158b0b07d12d1e2f787cd13092b2e0828d09168e2b2c4bf941d12f92d1e6b38d0b0eed2b2e78787c71c6904166848d0b136226b44b98105135529de4e889e713723bfc4c146178fe629722ddc5b90b7610e498b800c841b282c32b8a1082830bf470b40d1828227ac06889c50faa1f2c3eb89e913de278c3bc89ef25662fca068ca77028227ac01580d113de1f1c3e289e913e2185c72840d1841a27740a089eb01a229ec53f8b4f221227944f385390c924f0c4f08b8108722ba484b94110a5d08360a089eb18be277a0a0c0d1135a00ac0a089e30f9e1f4c3e487d713e227a44f789c51c8a1de465189e7245606e461786eb175d05060a089ef0f961f144f88e450f8e45744d6814113de1f2c4e287c513e2394c0a089ef0f8a1f2c4e280d1135a00ac335820d0c7d050606889ad00561f6c3bc8c4d13d21f343ea89c5028227745658705245606e480b8c58828331344f48b4713c205047a389e682831de4068802b028232144f24141989a27a43bc86bf028131369318c4c98b3279462ac65b221131363bc8cbf0fba279434e8779189a27740a0c675247a277c5a389e101a21ea42a5814112ed313687780d1169d30ee29c87a8973b1c347264b9b903616bc4054b4781a24ec223ac55f008611d21b7c4eb06dd2c46922818e960750142f0436f8b5e0dbc81185e900ee5012552c5450f550dbe27587d10aa216bc1d785310bd2059c00642bf8da222f2106c1b9245503464ef877d06de27bc10682bf0fae034488042bf93be0dbc4f7820d0efa0afc4ee854722010dbe3be89ad14d2412c01587c70f961f244f489c513c60dbc1448ac6857f278c4d68a69209600ac48189e50ef60afc4f787c70f9627a44e2836f05122b1c4ef42bf94d2412c48189e50ef60834880904b14d2240c4f282bf13d21f543ed80d181a24f1215fc7db13c61dec552420d841a1de44f889ad14d2412c170802b0c92503c99589e50cb6195c4ee89eb1bca27845888b0305120afc4e287d7167e278a588c9f10bde27a43e987d513c6391459f4b039bca2784170804326622c0c3eb8d0513c52c0e6f289e1191a27c44d689c51c8a2cfc4f1855f0f8213ac8518d8b086e164c00681830bc50836534904b0f9e1f143e689e313de27a43bc820d0c924cac4f28aa58d4e4acc3ee420d94d21f443e289ef05c20344106436f8bea17bc4f389e50cca4caa068d04b0aaa0342106c7cd13d21f3c4f1820d056e027c4ef93c5190d08360ce81b318aa2792068ca6920960b844f787790056277c10687cf0b5e1f344f1852f0a6227a495984f1083a034406a836f13ce503c2fa8c8b13d618c440d906b0372202c7dd82731dc627742a38c4b13ca23fe33b932a86df16bca068ca8841b0b848258a69005627c4552820d0fb2471c2978531087e110406880d511fe069c0e38fbe841b2dc42d280d101aa14bc8348441034e071c0cd800d056e0acc10680b506dd2a964f882e1209629a4a078b0313c61f4c2d28dbd15492c0e1708a692096503c72289f113de1de40158ab90fee2cfc71d859313c2155429785312202277c2a389dd0d062bde2188eee959727bc4f38655121627c24b5c65b0f55241e1d583ad207e0032481c67d265523ee9c98039039a29f455b817105b5239e2dd85b90019235e184867b27bd228e0178031127623e2126c7f3049a1fda44fc319168d22760548c86912b0c4441887c291070eec149855327fa26ca096c61d0c36076c255812c90e30c244dd486f8aa6324a158c3ad001904d62cb891281ff4a545054035a4d62842008c40912f1003e4c08b1312f500360078011001a00d4481403b8cb6439201ac0ff1cc6006462c8acb0022003c006803511f64de41788a78806b03fc731801918b22b2c79f4019826a03fc7318acb1f5600440078c3b001a0ac44838019114600ec44e865510e20ac44838019114603fc731803b113a195409a8acb0022003c00680351912155444f87ab1f4e0bb4a0b40358562241c3f7803b113a21bc67088330032228c07f8e63006a15542e5889f1f4e22549bc921918c62e6a01ac03b113a0ac44838019114603fc7318655026a0044007800d006a3eac5e4889f1f4e4de478e82ed16b500ee4378ce1001e0044006803b187619ac321486f81fe398c15889070032228c32e813515960044007800d1f5630ec4378871a0fe42d446b8c891e3a155444f82ed0f5521be56582b1120e006445180ff1cc6336c09ac0ff1cc60044007800d0ef21dfc47381351129006607f8e631596003c008800d007600d461d855115d2227423a80191eee2a5a23ac4eb0d0611e2158c0ff1cc62b2c008800f001a3eac61d887120fe235c78e82b1003211d444a82e721ca03fc731800f0022003401d8c3b0c921944321889c8ffb34dc3f64475801e003400880ff1cc62b2c09a886f1e710ac6438907f0f9e254c27b8fab1876235c78e881f0022003c006803504fa11d4341866b1146227421387fd112a0c340fb896b061a063490382b1021d1ff623a80ff1cc61924438907f1f56) (ReplayFast.packedGroup 6 0x4ee407e89df0db606cc82689b1218a1b1c3b18a1725c22e82059c0b300e11b7636e93bea18b0ecc3d083f721e20afc8be445d88ba43121d9ca130766507c50892a125de0f32950ca13283e28446b68a130766507c50887cb0cce463c65492a1273145d62d99174a83f284ca139429079a21bca1483cd0f96284ca0f8a1728520f34406856d284649f49459398a853284ca13941f142e205c6245427942619bc1d9541fa846277c509941f141e1bbc1d9876318ca30343fa89c906fe1f5c4d88a090b2e281c2a987cb079a4344330851aa847284c1d9941f141e1d8ca118a170dde509c50394290cc220c458e82ad079a1f243e58a0923623ffaa14ca13076643447bb856ca84f284ca138f370ad9509e50983b30cc22c8aa11d4250766508c50954258f8a4342a11c8190cc22c74a10c7c507993c1605e8c7e87670ecc5094765879a4344339926e87670ecc868856d0eca1ece340882118911d96a0f8765076643442b687b3062a31246d087bd1e0a50823b2c3b30ada434495087b31b422ddc5068a0b1422192c4f9941f141a00d43b294218aa6281a3d9c82321a10ece02b8a09141a0ecc94594010f662844966c8170aa6285c9ff8a068f674b341d9c7b3079a0ecc33d80e487671ecc1e6867b141a4afc1d9886f140d0ece4bd89f3076626c23d9c67b062a4784a0d867b008a16a458f87b3283f1f1c1e691cf21a1506e2ae9419862a36e2216c42d0565505e63289c8a2eb16d400647658eca2a2a751c553167e281a1fdc4cb02e60032153c66b197e073448d89a91dd60c24183898d054e0b7c05e8a5d0056190c31f841d190a037c513854507f6148c27b8d2887f729740158a410f12294c2f782831c8e1dda153c3fb12363bac18089f1061229741708a4113521e240e6866b06ea190c31f92d125da34ec4ed828306622b84153819d013e45d4751819a9dd70734335930c923719ac2a1c2fb27bd0fee0e6866b07f60bec7758b1687f719ac0e68643087e289c2198a050c7e321400b8a4113520fec4f8854314ba150448d45438cd6073431f8c851482190c219801707f6150c1d289db13521e2465f92a114be36cc471454393e226a433581cd0c8610fc5138433140a18fc6429093131a150ca0a891b92362972849c30721250fee0e6866b04fa0c041fd839b1e3a01148198cdc9c13005c7045415905a3e6a385c7090e160032a08c8230051503e4128daca81b05a40b382de8be719c4184855d0f7d12d632586f3096a1ce20e0c5ed0be60702a02cb3f14414ff64cd8fb5132d4fb654789e2a7b726a454789f0a787013c46353798c9a44225d3c719174d4c860ba800ca63f0c045a1529180f201ec1da4adb8cde1a0433d831515b61f1c782cf05240728ec4fc8a371da228e2782c0570ac219243e58539263e1f149018f05138626d409a89b8a40714543d94f059a0614546b3878712960d8c9018a2f1456430c78252039a0614549bc9321252204d49018e8113054de65258a5921862a2a98fc5151ace27dc96b89ae95b719bc02b85610cf60c5429c82bd0f8a4de47e081df15b64c7c4fc53798cde145433d87c51a92015c340864916620dd43e38d0326f2462499087faa6f329645208a530d3e4f6a990c597231228bc9e189f695b7145433780571ace1a0433d8adb017a1f1c99093790b2e462451793c394564ec67828a28a6f314546a48cc314954c8628a8d490a414c7e33786810a7227fc4fd89f7135e28146aa8c7f037202f456d52d792f22aac2cb87c514094a5e7b587310bfa20c440b882313de297c8b193e71316292437887f30fea164c1bf8e1d082d4a564ff8a0313f2112c4fd528d9ade0112474c8e914092b764918bd89547015c5068c570f9642fa053c28115b902863c184f10a92321c2848051014e028455143878e060e1c55c4aaf90662aba943c3a1073e0032935c3c920e1498e13f8077250d3d867b08a5aa48b10fc8304ec59d8a288c4c48543140148ee0b385e2a45726343778984a423261c2a58a10a3d312a437150fd9d9619c429c90fd23ba4186830852ea3b7198c8e3d30125094546332902ca1fb477421c8ecb9d962624509854914013eee7dd8a28a1df297c90887dca16f295c5178c87142142d60b98fa8a1470e540065091942e3e0662f8a049537017402d8361016a42dc37440fd95363e043e380fc9f030d8c186827d10522dbc5ca814d247503f6415830d15360d8c3e28f81039a2df458b90d323d203f4775908983da0fba835c061207f09dc9034f819f020c3454d8363056607b49034f819f02256e1b1895a9f030d8c18687cb1f012a6e1b1830d105641ac5e282b30166025c54d8b6f21221f143e5903f1f033e0484483e704e2076484bc63f25a21caa844c16922d24bb27c0c3ef07d207647c0863ea0d70d8c18682b510560d8c05b81490f8e41ac5ca86651a8941ae1b1830d0f8e0ad481680b71a8a49145ca503f8f923ddc5db81b30c9219c481f906aa0ff263417689c2a0d728f44df8a4f1462284c9f689d6a07f3b2c5304ffd937a3efe17689869f77195c5174fab9f163edc3d4407580ea29827bbc66f104a2c727acc82b030a3ff41f44f3f8dde295279cca29145a203e4078a2e9e3b19ac13e81f880e7422458b407180e201ca777c0c318fd01d698f932080e701d4039800c9cc7297451889bf13ae)) (q (ReplayFast.packedGroup 6 0x15c2244c0570cde1f3c9838b3500f201dc39540e3802e19bc834925925c6190c0e68baa81c3015c33787cf00e24bdc0e3863f0e560954975807700ae01c40e3866f01c6154c5748b71008a038418481fe81c7015c3378071038e18fc37592f70f9e1f5c55e80e31c1e15746a393d1088739146a687f4828b110c18a80571f1219bc62492ef0fae1f242e4855d0baa20c402290a700e20fe40a2857087f31f3c24483f888870c5402b8f890cde312497787cf0fae1f2400a85c90aba17544188553028a15c4263844325c94b3e2ae80449d27296405d92ff1482439c749524fa49e27aa950ca172537294c97d8a58a51b0c247b5524f94b2275451089871d0226f2245d2e900ad0fe692783f90915496621f863ca49f1324395924f00ee4c2291ec553143123a647489a8a4131e749044df3906237ca8d8c67b20ed46b603c81850b6240a28d2c71f13b545f64c389a30e3e27521f1c3e313dd44168f18a48a1e315dc9004b03a7b213145814eab9d5605a4814504da5ba2632755d0291fda063a717c9df12ee38bc4c94e7f934641344ce4d999cfe495c4c94ce58cf63c8494d8315251930c60e38ae897572eac395807919c92eae6188baa95971e2468048218a7214323fec58d16151ece08082dc8457441411541058d0204120f5d1b1142d041641087b90ac220843dc855321e21f140f587b3020a26a4513898d142e439c67c41058f661f246b388210f7202ec29c87bb05c21f2c3e281eb16523e6c7e18e450ffa431c5658105140e36644e541059ace3aac2cb8aab02093aae4da8eab13992b2e3e28d4d0f961f244bd897d12fe165c56550f1904222ba86fc07900ee1cba86cc9e306f6273204ec09d00e13a564d58e951391431e9cd89c4a18b0e841f550af8dd61fea06cc9db050626a201bc0d9006d42169eb8a16a0fb02ec3bb4aa39546260a75dca1d0b2e28aa233cebb145107ae23386730da2187441081eb0f75119e368867310421d843ac846700ee1c5412f825d0f92186c30e819d0f960afc3dd87b905c214e48c785610ba602ec6b390c70fda005419780e305be3f0c15287fd935225c44cd89991e16263a233c6d1104219cc6ae87590ec21f1c30d87c5057e1ee439784670ba61ff2826c995194e265a7f6d02900ba05347f640e9831a03a2800c67524793f362578237170e1b543734f7784ea0e7c1f64f2d8e9a0fa2786cd3706ca4002732c7ed078e48925ccc275215d2e2620482a1959e0a84287476784aa00323b1c18d10522e6236ec18d0abe17aa008c01112f518564ff89fd21be39421d9c313235902ee3b3907d07661df405d87cb13ad0fde1b1812d90561fb205dc76707661df43c589a507ee06cc3b383b30efa0fdc096861f01761e2c65d89a481770ecc3be876707ee41f43c589a50c2a291c3b3907d07661df43e28a5d171202ea096c12d07661df43b3878b134a41f41fb87c514ba2e2452787631ca21f1452e837b070a18544f689bf0dba0d8c17c8619056518563e28a5d06f60e144f689bf06c618525c4c7670f8e41f23b3c76707661e1c5c4942514812e263b390d107661e1c5c487c914512e261d987870ece43443e58e65234a2e2459f93e89ccb0ecc3b38b8927d21e1c2b690d1025a1f2451493ff1eee28da5c4c76707661e1c5c485150ada43443e5812d0e622f644118b770f8e49da5c4d4250ecf473c1e687c507661e2c8e789a90ece0ecc3c591cf079a04b4398876310461f2c2a98af11322395c6328a951cca264a3b3c3b30f16473c4cc8b8912e214fc1e687671e1a4a2c4c78f2d13522aac2cb87c913353cb68e794209e1b473c41183cc9713473c1e6867b16cb208c9494b49a73a011441887e5862a06cc9dc820104661f92535c5531de91f960d98f2c825b0ecc3c387830efa1e2c3b3812d14aa268c51d8a570f92208c3e28a2f14b21d9451085970fca2e2493789871e1a26f23f2ca210cc219e47e687e48ecb19ec43746c78cf63122096c12d07661e1c868856d0efa1ecc51e412d87661e0c3be812d14b60f34363882d062a29aa363c3b30f061df452d882d07661e0c1e6877d14b64bbc339876517124b3a096c3b30efa1e2c15f89a5104219cc94983b30efa1e2c4d2867310421b440968b6500aa29ac27586c703e61d82363c67310423a94275855d281104b61d9878b0efa26943e4899b0ce6208436890d90d8e1eec09687fd9ada208433987bb0da2186c30e87cb0fda34d420a83f503b64212363c78b133e1f144d4877d0f162694339813510de26621d9c3b321e21f1486283b3141a43c48be8a17209a1b1c1ac83631392277c1bd8ab88d8f1b1c1d987a107ee43c48be8b490c2a277c50b83b321e24314506904d0ec64a8230ac82b05f20acc30a81b50ff92d261d9917d21e24314506904d142e1e841fb895f169141363e39258969326c44ef837f0ec61fd2363d0c5141a0ecc3d083f721e245f45a489df277e1b1c36d8a0f0f8a285c0d9904d21a54e6605a9398a77f0ecc3d083f71db245f29ccc2fd05694a863e59416a1a730544d84b4987661e841fb90f122fa2d2436ec36310561fb436e8d3696930ecc87890c5141a1e841fb86c70da200d43e48a090f8a1f2c50b83b321e220ac8be8763157236bc1ba91b1140e2d2417c90d30282062c69080b6a18b0ecc87887c5076645f487887a107ee) (ReplayFast.packedGroup 6 0x66c31e8a7d150b1bac8f741038f8e1f4c52d8c890205066e324921f0642066c3e387d314b63224542902d02052a1619086490f8e296c3e98c890fde0b8454289892656040a542c32125d21f4c3e38a5b1426398c38f8439087e2a144d252e98f8e296c3e993df25ea0bec09892e883371fbc324921f14aa293c377819b0872444c54a89bf25ea47d20cdca55149e1bbc3f78649243e4bcc0cd91eea5e7295452786ef0fde487c8f78625166a30fc9ef84cd212e0c1c975901fa03e0b7a34cce51149d066e52a8a010ca6291c9c88649166a4bcc01c84cd25d502760d481c70c3a1a640cd4071806e01c404e52f586024f7a979ca470c9230fc321521f93ae1f5c3ea8a4f0f96296c52a80bb19122fca791c0bb0a1a1f8c50a47878f163c8a146c78705193ba63c28ee8a3731e14791462b8f3a18aa626c797189946c63c28c78a31b02ec9fe51158f124bca7e4c5151f91422e3c282a4896b17b425a4e898f063a22097d115025d01d63d08074a0ef151c55f4d2f802e46c2534c01720ed1ace3cb88ca8a571f3c9e843a7a37229a2092c7830d6503763cb8dae80e3049403840b981ba01c2057c0af00e102c60588070802b005405c422b8b5e14ac1d381b303923f0411582d8874f14ac1d38435211606cc69743a78a5630741d34def92f625fc7b6898a8f634acc4f143a78a56011403d807905b237bc5c58531074e06cc159918d1aea10143d8921ea31b06cc159832f0a7202ec3e787c5224a463420a86230c924404974ca3114263db452d452b8282035c57683ad075637bc0e2852b00e14b9605d87a8a5c729cc88452dd941a02ec53f8a10a5a33abc4c1527182f2178a8b5d16b14bd498e85f87f4a4b7137c21a847086d700ac1b552578a722afa3d7c0430f5d469e51a916d942e3dc44f8516b93824a045d089eea25f03244c3512d8152441e2a48c869d4f062c75350bfa606297a0a2c145131d423e52b80c91346261c4de89eb253e2842834c9e309e2277a223c017088d3f268678fc9220e14845fe80c312f140ee4f389e112ee26b477989dc9fc7165c4d9837f13c13cce50690bf0fb938ce7198a589e5b42fc5064e33a80a28ba704c6f1185d37de96892629a4334844a38070978b0b848164bb5942e33ec513494b85c232723b4c18d0abe178a05bc5511769025e05b89a3178a0d8c15987690f8a296441587c707ee38244de81b3012d1da605b8f2d134502de1418df6812f28441598237149a1dd43b987691476351437184a9012e02dc0c686dd0bd627fc9c885391295025e04b9051161229145328e329e5b0d8c740c2b3035e34da704c2891bef1f2c4ea4cdf99be213c16b8b8b07b609448ba8b17128e076440594130f9a465477091a7012e0ada66fc2d707ce07641594b3780b62cb40d88b36975712bc1f483e7029a08cc0304ae78cca03f476c42c79bee2962064c5611afa2eaa049c7730a76109c3cd84f112262b9c2918a8b0c62166404982c7049603225d5cbab102e3caa5d5ccdf1c120dd418e8a5714222eac02b8a2f106206347964e0994b22eac02b8a2f167e37cc5104cdf975602ec5088057145e295c2bb89eb19be38243ea8b2f13a9382652c8a9d2315337e66f89a314b22a745088bab00ae28bc2788f5713fe29141ba921d166202f406b8a21084e165c2934cdf93d62eac02b8a2f19be28426fbc7cf145d370e2f68aca9a8f15dc5084cdf9ee2295a5d5c56101c12b662ad8f88957b334c5c04aad81be44b254ec02b14aa29643cc89bd0f2a136c522479382ea4bb2395c55b257a17263e980128a53067476b44c799a618fa244cd9912e6263c17789ac836f07fc0fe8e0904f206da0a2c99306fe26a2070c31f1ed5004e009831f00ae15847b54013802635b402b80e115b2004a070c14500ae19bc3e787d70f92122402280e10612073476b8be71c1208bc0db40e19f8603844ef84c7142d03860708993135249c44c840e19c8a3534070898d21ce123667c8a2681c33f0c05d80e1091a277c263ca0712f62ab44d8448d9f86123492d8cdf130a25e44c0897d1e4617bc353840909de4bca246c9ad24ae431a244c01300ae157456b40e1891a262a06dc63f03c21d7a009c14500ae19bc3e787d70f924c1400980db0be603842ae93d081c3443424480e1091b276451289ef1d022702070cd910919036e00993050f9244340a287cf0fae036c24684c70a520384244c489130d14a64ef8a17139237e49708c64898f29044f28e391bee4192244c98d245625d44be848912ed038681d840901c112364c98e55135226444cc84898f2e3192070ccf912c6272a06dd10d147e4d3450a8a5714064e5c32c879280274c14070801500261f240a280570cde1f3c3eb85530b4a2a345b893d11fc6423c02280db1f86391400681cb25fa3dac0fd82e1036e017c02d849122d615cc2218f331381110e05d920087f32cac02b40e3a60214a497240e18f9e1f5c02b80e101c6122433783f90c7a10cc9508d4d0f92110c5288a5723563942221c7cf0fae038402b83f901c61224337863d08664a842468dc3088512360a287c9221a015c33780e10f9e0fe431e8433254239546e192f887f31f3c02b80e101c612246a687d70cde1bac1fc92e303964bf42198045254207fc18d8c2e87f3015c33783f90f9e1f5c54e872b00f2123497a916d225e))) (q (q (ReplayFast.packedGroup 6 0x3b92383c5a10e0d382650f86a71435380650786a7141537de4fe86a713f1374e1cc839b001935ae03d8713199d344e958899c99df2614353898099cf20cc42783e907ce062c13d8060999f45d44054cc38cd213843ab4c2b941e47645164bf7903e2fda5dfc18521892d8685d919922e92c8613c900480b32d84380805895e71dfc8804ad785ce0a046cd48c38e022bf22e2c02b1ba514a62ce83830fed131e0c68833113d0a361468823118614a2146c9d90a5217144d5828d0cda02ec263855d0a362bcc90045298b8a26ac14685290aa64a32535c30911f514a64e489c7139614ec87a80bb098e14a462589ce8a5314a42e2928b135514a64e485c5135614a44ea84c7051a20c441189d9192e273c3308875008a0c240e68df71669230e02a828c8f7f47fc4ec45c5851a19bc2e287bf15ae2c723dfc9c90f7e25d453589cb098e230a56bc8310b892b264188e3c94d72c8c2e2cac913b2171456b8a6b1e4a0a344ed8799057a30bc3758cef199d2b5e29489d51392131c64b89ce94d729ac2e2c5291592276405d84c70b8a1f348fb45c593921efc4ba89cb0a7e460c15e89c505d2276c72285c495931efc4ba89c910de272c8c1853f0f8a276c3e48c7f13992a4e41187ba8f7f2a4c4c883170ac21efa549ca9316ca2762549ce0d052602ec26392008a5314a456b828c8a5315844e484c7051a25d497785531525131e4e4828d098e14a42ae8f888b8b26ac3cc828d185e1bac07745638aa63e22294c28d098e4bbc7c4866f273a15844118b4913b215dc2e489cc898f0a343378991098e272c2a98a6b10de276c4ec8577139a2dc405e8b23138a14a44d58e450f32305a294d30f0519131e26389c510622cac14644c7898e15844ba8563138e14ec277852913b2208c3dd830913561f243e289cd1e16276a294c975077601142bb89cd0f9e276c9858991051a14a461544c793220a3464989d90aee27343e789db0f2e2c8456488751c8a131c2e24ac9a47e4c2a2b1c28d0ac6271441880548ac7157464989d91b2e158a406c43923c9158e2bb89cd0f9e276c1dd8991051a26ac72287991db6131e0dc84c6851b0a344e48057139a158c33c880d0aee03944ec480d901a2efc14685630cf227442ae8ef513b61e543788ac90a3630ba564c80d138a0a342b18679198625d44e4899118ae272c4378ac899870a342b186791c1a4f425dfc9d50ac62cee41688ae9527230c4e545638ac6015c4e689c9051a2a4c2bb939b13b12a4e54989d50ac6015c4e689c913a22cec17f8bbf065e3db44ec87c51046276c3de93ff0aa6272a5dfcb3b1ed20a3259dc563101a2714146899127362b2664889d89527158c02b89cd13920a34082867313b215dc416918f10ea49bc54948c398ae26422b1c80d27a220344618553051a2c3c4ea89d10ac62efa461c9ab12ea271c4e4854913a21e7402b89cd09e2272c8c18cc291730c74564480d87ae0a322e2c9ab138a391476d4563902e26ac3ce8e0913b50c1640a8f9a851b0a344d5880d00ae27344e88563060a4a0c4ed89c9138e04d44e585531e6e2c1c4ec8dc724d9158e14689ab00ae20344ed89d1139a272405d92d5138e04d44e585530ac649b44ec88231709158e082882d13b22ddc878428d8ac625d44e482bd051a14e42a489c716aa3a5470786850262324c4ec428d93a2015c4e6880d13b6158c4e780bb13921e5427885ed117224f447e8b3b0b8a041446189d9138a15dc3ee8373068a1adc146884c8b8b0af44ed879513aa49b437889d90b8a30ba59dc2bd13a21e5427885ed24d117164e789d50c96272427885ed1e6e0c441b189cb097e17142ae92d691873cdc18889cb118604d44e3456380ae20344e489d10ac64f4240cc82d1c01203659d880d0aba20646b5480d80ae27344e4880d13b215dc59d80bb102e22bc89a480d967620347844b3b96763ee43e289d89677273c59d85390d02339a59dc057139a272408289d90aee344c4e34563939a0c744ed8563138e04d44e5855b160e2764004926c8ac70c7459d856324da2c1c4ec53d193a216a44ea8f6f13b61e5437893d113b2504461753d18b5215844ea89db24da1e5437894011c8a1fd29dfc67d23c14e6e02b89d127362034945539b939a04144ea89db0eca4ffc4e55309831a0c0c1f6491f831a247a983c6831a1d4c0e2a58a78a5ff19748844f459392271c4e886551e894bf629e89caa5f725d417a8a7a897b12f41218854a5f3151c03a52f795da417c0e48ea08b8b0c4458385c524da27620b5c30107cd006613e84eb0d0623bc3b086c10da21b645b78bdd155e062c267816b07d6097c00c52f3971a1b445858e2d0fda06c469b52e9958a0d841d9521f8bde3d228fac65719f534fe1c18d3ea3df1bdc1c087f499a30bc453d4c898cca095c6414699936e195c4de410394aa040c52e87c514b61f3452786a10f9e02ec34c4a85830a179a34ccc890fb9040e324921f14aa1fbc081939114ca2a1451191130d3226fc59a92f50dd647d234cc385167e28c43e98698950b2e0484c8a84833710e42a890608207284c05d921f064229540cd8a470ca6280466887c70fa6296c6448f610206398e186922099a3295452386f10fde364c90f8cd124420c3417d8d5099a3291c52785f50fde364c90f8321134a334414187c9158e28c20cdc649243e) (ReplayFast.packedGroup 6 0x28dc6588b1297b304145ec4cef902e1c34667880b0cce171c5ea4bd9949228349e68982962b2b742a9830516292ef64bf80a914112eee09e8922962b17d43cd87ef1c8e02ec58a8776974b27044b989b10e3e31244c74b15880a3f0a56ec5530f9a15744fa8a07162a2b7450e828b0ac225f429c8817174a1b1c4cc4ba58f9e227450c4b158aa6427a56ec553213e154c50387cf143215744fa80bb0a7215dc45791bd17b122be3e8828d0ac2154c4be8a07102e135c170871f273a2662145c28b15b919fe3638bd8831f205c3de92c91fda40a418d818e86170c2c0ea901f1cdd17462ae86851de9148659f899a83e719bc59a41b7a5de0c240e681b6827b1f6c2e8931b027a43d4677413d974a37dc6c387db0ba24c6c33f813d0d3a14844578557105a13ac5de87c30ec21d5c0f994030e5d22be3ed85d12636361c4168b150fb6174498d813d01d62e946fb8d870d3a205633f84eb0aba1d843e181f3281114863ed85d12636361c40a8ba5115e37da060c4f70b32030429045d1974a37dc58a92131c0217442af8bba8ba31f6c2e88db31b0e2e946fb8683103613ac68791750d3a1d5c389800d1c022c5490985e903062eee6398cee8ba32e946fb8d870d0638048788b15242631cc677802b027a340c3ed85d1060e0c4c6f48d1323622bde280806c8ba32e946fb8d871c0243c42758539162a484c6398cef008611ec29e8e090f8210c420c805f00ba1a7409e87a10fde3b7c4098d1315ee045408b89430ba2417c9524af79c0243c429e8e090a722c549098c7319de1f6c06b92ab1bd1204e2188435008614e457b8115022e02c40c181a71776204a878cb15242638046398cef174a37dc6c387db21c62d3c5a8864905c20bc46f48d131ed3010c9f184eb0abe1f0423d83f5016246cc08a4edf8a721d5c3b0847921be133412a88129c9b16c476f4ba58fb60a2c98d91e50fb6112409e828b1ed24c6a125c631049618b240cc38325850a2e3ed913127ca38042bb8cb1103237a43ce8ba5017613c487a8cef21e2255409e8d03122a28e4357828a9033206472685531c1120666c38819238e344c3ed913127ca33bc8968e00a38f361c4168b769c9b1f6c72693e5226304f402b4e4d89ee1f6c7268de91962109c6c385a91a7a33ba726d4151b0d2c563ed8b151c9943c62a48c60a00b20cc13e8f0a962b361c4198cb10d3a09f47858df7265e2c52785c4eb20092c563ed8b1519de15348714cb1827a48fa58ace01031a361c419813d0d3a32c458a8649238e227c7ce84c504be20243974b15996206346c388330d3a1f6c78593e521e213ac2af8b611b663db4485832f05c22c52785c5a519f63822658cd87106604f43ed8cb11bee4ac478550f19bee151c3ed813d1ed34ac48714f0989c6443a499c30d04fa0e747f38bf7199e0b5c0c289328bbf14f43c6413d8bbe484c3ed813d1c9b47fc98d45df8fb6177c6f48d871c9a1c346d987990dd62e82726c7db027a4c6c6c3882d0fb604f498d8e4d051a361c333869d0eae4bbc2758e010fae344c6fb93e51e1244b46774f098fb604f498d8ca91b0d39366c387db027a4c6c7268ca919dd39363ed813d2636361c9778d131c02177c6f48ddf85ca1c7a09ed30b1b0e1f6c09e8db30e1a177c6f4921305d61de49178d8710361a743ac82631bd61f449cd413da616484c3ed85df1bd20bac3bc8d870d3a377c726900b1e1219246fb84eb15721bac3ad826302793c2698592130ef21f6c2ef8de9201619245a885391b0e196c2a0854d21e23822726d30b0bbe484c3ed8de916a24c2c2ef8ddf15721bac909802b0a264da46c38f091ed234fc7048e4d23ca37da784d30b0bbe377c55c86eb1b0e1bfc8988df71c9a3c22985c7db1b0e4f5c98585df1bd21a74419818504fa1d8427584e91bee47945a782e105ce0fbc4278d129e133c24704506d8b6a41b29ebd30b1b0e1a747c253d18a821eaa9cdc9d30d4e273a9b4c6b70d5a28e26e7c7971b9d177e98581cd0bbe18fa985c66b1b0d0b5616a8646a5ab310492c80b926152ab633581cd0c89252e2a687aa8bbf177c6c38c85129638242d880df0a6d177e3ed8d870e1a36cc556931b190a252c70480df0dd618ec2ef82de955b361c642894b155a38224a5cd87129620b41848b6892971f6c6c38c8512964c6c2a092d4a61719140ea9080a5af15045a7494b9bee252c84c8e089297361c3ed869d25ae0c2498d8307129633ba96bc1cd208219a46a9905102e200346428253256a4c5c232875aa5ab11245a781cd25aa034c8498b7d0736344c1789212a5ab0b846c38cef008a0bd46089212a5634cbc9b4510f903a443a934c7591aba1cba91fca370d4e290a8ffcd6d1b0d471e3248f1485171ddc14580a0a1eb16a46c34f85906632147c290f4a0db0e8483650f5990a003413a8758a1e31f6c6779183088247dc6f491c71e420b84878931b21ea0bac8bd81c713ca069c78e51f7860e3ee28e3ccef0fb6471c790931aa38f471c67751e58a8e38028e3d183087237dc7008547169d46662d8800ca30714cc29780d5238d43d66c3866b19de2f8c21f87db05c23ee46f48f2126360bac8bd89e5016206042aa8112a1e3361c862cc8d00192f8e21f844117c53ee606b90509ed33da451c86b910ad3da635786a711a13c2e2a390e29e1314f47004e958abe)) (q (ReplayFast.packedGroup 6 0xffc96082810aa64aa41f143ff8aa6393482f85ad1d090de60078f211be619bc1bc910514bd0de604a800f1e4237cc3378feb0aa60de49608e4d20be16b49394379851a0a0c06482bd1c8a0de495383e286f327c41828a40812b154c95e400f801e3ec404a418f8b5e14bc2609028812b003c77a868106f2205c00787bd012a200c3e685d11ede465418d8b03031d031e12f8a70812b025406343058f02316a0afca2b141a0c2c4f340c782be0de440b87d1001e3bd42e880c7060a0ffc50e85af10ee202c0b8914f0d02063a1ffc379018e0c142e889fb02be26e43e78a2b001e3bd440b87d109ee1a0496484051306164c6ed40c7902e003c3de831b001e3bd406386810ba226540af898f0f9e266c40b87d1001e4b244b884050b2616bc4cc84f71bb5031e06385d1102e003c77a815f07fe0de43e887cf0d024b2420285af1ace433c3c48c7a880b202c8a78eaa87ff1f440af8fc286f3003c3378ef4818f031c182c00f102e2db2145c1850019031e063815f902e003c5c240c78fa202544ce89e5001e205c14683311e564b9c04ac00f102e0de200dceff0519003e40b801b273a006c04a800f07560eb4006872103e5003e06387d1003602541ba85530aba158440b800f02be26cc4d889af131e49d44db415f9f860a345958d99218e3bf401a8a06801f1fbc2a98e47017615742b085390f9e25fc4bd89810022003c28489870aee04144c5400f8f9a15742b0897913022d1c4c286590d3e003a063c01b0f9a1f4404a83750fde154c723855d0ac214e440b87cf09ae1f14595914f018e455c45787b70ee5031e330870d1176381c0ed91470c3d00fe5f284ec80371f4414685530ac2006c503897d007e26cc063899905ca1c7c84f40c78aa6006c50387cf143215744fa87ef1c8e205c84f85390aee318433f403f8aa6006c50e8a070aba27d440b87cd0f8a2894945828a806b2664600926080371f1404a801b102e1f341ce87d10aa61574146928b060a02ec3e7846121b60cdc01a8f2d196100d619b803513f230a44fe4035807e3c1c5dd8034807f28e47688a3a80371f44146809506ea1fbc2a98e47017615742b08539102e1f3c01f8fc90f8a101414486c71b5a36648ab8a77226e057c00d888b126225fc2ca8577018e0ffc28444058d8e19ec6d6848917490c2e2bb8b2e82bf3bfc81d403f8aa61fbc723855d0ac200fc4fc8a37136e3bcc4c0403f8aa61f44146855d0ac214e41858405020a1cc43f78e470f9e00fc4bc89af1dfe35b44ee403fa19e3a5c7e485ed0176109c3278523049640c45778d5f02be216422b8847007e26c454189c0807f109c69e803e880b04143f78e4701761f3c4fd8a0d1e5a312a185c5530fa202541ba87ef1c8e02ec2ae8561102e0c2c20289fb141a260c4dc8659081229dc664899f163a1f3456d88f6880b1f4414685390aa615842ae87ef1c8e433c05d830b1f5a39842f689b1135e102421384531e0e1cd4589430ba3be2882060ca0d141e27cc3298efa812b1f4456e87cd0fde154c72380bb0aba158429c88170f9e0a34202830b0fb6025406088c112de3cb4993928b196125be875879b16521f6c19c896f13fa27cc4bc86a10aee02a4791496f8f3625bc2138c8b16d24a2c58a4b2993ee25bc5944b699916283a4b7c6590ca64a2c51b48c1851a1fbc72390cf1182222c4b7865316d125be445896f16d3267c598d0a1141925be866896e965328ac8668a2c9183433c3ed8731051a1fbc72380bb0f9e0b842448d751a06361c9018fc921d6164c19c880b0fc62ca43758f2d0c92338c545857713ed030604a830b080a2b743e68561102e03045b487b78fb61cc414680bb0f9e0b843db8ba5165604c4717934506ee1f6c6648dee81830c24060488b932a27cc38f89788183205c3dd82d72092222a04ac0c1102e14e42a9809506161f3c9ce88c0950715dc8de48c18fb602ec5068f2d237a1b1c51b40c1812a157440b80c0911718dc66740c1a73a27ea04ac30b080a1cc41468add0f9a1fbc2a98e47017615742b08539102e1f3c312879b11163a5c7e4859310161bac4b786a11da223044a289f313ee25e44d7857701821f8c3638c490676480c324809492df27f44c28ef3137502862bb80a09117158440b888b24de0bfc59881df1f810c2e20287310f9a154c2ae830b0f8a436a185c4050e620a3456e87cd0fde154c723855d0ac2205c3e28a0313160c2c405896f13820a245f88a832796190a541c7bb05c2262c4e080c30f3e368a4b7c3090f7618dc16b430b8ac21f144c58add0fde154c723855d0a72164c8ba8803155627041859046880b2b743f785531c8e15742b08539102e1f3c202896f148a1dcc3e28a568ee7261c508828d017633bc26b866115060b843b9917d24de0c444de91d51df933be517857713fe46f451d4bd9a69e1f8a541ca11051a02ec26b866105c245f493789bd26c62a0a4b7c55d0f9a18944b787c5221a3e824b7cadd0aba15844c387ef0aa6391c40b89ff084e34f494589bc880b0a343e6855d0ac2205c0828cef12de294452189fd141e261458a86730f760b8438f840513412c565dd8a3892df2c5467788170ac22b7414687cf14562f644cf81051e5a29243e680bb12de279c19b8cb10ce649bc53b4cb199621f8a4b7ca0d0aba27ec0828a49102e2c744b786491a06) (ReplayFast.packedGroup 6 0xb9c1768935013624c26f0c917129a36cc4988c71808631c26edc7c71baf01fc4b44dcf86c643da6d9c54b1291368e1a1909a9b3302ec8844d87827a1f726bacc6d129135b63bf8b5a97a32db44b24bb9928a14e475f4bb184d2251248bc53d129123a6040808708b109a62a389488483090413447b79466373c512478985e63272295c30f01d1123653d8a58855b09dc030427f98e62632072c0e51c1e27c47028a5f04fe0d0c2ae8a171ada1e2213fc0e50aba2d544d440e584fe03948e789a881cb0ab441880e514be12344c685611ada469a246c2ad106227c40728a5f0686285c17787b723490ab613f867b055a28145dc92932516154c4c689c3144e123426b8ef31495123613f928b138619ec949898d01ca297c50b82e1062a0c6c4d489f105023d92072c1050f8e039213fca1721ce245c337827f062a0c7c24693ce84ff245c33790e7142e2a4c13f8a59105a16a468c8bb1091b26344d48553091909fe13f88e8855b421472385530a5509fe52f8a410d622f44022898d122e1cc407284db13864dbc3378f891e52154c4f8827f1a9a0ba40dc82ad1c2d2f4648b866f0ac238347c493da922f29045028a4b0c9e17b448b8a270aa62ec452c80e5142e281458987c70d62297a5d8c82d17a1245e8738a17122e20b42d48d191761245e5258a05142e290452c80e5122e1f1c52f4d6d80ae19bc295480d8aa22032634c55518d1357e0c680e91a7f138c6ae875f1ac24f0a69ec2e7135a131c8e64d1384fa20cc9844cef82a613142f34ce3a632333a658cbcd0e260a2c4634c2d89c64bb2615ca0b0aee28a2614c5551ef12a2649288e115112fc68368f8497cb19dc7ce45d786060e745e6880b0e26175a5e8c68117734f3c3e14793a6021e4a5d2c31b1b712e165088ea9225d2db6007896c96d319ac7ce4b478c924392594c2751066063407483ed009e08b258fc54b169d2c7632a8f5a962b31b45134b03808a2bfa57cc2f122112bbe82391f905b12bae2aa8e4c947308d40a780608a7f28e43eb924e81df4dec4da897f1abe14fc0774adda83a26c2531ca630fe5119e2338981136e3c3c50d4ad98fae30ba564cd4d24c52a0e9f384671d76165c53bc44b146529c68978a11145e4f345104a638fea3f8c9bd4a39a43a38ca4b7c4e5082611ea445cdd7140d20966bb828c8f6f285c3eb87899eda28d2156ca170fae4f4c51a41f380f601dc2de412b8aba2c3a072ca170256297c072867b14a61a1474940e581ca4a6c3e5828d03e621bc51389f110462d944c6928b1bc107ce411801b03e62c8c513940f1482383c5028b2b1e0e292a0f9c8230036503c5208dc1144e19bc3428a4b1e0e2812095ca5314b21a843ed80bb0fba15dc51a80570fae30b409588311e52015433092a080370ab43db800f14a6006c3ed86a10f1202ec50b81f321dd1e26156800f14a620c47078dad1d2507ce616857727f1006e156800f0f121bac52f88231656006c0f989c28037003c1568a5f11162d944c68825144e27c43e5801a926f241c58b48f7944a281c64b8a1a9177154c73c482591163c94007888b055a154c9e747b78f6e0ab63f782ad225e2a742b18a570f9222ec41289bd11ee24dc51080c300f924de156856314ae222c43748f7855a158c52b888b0a72324a438c82317a1158e97082ad225e1fbc2b18e550152462443888f7137a24dc3eb88bb0aee315c5108ac9220e4bc249bd12f1bbe0a3247bd2e1055a44bc3f785631caa02a43ed91890dd64a349c98539002642da438d2e1055a44bc3f785631caa38dc8e5834313aa1f5c7b688ba8ac70ab48978825137a158c51080c325c214fc44588710fae31fc45d487181921fbc794924e8ac7158c8c44825a3121bac0f942ad904a1bbc1568a5110e24af48868013185521c62b088258dde0ab452891890fde222c97088251f1215745a48e390026325c2bb88ba904b4b8437787ef24560ab45288e55104a15dc51687d7051a45cc9db8e3707ae44344b148258dde0ab45288e2b01761bbc1568a51231220c44128af12235209637787ef24563954970855318ae287a18ec41d1b9d0ab641187c911760ab471b86ef11161eec18e8a1f0b2e2204438431d91162baa156c7c911761bbc44588251f060ab43dc831d0a724b8447b8b23143d23de27885972055230605c8532917728bc3778a2c915f1a7c589488b8cde1e2243bc5771931211e1c68b3e902f1e5c69f4803a186292a3c4c80323121e2400790c2900746243dbc00f14b11e260078a4a8ee7292452b86ed14a11cd69408a488cff298c2e8d0e122111656330861a841f01ec0e1820e898319c45f3446188924be21ffc52910aa3b0c75e437981da304a18bc42713b9057e721855901aa476c29740958aa64af404a8b1f0cde057c04a8b1f0c92154c57c8823062e37cc06480eb001e101488f92c106f20f8c1bf83ff08c228dc93f87f488c31f5c05d80c908961ac4799437994be290452590e71ce1057e04a8b1f0c92154c57c88230192003c1bc8d9f02be297c5208a05126e292a0afc28d001e0de42a9809515f2208c18b8405223e015c05d8df3019203ac1f1837b07fe1fd4378815e880b2ee497b43ff9046154c28a9297147d0de656c80959de23c8404a8df30192003c3378feb06f2297c4f88a9114810de604a800f1e4237cc3378feb06f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2044b2806300ca012403380470096020c46a808512d2154c1eb800911a2021e2258960810b02044b2831b0aa62c1a041c08112ca020c49a92ef12c219bc582806700ca018c0258047009215842ae8b49128a234432c8bb8810702044b2866f01064c3c49c408381062504134894d010e02044b2866f129202144a887d7127a0e1466482e2810b09a44a68083128202144b4808112ca19bc2bb8c5705c738344984083810e02144b4808306fe0b8c5c842699292021c04089650aa64a3449c87990cde2c1449a808512d21fbc134857712a22dc43eb80bd1646391460b894084d302044b2866f0aa62c1449a808512d22c8c6488940810b02044b280850cde2a4a042c08701022594042808305c20c6c1848941078224e2043cbd101030124025806300ca019c023808711a209a432b89610c9a256432d89450c921dec47488a909d602044a0883311de321431d81850f8237a2040c0811bae25a2040c7cb0092012c031806500ce011c04388d104d2195c4b088270cb6251400c894111d206e40408939115200ac1d942698092012c031806500ce011c04388d10ef609a2043c8a900ce0194031804b008e01246f08961010e2354133c0bb14fd021e0438de112c222a49dc89350efe099c97f894484cf021c9dc89351292099c757893084cf057c6ba40879152021c49a877f0f5237844b0895d0cba251413389591b6624c448b815f8872057a4aec087126a1dfc134c8a92211099e04389350efe37846338960810f37844b087a100ce0194031804b008e012404389410176099c1348945013643f463388d4810f23a40dc8081127222a401580870767347449e4087836622a4043895d0d921b2c7c883b312924c0c49840878d3a37844b0808712922d144ac8665265631cc4984b458ca22d126f0cde112912dce01586eb16e6231a6f0c77d0cee23a404088a918da1ea44a685470a96251449887c10872378413e88ef04ba03326b0c4e31ac21782474c8e9128a22a405d89491c13151c3d44def89c600326f5c81f031d0f061bf83c091d323a44ac8ae91aeb25344548d749bd324c46f487a88dc302f43704de98a7215142f485b11299343e0c185ea977f1a0c2758d0f22ea23bc802827d0e2600340c28bbf009e179a474c8e91bc325040408939115237844b6837f233537864a08dd70f8a25a26ebc081127222a40428083078237ac1bf893d0fa225b2474c8a9017623a46088931017622a46d987a8982309f46084c67915229fa00cd00500321b5c5854c1186323b8a4aac0bd232123a653f8960826715dc63340f986323ac2040c8a9010224d43bf87a9122e37a407c89411152035c575905f0b5a003409983752335099e45487a881f3378404089351152439403180650092019c023804b01f2385c4748c8911aa19f41808def04ce258413e8833171a40144aa814a91d337846eb894d01f20c044a280451c1225640e68a7d182210744b08def11d1385e6f08dd7129a03e46f989451c12256453e8665083a095c4748d131bde2582704c655084e23a26f9c18d0602157c33e8d09008635e460380d312de01840a7815127d6003426f8ded0ed1378648b8dd7810224d43bf88a90f52018c032804900ce011c02580f9060223ec46a8de112ab03e404089350efe22a41ba839d1ba625b453f8961194619dc13e88331aba1afc4ae426781f237bc32a8961128a1b4480240f98092012c031806500ce011c468826712aa375c07c89609bc340bc6f44dd79a2637a24aac2670092012c031806500ce011c04089350efe22a46e9895511aa29fc4b084e31bae16b4267894d11de15044a24dd78a7242ec6f44955873a25b404089350efe22a484689611bde2d6a133c0490096018c0328067008e23440408935115243943c68def0cb625644b08945039a320c8208dd281f322a453d408185f6375c6f089311bae22a4040808301f22554133924c81f324c46eb88a90102020c07c8dd71152019c03280630096011c0248b7d0f1a23526ebcdd71bd336cc4984dd7922e32be17d8404976306cc6e748a985c200ac5d88de912720b9c17682eb126a24c44a0818d1bae09f441984c70a560dd442784e91bb625b465788a90bcd32be2578caf0fe9376e27488331eee0e848ba800d0bce12bc8874dd7813625846ed896d128a19743e28dd69bb7026c4a289610cba37cc3778ddb12b937ce04d89450cba3a7a6f4cbb11bd224c417982f5126a25046f98e0912c237bc74f89609c13019c03280630096011c024827d106638244b487791c2e44043248e3311aa19344aa81b3171a43e2719c70f00e538be33b8b8c9c2f38244b4877904fa23bc4a280451c5e44026f9c6eb1be6258413e88ef128a011470b8e2f8c9219545f489589c2f37cc4b08dd71c1320cc13e8dcf06c606bc61b8e019a6e062c5b783f69be71bac6fb896d1bde37ca6fbc81f073a3dfc6674de997620b846f0893505e21dfc4a08de912c237bc8804df38dd6020404386f112b207343238b35083a19c422c89449bdf195c3288955191225626f4c2e11762378449a82f112821dfc13e8833098e374c8c28d5e9bc310144a680bb1bd237844aa9185205937a605d91010c923da44b0865127be25626f0c0bb128a196c5924bb185c22ec44a082f505d60bc44988939126a101448bc91712992ec65d88de11272) (q (ReplayFast.packedGroup 6 0x24221d3c1ad12320b34595436b835a2464166855b0cde4a3a166c2cd122a20b441188310aa6248449489010d6206b448c8f89151e23d2166c1ad123229ac16642cf8aa62bc2166c8f9059a0b8416788f5001e24b43cc88a2859f24c4166831112020b84018802f23250b360d688bb123106b61668939059a06b4293890d059e0dac48a864f16b224121b5c527121a0b340d682cf0c922424016802f0f761ee417085390ab623c436380f711e90b3e293890d059a00c4019911d0bea17b448e89150c661f3449686f112790b3605d8925005606b4293890d074e24b422c82cf11e20dac2eb83ad11f200c401782cd05121f4447e45d78a4e24340d687cd123a17d401583ad11f20b9c47a809b12924cbc88e43ad81ae1e3c2eb436b92020b3c47889250a4e24341d3892d006200bc88b87d111f223f41bb836a859f149c4868925074e24b422c82cf005618d2167c925106a06b41d3892d08b21ebc0758527121a0dd416788f9075a0eac473800d0f8a24a42719343280d0b3e49281ad074e24b422c87af005600c401782ce906b06b41d3892d08b21ebc0158031005e20d41ba839d059e23e241ac527121a18d63e6891d0bea00c40198b9b0dd618d22dcc5b921e51ebe17682f305ea23e447a893312011e3e63588e688b3248432883a7125a00ac0198c8b0f9a24721d3c917074e23c441a8915006200cc4a286bf117a23421d3c3a711f200ac3128031005e11643c786550c9a241448a80430f5e0b3c1ba837f098e24023d7c8f905c20b9c9df88f48f1f00ac0d680310066243c3088633123a2454375917088b3134c27589050caa00b4019878f08b10e9e1d38527121a2354232c5ad20bd0e9e23289050caa149c48688d50aaa39341d3910888cb149c48688d501ae156405b84650f5e060c00691090c9219449ab89208f1f151c484446585c2149c48680d7035a02dc1d381830b62045c2f484650a690e9e293890d01ae06b400688e902820e9c3c78251261123a66e98b7b12022bb447448d591e22354468c8f511a2229246ac8d1152e30cc3d48921122a0bd44a4890091a3152c484482f8a7235a20d6c82f124a06b4468881f11aa24b2468c8d1035925261868b0106c319dc0d98361158920463698dca835b06b4494882f124a2044413892d122f23544904835805600c40198916835b20bc492802b006200cc48b8901106a23d441789250a4e24344a48915129a23e441789250ef2442441a88f50a4e243441789250c921954482855103660bec20281ad115a3f040e48ea10a61253641789250ef22404018802f12a22534496837f06d52546417910912492536417894d1249252617082f505d623c420288f8906b20bc4928835125a25244a6c651103624824a4c82f124a1dfc4a48af91201252641a881f1259250617388f8906b20bc49288351202234446ac02b11a923464198920906b1fbc41789250efe00c401982f111a225044908827106a2516487891c928320bc53f8924906b20bc49282f107761dfc41a882f124a34c448a86bf0a4e24343d491090a72192432a8e770c3a24140d484eb081e416c05c8e4d016e0032468c82f124a0bc401588a2905f00c44688915001e24b44178d55124120be4a0800f11a224544178901125a1e5401880330c221e54293890d005e1924327890518ee0c245a988f89283003c496879511a22454293890d006200cc47a86110c9e24142ab8b54927b3bb449049398f2a24c6007892c91a3149c48688d111ea154ca0c48d18a4e24343b289290cf618944848057122215dc4688b23120123463b28c9112511e6e28a815a8a4f234448884f70f3600bc0198931124a149c2cb8935801e0392468c8d1124a24c63cd85151212056e29e815a922f193430848e985e223d246ac0310066194490548d18c4a015a454c5150a76056a44ad0530f55215e3348bd48f6326c429e89b287bb45344fa8547140d0ba65178105146103be3d88577143226d44bf82e901dd0f061bf9373217d0ece0c08fef15750b8e62c8a2480c7018c4e0426987ba021e0ff8201038e40ca042cd4d00cd020e04087b1152230aa040d1210fb9019e56c8a6280cb187c1fa8ac280c7325c4db404b91ce3df2024c7810afe37c2023c08112ca020c023805712a1011e03180650092019c023804b01062354042894d01022594007896d0b2e021c2ae894912262512043c26912d2021c2bb8948810f02044b2800f12da0b8c043894885c702044b286490d020b8a043c08112ca003c4b6826912d2018c032804900ce011c025808311aa0ecc49c830928021f0c468882d010d0ece1d98085129a02044b2800f12da315c59f893506fe22544a043b380c601940248067008e012c04188d5010a25343cd808112ca24c402b8951076625b42cb85a90c7225821d9c081001e2592171c96100c601940248067008e012c0418ead11a909a604089650106015c4a88085020a25844a6806300ca012403380470096235400793ff12d9021603180650092019c023804b01062354040896504d20c54184893512721e74140808512d21d94468894900ae25443e3892b10ad0216040896504d20c5449a82e1010a368c4a0426984d202044b2806300ca012403380470096020c46a800f104620b42a9896d12d225846dc844b11a109a60408dbf12c90216040896516da) (ReplayFast.packedGroup 6 0x6de2258a2b0cde003c07282cf25de16a44cd897f0d02154c2ae8a19008a06dc6e389b510a2278a340c44b14564bbc4cd85a914664a3400489b512ba278a225c00f01ca28cc50482cf1452112c5178681105a16a4624897f133602a440a8a190aa600243e189e30612256240ac00f01ca28cc1678a29089628bc41686811892266c2d486250a2a25944fb8e0f102a1a749f649659412003c0728a33059e28a42258a2f0b5225fc41686811892258693a899a92b301b44da478794121e1c4bf85611afa1e1c4bf85a9145e003c0728561063e0b3c5148a3308963dac51549358b5228bc00780e50ac20b3c51492671f12208c53b8a2a8f0f1e1c4cd8315126a28cc4118a931b421ef456d923c926b1e1c4cd8935145e25464168d18926b0b3c64b8a288f0f02a41678a290f0e31f44fb47878f0e28cc3428c5710de28623c3cc57143235bc18d8c8f0686278a26bc38b1d150b3e16784d71062278a26bc4d71269041e69781b328321e1c022810712cd24be3cc8eda8f7736ac51644d789ae473c4cd4787836619ec18a81fd040209443f28ce9184a467226bd2bf14121eec4fb867b09ae28cc1dd82cf12fe01145de854905de01b44da882d061228bc7928a191ace1e1c8e5828d023a4c5451586f1084e35fa3ddc4d714663d5ca0d899b0ce625744da4673861224ba26bc823059f1e844a889e3001e03944ac879906fe0b3c51584d716ce0ba226bd27d12b225444f18a3309ae28bc33987bb12ba0c544cd495d977a01b226bc00f01ca25444f182cf145648244ac42cfa4fa25fc4ac800f01ca25444f184d7059e286418a852092b34a2c4da49518f4236b451841bf908221cc0df494f83063fbc088412d961604b24a6c6d70fd9251680d816902ce0b624a0c3851ffd221e4438840911301e403b8445002e075a2b5c1751fb9125e92f8a1c89071e9c08842b187560ac211fcbb3190a3f8400640018ca2000409fc6f10f2a3f143f940018f2a3034328823f128205843dc888910921de43788c3525b61f7c3ee813f0442125c2b5879f0002120a4a0c6f11f3108fe378873b047e30e2494c01b125124f617d853d0a96287c202898492731bac9c99188902306cc17d88111f2524c64c185451439160e09f8582925b293c4d082e71375079e08981e7022124a679f8a4e924b1e547a182da92432074659491d8d5e1ab43cd49198f0a18aa48bc877146d245641b879a922325ec5038ef313e514861bf88510a4124364bd8851132d242647e91e6920b2894036899892030d3c1f348fda7ce165c5418a2e808f011c54446bb808e1aea016c02d008e3d9a1ffc02d008e0ffa25ec047005a12f2049c02d008e024a1c7c02d008e0e3a199c047066523ee023802d189910960168047084902860168047014123e601680471e05068e02381a291eb011c74448f1808e4eca474c04726e120f6023883c84cb00b402382648f4b011c01687a48b47011c01685a288af011c016845691b700b40238d4a91ab00b479848d1805a011c76148bb808e00b462348a9805a3112451c0471c7d21660168e2290ab00b4725484d805a011c7334583808e160a425c02d008e37d241dc02d107500160168004906f00b441b4849805a011c5434841805a011c42c4835808e00b442a47b9805a011c4204069805a011c034404d808e01323d7c04710991e7e023884a8f37011c424478f808e2ac231acc43133117ce38a8b9a8baf19a40cd455ba3a6275a238c68308e1149e7ca915882b706342ac815b1dc906060c080d5022511663d38530875b3a3c51043a79a8e28ba114ccfb136506b640f85af0bc9056e27590bb165203de2d691988063063474a402f8cba2d6a016c031124a02ec484802d125a00bc478854b01ee08a448040f7835a246407b89150cca056a07bc0f7124224240188925005e23c42a5934881ef06b448c866b02b603da166c30111f5056e4848031124a00bc478854b01763abc3d48bc511e903de4848031124a00bc478854b017606b448c89151d5e29843d488f50cb60bb448288f91c6623ba019c27d0cd64bca017c909006224940d689190066248462f890506d600ba019c909017600c449281ad123219ac01989050a8e1ea488082e10cb6245407b890105e240b447a40f7835a24643358031124a03dc47c82e711ea06cc97440f78cd60734450825721263212019c1ad123219ac4848031124a0dac021890d18da00cc480809b04fa23d45f48940806706b448c866b0062249417882eb11ea23e40e68b7d26ae41048fc402f80622494015815b121900b6166890d121200c449281ad123200b401985af151a24142a3802f0c9219947278914805f2424166890d01ee23d40d689190b5e2a344828031124a012c47882f3005d012e2aa804b0e463cba017c031124a151c01740f7859a24340d6891901ee16bc546436b8ce210e42ac918281ef24241b587cf122213c405d8031124a24142a380f70a110dae3e789110aee1f1449442cd921200c4492802b0f3503de0d6891907fa102465d8914806303dc48280311c1e2402018c36b11f203dc48282cd001e1574496803116aa23d2018c90d0f3e00c44a7436b835a246407b85f3120903de166890d1212003c4968797115100be016802f01ed0b361d3836b11e206b448c82cd1c7a2414016802f273a136c47a848911b6))) (q (q (ReplayFast.packedGroup 6 0x2020cdd0270fb62f043eb80ef0aee003c0728e0f03360c447f5419b8d0a066a188cc9107c50b8e3c888e6820b110416a853681ff4fc400640c18f06245a035cb011976104c427403581c201ac1888035001e0394146837b018203fc4cc87c9167e03ba07fc8230aa61ef4170886f001e0394146837b0cde0c2488f8fc31636263a060c28d0182208c3e38b770aa6003c082801b01ca31949ce8d488183003c41187c7020a006c07283bb062a1ef42a98084806b0c4403580e10182003c072828d05263bc408287650f8e006c63287971bf200d44be40c180d60c4407082e309020a34198828307763bc407f828d001e039408287c70036122c6818c650f2a447c4fd8a0d14860304457448b801e1f2407780e506f62cfc2458a070cde21ba245c66f10de27d432c8a1f13ea38d4457448180d60c441468331050603840828b8486231f2c07040c18c9221c2035c0e10f96038417188230902370407082e30902122c6b380e105c60a3424080c10622003c77880e500d60f5c4ce898114362ccc4db406b81c20b8c24080c107ae01aa2bac7fb06ea3c1416c406b81c2208c57a853905c6003c24580ef01ca27e450d806b0aaf2cac51b43119e6a3ca479b83d715b6286a060c0c11e6e3ca43248f3506c60c443e38adb0bfa27d471a9237140d030614685570f8e0414508882306362cac3de85530181155e007848b01de13c42fe81050f8e208c18d8b2b0f7a340c2a98d49159617f473f89a089031f2441185570aea1b1c4f2447f8d221a4c240847f040e081439a879f0af2408239ac84d0ff6167442445758f8e15d44f445579de204144f589dd0f8e27a42ab828d13260a0c4bb89e5017641a44ef80a90a921cd454982e11c291cd633d89e48aeb04144f589dd0aaf196434f85ef1626277a171ce0501c3038459d80e105c6155c6cb80e105c6383c342800f14be270485f879910b62af452442e385c628940bd87d7001e297c8d589c101c215745aa8f5722a90b8e0708e0f05c5146e782892485c7003c52f82e3144a27bc00780ef14be220406e89c109b61cd2095c529049a2122070c80d0a362894007857501c204ac52f8a5709b62424524451b8f6e146a406c5a90a3728542ba80ef09e204ac9cb8a030176262c2a4851b1d1a269a28dc0e109b6038417f8a03142a262c2a4800f0aea03bc0958a3f14be458c524864f21ba355c512851b115622b47e0814f246606e40e48611083a420228dc00f0aea03bc52f8a03142a262c2a48a4901c20bfc6ab8a2522c6154c28d90d703be1cd45ff457581c205ee26d805681c315d40bd80e10a7227040078a5f0aa6203451987d7051a435478c89ee901b262c4e08a250186003c63f8a5e8aeb05ec07089c100ae154c4068a2482f71584070c17b01c215d2339c67302f915d65018a150aea14ec512817b0f6f16a404a457582f621a450a800f00ae03bc278812b147e292452f9397140623943db8c610aea16a49518a570342067c66b84210f8505ee0958a15272e262c501854902f62214434c9a716ae435c4344885942a02a43db4869801e292442dca5f13821e648b5480d942a003c0778a03131615247778a5e82f705ec7c489a68f3b1bdc891417b801e27044c58b57217e27bc52f87990cde1e742b387d7051a2b5452b8cc923de304c0bd802c8f3b04ac5018a15131602a42a4939701761e723dbca150176015c3cecae301dd19ce03488688c97132c16d849b82ea2dea095c00f14be126c51287970c9604ac33987d30cf3006c3fa46738256126c512800f207904ae1eb812b001e19ca325c12b07ae003c325867386ea4b7c85f464b825632a4977882d09364a2c8ab412b9492126c512800f14be015c077812b0a722c3c9ff8a568257126c007805714be04ac52491290f6d126e776812b012a154c24d8661248a2b0c0ce940128324ada24dc553001e458c5249401174a45aa095c00f0256155c752867918ee0b8452f8309062a270485f89a70f320a0458d446d901a015a095c12b0ce6192c33c849b1b3a003c85f846d22ad192e33986791b3a003c52f855d161e1cd456444b58f3a192c5c185f7096a20ec442443d887a41ca40ac6d31c251f9642d884888db06cc3378b050fca187c23681068f87029405589148f0f0e849cf473b93d60bac4de46818f4e0452246c48d1481139e34184e708f5124e18c849289c3195c8844437886e138423c444b83fa08bc0ff42e98c9a286a167ca09167628c406b8a190a7a0b3c419882713c628cc183826513360bc472442cf94120b3c51480d714322cec51883071be609944f1916513350b3e2fe84eb0abe010c34187c126ae11ec1fd83f5232d09963418f68836f1bd442440ef836e19bc0778a09059e28a44118c9316ca01542a98c4912fe27dc4b08a18836f1e8407782e9059e28ac0db800f192615742a980e504ca27da0dbca2b089606dc07787a105d2003c41180e50f7a1e54378830927f5112e34289f70f4203bc17482cf001e154c072826594321bc49d841b781de1e841748a09059e28a418d8f830f8e1a145168ca713ed03be2258a2b1e3228cc1678a29036e28bc3588787001e112c515866f01ca28242c0857f119a278c340899b126a3e242a9855d143227dc02288170cb22d2c1328c030e7606743758ed701dd1a064f181b7145e0b3c5148a911465) (ReplayFast.packedGroup 6 0x1dfc1e185af22ea2864884864904e619821e1ca2f078605e40778a3105e21dfc3d48539103617a427589f70a8e28221e1c33101de28c4178877f2212192433683c304c6198450c8a091d5e445c4bf466d982626d2330c0ef14620bc43bf87a90a7215042a2881b13ee25fc2758bcb0ebe1c548ba8ff3001919666368a088c572824757897e80df1df403785010c5518f60778a310b2a44243248caf00860dac1898a2b23c217263268a288b2b03bc51882e105d610144da4569951a27da244c0ef1462151c2a589f7013625fa22fc0ef1462195c67d8a18875303bc51891012212402c17082f105ea0ea44da43d58f9e03bc5188779175226d4880910905c20bc417a83a9933625fc2028a090a7a28620f3c319015e043a0edc80526320d740b486630c7a10cc3c981db14ea117422f87ff0bd1076e98c835d02d205c4331863d086637f40e38b810f261f3c1d487c503b6104c22e845f03ce02bc2c885e283b737f4331931906ba05c40b48b810752010c30f81db1b010ea63e283a107520dd400791dd22ae122405d87a907a9158e00980e08aaf0e641f54549861a40b229fc1a90cca3f92290c1732475136e32a8c1e89171f6c01a4481936211b6009803488d302ec3ef446789c613a4419922d109e2e540b4818b16f63e3a1fcc5470da225ac51443d78aa20f5a0d6c555031a06b21ebc4390cd230f492288c087ab26fc4c489d71426377c4d243c7801600d21e0c39f074200341e3804f221d0e9e80284c70ac902d605a8ac487070c646b1431f85f213a42718dd319cd0c6e414831196de0d9c06442ff956a34da0bdd1890dd605ec36b84e904fa44f20bdd1891052042e58580c984fa481a04ac3e50e9e0fa2041c3831945002e00989df00ae28340418095001503061bf892e8147281c6ab89f2812b004c504800f01ca02541d386f1014626c494592cd2801028e3ca8ba0812b19ec00780e50526004c4168b0f0b523e6c8c78883121a281a005c083001e03940098a0d0f2a015c50489df0fb6282c6cf85ed001626c48d885691101002e416800f01ca002c29c855d0aa627cc5038d6711162ff2041c0131922277a031c37f136101564d080a91309004e03188311b5a018c418805507f2004c79b8a1b010628ec418800f01ca03bc9ff855680ab004c03180551e6e4814041809501de359c2bb84690f0647643588c4b13fd025698280638026018c2a9809501de3e2402b40958aee020c04a87831b0e1f5489a4063812a020c0318a211436042c35891d901dd018e04a808300aa1e0c03180c9147627fc234840902160e9c85540638026018c17f809501820dd416c80bd014601543c1817b0a7621dc4fc417b801e31fc072410b82f6018a060c00f01ca018c59f80a382f603ba031c0a3001e353404a87db01ca0304077857711ee018c2cb83c10fed030604a85c88147003c04180c90a7d0256041801300aa041a042c00d0b5a501a041c951002502060c180d3022d00a600684e30b5a302a00dc0150f4d004e00d94150025006e02a80290026006c00780e50f061f6c0bd84db01de4b1c94a8feb09e202a42a493d48053004c00d80550fb6003c0728561005220b4064809502f64a3406080ee8027004c41888b9002620c400d800f01ca1f6c040831b16561ef402b8feb0aa603bc5388dff0aee20949ff8aa28103006c00980551b8d019e24e85088027003c0728013010220b403385a90103020400d87db0f06423c04287d70105021602a801b0102021404a85610fb6003c072831f1ed636ec02b88fc810b1f6c007908f01ca122405180570fae0a347e18e4502161e6416480851529042e4db86b11b21028e3ed87830105021637581b90145020600d899d0fb6020484786b10f0646343eb88e3051902064169251105a004c00780e500cf3dcc2a984670fa603ba009c01300aa003c0728067012a158c04240678b52004e00d800f01ca019c233801280cf006c2a9802700ce15dc009c01301dd019e3ed8081211d006e3ed8783003603bc2bb80670216154c58783d7211e0c441eb801b01de15dc3c187d524010c465f98e2a8217019c00d80ef001e03941eb92bf08cd019e33d80670aa65002033c10b10ea006c077857709e2015400780e50f06019c4ca899912e215242cb83d50fba0ff434e85951fa5019e18880ee8037015c1eb801b09b6003c07287991a9a263c395848080370f5c3eb828d00ae015400780e5003620b47cd8e0300ce1bac6a840678cc237f470381db00c9006e3eb83d70fa6015c00780e50036235c6174055801e03942ae8055161e3a946cb848b01de11b46a680670fa6158a245c7db0aba01547528b0f16aa365c84787830aee48045f987d51c5512063b787991d39119e2b38311132626644b88521131d0c4618883159ee225da188c5771ee2315c4f04055967601520cdc1311ed901562ae8b5500aa0a34707819b133a268c1828992833715745aa80551c1e04c41468f1f03361e0c188898118b625da188c19b23963fd44f2419b8192261c8e589ea80ab15743ed87d703362cec5aa831110620c5402a928308cd015600780551fd5119e00780ef01ca29c49e98466862b0c443ed800f03362cec3eb80ef01ca3834064866d018337fc9ff80c086232cec2ae8b550fae03bc2bb8311134632444f540818f060202188c7830aee)) (q (ReplayFast.packedGroup 6 0xfe4519836110660c440778a3100d6266c263827d11de25fc3af89f70a9a2d1a3a8c18d12fd173e4858a3487f30c440178a2f0eaa20cc434886f07f2173c3a883ea90df21a40178a2f10660c4417f87ed16de062c13e83ea90d300bc5178833161613a436b827d0eb91d5641987551616163427486d70bce0f6c3ae4755906603c41fc8b6f0ea2360a1fcc4e910663fe409687551cb503c641982ff0fda2abc5b7402f81e228cc3e5886901e228cc415802f00d6266c0778a3105ce0bcc4da897f031a1e4c85883f890d321a4438886f136a220c0778a3100d6266c3bf939314fe28aa441c0ef101e28c2438c0f114661f1451a486f939a389c516486981e21f1c51940f181de28c4035899b0efe21bc0778a31062201ac4cd877f01e228d2017c0ef146201ac4cd877f005e28cc4348a3510df03bc518836110e121a60778a31005e28cc188806b13361dfc078c81f199e03bc51883610e6229fc43781cb145500be3e2806b133603bc5188a350c5603c40778a3100d6266c4da82e706221dfc18c82ad09ca00ba1e9cb5b146903c6078897f06220c041e982ad90562c2c5d783e703160ab21e9c0ef146201ac4cd82f309ca33ac4fb40f190560c440778a31060606349848baf09ba13944fb8271001a1f1c8498a2d039a28ac57580f114310c460778a3100d6266c3bf83d30e9e0b9c1798a33136a25fc41583991ba606341888a2f0f260fe426184df0bca27dc29c93368f2720ac2c78d370b1a0d9483543f9831a1e4c2f34311905609f4271831122210f4e1ba806b133603bc518802b10d228d41fc8a3307a6220c51784e309d6374c44289f7136a342c56b85c5169e1504016488381de28c44348a3507f228cc035899b0efe21c6398887087a722bc43483f9146628d40778a3100d6266c3bf83d3110522be0778a3110d228d41fc8a3300d6266c3bf8833110728bc438ca7f145628bc0778a31121619747dd89f71cd61caa1e9c0ef146221a451a83f914660f4c767875e87f30f4c035899b01de28c441583f910e228bc888875f05fe2dbc324818b0bd614e4872487187f221a451a83d301de28c4035899b0efe21c40778a310e6220ac035899b0efe29fc5158b5b0f5219747dd89f71cd6481c8ee4871905600ac58583c90b1a2e8c2f543f990d228d41ba88711ba626d44418a2f141201ac4cd80ef14621dfc27589f707f2151c5a38ff8910b0e4c85148839d321bbc891487181de28c4035899b0efe138c26f8a2f005f00bc4fb486987a60dd4035899b073a0e5c1d0839f22ea342c00687c5136a207c0778a3100d6266c3bf802b059206e4434886f1e121d7c32487ab0a7217a42f0818b095e1642437c0ef146228bc53f9109145637f47dd486981de21bc51843d381de28c4035899b0efe094c1e9886907420034437c4e309be28bc97f89f690d328d40778a3104fa28bc434806b13361dfc53f8a2b272626d46b6865d13ee39ac50c9375141121a60778a3100d6266c3bf827d01de28c47dd8b5a901f29ec51443d384fa28bc1ba80ef14620f4c5198e99206a1bbc55c43d387a2094c1e980ef146221a48ba880e90d30f441e98375146a03bc518802b0fee164c407d3430bd114ae552897e80d714ac51a806b145e20cc13e880f14561c34836866b1b8a1d7c616922c901f01ac51788330a5628d45df89f7101e0d840778b1d1461208e3bc8361221114ae407836101de28c441189b5121601ac51780ef146209f42958e33145625242e4485b94521934515482380d628bc41980ef1462208c3758ab9152a0dd44e6834d109b09f472e4823901e0d840778a311046242a412c6b70f3d208e0358a2f04fa14ae324806b145e20cc3af8dc51aca213c295804508cd01ae4078823145203bc51883610ef22dac515910901de28c432e89f7061a01aa411c0ef1462203c1b08a7a901f28cc4ad8a330f7a067451487c7145a03bc518880f06c648640d78e008f7b06cc4ad436186c22822244c4e50db9117e6ed884e86c31d3c0778a3108be26d417582ed13c625fc04d8489031a27dc4118a2f24320d84514865b0f79208e0778a3108be26d4176897f0e9e0bac4f1809b100b317c4fb445f8e9e03bc518877908be12244028a29191228ac4a48a97145d203674d883511e9201622f874f01de28c44028a2f106609f418f87bd0c9219343af8e3314551ef607787bc900b03bc44b8a308b2b201450c445f8e9e0b840778a3113c60bd44bf8595143214f43ff8a2908be28bc132880593ee196c67d47ffa6ee40b23dec07f14611d3e3a7899a8f6f1974592479381de28c4015859322ea28d43f987f706ea131c51786f1190628aa3a7c0ef14620bcc4bf82e7136a0bc44f1874f0f23035c635876f81ee417a3a7ca0901de28c450c853d05e625fc17389b505e2278c17087790e9e28bc8808a971f763224515474f81de28c4689827d1066374c9bf8d5e8e6b09f4074469181de28c43bc8a190d221cac0778a3105e20bac17a899b136a25fc0d980b524991cae0778a310d8f196450c469181de28c43248675164a27da342c3211a5119b63e58a328cc30c4c33e938687870f0c0778a3105e21dfc81b87a9221228ac32e89f7141214f47578a1906d625fa1e1c0ef146200ac1e18a3506420eec86c8c6506620bc41de8243077e056432c802c878728bc0778a3105e2) (ReplayFast.packedGroup 6 0x9241c742cfa7121e9a12dc0bb220103be4688a9480df00ac3c6864d05c22d0468f402f805e0ea2035c4d50de61ce2017c02f00de01ac0778a310ca219742b48a2a805f03bc5188a09143214f403787310efa00bc7dd9100805f00bc4cd80ef1462282450c853d0e560b843ff402f81de28c45048a19005e45944f1406f84b628a451782cf005e278c348802f01de01bc4da8a0900d6278c518905f18e625fa12dc2cf06c203bc517806f136a2824518825b0a7a151c50c89f707ae34c4515425b859e0d84077825b14610b3e51982cf005e03bc517806f136a28c450489e305c20bc417a899b12fe0afc13284050b2a28a21acc4eb0aa2501a167c06f136a28bc41387c5146a00bc0778a3114121df403589e318da33d43d48c73221228644fb853912fe192427593570bd20b3c65783070086060c05b8ef680df03bc5188a090efa00bc4f182eb00de266c3d480ef146228243be802f13c614f42a58547143225fc31e89f680df00bc4f183c3139a19b401789e3078627340778a3105d62824035802b06b214f42a38a1913ee1a141bf806f14561b8460b4359805e278c0778a3105d6096e53c8a0884ab20d445f845683e7214c0d2406b805e03bc518802b0b2609540358a1907560d6451a81f304b60d841db83d3145619a464e897f0f820fec60793f287a70eac12d802f13c60d6451a806b06c203bc518890b0d2217221dbc25b06c203bc518806b14324b5c4fb425b946600bc4f180ef1462096c1acc06b143203bc51887c506b228ca1d5c3ab145601ac50c8a09145e03bc9de8a30875700bc4f18255075603bc51882eb05e226d458b899a875701ac395435986c21962035c5af146a00bc4f1859300d622044da42b38eb217343ad406b81de28c401789e30b5e28d42c9802b06b20acc32485af146a03dc12a806b0b26427429692d50faa1eec51542b3856628cc1b080ef14621de42d783d2856700bc4f180ef146216bc12dca350b2600ac3e5835884ab164c01789e301de28c40ba82b300f6096c31583ab146a16f412a83b7136a0ec417587cb0a390f5605d8b5a875703bc518802f13c618ac51782b300d60eac4da82eb101e03bc518802f13c64c643e28a2b146619441ea462b856618ac400871713ee13ac983471781de28c403582b30c5620042d78a190e2e28a43bd83ab136a00bc4f182eb0e47196c9e8471781de28c401789e3075626d417582530e2e27dc2a086770eb21b445a78a328e2f13ac33a875e8c5703bc5188a350b2614ae01583750fed14760778a31121628ca1dbc02f13c603bc518802b07460d6645889cc856705d4035802f22ea03dc4a98d33076e132c1598a2f06b228a428e83a9817600bc1d489e28a3b03bc518864d155a28aa1acc02f13c61f2c3488a32856702ec0778a3100d61cc4159851d1f7619449c98a2a856700bc4f180ef14620b841b082f11466266c1ac82b3033a06cc3e38f388a3b03bc1e98a3080d703bc518806b146a45d438a8723145e28ac32887c5104628ca1fcc343125e0a0428e406b8dd6164c0778cf1146100be0778a3100d628d4017862b0b261bac6784255945e03bc518865d0ca227dc5748a2a80d718ac1fc8a2f005e03bc518806b13361dfc2d7917514321c8c51586510e2e14ac017862b22ea0954404881f123d1c5e017862b22ea0954404881f00d6266c0778a3105c20bcc3a883ec8c5701ac3158a350e2e1d3c3e28a328e2f0fe451780ef14621c5c515806b1ab6266a38bc62b146a0fe4517802f00d6266c38b90351a5228b45508a328d8f0c0c577462b8c561b1c519462b81de28c4035899b0e5a0634315472d81de28c4035899b0e5a1e4c315472d8e5a20ac0778a3100d6266c3bf8c3b0bc91cb641587430fde0fe4017806b133603bc51882e705e626d44bf90b10f2604b42f384dd001a374c39681cd21251d0e1fc8a2f01de28c4035899b0d8e28cc415874305e625fc0c687930bca28242af88048e871b1c51983f901de28c4035899b0efe2d6c3d48fbb0a722f7c59646c787f228bc0778a3100d6266c1b087430cba19444fb8a2b151a1b1a3a1c36101de35b451843f9805e03bc518806b13361dfc41983f90e861d14519836110d215cc4378cb10bce28d442d8b5a90df00bc4378a350e2a45d2437c02f07f21d1451988690ae60d840778a3100d6266c3bf8b7310b644223a2c7430e8a20cc36b8b6f1616163c0c583eb0bce097c0ba84cf001921a61fc869d01de28c4035899b0efe1f7242dc3f9005e03bc518818b030a1b54642885a87f30fe480289f687f321a41fc8a3310de20cc035899b01de28c417382f3136a25fc689818d0f26374c73285ce90df28a4035899b01de28c432d877f19c228222e7c83319aa04b21fcc0ef146228a432d83610b9e00bc38683f9145521a6419802f0dd603bc518806b13361dfc434865514561c340198c85146a28cc0c283610f522ae42a68375113e25fa434c83301de28c4035899b0efe21a4519886f14563e9c4bf818d1412151c3d582e11e1a04b4438c27d1c5d21be419803290d300bc0778a3100d6266c3bf836107f228ac38683d287f30d84017806b133603bc51890e512163e9c2a08a3512fe28642d787150e2630a4006431189d619d43ab402f80d6266c0178a2f07f213ac4fb831101de28c4263897f0a9a22921fcc02f145e)))) (q (q (ReplayFast.packedGroup 6 0x16ac01745a78b4e00ba2d2c5a5005d16262c4802e8b0f161c01745858b0a00ba243c487005d1f263e4802e8fa71f4c017478b8f1638523cec31310250dbe40d836e87b30e2c3ce426987b209a202cc79500b11c1e3cb870681b719ac06d46e18dc24f52404c553101128a64198d5e8f031e048804a238bfa2eea50cc05d1d4d284e11c8fd8893f0fd424f4a098ea230ba500d1b70b2927de99485608f331e648d841d183a23f1a4f6d16f0ab9278e3a88d4e8f8719dc9c1406b8ca601aa00fc01f0f85204633a881091f30bc469e48c38f2a230a132c2fd04c910364158f0c834719f420640cf8ce2033a011c02311f1008601081a2920f157c6bd41db920e076a363cdd30d8d10de3348436926f19c449b49d78ce24bd24e6c2fb244126fe3cc8bfa936b20745df4933903624ca107c077041d269617c91fc93371c3c6614989809e2eaa04ec665013925fe2a8925a803320ac00c49078ce2241a4b6c67d180d25a6186904e84af199412b49678d064d5a4b2c3d71e95258638690168e771cec2e64931926215823d8c7b10c5525762d88c288d331a64315495ba42217324accb6f1f990836106859492a74d2c2b44951a72a16a249ad3c50cb11a1e3438560925f4c742e4492da0a61722493d24b0c7924968c085b8923f45ec2ae4917a2ee16521bec37d078524568a983b6922344cc31e490da41e1582484d1eb076d241659e863c91fb29b431548f794de165247aca730ad111761fa845c81a3034432c48e582d249aa471c40f1da91f06441899305e625dc46086c10d0e27844f5865119f6277a360c99305e625dc44182e101021f044ee40818086157c04086c08f830b84441899305e625dc3e080d320a11f06170888313260bcc4bb8fb913c202ec3e088e1990a22823e0c7b713d51b060e680430d81130602186710981126e817849b115d15c62b8802e8d8319c482884c1256a4fd2265c68326ae010c04084eb0f82209c00684cd09961d5c70c932d0bc21b045ee44818ada1202260c1cd0982112c79e8d5291af1edc4ca47d78fae00ba466c6830cfa3faa460d05f01ee072445748bf924e2652009c68326ae206c00948b9934e172417889ee915f035c18382da913f295c2e48a97149100260048e5e874f00241d3488b801224b2441c00926a5156e004855a808f00240234875801231a2437c0091ce5204e00488128207002408140978012025a434c0091ec121960048c628c2f002430b485b80124e42429c0091d8920c60048eca905b002487e4823801245fa407c0092289202600493ee900b00249c7480180124d9a3ffc00926351f9600491a28f9f002492947bb801249523d0c0091e351df60048fda8ef700245ba4765801236123a8c00922311d3e0048bb68e870024533472d8012364a395c00910c91c5e0049112864b002419246f3801246fa370c00922751a4600491dc8d0b00248ad467b8012432233cc00921d919be0048c3e8cdb00245f546678012238232cc00913d918f60048a4e8c5700244df45cd801229522e4c00914b516e60048a008b5300245114565801215922cac009142515a600489a48ac700244c445618012291a2aec0091479154e0048a648a3b274469889ce89ab07ec18c80448917069c8e144818f5230cc178899c88db2d444db8c331371115e3419354885b1a0c021855f164d047e08f879a880b002482589bf278227b21fdc009137e4d9451143d380122804509892314790f1e1ee87aa86f3002468a428da63a174210bc00923ba2d3a08ec0092172296a083c81b0bcd039617a898c81c32e6c2dc80578e2a003201ac5af060209f41ce8bf7179a16e4145401380861a0c3e784eb0abe45d42f485e108f605342558590801f1c34450400b801227c471d8ab913d9002600588311656015c0708553001200d43ed800f001620c43988dad00250026236800b00122842070c46d141a00bc00780e508da281c070800b1aae4b2c93240e181c211b44f940e19c1e002a009c0e10026367a076c7cf005d009e0908326801700d4009800f01ca002c14687a113be0dec0768997004e4bbc7c485531bf231943fb89290fa6222a013c0350026003c0728057005e3a8c01a80130fb6003c01394191b3d03b601a801313be0f1c0838a1101da25ec2b092bd1522282a076c03500160a3400780e50cde0cdc1bd80eb05de0ef41df826301da120494692cf184503b61778e0b01da01b2083c03500160a3400780e50026277ca0a85a909024a744bd8e0b06f201b2005c11d006a004c4ef92cb006a004c1e98107001612043eb8d67141a383c48841998332085a105c7e5041504763d0811d001e0eda08ec035020e12041bf80130fde0f4c3ea82d2801704741e9846d01ce003c01a855300161f6c4cb90d71b3d047608e80e70eca158a08ec3d3020e1d9467280e1002604721e9c46d001e041c24080e713be03941bf87990fae0f4c333918f11161fda1e9c1070902039c4ef837f0f321f5433c4309920a278208ec00b132d041e2459415020e038400980e7023a0c240078d9f251a19bc98a8875259d041e070801301ce0474a00928b01c2004c2ae882d07a6041c4cb43d38cf65004945830910ea1574416800b008a4c521e1c28d13ad0ede0728a5c847709e411d43ab85fa001c9cc842c875310d4006438f839a2e9c6e98c8286c3) (q (ReplayFast.packedGroup 6 0x1f2c2e4441b814216e21f0c4eb199506961a580ab1e2104e61b9891c8237046c1db813d0b2a13c4315863d0d3a04e4004868b27721e642b44139827216a4527813d0cee046c3a783b701de1a740d286451766003453883778cee20cc13e8185171a37720d2ca4f027a19dc08d80ef0d3a0694419827d200a2e34934834f08362a1c0c59380834b1d3c53883b68273293c09e811b0e9e0edc2ca863d01de18ac2cb81a5027215841bb85691ab21df43fd43778b2e15dc278891918ae1fec32c856306530dd426341398e9e18ac34e93b90ad20a042ca85770d5a1abc27880bb0d3a17e43bb85fb003e04e20d2c11b0e9e0edc2ca813d09e218f405d862b0d3a002434593b9026f31e42b4411b8fa203be2ca80bb0c7a1a742ad81a50d461a943ff80ef01da2a0c2788aa681df18f435285c90d5a1abc2ad83c30b2a02ec3158667076e1d3c1c283770e9e0edc35285c90ffe1a8c0d2855b078618ac31e811b026e41f4347869d0cbe3e140ab866701dd04e62ca80bb0a220ff465e40ef870a0ca4191813901de247209bc3c30c560edc1c288d10c79046e35285c90ffe069435188330b2a18ac34e84ef0b52169408d81370ee21a5433a831123820f823b8c69d0cee186a34ac5a5026e18ac250867707c111f642784e918150f862d283c3076e0e14419861d08fa06343e18585171a15c41ed83e10132236c15a856888fb20cca09806104f62acc3ac825f24d104de419865f197a3e140c294130f85046e2ca84ef0b5216943b886a50b921ffc0d286a30ab60f0c31e86670d3a04dc2c48aaf123a13ac42c811b0cbe32f47c284a1024e15c208dc63d041218ac1db8385001211f42b8811b065111f623e869495270b942b148db8786046c87f46a58ab6165405d86a5152521b656387c88d4b069435183c30c561a743e283b7152a1f141db86eb0012197c7fc46a3878618ac52785c90f8a0edc2ca87c90e9e18f42e6855b0176199c1c286a30d4a0dde27885f90eee17ec34788db065106961e1862b0c7a19641bb81a510d923c63e2874e834b23c444185690c560f0c32c83770b2a02ec31e869d15461ffc2e485fd155a206c0d287a10cf61c3432f8961173a4ae43ac81d900c9069635785fd066218ac1bb86671db606e44b08561037632e405581a517a52ab62e486590c560edc65183f895472a8c3e44aa78ac21e846924aa38b2a13c42ad80bb0f8a1d3c3bb83c30cb223c42b483310c560ddc2ad863d15431a3c19148f18ab6165405d88f10ffe2a4e43787c50f921d3c56348f18c560f0c2ad8595017618f434e81b311e238b42b087a10bea2a4c56380ec9527196431e856106ee328c1db48f18c560f0c32c83770c7a21b652785cd0b921f141db874f1ca106960d2886d11e12a267798560950f20cc064867704fa2f94022926904ba07ea541c65f17e12a0668285a894ef1c7c2b141e7830e079a539c1cd212d135613e84d51e3922ce33287170e9e095e12b81cd047e037c459475b8eb618fa538c77d0fe91d6e0dc80c08c8b199438881cb04e619143ad845d0c3529be19783311e2615a2123c59501762b1a105c247041529b6713862a94d719946ea4a67967e16a2532cc650785298e59783c2859f38742988f55059d29763e883c2879f20a41e74a5b98ca1962468cca30ac11d0e6d585608e4315a44508742804f1a3401388d0885310a470842e398da2832082c2b10e420b8c0824a558c7a173434f855c949f18f435085cc948f28949b085c88df729ec4d142598fa21f145238996847717d437d8afc843b19dc13c81ab0eb208740d8823a843b096410e4a4786ba269c0988f6d01d9290e32a93d0946b3db44cb4a2f99f626621aec7cd06ba1f144d3901901da15a44ab8577132d0d761ae88e7873a207c47387b5860209f47f3828b07d90d7640f856906ba1ed45188a2f136a265432d8655133a267c3868ce29463131c80747b5934603b43e687c51342269c3da899686bb15a41cf83a1200628c48078a2f146a268c47a89530cba1c841ae8994946b1924801881f0e26138c13e875e94630e7c8ba9003103e063451884e30bce0f040644a31a0060e7c8ba8a31132a06342b489a30cba28d451ec5551bd528d64cc8569146733ec4cb4a3189be157c8044a2f817644242b44a2d903e0e7c1388a2b85c236dc80748e7873a20746b5481391ce037c05c852f087600323e0c7cd0efe0a4c0159109220240dc21782f3102623b43e081b9154e2612409c77f22120b9c3e289c10f9a0a4c3bf910911160b9c3e88aa113551f0629c8fe71a5a00340c6881f27b237da089c31907de053c08946c182f61fea325c0d71502192c70e46318cd24c32265c55101ee404c006442f9326220c1798977085e23044f0442f91061b044f3899305e625dc3e0831700560b8428a863113ba1a0c02184750abe13ac59384cd085e3764265932d002627c44098515126a4fda409c97709d6157c021868308f614542cb89350fb2018412d84130c9a27923ecc1890b12178a318c6c113ce19543ec40038c62092c0df800311d10c5e20e905d08ea0c5c4f047d981762c92136cc3313cd0906120826c8dc30be466f436f8aa20dba2dec4f10dc100063508000887b1c8421e45678ace16f22c8c5670fb1162e2b38590892b159c24a448f8ace123a017c58b005d049e093802e8b57) (ReplayFast.packedGroup 6 0x2ec43488110b9219646488568849b17d41db84e30d3a165412685a9066616e406e8b210ea90cce29d8a8b1aae19249698754849b0edc25983270b72093428a83b70cb2185c3fa80830702168a193c079016e035c1ac424d896601ec22486670cb217243578595017615cc2948ca306ea0e0441a891d049a1dbc418424d8cce07546438563015605042b441d589e217d43bb80a10a12064c61c844d121d047e06e85a8815b009c271869d10361f1438990ad0ffd019e32f8d2b1c59009e01385c10b86164c01a86590d3a019c2d780f70b620edc0568d3704de1d743758c850e5a08fa056c3b701de18f43ff816b0e85019e01380ef00ce02b43e291750e1a1ffc0ea9016815b18f407780350cb2009c2c980bb049a019c2ca85a909de17042e185730d3a0edc38b856702ae05d408f80ad10de1ddc3e583c306f60a0c148828f0ad24ce43fd86910dd61bfc37e8757008e19a420f85b8823f18f405d80350cb2047c2e4424d8ae60932033c0bb004e17042e18573006a1964033824d8b0e0932033c5610cf216542d48593006a196434e8067076e159c00490df0eae04d42dc86750ffe08fe3e592390785019e2ca84ef0b261a743e291750ffe1c541888fd70b71009e01380670cee2052033c067004e02b411f83b701de03b417f82b120f61c5400685950b5215cc34e8061028e41142b18c57117a15a217fc05f00b6162a11fc067004e02b42e485a9017615cc01a86590c7a047c11f424d8b9208fe59781638fae0f0a08fc7970cce165c3f08347123a09341ff40ad8b2a16a427780bb006a1964077863d0f8a161c69b858d0b1e1f2c1db87170786165c1bd80ad0ad20cc41418aa10eed02b62ca85a909de0eac0da86910d1e2b12013c59500ce16a427780bb0ae600d432c863d0cce1ffc2ae886f0f8a161c35486ab076e1c5c2cb87770f960f0c1bd828305220a3c3fd868d0dfe1bf40568327004e047a056c4ef066a0ccc3d780231092217c28881630159019e01a80ef0d3a019c3ff87c502a634dc413823f1c9a437c2e982ab84f21d7211fd05f0b2a161c27888270aba15cc1ac822f8b72087e4188c6082a716542c384f1017615cc1eb880520be20c4284406781de1a740a98d3700ce29ac00680df1a6e209c3e2872f0622087c3ae85d31c99087e11791670c41019e07787c5076e00d432c87cb07860dec69b821f0b2a161c27887db0bfa02ec2b9873100ee08f40b5872d001208fc29c8066847f1f1403b816b0e5a08f41db8d370b0e15cc82f8659104e1f2c1e1837b043e165427887db0bfa02ec398940709d620c4033c7fb0b3616743dc889b00ce1af20a9c0ef0b2a00d432c863d0b9208fc3aa82ab001a05ac11e8153076e1cb400486670fe604e62cd859d106a04e2155c0ef006a02ec2b980df0b9221a43f282d90fc20bec3bd423f8ae6017c02d858b035f02ec3eb886882d7197c11f4153856217ca01ac0350b2903c654585a8806b1a9441980ef0d3a054c01a87ed0b9203c42f3831f09c615a46e983e905c20c0c2b186450e3e0f0a078c1530d3a20cc01a87ed0ffe1a9407781850bf603c41ce839907a219dc93440f1831620cc07885e109620e9a078c18b106613a4030827b02d500d60a986a5106603bc2b980350b0e34dc13d82ab0bb203c40b58185190a1f1439686eb031a158c1db83751ba62adc17f8569035e373a17fc4f1017602a43fd85970a1a20bc2d442ab806a34dc13d858709e203bc2b9815301761a9441983eb186e0fbc6e985690606138c2b185e90152208201ac15301de1a743ff803505fe197c7c28dd3030a21ea01ac7ff02a61a9441980ef0d3a0aac2dc8733006a19dc13e876124d217642ab47338ac216a429d87490cee1cca3aac5850b1201823a4c83309d2138c2ec8dd307d609ec3a48061124216246ab83b68e6720cc78a42ab8d3a401212bc479099a2c9a0a9c6a501de1a7415582570ffa1ffc0a984b0899322742b444b1a0be0c0433b90050d16011457f806084af03bc15584b10992095c26482ab0d4a20cc077869d006a417c180827d0d8f401402292b524d100d64198034899319dc258c6a50d3a1ffc2ae87c506a60d8c2e783c30ad206140c688e50eaa32142b0872d1b8613c43e442ab8d4a20cc34e82ab09c61b1c39987650bce1ffc66088e507b62c2c5c787552196132425846c78d3a0aac36386770ffa1ffa363c83304fa357217fc4e310661a7438782ff0eae197c3ff42ab8b52165427782aa8d5b061464242ab81de1ab43e8893307860aac2b446ad8b521a94077869d0d5a15a41b1831f109e1ffc39986c70a7242ec34847339066179c3b283db19951b1e1db88330b0a12ac2cb8cbd0d1e2e343ab82750e5d1ab61db85a90d4a03bc15583c3069e1ab42b1925d0c891ab627488330d8e06345e385610bce16e409a858485570a4c2d4832f01de374c35288330d3a0c8414186ad0ffe0aac2b1818d06064c245cc827b001a0dc4069873302ed0aae33b82aa8d5b20cc58584e90b1a0e9c2f046a581de1a7441986a5106609f491246a59ba61ed2351c71f0b291a5627184cf0ead1a3e32f86750ac22ff42dc468b906621c2322c69d079e03bc3ff87d11066322433b827d1fce49a22fdc65f1f0917e627185a70bcd046e2b488330c560b9433b827d0ac6357444284c681df03bc3eb80ef0236))) (q (q (ReplayFast.packedGroup 6 0x330423a856b182105b6021840f03ce068a077d10111ea22940778982823f16a4179897c81df0bcc54b8986806f200c52c402785e629fa003c0070b29005e2cb9238800f009c00b83b71252001c38b85a9149e17243e48daf076d005e0138a4f0f8a1722003c02714aa293c2e485cd01de18f434e80170b5a00dc53e905d0ac2158c376811f0f9614bc29b83c30f8a0edc3968725000e128431081a9036202e469b8485025a296a003c027149e172434e872509a2176c26e85d30fda04b4197800702da1962070c0bb0ae630842c34037883a110421a87c50b9a16e42b086530331005e0138a55149e1724077869d0f8a00dc070819303aa00e439284451726005c31081ef03da077c0d887cb05ba086c06f82610019075601c933a832710743e2863d087215841db81030e4d038634e80ef004e2954070811f8aa202b2070c037004e03bc52785c914aa173431e87c5076e4174070865906023f9c95782d881c316e453e85610ca6158c61c81b9027215a408f8a6f276d00de01380ef149e17243e283b70c7a29541ba92eb006e0384468413983660bec45640e18c8e0b546208e6f210102b633e8d170a66365405c40378f8a0dd41db80370872234201bc41d0f8a0edc2e685b9258a4e4c2b0402781de1a740138037015a07840f485950272206c0c9855103ca0ac407080df03aa14da0f2c81b09c61c4c85641d585622e4c16f862103be186a0c9c81b1c9a408c07084e3056104e631e80ef006a196401380370ac202b434e810103c207a41db872d001204e4632816282730edc2e486af027213c43c1905f0ac617d4333877703aa39342978193001a10d420d41d58aee1e0c33385390aa207542dc41398b920edc32c8667047a04e40f241e98ac218f42c985af03cb36ac1db41e1806e16a434e80ef006a009c05681010b9219640f083c3066e07941db80ed0cee22f430d861d0ad20f341fe819d05060a941778563002616e42ca853b1fa1079633c865903c7002463241e18b521f441db800901ba1f5a0ccc727076d040632c87c50f960edc39683c300121f241bd8197104e1fb43e587c5076e0024080859501760f0c197865920be158c0cc81e10bce13a400392890ad1078641387c50bba41c447290df01be07a470c4199a0be393483885e4832f3ffc2d441018f8a0edc32c87cb07860dec3968b0c815b00dc2b08027006a03bc34e87ff0f8a209c3f683b7015a16540cc85a7099e16b40cb81008333138c03c87c5076e209c2f385e120e211942af87c9020316a409a85b881e3209c3e287cb2522138c03d82fb05ae0b640809269244a077c078410185f6138c0f281d90d2a03c645585e70bc204044a240ad8d3a009c3ff88270fda03bc3e28037015a003439780f1000e13a43ae875703ea0794584817105ad03c601b869d0ffe209c05687c50e5e03c40cbc4eb0d061d5a078c03701de1ffc3e280ad001a0edc004869d004e209c31e855d0fda158401a86590b72193c07881970f9634d20cbc231065e0d6c030816d032e05fc0a7856303c2078c78040f18d3a00d401b87ff004e209c3f6855d0ac216e432780ef0f8a02b439783b7001218f419785f50cb21d74274835b02da158c3b780f0815b00dc07787ff0f8a0edc004869d004e209c3f6855d0ac200d431e80ad02cf0724413800705f613a411682d6815b072434e80ad0b72209c0b387ed065e19643e581978bea05b42b188af01e105b62b483c305063aa42ca40ad80ee209c3f687c509d608b40b6875d04ba02b20b6c82709d608b403b87ed0f8a0944056c0ad0f92159c2a882df0bd6035c83841678c9e16e41398f0a821b3dc42ca40a19eda165201bc69d01de02843ff816711c200dc03b819911421c3465e802714fa01e467f863b02da0e94086832c82db16442d58571024e3ebc0b782de82d3037c2d88537093e17920b3c0a10ffe1a74716410d82da0b7a01bc0a10ffe1a7401b8e2c80e3197c64292b91fc22f0c75a40378d3a03bc01a80a10ffe197c65e8037176605ac06f85b11c9a14dc086849e806f32f401b83f514f900de11a8cbd11c2197c01b90011472018468b8070806f01e40cb8415006e04368928bad0fca0abc16c40a18b2a1a740138827006a1fb405080ef065e196408684e906b6001c1e181670ad205a46a980c7114105a6141816882cf15a4141865902ce0b6c0b4c3071d52158a0b3c6250cdd043634e8027104e03bc086875d0ec2321431b940d0bce05d4627410d8d3a209c01380a101de09cc006810d02ea05cc607410d8bce059c0b48c0e815b179c2f09071021a1eca050c4e30e1e19ac3ab40278d3a009c27180a1104e34dc056870f055506be55485a8815b02842c3859509e202ec69b863d015a158439685f50f960f0c0d783691a0215a20d7c69d01de009c05081af015a0edc2c380350cb215cc69b85950e5a002411f85970b52209c19387cb09e2087c10e855c843f16e42ca8465043d06be05683b700121cb405080350cb2164c11f411f8f960f0a050c0ad076e009c07787ff035e002405085a70b5a047a0d7c70f2725028631e80ef006a009c05685610e5a0edc004824d0baa0ccc2dc85f50b921abc03d8667017616540d784f10eee04d42d4819301421dbc2b14193832636f448741af806a15cc0d74333806a1ffc19980ee866b315c2b143338ae6) (ReplayFast.packedGroup 6 0x1564066847904c6134c39e405f8c72158202dc2e11106016c807818d03c2492448b805f11161b2c08781dd808619f426f855f1af237b46e6405f922e016c170888300be403c48a81e124921d3c34491c51faa077403092bb09ba1da408741dda01e220c4b6810f98be249202fc6db03d9016e3a7891503c2041c44182e10b9a15a41728563031a016c59686cb111624a408787250ac23f5402f806125761374251876909a216e420e931280bf1d3c02f410f922a078436589291106041c2b482e50ac606343a782e1021e017e02f827703321fd2087c6cb11162cb40f08883020e15a41728563031a17343a7891500f60b8403092bb09ba128c2568fd50bc6155433285cd0e9e16a446585712182350c087861f03ba425a02dc883020e15a4172856303c21d3c48a82e100ba016c0f4826303da1b940fac5cd0d3a1f543e9869702060f0c1c287f71e4e2cfc2c9856103ca16a20f6c07b00f237ec15641e9820e15a41728563110607a44158367070507a602e805b03c2173437282e11106041c02e856905ca158c0c6891503321d3c0f485a9167e1f4a0f4c5ad03d21c640f241e996ce15820f0c10711060b8413e867703c215a41728a290ac50786441827d05c228a4807419986ea0e141f2834f0785041e44182e10c56403c0838199137a09f433b81e1138620743c380570da21b4c0a5839f1452003202bc81d04fa3e746ae805683c318ac0f089c1020e06644de888304fa263c80782e111f220cc074868b06ea0d3c55c86eb17ca1a749e441e18fde06644de888304fa18ac4c7900f05c223e40c681e701d106660cc892503c218aa0f2c6650aaa49646fe81c708b1078632e898f0efe440431581990c2624920eac5552489041e0cc89250c56263c3bf81d52492041c48a81e919b5041e720862b03aa4924083891f201e263c44182e10fb6063440f83e9072e078419c89aa83ab041c315900f11060b8439a410783322494315891f0cb6263c3bf900f11060cbc0f281d5137a23e40c68107122a079c4e08f3b0c5606344c7877f03da164c9a0875283db14ac31541e790662c2c1b3835316de1ff42749169045a4c842e74107a01e220c0c68a2d22ea4a1c27183c1020d07560cc8731124a18ac48f865b131e1dfc44181d516160d943fe87c5122a079c592895083cf220c415862b201e06340cc855503be46b42f284dd001a164c138852b14550756315832f03aa247a0f2c62b03ca079c9248199124a18ac30989b90c56263c3bf8a9683cf247c441827d03322494315865b131e1dfc807802b11f206344198d3f06ea4a1c48a81ed22021fdc29c917883cb18ac8078883031a247c315888305c2079413881cb03f2067445381ef146228ac0f3924883df01dc03d92ec83cf220c0cc89250c56196c41583cb13823d4c35886eb0c161ce4228878083cb0cbc315891f131e1dfc44181e5105620cc4e08d73249107960f2803d03322494315891f0cb6220c0f38a3104fa34fc1ba800d20da05d448a81e903da179c26989170812116a0f6c62b0056013c669875883d3184c31541e7833218ac807888303ce14e447e9183235a421a0f3c62b033224940f3891e83cb0cbc48f81990c56220c17093f104d2021c13e83db249207843fe81e50332249431581e78cb62bcc4c74117822e42d42f241e58a7223f407b85e483c318ac0eac98f0efe35cc4e041a386ce04a200dc94300350666315900f008618ac44182e1031a157c0c981a30232066427282ad03aa270c40f8a2b07d209dc0a7834f06e1075631581a309be064c0cc80431106157c5e4818d05c21fbc0f081e506d603544dc800d04e207520f2c7ef03c218ac0c9888305c206640d184e5055a157c021818d02322f240f281e7258219f447181fd035245620f3c6710c850796021855f05c2220c0c68fa912a218ac0c992490346118c0fe891719f61a6432881a9137210cc1d941e191060b8431581930332068c27282ad09be010c2af8bc9031a078400680d503ca079c22381d683cb010c441855f179218ac0d184df05c206340c9819909ca0ab40f0800d01aa079433881c708ee0ecc20789170f624df20f2c0431106157c5e4862b0346137c170818d0326066427282ad03c2003406a924913721944114891683c3010c03b81cb03863ea496081e90f4d068e80781930332010c441855f1792063417081e5122a07840d1807704e2072c0e18fa907da26e43d3882b082e07a621888e28347010c2af8bc9031a068c0b980f71f51068e2af8043031a04640d1876902a2079c4a181d683cf157c0c6804306d6071c21983b31f5107862af8043031a04645e481e1137219c41b5844b08f63ea40ef852102a212ac2c5875483cb403c4418a2d22ea40220f0c55f0086063408c81d504ee077c20b867d12de11e40fe847b00c206a41fa80ae83bf20ac69b85ea83ab07fc1f6867d1056105a0ccc55f05c2010c441818d02322f240b88fa906d626e40cc81df15be11e423981a3122a19f42d680f7082e2dec138882b216607520efc88305c2139426f800d250e09c448a8b7b03ab07fc0fb867d1472105c41590888347157c021876908f211cc0a8867d002a2f5a0ccc0430abe0b84441818d179205c47d4836b137210c421a852d0f4e00345bd928704e242a448a81ff0352118c20b882b0bd1064e80788831462)) (q (ReplayFast.packedGroup 6 0x7560578738838f135c3f988a90fe906de16087f482ab006c2b483cd02aa17220c9c1a9038e07e20c3c7d5078505b62aa80f703aa11620aacc0907861f74057c7d5000d025626b8848805f1bdc0db401b815e492448b810705ce00bc4d3801b0382220c1708095124a0dac4cc853d112e247c0a1c18d0abe07fa017c02f065e049e02d81c11106033641592070fda09dc69b401b805e0cbc08382e704b2016c0e0888305c202bc92488f5019a247c7f589171f16317c67d8539124a25440c6882b1a1235e43f681510035033606681270f8e222a093c1270286018408382e704b226a4057924911ea267c02d81c11106000404a89a704b6249429c849302a204b20a1c10705ce02bc47a81c1012a096c4928539008619f44b740cd815e492448b8c5f124a19f406641278382220c4b68925012b02bc04a9248815f00bc19782e103821cd4441408b81ee3e1a017c10705ce016c0e0888305c202ec48b808b2492049c4d38c5f124a00bc8808cfb0a7225440c68d091af2006c0a8805d025900be0e08043020e0b9c12c89a900b6220c17086490f4623d44a9814306d625b429f81a3030e26649ee840f02da02bc05e90c118fe00bc0aa4143a492041c17381c1110619744a9892512da04a2093c10705ce245c0938649145e049c48b81c1020e0b9c3ed82590116492462f892506d62332093c7db011603360e08883031a041c1739249122e0b8462f89250abe03344cc8cfb11ea07fc4a940cd831a157c6bc8d0904b20dac00d811903ba3faa062c1dd0231022e0e0888305c209f407489170176041c17382590382220c0c98a311066063449281e70a8e269c7b687e10ae617e444290bd2202041c173888303262494419805b0c92195432d8f9d133e247c6428cbd0f86049c2d584a10ae1016e0e0810711060b8434e805b0ada031413e831b01160b9c4d38da701d1022e10f88830382031418d85c905c2016c13e891f0ada20cc0c684c701d20334027891703de14e443a808b06e2221428485770bf1022e0e082e11106016c48f80c5043e09f40f0831b01d220cc066891703de15542d48539009e06342dc8ef90d2e08a42f384d30e96022c0a1803d0ac236c422a42298b26171c489875f0cd615820f7c27d01d2013c41980cd098e06340f085b9063615b434e8eb9203a17ac373834f02ea1d2c3e683b903de15842f68d06843f0b840e0805b018a220c13e81e11009086ea05918283c3010c341808b046e08020e0c107201e2a4c2b441738b5a1104297410f900a181a062c0c50436016c0b9810f123e220c0c6855503be07840e0859483d3457c1e141e18d9e07a20e0c5cd0b921cac64b85730aee169429785e308820782062c10f04362454083874f0b52173426b8b4b1a82220c087821b122a041c02d856d123e15a40b9874f0b52087c42d82810cce1a741708849018a1ddc27c84fb1076067c30440c5908221cc42485a90cce21bc42a81c10d9a0314156837505a1087e42d85b90cce1a742e4821f1dba1f743ef829f0c16300c2038582843f17242e68667043e15ec2be8edd0fbe1e6c14f860b0452182406288d484531e7c11486f70dea211c42442299b4a114463f421f8fba172210dc05b0f8a086a10ec7c70c79086e3e686de82e7220c02d81730abe1f340ef4173821e016c44182e10abe077c3e381730e55077e0c681df0dbd07d6224866709de13d427985a906d612d42b0410f80b6041c44182e105ce096408781f51fd605ce1b58043031a157c6848fa9228605cc10d804f224e49ea10dc6710bca178c13484e5224e1ba20fac10f00b6220c3e3818d0abe077e41580cd0dc612a40ef41e99a6e20ac0ef8a1909520182087d249124a025662f891680b7041c0f482e704b226a402d80950d7e395c924900f0d96245c0fa855f021d07d6441900f030e0b840fa81ff808635e455d853f22b210cc47141f5821e492204ac2e11106041c0f4900f05ce096402d8e550da209f407489a7079a1a746d3405b922e07d404a89250cfa016a04ac1e9020e0b9c12c89a905c2220c8078375070a26440ff86d5030e0d4404a41ff98be492202dc1e9201e016c44182e103fe25440c6811883ff07a429e810705ce09644d4838513220b0c63f87d683eb041c0f482e703e904662ac804303fa07fc08c800d0036053c9f541f584b22ae44d441e980b6041c44182e10ad20b940f486d10daa0f342e485630d3a08740c3827d0d3a36a20f4c21b0b920f3434e8da71106041c02d856905ca158c0f489150e9e173410d85c9043e0634170912703ea1b2c030888b257612a47138c0d0786164c3eb85e30d6615542d441f591060b84083856905ca158c0c6805b03d224543a7821b0b92087c1f2826303ea471210fc69d043b22144b183c28437041c2b482e50ac6016c44182e1165a1b6c1b3821b1056163c9038271001a3d640b88d0909d9086e44186db05c20ab20ffc0d503fb156455d41e98f8a220c02d87bb05c207a413e86d3103a052a0f4c88300b61eec083856905ca158c17081e883db010c33e8ae483d3063440f83ed131209c400691752462179c0f0c4a909d9016e34e81071106078402d80ed0176096417382e50ac61f142e485b3031a207c06689170aee07a44058397193e0f0a0f4c5b30e3a131495d85e6819b09dc11c920680f7010c03d836b086a) (ReplayFast.packedGroup 6 0x4424130846113ba402c17889af195e2652130c0bb2212277c80582f1136232bc4cb425d8176265c12ac1c52211094e4d18a211422071463642519942158a126c3dd04b5092e2ae863d0b7217346538594847f26a470d8e748473027c8e8423193ce08a653f89ea843f4bfc4e34121824239a210ac41d2429080e4e789750c9a0dac4e841ff9326266445a899083fb13dc41c41f9940a1c8c52041f78e2e26642cb8fe883eb26542a6897083df10bc17a924283d30c1c26041e7921212320e2c2f1085d0706728863c837b1bac50441b580361ea20d7ca410de64cfc50241ad94b20dec4ea41a793aa261c4de88cf144105c63268a4082df22c471b87f282a7331c4e5412389461252085c1a7038a251c16d81f702e2094c1da41078efe00ac3bb8609052a4422046c1610119015602a850e81c718ac3f7874f1fbe0f0a03dc59500bf248c2dc401780be158433580e300f6017c2b085870b2a13c405d8573002e170427585b9100a054c0d7401781c601ec3e583c300be158469b86d90b0e209c3b0875704f61bac32c801704de03dc0a940178fde16a438b801681c7017c2b08d370db229aa03dc05f0ac234dc36c8a6b0f96156c3f7874f0b0e165427880bb0d1221bc3bb405f8b0e209c31287950df2016c32c805f09d601ec3e586590786156c91c85930b2e16a42a88e4d1c3a501a03dc7950bea091c2c3405f8f2a17d42c3859509e202ec3bb8d370db21f2c2dc86f90f2a161c2ca8d370d12001c1e1855b24720a0c2c985970ad216a41b4905f124615740da86211f2e0ae202dc5610df21e5434480070bea199c02d85630032017c2c380bb0b2a20c427887cb08fe0f0a02fc05f0da21a2c096405f817616e42ae864f0d12001c2fa810e80b7209c2fa810b0b2a02ec0c686d70b1a3ae41fb83cf0aaa15a41e191410b51015e0fb81f90d06011200dc05701da01ec00d85a900be016c0e0888305c206348028735098e16e40f383cd01c615cc3aa8235122e14ec62983fd1ebe2012071c01b1106017c0e0805701da016c80285b91066245403d867b0b521cc4075810701c62da44358be50ac2192448f84270c2217b412582c51186048c29d8594824709542d0852481c7006c441805f05c2070439a818d00ae03b426381e701c60d3c8b483751066016c802891500f619ec375825f0ff600342c9816f0bca179c2b888750e8e1284091866d0c361572091c01b1106017c17081c10e6a063402b80ed098e079c2b483cd00f619ec63c810681c720cc2c290bd0bf2221202bc88300be09f400d81c105c2015c2e4818d0e6a131c5858ddb03cd015e00d80570786017c0e0888305c21cd419584c680af006c03d85a91106070402d81070ad20a0402f867b0f0a015c6c5891480af09f43e6881d0f0e015c33b886f150101ee441805f003615a40e0807b01761f343e8803507861f142e483390fc615cc0d6407b80f6220c02f827d020e006c02d81c105c224543a780e30f8e17240c385610e6a131c19781e9123e07bc88884e909c60d3c3e985b90c9e17b42b483c306ea145414080eb024615a41e188c30cce0c9424c8121040606f434d8703091e21041f888630f1e032c7f84123824623220f7c555098e1cd413e870b0e12031c2d88395030214d460590bd147222243a381f883d315542638833031a061c13e867717ca2374514870b018e03dc0c085350226005422241b787162dfa071c05f00b6070444182e101c6061e335827d098e21ac5148c85018e16c47ba40e3922a006c083800901c62a541e1412783ce131a08dc8051a0d038e48a801b0012158402f888311161d3c03d85b900b6041c071811b0ab9038e32781b71a3d01ee441805f03820b840ad405f8036070444182e101c6049c02f83b701da010c0c6855f103e35e403d81171f5205442c585b509ca402203dc55f031a35e40c381ac80bf006c2ca801b0382038c093807b00be21bc48f8929000e1d441e681070ad20a040f4877680f7006c02f8929000e222c2e681c101c6041c44182e10cfa1d4403d85a91196050c2b0885d02c501ee0c6807a830f05440ea407b80f6046202fc18700be006c09387ef0382038c395836b0b52165c3e9405f8036049c2e4805f122e15dc3e9418781c607043a8801b0b9a041c44182e10286158442e818680bf038c0e082e11106006c09385c90b9a1d440f786b10aba050c02f41ef8036049c2e483cd0fb907a60fa85cc83ab15640218fa303f9049e44181c100b6038c081c82b019a1ff436e84e51615038e02d81c111060274081874f024e063441580cd16161f2448b87c7111607543328cc50822504c07190b2824f0274441882b0036040c3a78915013a041c0e08883024e2c2c1a983c3070a1ff42e685610de216e432981e909ba07bc2d48427191608720f7c18d0aaa40a42c987c70d8107a60c68b0d0bcd049e093809c83ab006c0838569050224ac48f41038f8a027604e87d10036027408187cd000d06f62fb862f0c5a06f421241038036203c2e4409d803617242e6856900b6245408186eb12521bc42b0809d123e1f540f441558aaa022a04ec66502aa1a6c3ea809d14d64c4410a41558942186a081c01b020605520e3c5770b2905560aa801b0b9217342b486b50e9e245400d85c90cce041c54a83c303de07540e3879f0b02245a0f7c57f0b29))))) (q (q (q (ReplayFast.packedGroup 6 0x36e3e487cb03e6036c4ef89e913ca264c4e284f10bde07fe1418f4881b71f243e580bb01b6092c0e281fe849713c40158c6d1c6a30043bb41f382a6246c04840db939222d450340d385c207bc82880d311c1034645081cd190a0b7c84980bd0d2231fa048c7c7012216541db874f02a602ec31e80d10f960b542ad87c909e2036c090cd250ac1036e41386d1002e1fb419787cb078602ec73a82bf033a33dc2b440d1812221bc2ca874f01761f2c2ad886c81231f1c06d85150e9e054c05d87cb1c8a092c3e480d113e2285c4e18a5313b6292c175828916ba24fc0dd835b0bfa0afc4d4833115c204847548cb90646024410281f310c10d6e50b8153104e02ec52082f10f1a281429c854b09d61a0c4c68475008610c43ce847b08322f5c17440d184961f2c722835b02a6034416a86d104961f2c722882705a633d489183658dd60c4462e40d184961f2c72280d106b726ec65189b88407029442540d184060bac068420384961f2c72280db0e9e02ec0688a0119ea1ea48848c730a7220fc10189c68497036c125815285e3151c4b5424b904e02ec12586d105aa197c65e8bb30bae1ea429c883120c2022c22e8bd48497175c068824b136e26c470f89ae849702ec17591090f52192429c882d1766092a174cd3512990b9680a899c8497323404540db8f8e054c06d82d50496379216ac2bf0035092e0a980db0f961b44413824b037a0c42125c0bb03b30f743d440678da2209c29c869107ba13ac1888067190a34dc687416f944e177c52540db8176036c4f88a17144e22644e140db81b6006c0b7874f14020764636849683b302ec0ec8a00835f283c2f78a0a82df05bc0a980db003602ec3d4866909d6209c29c8691035e010c23a8c8508f610cc3ab86d7083106be33484eb0a721a440218475030611ec2198bd70bd5036e0a9816f0f96391406d81af157107668848c6d05d20bc20d7c7cb0f92092c16a925e81b713ac41386691d0e036a08bcd37022d036e06d863f0eae1d7c36b81d91f1905be1ee81530f921f2c0688e45035e05bc125932f04b5092e4dc8a1d1b1627420b7c66b02dd087617589c282df0f743a781af1d0e05ba0d6c2eb135e196c4db416f8c7e06e459f89b313960bac5ae4153849605bc0a981ad0cb20edc2e6825305c906b61ad87cb02a605bc12589cd0f8e0da405d82af035a08741b4836706c90da60f780d720be02dc24d436784ce06b21b2d1890056279c63289d0835b29644f581ad22710d86021848286b71f1c3e58e4502a605bc12580bb04a60d8400d835a86c3092c0b7815304a61f2c72280bb120610141add1390659094e2a8866304a50cce50692d1133d0c9e81783a30edd087653f8a4a838329fc4f34153849605bc10e87cb02a61f1c38b81c10cb20c9c1db41c18e2e07044e68909038a46248d74325838a26644cb88f519f50706170866327bd054e0a987cb0f8e0edc32c83c306f6173438b81c082a737943e3815284bb410c96e41538e2e1f2c12e92470f961c5c12e93bb064a054c50f43258f961c5c636825c843b05bc125821d0036240c202421d8e2e0c941db85cd0efa394410e432d94960cae53f8a58864b1f1c3e58de51412391438b832527761bbc8a54325941e394450842f1a4361fd2173d3bb14210b9639685610de21f2c53242dd8cb20bbc460856285b323044ba42d7918207ba0b0c16106c10b462d2852e84a710e483042518ce24f7a0f3c5950b5213bc348825082df1f1c12587cb04a605bc32c83b712520f0c632875121321cb20b7c16f03ce0b9c4f8416f817605bc1688a3b141626740e28eaf14fe26041b58a3685a30b4410689530aa6195c1b593a885a302ec17282d1005646bc0e28a7a85a31bac8c48439262e03dc546416f80560cac2a8816f0c92154c32b924508722a3461889d50a66164c05c91c882df05bc71b89e913d600ac5048e5106ea29ec17082d920c60a7e06f84ca82df05bc16e86ef005631945048e5106ea050497d416f80562754632918913aa00ac0b785931519097697091f084a71f2c125829f05a21c5c199871704ba0cb4129425d9f7a0b5c38b832504b90a7e14f82d185a20eda14fc7170f960bc48c4829f06b6154c5ed435b8aa60b5c05d835b2312462c6328e7d242e272a1add18923e10bc638b87cb05e20cce32c832792522992178c7170f96092c1788327065b195c195c9e51c724192193c2dd064b1bbc05d910917b60bd45048c6503d225d2178c24b1422288463689eb05c21cec17a8081130d0b9e05d82e705ea0bac4c68caf13850b9e52c8a4109c20eda172c25513450b7650780bb04b6442449e892685b717bc54f425d84ba278451090fb143909762a98cfb04b90b5e9f08a1085ab165c5b142d1942e296452091f5144d0b1674685628587285c7c08a5885830f7403a42b18b560032155c8c1135d09be278840b1d21098642d846e84971f1c05d824b0c7a294c4fe8a4d1222336a125c7cb049609841379091076d09be125826f05561d44157872c85571f2c12582610dde0aac14f42af8cca4e4c01c825f14e50aae30a86ef18be47c2137c7cb04960984377871704de0a7e532865884df1c5c3e5824b04c2093432e861484c327fc50889eb035a296454e87f50b9a24e439d8cf4849709841254269942e1184502426180ea0f74418885b0176) (q (ReplayFast.packedGroup 6 0x45a04bc093002e00dc29c87c710561a444188253166e19f489c812903460dd40c58bdf07d609c407b40938f8e025c01b8539036a07cc049822b83e6005c180882b019a17842c682ad2026374a0f9c0171fce03da066c0170602137c27280cc825f005c415836323ae3f9c69b80f707ee47a42f040cd9ba60ab204bc0bb0f8e025c2a980cd00362d6a066c1f3012e00dc29c801706c61f2c18680cd1d02005c1b183f7056a35147ca923322b214c42c9812e83e71f1c0da8036812f1f1c01b81b502a6025c00d81f30456152c2a38a7b04af26041b589f8845700ac08041f38a72005c1a980e70a96033453d8980819b005c0ef80cc836b14e400b83dd03e61a420a9c3ad01b728444ad854706d627fa04bc01706c608ac4164037802e20ac05d80db0f8e1f2c3e48257012e285c52c8a5313b6292c01b84f10ca206d413689a90f56054c1798a27131a136c6f98a04836b349c4e1409781b6095c0da826d002e1f1c3e480bb012e0a9e66d8a970f5227ec6f980ee812f005c18080bb005628445268a45012e3b02139c5970ae906d606d80bb036a09b63de801682870c640a14257802e036c64480bb036a036c5738016846b02a43c540db8f8e036a0a9c2f3047e263206dc0bb046a036c0a9825b2132216a11fc18d21621dba06dc0bb01b608d62a9910081b71f2c93b8f8b01b508ae07e80cc8203283c0f58e5081b7054c05d8a11137a293406d801b13460a0411584f10b4a2a34080422ba43e28ea06dca11002e0d8c07e830d056a036c1fb41f383be040a0a9c15302d3154c12d415382a605a40f98a270f8e296452086571352285c05d8a530bde1a7c87282e105e607344c6860721ce0b6c1158573117507ce3e381f3046a286c71c80dc846b054c0b492e52692005c4158a3b134608d417987fd1a6e40fc4c341a7834e2cfa0f9c1690f8e07cc0b492e50b0e054c05d9347046b0b8405d8a1121d2268c52682f30bde07344c3822b10b62e244ff422b802e20ac33884890086040c22586e283e7005c0158e390fea069e1ba8c8282ff13c46b8416982a6006c9724153802e01d44eb8075002e02ec04d87cb1f56054a0b3c01b0ada1eaa0a9c9bd1f7e29644de89d5070a069a0a0c19f0549040642d87aa81e3329c2dc40e185f606cc1158aed1159024617d9150802f1f1400b407184da2792037c0b1056d005e3e3801680cf15842f687ce802f019c1db86590122054c413863d002e01bc29c80710e5a00243e487cb078648e42c985970bc216a42758093a0be20c2038c06f00ce0edc0a9863d002e024403883d723ee20c2038c5390b2a209c2d486910a7616e427586690bd6060c0c48c8516de1d5a037c067076e18f40a98017000e165432c8091104e1f2c1e1806f0e5a158400487c92472164c2cb85a9021216e4491855d0da20402037c0670f960f0c1db81530c7a005c2ca8091104e02ec3e484f100de0a4c174809301c215743688e75197a01c43f6823502d205fc1b640e187ae16e420491f70589024e0338659076e0dec0a980910e2e16a42cb90af114101be033809102a6246c2b440678f8e02440a9882700ce285c04986d101c214f42a3854b00de289c5028167131903860338a1702a6209c04986d10f96276c4f880910176038448480d913520cc40788a4b1972027c87286771a2e2b8494c8655033a0c1c502862309d60c44207855f00861a0412b40f180ce054c04987cb13b627c411f80e182a60afc049c067142e02440708a4b012614e429e854b144e26343e5814112120d6a049c06714820384525864d14a617bc50b89f1005602440a980bb01e21f24278878d05ea26346578265144e2814049877681e324243c640e180ce0244153815281b7027c070406f8a7a151c51383d71409019e0488153104e01bc368806701b6277c07889350a8e152c4ee897702cf13ac33a831101ae1d8486f80b70ecd03c606d815300de1f2c41386d10122019c4f382bf132610bc872865513ba3c2c13c827309d60c4469b872f0fda133c8958d0c81b7054c413806f0da21f2404880670f9600ac05d80db01e207cc2a3854b06ca0e041d18c6506fa059c4ba896701ed07ce05d8383157e1ea40e2868706d219544ca416793a219544e384eb0622154482f90df280d03c60a982bf00dd036e0a9809100de019c3e581f280cf238406d85391c9a019a06dc2bf01a64b92037c09102a6036c3e482d513be27a44f289e70c9a01bc4c9842f21ca1c9c2a5831712ed01be4ef806f0a7224d42a5814112ed01be4f389e90df2277c27889e5104e0bf44f0878d05c20e7c4f389e50f1a0b8432689e913be340c4ee84bf0fd21fac078806f02ce4aba17ec64d0df21e34170851a85ab1f2c3e480db0122054c05d82fd03e60e9c9b582d50a7a152c1d9864d14360eac4c043b3943a260c1d5c9670edd0e9e1c18abf0a8e0e8e88481c506d2265217ec7cb0f92036c0488153104e07cc1c182fd26d60bec1cfccaf09d615447268b11010a17ac83187e704590bf655f85390a9639340a088f3130625d41ac837b0b261fe44c2414182820bf4325438380560e0610c8597143e272c8cf8a1c86cf14f450d864d14390c8e278857923d9028e1ee80a314190b7e20e864d0e4d0b563d484810d0d07ce01588d923e1036e048815301b607cc1eb80bb23ee07bc125c8310f51) (ReplayFast.packedGroup 6 0x1a44003863d10de023477e87f11555030e008807d00361a4401f407d8022423403e86590b9215a45478cbf000d025e2c0802280fb004434881ef007f43443d4403b84fa19ac5f440378bde0482019c885001a06141f440198606056a00bc63d0ac217d41234011807e00443e28716802300dc00887c50065004601b803f002200ec00b807d0f8a289a00bc01700321d8c02280fc80fb00ec01b8017003200443e2801b0ada07e41db403b806e005c00c8011007e0c0406187c50f8e292c68183b7144e1bcc5208a050c9a15043e484f70076043c50b403b807e00ec513405ba6d62b4a01dc03700fa13dc06c877680231f2c0088037002e00643f78097008a03f400d803f10a6016c0668a1b133200ec4fa40fd802e20a41b18b95109a3624233818516de08b46fd40cd8f92165c27b87c7006e005c00c803f0fde004404b88530ada3f0c3bb902b0bde36d204bc0171052025a051c65b135d004602d8017006e09f401f83010f8e030c681801926d60f743e4817f014603f451b8a1d13f6165c08780cd02f60042087c10f002d03f602d87c7006e030c01f801700321f24051817f07ba4dac681807d060203f450d89cb13ea370c4cc810f86c612fa07ec05b0f8e00dc061803f002e00643e480a307ba04d44fe82fd13f10336051827d00220ca43fd40c3a11a005a03ec01706020d4c1c8880680b700fc2d487c710de02ec2ca84ef00fa18ac02d856101fa04da04bc18d024e032203ec037002e016c846856080b700dc3e3862500b500de01b822b007e00dc2d487c7125201f431587cb0f9225041e1407d806e01f400b8301012e158433293de812f00dc00b807d176215a43e3863d0bea1f243e583c30506091a03ec037045600dc01f85a90aba173408785610de21f1c0038f070b7218f400b807d057a17b42a9882b019a1f2c1e180970b0e1b7464586930856082410381e7037e208a04bc03f0b52005c1808247050615a404d869104e501f601b822b006e00fc2d487c70aba173408785610c7a1bb478385b9012e18ac01f85a90ac61a44061807d0f91043e00b812913ae043a094c129021e025e2af8096821f00dc07e856d10b61f1c003886f021e1572094c0370c5603f400d87c5076e15a42ae803f0f8e001c31e886f125202362d4856301860a042ca8691015213bc77e8693011a0e1425d82a923a208841054055900a33e201fc03f00aa04a4097803f002e1f143a7838f055d04a601f801704fa23c43e2872d0cd64264094412f807e00ac2ae876b002e01543e2874f071e4264003885b0b722c4c2ca40558f8a1cb201fc03f0f8a04bc02a8033802e20a433b87c70da22f9401981f2825f005c4148363061a21345ca8d8916de3a043f6412d8ada15742dc8805006a18f42b0864f1b19015601f8055002e063418d83190aaa103475c812c80ab00fc00b801900aa1f140978187045508d6179878c84571f141db412f8f9204bc00b8055007e00643e3805b106208ac5058a0d02321e32115c01704fa0c0402d801900234dac68188310ada1eac57d81a3002228dc4c0899d1f4e27e2008c731002226544cf8acf187206740dc8056802320c41378c1b06460bcc3cf8979002222320d1c1a3134104be02a803f002e00643e3812f00b507ce00b827d10521d149348f1704be13a45858e5b0259016e00b805b0c79061e4d48a05131a3e9c5254167830a0e6c1f6412fa6d620c40b3412189e24f1a02ac03f025e005c13e866b003204a400d856d024220c402a8a0b12d627ca02ac03f002e0064097827d0cd604a400d87c500aa29044db8981133a1f2c4e78385007e005c00c80a78cd6029c5ae4055824200fc097801704fa19ac00c81290f8e01543e4412f802e0c6c18c818680ab20c402a40e3910a0faa053c0a70372038a02ac4f100aa04bc4ca93c7135d04be00d856d05e101562b685ef13fa102402a4121802e00fc13e866b003204a43e3856d0aba2014437812082530c048fb804517cd048600b87c5076e00fc3e380350032006c31587cb07860e143358b5d0372183c071c19d09a900fe00b803f06c6257c01f80fd0aa600dc3e3886f0aba15843e283b70f9224a431e80070b9a145405d87cb078601ec2248551025e038c30386931916166c2ce83f3040e221a07ec017061a0d8c07e8e8107ed00fe01b85690f8e1f2c3e4863d07860a0c05d859509e204840f980370f960f0c3e487c70f8a15a4157801b04a600fc2b186650506165441884f1046900fe2aa8129007d07ce3e380370c7a15742e6859503e6329c2dc8551045507ce01b859510de15b42b4862b050221b20f8ce25078500de3e2803683bf4cd488041b5a66a096a0d1c2f3130904664bd82f3132d040e04f8968812702ec12d8fab0f523efc34c40378056005c01b85390126296408187c714a6285c2a5853d0a8e26345138a05031a026c0af8a4b0ca2322c20e852f0b5a0c6408c4103812600dc29c8a170a9626342a38a05012f005c08187c703bd024e04b80370126005c7f381a31be61dbc1ee41a38a721a441158830822f28442a389fe812f00dc29c8093002e20ac1368097031a0c6408b81290bd6179401f84c3023319f408c41298f26005a01fc01706320634136882b0bd6179450c84c3165a13b401f90b30c4207c47d18bc8822f005c18c818d0a7220ac1ee8b370086))) (q (q (ReplayFast.packedGroup 6 0x16e008802b006e434406780ed0f9a13c4681805b0eee096414187d1139d016e0088037019e1f34681825921a2043c9b58003027a016c41883dd222e1f4400d837d0c0e0ce42838cb880b703b412c87cd000615dc648936b18de04f4681814d1a22248c4ee818d00b60b8400d827d17ed016e12c802b00b505364bc8a231305000e008936b1a0603b4278802b14062924528854717da3e9c4e0898b222e46d411d8a25225216640019038821f033c08780ed0aee05320b7cc9f12e905363e6813d12ad043e00884eb019e03b440d8259006e2924326810f0b5e154408485e9029a31bc2c5898b0956010c273410f8022033c08790d11129043e00889b51171033e01b810f019e4dac83b89f8819f00440878a3f148200dc51b80cf09d605bc324817b0aa206642a58981008611d423d843117ae00c44f283ab136e2bdc48c4199802200dc067810f147e28dc0cc935c82f7004401b80cf021e28fc51b8a1b0a7a05ec0ccc133169d05ee50d853d26b905be0088a3f157e152c0b78980821f00448688037019e043c9b5812f21c6442441881c5003620cc11f4137831a2e643b7412f87ba049e9b58abe823b004408e410f8022033c015803721a213ac08780eb0abe04cc0938515026e04bc324864d008611d41d9847b086226e41fe8bd7169e00c44f38bd300da180c2ff8501222904be00890d1019e04bc087416f8266242a09bc01114921934097c1332211049e00880cf021e04cc01b90d1024e04bc3268cb7143904ce0e28cc108ea30442b584c6825f242c0b741278022043c09382e111721cd4018804f2009049e0088037149224b43c6410f819e00dc093812f0aa2043c099864d25a104ce275802b12160b840f78833200a09f447786eb15721fcc1ba859307ce26241ef410f8022262c008854b021d04be525898d0c9a31ba093c691024e2afc32689830f122872093c0110d22262c087c2351491033e01b82e5019e41dc4ca40cf802226a401b82e5145e269c067801b1215033e00882e51352269c067801905ae242a07ec13d1f69033e00889710a960b9487140378022434406785c90ad2165401b803d81da1f343e880fc806f004406785950b9200dc868803d0aaa19ac8c1818717c6001c09b40558aee39ea01ec011019e0edc2ca85690b9216a4277803d0a7616e402a862b021e1c1447789351ee21f4a087c0110b9221bc3cc4055819e16542d4803d0a7616e402a8036810f1dec234403d8022033c2ca85a909de1c5c1db85690aba172401b810f024e16e44028cbf003618ac140803d0cb246e43cc8ee919b217c40d0812e807b19ac2b482810e0a20cc0c6827d0632032436181990ebe021c269803d059211540dc841d0c8104be024801e824f043c06785a902f60eda087c011019e21bc2ca85a909de1c5c1db85690b9200dc08781cd11c2228484986eb1a71043e3cc862a819f004401b90d1019e0964386812701c6043c4f98a0b0cb64f4450391170b5e15545cd89b10a620dd44aa40e390361c343e686690abe13ac42b875f0eae45d41198bdd0bc1033e0088037021e265c5058a17142a049c067836b1ec627ca067c0e3021e265c50b803707ba19a40678705197e23bc4d8875b1269033e0088a0707ba14e450a802b035e015402189b1086e033c49a837f0f32145c3fb40e3821e265c09380e2821f00dc0998187002204bc29e810f024e04cc382802b21a20f744968a1b197e23bc3d8893506120a041a1850121161ddc2ff8f5a830f1c143359311196a05b20bdc7050fa60c746f14133802200dc868810f025e14e42a3813306d6280c09e866b23062f8c09bcfb5025104ce008853d0a720f749d7892d14361a9c0218437019e2a3c49a412f821e049c01f41298b4a14c2093c121038900fe008803e8243423400d4055860e0152087c037021e14f42a3899906d62652087c0370022267486890e30f52196c1708995003601564eb8080806f0044868805501da09643e687d1006e17242ca80fd800e0f0c2bb8c9e806f015403e80370232038a06cc65b13e501f607e8690806f03b427887d10f9a096403e800f00363f0c06c8981130a00dc4b940d989e21c7c4e7921f13a501f6008934d03fe276202ac07d076e015465f801b0c5619ac76481b90faa26fc1e14055802201f42ca85690ac602a42e48055000e0364315806d0cb2043c29c88310cd213ac9228bcf083212b4802410f802201f42ca85690ac602a42e4800701b218ac02a90d1021e201428784f11bbe058a087c6690872154427582d1179e13c409940d980fa158c2ca805507ae20c41eb8569015200442e485bd0fae203a03ec05500fa006c06c80e301fb175c41840e38022200206cc01100aa03647a3883100fa043a06cc01100fa006c86880e301b22602071c01101c601f400d805521a203f409e81210a7220c421c8fb505a10486008810f803600fa07ec01121a227049a682811e9213c42d28a8d05e2280a071c01100fa006c868899712e203662a587a881871694546407d80aa0f5c418807d018622944bd40c3997e0f5c9ad808d811a04f445289851ff625e2046c01121a2262c50182f305e101f6008805507ae20c44ce89950cb6438a02ac71700fa006c06185690b2a158c1db85a90c56214432c808d0e0a23bc02a40cd86a2038a046c2810b2a16a427785630aba) (ReplayFast.packedGroup 6 0x64868803f010e0b8400d82f30f9a1f441ce910d000615dc0b7818d261242c41f4827722ea333c1b8801599de1ca2001c011010e006c01e825905c20e744a3881f0f9a0bcc01f898b0006063468480432366157c1f48eb7029e0052043c011003200f407690d100b615dc53d87cd0fa244345ec403f807a00fc023c2e11e9e006a01fc03d0fa21f34076801900b615dc0e8403d8022021c01f803d003204bc023809d05e61e4482640878022006401f855321a244240088019007e00f400d82f3209a31c44044047802219fa01fc0110032434401f808713f228ec0238a40810f004401f803d0032021c04e8261071e47dc418808c810f004400c803f10b6174201fc03d0892013401f80679d5e31b412b8a1a809b275c00d403f803200fc0268a7b01b5016e008828c809b00fc00c8a7b075900f6008801921a226a44d1803d132a011e2a38cda807b00644d1899d007a006c023854b0a7a25c46388998808f004444b89a6807b2674011c0190df5007e01d8045039a23841cd90928033016c2b485950032008c170801b003e16e4418853b0b520b7401bc833026d007e00880230036016c2ae80370ac217b42ca856921a2007c01e865905de158c1d587ce807b20cc011801b05c2006429c8683009a4014477827d0d2201640b392d9046e1c2c4a38bdd1ac2374a00fc01109d6008c00c853900b6157401b85610bda15a48688295007a196417785630d06010c23d83fd003e183a01ec05b0ad20a0c1e180230036006429c86830079008e01b805b0ac2008c3e6800707a600443e680070b9226d404340238022006429c805b0aba00dc2ca85690b921cb401185b9106214ec2d480470cb2025c140862b01ae3dc409440478b2a16e429d85a9106214e42b48833008e131c0648375065e08e482b8e21017a0b2c315404785060a041e18d8f0c55008e00c805b0aba1654011804700ce025e00885690b9219643bd91d10a0a3242033c01100b6157400c90d1009a043c348405984fa23bc419830102ce015c0e48ee101ee404a023c01109d6016c01b872d003214e42ae85610b2a15a42e4804707fa140c648865911de08542384047802200dc02d85950b92011c026877b1eda1f4c1bc404d822a4012023c0110046016c01b855d0ac216542b485c90ac602a402391b90cb1011e00885ed21a2320480240238022016c01b855d21a2006401186490ad20a0431582830786007c00885390b92021c01ec83307224014477827d06022f844c481671ac23b82011c569007a00442b080230b2a140c2e48acd05321f8a011c011050a0a1c2ca85070b921ae4302802306960a8a01ec5610bda181c2b4801f850602bc1e140198022016c2ae80370ac217b42ca856921a200642dc88050c9e00f4023801f00360a8427784f10b52169482f856305de19643e9812c808f1f340038922803f00442b0864f0bda172433387310e5a0edc02384f509e6007c567819f000a01340d080590afe1eba026c34b23a1007e00887310cce17241db804709e213bc2d485a509e613d4054856310ea38743158923015202ac35c86b70f3e007c43081bb12760b240ae80ca808f193c2f68c61034a181c287857f0d7202944618acf033e013201ec64f0bda00f414a860c807b16543ba850f0c9e0a7414d8ed28033004402d85950ad21724868803d003101061418a5c8033004401b805b0ac216542b4855d21a21cb400c82e10036010463d84ef09e216a42a885a51c9a0b440948e1d086210d42b180b9001a0bbc73683990cb1010600884eb089215842f685950b92199c3ba8283050a0a1c14a8297008e192403386b90c1e100c41b884310fa0ff402080970cb20bbc2b1855f0756241c22b409787860af417083bb10660e4413e82f707da05e407a80bd263d019e00885610bda172403386010a1d019e30780970a19011e0088295050e0a142f685950b92183402380cf0045011e0088775052e48342e440198022011c02d80370aba165400c90d100cd045613e831903c1019e2ca8067021f00442ca85690b9203ec3bd84690c060a9207dc833200a1a747da87dd0b4a15cc08440478022016c2ae85690b923b74008805b0ad20a043158287050a1dd401b855d0b2a172486880530046011c1d582c4808f00442e4859500a6004414382850eea15742ca90d10046143c2d482810c561dd43968595013e02a42b1855f008611d41838115083a33ca00cc011076e1cb42b085690aba4344023810f0031016627a80230a15006600885690b9204cc00885c90bda440c2b480530cce00643bd8c7b09ea13cc3d781410009006600884490bda1724333805923f6440c3cf8845109205646cd862b0032158c054804101f5043e00885690aba172408781338d720d240d08cfc821f00442ae90d10b9215a43ba8287050a043c201840b0046007c906410f802215a414183c30faa0de2067c6b90f49011e2d484ef076e1cb42b085ed1cb21c1c8fd87cf09de199c1408285050e228c0238523080633e4474405b802200dc868805b1416283432680cf021e285c8848997038a006c08c839d098d043e5068997026620c41ee810f038a1e4400d414d8c9a242a099cc2714190136026879b111e20dc26c84010842114a067c01100b6282c01b8a0d0c9a28540678f5a821f0044326890b1429033e4cb81330231)) (q (ReplayFast.packedGroup 6 0x6bc061824503ea1ea20b2c01d035e059413c82ff02ba043c06b81c9066222c46328817050632b41df84bd10ce05f464d814e82fb03ac0be834102810bfe13c801d02ca000c0d782fe860306bc04b42ff83b2197c27582e3a4521ea449a837b195a319413186eb1f4a258a13cc27900390ad60d7824a848b1554122416584f2000c0d7816503b109e6001865f055a030c29c8831048b41845f18128836302544dc41a585c6287204bc6910f510146275842c803b1f5c00e403585aa27ca00ec003035e00745258a17076e26a44ed82bf140a13ac33a80350d0a27c4636855f144e169474180430fb2270c4b780611a3a06c413c81b926b100d650b83b7025a0afc5028675067232e40548ad1131a09f40ce8ee6803b000c0d7801d02de199c2b485610b2a0f0c14181ed012e16e415a85a909de14ec2138423034a0bfc31e8035001217d44878693048a081447d80510f3d0bf6419867704fa0bf217fc0030d7e20cc17f87f50dd62f9217fc833070a18ac33b827d06020bf60b38018856b05bc2b483c306720a0c2ca8003035e0ad42d28833031a155470e85e50c561d544df867704f606e418c9350856b2fd42b141ed82de0ce432c805323960dec6328819077e144c3818672812f0a0c2b082b5012e18f42fa87ce803b00740f682e587ba0ab20f6c01d000613ac33a81ed05ca0bc60a082e998da043a172c131000606bc91487a90a721a4449a837b116231941de85930dd6098c3ec9078812f20cc33a84eb0d7e00641f081850b5609ec04b41ed800606bc0b2c83309d61ea43488cc10062164c2c487550fe61b543758eb2812f1d542f3401d8e62007404b816503da08664cb8cf5132907b6398801d012e059409885a50a2a06bc3e981ed22121ea410c883120be0b920f6c1af06fa1ea204bc1af012e05620b2c01d02ca265c0f68992856f15cc93841ed8006154427585a518e625c40f687d908261f0a0b2c7d3003a04c42a884eb0b4a145400181af22120adc10c82e507560b4421a843120021f0c24885890ae205942f142e58506391417289b90a26171456b85a2856f15442d282b685cb0a641c389ad005b206401642b789d62724757900112ea1f643e1401d80060ad400e8997133e0adc4ca401d80060ad40d782cb00060ad441985a5035e1ea429c8831003a0df215ac8330b4a042415a85890da90b6e0ac899f132a0b5632a890a859704cc164c141058b045415fc65519c10ade32a9076856b20cc2d2810907c209ec3aa41498daa052480e42af906617e46e983ec80331afc00c42ad835e1ea2154cca303310a8e14c89ae854315cc6474161994636ac0b08c38853b16743fb429b800e2a3a109c1cb0e360e4c1098f5085332a5431389be852f4c7c7f392ae8023004417f40138022004a14ac0110b150a360088a46850f004444f42858022379a139c0110f7d09be008830884db004431a426b80221dca130c0112099095e00890be84ab00441f1424380224a5211fc011153508ee00892b2847300441e2423780224f9a0a5c011029508d60088dfe846700444fb422d80224a8a115c011125d088600887fe842b0044960420b80224092104c0111b3d081e008892c83ff00448f141f9802244fa0f9c01121a1079e008872a83c3004488641d1802246aa0e4c011234106be00883cc8343004468d419f80223be20ccc01114a105ee00889c082df00442e4415d802227ba0acc011134d053e008898a8283004450a41378022295a099c011149104b60088a5e822b0044501410f8022289207ac01106e103ce00886e681b7004451f40d780222762067c6b9104903368dc80f3172102ae00880aa8197363c4c640bd80220a0c3e889d8815f13ac4778c5108e102ae32685d0803320cc38587570eb2138c00c40a58cd61c34836827d0ebe32346f7409da44e277204bc01113de00ac4ec91a105060cc463288b1195a206412184bd10f20cfc135409586fe0fe2046c66b248a1c147149311196a41d407b8ff70a6100f6335803c810f0dd46c140678316033201ec69d027a1c14435401984ea0032001c01121a20064001855d007a1cac2e680110b92165443b80ec807b00f4033801b0047000c2ae80190b9a008c2b440678022000c2ae85c9003217340438568807b0044001855d0b9200642e686b10b2a434401e8fb501d900f63128019000600f442d80670e9e1c5c3378ae880cf006400185cd007a216c1db85950ad2157400885c90d62199c0298a9122be476403386590786030c46f85a90c5635045a58094807b0044001855d0b9200642e68569007a021e5488658807b000c2ae80190b9a16542b48011076e172433380530046019c3a7862b0502366c26b803c80cf3b74092879e807b212401784b91b49008e00885c922be237c1e14003802200640018997141628545088cd10d62277c07389631391000e00880190006008c51f899d038a00f401fc5531eb500f651d803f0cba019a011c0110032000c86880230aa600f412a8258807b00442a990d104aa3faa011c0110032000c8688023038a00f412a885b0cae27ac04381e906d64ed2043c65712b62d3a01ec0110006008c0e280190519008e00c800312a6008c170801b03de02048fb846e8007004400c90d1007a03b40018a3f0f9a44347da403f80223d6c51f4003802200f4076881f04b2) (ReplayFast.packedGroup 6 0x15a40b78019003a000c033859502ca158c418889c80d3321c0b74035835e00d40ec803500d2007400181af248201e48b6812c80f30bc403c80cd00f23dc40bf89191362025c028c67509d6157c028847500860c1c266896f265a01840c481dc80f324d43d44035803a000c0d78079006a292c18884eb0cea285c9818083131900d6056821900d2007401a8086819b3dc45064035815a00d2060ccf5028102b6034801d015a021c4cf40ad800619d42758079003a02b40ac814101063abc0a740ad800619d4275807900d200740608993132e020c05640c1800619d4275807900d2007406685510cea13ac0418e4d121603042789303123225ca060c9b101820dfc3138ab8810715442d88082819b15442d889df260625dc041c18301aa178c008804312de46a4088407980d201e409689a913e200747b88a1680f301e416d8079010606bc23587a8810701e401ac069003200740d782c9035e092c0d78327006a13c43d4854713ba24644d7407980f2265c0348993133e00643ea89a1010602b663989708107264c1d58c15131d01e60018069003200740d780790106021e0998a0d1ee2279a041c08302ba02160a08c73029d020e04193030629020e3ea89df141e434c2a889df06861f545078083057a021411e8ecd1b5621042c988730a5e10740c8890e810b154433a84eb001a03dc042843512fe02b420787410246134203cc1af0006007403480eb0cea13ac2248515075611d421a800d00f2021c0998a0d172e279a043c08704ae0aa2043c7a9010e3dc427889e9135a17d463c408793be23144d8854f1232030444884ff09fa06ec41b40798d7e416a034c019003a000c03489a900f204b450b857702ca49e203cc0691496000c00e801900ce28140d7830880d306bc03481d900d2006400e8079072a0ad42d881851066155406a8c0b0bca05dc2748147052901e603481af059601a400c8003035e092c419818d005209d491a8b8d0c923d6a034c003003220cc345900504fa23bc1a786d50dd6021c3fa406784f21544419868b04fa23bc14a818b27b2019a00cc0690ad20edc2b083c3003207b42ca401980d20f0c2b48561076e006400e80790b7203342d481350b2903360c288330b6205442aa8c0b01aa1794274827d02260a5203cc16f0ad201e407d85950b5215dc62b80510ac501a600e813b00d2066a04ec577191d01a60d7806902660b240348159027600640a08eaf05d2053c2d885510306035482f8043076204446a1817680d304ec00e8131146a056c09d801902ae007400185fd035e1ea429c890b00d20334726890d013a19541bd8b3f13e9033606681b113cd03360d4890a80d306bc3d481310892033413180690a2a165c458893484c704c40d5cf6d141901a63d483871d9a01a44498f6d0a9d056e09d8273003904ee00c801d035e04ec52589a9062204b403c84eb01f6285c513857718ae10b44c6413b803204ec0ac899f132e4e9c4cc80fb163a265207dc185106613ac07d413b8032007400181af027606ac0998141058a06ac419818509d603ec0ad86bf200906ae3d48339121606ac111c46b0caa3db44f941ab8a720ce415091ba8277061441981af05662724275922301f716c42a885e88033007407d816f0cce15a41db83c305060ce400c865906f622c42948c6523723ba45c883bd044604ec25e879b0af635da00cc003003a15a41418677003105462ca8a7702dd006600c801681f706bc07d82cb01f606bc18d80fb035e0c5c07d81510355070e4e88655138d05462b98d7702a106a632a82a282a3274416a89c681f703ec0a882f082b7035c14182cf0259054607d924101f6379407d80030cea13ac0d58573003a06bc18186751066025c6608567192a1a5207dc01d01f604b44d489db142e0ce47b640fb8aa2000c33a81ab003a03ec0ac80d70282056c0ae81c906620efc1de8eaf02f2098c0a78475008610d4218896f001a0a540a88361038606a49ac415b82823abc0ad814e81f706ac2b9801d0532110c4cb81af01f50a666bb8298819b03ac2a580cc853309cc4e48eaf12ea056e18c815a835706bc0d581d9035606bc18b81ab035e0b2c0d581af05661ea4418846b1216195414c82aa8637267c9998994862f292c188ca0506130afc50b42ff857e0502159c9d113920afc4e341ab8356490417f81ab1bca0c042af80030cea13ac18182b301ad0c0e0d782e285ff06ac0d78031012d0b3e099810f028206642fa90548357000c00e81af04f206ac0ac8991132e0c2c4c941ab800609e42a8801d03561a140018273035e0acc09887a91eda033614189df12f60dec066427381ae27242bb82728357000c13c801d0356066e096819b142d06ae00182790aa2007417f81ab056719d4275813302ba07241988cad077e098c0bc85e30b2636ac0cc86bf0e160aca0d5c01d000609e417f81310356164c4588f6d13bd06ae2a8867509d6178c0c486d5059e06ac800806085ff035c4e889c9138a13c448c83ab135509e62a884eb10663b942f0818b01ee1b5413a83e0803b1f5c00e41cb8ac605bc2b483c306720a0c0d78bf50b29007600e83c3003a15a40b787d3000e258a00ec7d7003905f60e592ac82cb20cc345834f019100760b28de502ca000c00e865f035e030c1228a05131a15343d44165803a059492080030cbe)))) (q (q (q (ReplayFast.packedGroup 6 0xc1d6801912b60c640c68117018b19f406281d4819b06bc53f409d803206bc9714051835e04cc53f8136806f4cd488440198032006c01b862500a202742b486590e420bbc375870d190a1c443378563076e1dbc8498717074a299204ec01900a2006c069803680a300dc0908018806f006400d81af006e03b43e6825900a207143438659008218f417785f50ac6445c02cc6791501014601b801911ce006a01bc01900360b8404e8569006e158c177865904fa20cc00182fd0d1619dc36388330daa052c0c58dd31a7e0fba01bc037013a16a42b083b70ad205bc00c801b00b219640018051053616542dc81350fa5027600c801b05c203344d4899f01a207bc13e883301aa0bf4345867703460274651837507da0f9c0a5818b01ea401458140d581a200dc066899912e215149af899e81a3033401b8999133e006400d81af0006014445f40cd806e006417981c500b2260c4c6801905e6071402c897d106609f400d82e100060bf434581a30df2136c651897906ea052c802409d8722240202cc83304fa006400d84c7019206346e98d3f0cee000a01bc019003602742b482dd0ad2006400d82e1106600dc2b1827d02ce000c33b868b00b201144188595256a2bfc05480f7001a018403484e30eaa2aba04ec01900360b840418037013a267c001805903ea265432a825a815b0cf42be87e0813b00641708083003600dc17989830006046402c8979106233b202cc4eb0aa2401400e80590c3211c2041c2d70035007621884351ba63b1a00cc0030032007404e870d01064e4c33d40838032007401580830006027400c870d2572197c5f18f40813b007401580190fa2072c3d091170cf1020e3e881ca803b006404e816f003a1dec3e6800701da071c041409d813a02b400c800305ca1c3440d84eb03b6215c66740bd840e1ea2056c09d060202740d781d900321f442af84eb015a027400c881b003a115c2d983ae815b0274001805105c9027600c801d00061f4404e80ad0e1a25845cd81b9020a0682056c01904b2007404e815d10361f4406b8331017a16bc0768003035e04cc0a08cb9057e02a408a82a5029e19d40848bc7033a00440c48034813b0064001809d0e1a197c4b08bb317362dec4ae807d0559027600c801d013a02b4156836f106102b600c881b0b5e0ab429c88311c9a0d6204ec01910361f4400e81310b5e09640768003035e445c7e1809d2212088c3d4409d8cea04245e380110312422c0ce80358daa372c030401d8032000c40e801d006a02742d4862b014a03b427b80ad0ac62a244da85b8815b19dc056409d806a006440e81af013a043c06680a50265033652189b50229027600c881d014a0272027c18d103a13ac2af803119822d8402785b322ea4a1c2db409d806a007400c825901da000c33b89b50fa202b404e8b311e8902b613e84c7063228a4943409d835e3f0c04e84f713ea3e9c4be409d90a61eac32a89f5135e18a44bc4035803209643e680ed0fa200d40b780070786165419c8577010500d600c8003035e02b401a809d059500d600c800320da00d2056c0ed09d609e48008adf03160a5203cc5af179a01e429c88310a5e03ec1d4409d803216bc5e68079003a09643e880030cee09f44da8a69008a075c0fd819d15a23d12041c1af0fc605ba03cc95d0051007e2bb87e2803b239c00cc003035e00643b6802b0e2e1d3c396816f0ad20edc0b580df003a19643bd801f013a165200fc65f0cce05bc2fe87310fae04a412283c30a72158c1bd85950152014c4b1850f000e127411386890d75007600c872d1166000a00cc01d0032007c096916d1351007e00c801d01a2006403c801f003a0bc40d780830aee1ea429e826c8107281c56e89de8033007c00e8019060205bc2b485630b2a4f342d4401980320594001401980f2007c00e80cd01d600647228083015a03460b780670ad102b67e180ad055a165c2ce859b0f62272c4cc8a0704de080c54a40cd8602072a056c1af0f521ec4056853d1956272a056ccab139100660018019106601e47e1801d003e197c0a180c9098e0cbc1ba80ad076e26a44e189db16ba06e454c84d4815b131c1ba8a67014f000c0a182e480f3007c00c801d000601e40538691015a197c59a8a7d1a7603440968e49076d02b62d4897d2606281a053c0790032000c32f8097966a29f41838d3b1aa501e600f8079010600740d7809703ee029c0ec8066814f072459f810e812f007c03c808309d6007c00180190cbe00740fb828d035e0b8c03340839bca0eda03cd08d003101de1e185690d46158a012c3a50049007e03c80030032007c0418077012e029c315816f0ad219642b1929f0b29029e0018019010601dc2d88a8d0569025e1d2803880f3000c00c808300ee16c45468831035e1ea40e5407780ee197c1b58078810700d4001401f8006006400e803501f6020c00f85950ac620c4264816e803f000c00c80350106007c09689a9142e263438f837713b5007e001803501f606bc00f89951c12265a00fc003006a0ddc001803501f606bc32f80970282035c041814f003e0744053817a812f1ea429c837d248a1b12041c0fb00ee197c03cd08302d900d632f8bb32189006600e803502de15a400c8067821a196200cc03500320074001806702de16542bb85a90ad2059419a4067806a) (ReplayFast.packedGroup 6 0x47bc4758b4b1091009e2ca816f002a19642b48f710fad008e00c801500a2009c02c806b00b2009c00a88830046027400185fd035e40dc0d8406b802a220c0d781c080b3009c00a88830046027400c81af148a27ac50889bd123201b428087a880a700640d7823080a326a45258a59206e27c2026c133206e04da013c019002a009c0418324804f00640d7802704ba010600c82e6804f009c00c8015035e442453f88f713ce23046398982804f00640d787a91182256a011c01900a1007e0d79108802b005400f80cb0035005600a8569035e158401180ed0f9a18f402085f500b200540b78569003e006c01180190f9a207c1ce80ed05c216bc88b880b0ac6465447685951dc23484054843b105e321a011c01500461cb401385950d2216a42b080190b9a0edc378804d07861f5c2cb8616809b15842d484ef1cb2199c0b787071019009e00a80230ac6158400c85cd076e1bc4396856900a601342ca88310152009a026c0150e5a158400c85cd076e1bc402985b90ad205bc1e183390b2a1fd474d83891eda17341db86f10fe614540b785a3009a01aa029c01f0036005430b85930039008e00a80190b9a03ac00f801b057a15a4333816f07760bdc2ca80d510fd007e01187d1004603b400a80190ad205bc0d783c30672014c527801e80a71f34011401f803e1652011c0530e2e1d3c39682cd00a61cb4011874e80a7006400a83b70b9a15a4333816f00a602f406985a90b2e165406f862b01a21fca06fc015034e0eda069c015017a000c02980190b9a15a4069859502de0edc33382cd0c560f643f9859b0b3a0312069c015076e006402980030b9a15a4333816f0b2a0b3431580d18502366c06a802e819b3ed42ca40bfa3b2165205ec0530006005400c83b70fa624a43eb8015076e0f0c54a8c890c55014e00c8015076e17342b080530b524ffc00a80190b9a0edc2ca805302c616a4333816f00d3034c5a5880c80a701a41908515002a16541db80190b9a158437881e70ad205bc1dd81af019a158c3ea8a4f0c7a014c2dc865323b204fc3f987f502c2135c1c685a280a714541db86f10cce05bc1dd80d1017a18ac140805301be37441a480bf0fe6168c25b8f5d107902f61db86f10cce05bc068862b017a166c2ce80c501bf0e2c89140d18cfa0a5c1c8897f081e3b1a066c069002a165400c85cd0ac215a43c8862b0fae05bc1db8667017a166c2ce84d7018b035442440bd8c720eda034c0150b2a00642b4816f078635dc4078577009b1f4c52740479da218f2013c0690fad005600a8027008e005400181af009a0c043d4814307b901360138015103e0d7400c85af151a01340c68555031d01364188b4c804f005400c81af004e04dc05e801b009a031408a87b7021d02f601381af017a009c0d78015003204dc001825325fe0452013c02700360054065cc890005022e1c4829c804f022c0138300814f235c4cc408b804e029c00a4027804e031400d40278116009c00a8003035e094c884865d12f24c0c4f9408b802a000c0af808b004e03140d780cb25fe2812065c015000606bc015836b0196033410f80e7221219742bb836b17e61f544fe40cd952a32ac375859303c9032e1b589af1362151c53c408b8aaa005400182d1025210fc22087a701160c6433282710325009e00c80270032005400181af0f52057c08b40c5802a0b340014027930e4c0c50840158032005409b813302b206bc0628027029d00762a8801d0a5d031600c8015026e04cc0d780cb000603140878df30f6e0452065c019002a04dc09981af0f22031600d8a7e802b006406282e10036032c4cf82f3130606340668a4b103e1f341ce8bf70fa203e4858827722ea333c00a80f4819b032c062801b133e0bcc4c1879101a200640d780cd0005032e06580d101be26643288a3281bf032c0688651018a006c0d79101118240444b840cb81a21944062801b035e0bcc06f8105021a032c3e88a2709ee041c0898a40820f19442f686b1020d032e3e880ca821b031400d810501a219440d7810d022204646f9811f87ba440208cc1af0d222a5a088c0d10ca2037c082810d0de2006406e8234821b031400d83911b1e0a5c76385ad0876046492b852e820b031417980d10ca2006c0d78105021a04443e08113931a289c6f98b251409044606881050ca21f044ed915f148104363c882f30ca21f044c6410581be031417980d10ca2006c15e802b077606bc3788003021a440467893ff1d9a167408f89cb1be60e1c4fa883510f20444227810482230894120873e821b1bc432882bd00560b648808cf1070e3b3429c85930b3a14bc20e810481bf1f5c07680c505e60344328801b01be26345da80ef8b4a417a06fc0ed018a0344328801b057a00ac00c81af0de2037c0868111022616842cf91010a3218cc3168ab9049203ba089c6f119e1044600d811f1be627d462f8a06821b1bc4328802b24da08dc5308cf1070e034c5a58519020b18cc31680ef832a06fa06fc01b003206bc2d2905f01de14e4168801d1061033606682a681ab1ad409280530f3d031606280d1035e29fc0d240cd921a37cc49840c5800603440d780cd22124c94062833281a3034400c89a3035e035400d82f3130e037c6f981de81bf0064068816881ab034415640c58632063406240d38b420e243fb40d18032)) (q (ReplayFast.packedGroup 6 0x1522054c779005a01dc01b40a7831a28f204bc003031a0c3c40f839d0dc22fda03bc09b000500fe016803e809f151c0a0402d805a025c0ae81330032035c053814f00ee02240bd82850512013c08a86551999013e0a7804f1dfa043a03bc14f03e6036c32680a9009e01da054c0db0c9a07cc0a78aa5021d029e001802d0266029c481811501760bfa053c02d026600640f982c9013b206c27586830abe11d4021930708f60fd48ba9196812f00b400c8003026601ac0a78949136a07cc997807792960452016c097005a01da04bc019014e00b40278216805b000c04b8649265600b204bc0a9012e006405380a9009e1de404e404f8b5e206c027836e815302a405e8779078d02f6054802d003216bc2aa8003036619dc032852e8157306400140a98006240c01640a780062524016c77900321f3409e802d1eb6029c3268f7b13a1029e3e6813d0ef2273c7e589e4813b20c43d540978ef21a443d5404f86b21544726402d803200b43bc80190f5601e4348804f07b901ae001827d061a0634263845f0e69010619e87e2805b26d49b54019808200b4099812d03fe000c016812d0082006403580898cee021a035cb9f03f22822016c08900d6000c0448779003200b448587a9266a240c050402d811200b43bc8041012e027419b890b0a3e23da04ec77914fe275204bc7790451022601680410112276c4f883371eda285a044c02d008202244e889e7066e06aa044c041011239140168019013a025c19b80831eda0b4a04bc01900820224722809d0ef226ac8058097038502760018ca3173e27a2016c779013a0cb4001809d008200640448e45001600b44dc823317524cd433080a1941a152c4c1409d80061de40208019013a292c4f88a1701420afc6398a050cc22632050ca17162a27c4077827e813b0104044802d13ce28344dc809d275a287204ec041005a279c4e88337141a022472287790b4a47cc1df8cf50f5215cc0bc89fb0a724032016c0030ef2006401687a907ba240c348402d80820224722802b0a2a1f4c0164097800627144e48c730cc225d2016ca09194645743818d23005902561ee8b4e8113242c3248019010f16fc0014083973e000a03bc831169d01664e6800280830164099804100db099c09b40598ef201645258041065501ae3bc832c80cf000c17c80ef17f2169400f81b3249a3f9c09c90f91f8202648408585011215c202ec00310660be402e818b0b12339c2fc8dd280b3000c485877900824cd404d87a900a2014e328895a8083000c4a48018807325240014019803200e450d8c6d141500e600c80ab034900660f9801900a600e451b89e514fe442451d864926d6000c50581f30f5231cc0358980807307cc02080390032014c72281f30a3a01644f38a0d066e44242a9936b0aa213ac28f806680d71e7423a406793ce0cdc2d291f3056e0efa02cc14d0031014e0298a0b000607cc3d491090a964dac04d898080a707cc02081f3029a1ea4028c003141a11ac2a5809b1305013600189c906fa152c04d8974807300640018039141632bc58f898080834de452540398a2a07cc0558a0d2212154c9b58b1f0765009e2a9936b1fce03ec265402380060c7c41982f902ce1a7409e870b0eb9007e00185511c9a073c168401b82e2292a00cc1f302664de406d40158526000e00f80150ad2009c00d80230cb20bbc2b180190b9a05bc0018ac10099000e00f8569002a009c00d80230cb20bbc2b191f7076e00e40014027803e05bc00a877b004e0edc05080ec804f005400f865902de009c3f780190e2e16542e685690b52199c40b8b4b23de031201cc023003e16a43f787170cca2cd437580390786025c2ca869109de014201cc015003e296a013c01f002a19642b4816f004618940d780270c56000c2fe8094804f000c011801f02de47dc01c8076803f008c00c8015035e009c4d1801f003607bc0f491f7014d007e0138997200e009c0118019002a096400189a3003e19744ca89a9213239ac0a28e86804f00540e280410282009c1744051a726073453e8d3b083a22da013c019008204dc0018023004e19741298114808300540e28019035e01441a180590082014c6f287a90f9a37249d7405380a60b1a020c05900ce014400a81c5035e010401387a90f620dfc55c87371c610166028805900d601b4013865d140a27cc7b880ec80db008c00a81c5000606bc33184390f5214e4830406b80b2019c0288015038a000c2fe80230c4a06bc036806b004d01b60118253000501ae32e8095135d00e69c98a7d1a7600e2020c015038a0102033c067002a07140118019035e01ac0f481d880d700540e2830080cf009c02c865d002a0714033802323ee426447982ac80cf008c84c89f280b300540e28023003206bc0a987a880a300540e289df248e0054011801913d6009c32e89dd13be0dac7578976804f00540e2801e8047005401180ed04b2009c033816e809b2a442ae40278046096400c8027009a008c12c801501da021c028802304b2009c076801900a73dc450840518046096481b8027802a008c12c81c500a5008e00c80150e5a008c2e68561076e1bc45388023004e01442ca4027804615a400a82dd00460edc2b080150ad21cb42ca81ed004e0f0a028c02302de005432c8561003217341db85a90de215a4333872d01aa) (ReplayFast.packedGroup 6 0x9e001801905c2009c8a88019007a01c401380e3018a101405a80b104b603460d68072818b0064202866b0aaa278c2c9821a8163000c33581d301622e1c068403d80060314038802700320b84335827d1066040c06b803d008a119c3af8761190a037c25781850aca3ae201ec04b007a07cc6d3803e8207000c419827d0cd6026c2638735109e13a46e284a7190a05d43b240ff85da26ba062c003004e0064170866b009609f406288330bae0114233817d04021d7c3b080f70e0a32140cf89591509035e0bd82ed029d0316038801905c20262038c02700320b84775402780320b8401380d71c8a038c03880ab003202d4072846d13ce27943268bda816b1ec4175893480e3000c00c840505c21554038867703663b647e780b505762b141058189018a2d8a038c01901ca03ec236801900e203ee20280f301eb461c175914881e7000c23a86830f3903960ae82eb02f5038e10e89f081af000c013801905c2035c0ae82f5029e099465780ab025e050206bc02700320b8406b80e300ae039432680ab015d0396348825a81c7000c06b80bb00320b8413280ab26d6047a06bc01905c202ac0018019004e32bc02b80d7000600640138caf00ee02ec07191010032039417a8975061625ea072c9df0a9625da071c003003232bc02b80bb2202000c657853905a21f4c20e87271209035e32680af93020bd44f2407781ca27c202bc98305ea279a013c00300320b84013813300ee053c176817b1292036c32680af00062524099812d022a050413e883302ce0c7c06d80d7033230e40dc8057033a08b206bc8330e163ecc3ae40af8006009c099801900ee252406d864d04fa02ec170802b200a23bc34e86eb0bda038a03bc003004e035c099801905c200ac03b817b051225240f980db0bda026411c877680ef009c099801905c201dc08a812d0f2203040fe810e809f169c15840278006009c00c8949009e02bc34880ef18663eda077c98305da26e206fc003109e48b490c916904be0a2a027c003129209f4013877900320b840158023009e02bc06f8a4b148217b43268a171246281447786eb01c718bc0dc8ca500ad037e001894904fa00ac348807f0c924dac6b286eb01be30cc6d78a1a81bf36bc50e40af80062524013809b26d601761ee807e809f000c4a4827d0046009c02e8a4b148217b43268a17009e2c4c502404f800600641709005009e284c3aa404f8006009c02e827d00320b8447786eb200a25245258a41018219342f6802b055e013c25684a3015e18bc2e581b90ae2234c584405d8006006417080c1129209f401187790056037c41988ef200a1bac02e8d391311017600180c11066369c4268dd30b4e016a027c05d009d037e9b58e528183000c13e818d0e6a0abc2c2884e804f000c00c82e100562524013809920fe02f406088f3024d030641988ef200a1bac3f987f50b260dd44c48108817b26c4176897a8133000c2aa818d098e1cd404c81750772213c2748b291d710266001847d0e6900de0018fe7006e03dc3c8805d00b615cc2c2810318f9016e001805d04fa0abc02784870ae202647d78f9f07922c62027c003109e475c030402780061e4400c82e104fa20cc0b38fe7099620c44a4802700fd00de00192af1349006601b82f1006e030408a8019026e197402787ac8033006402d80bd0182000c386865f01be4ae2060c019017a057c41692e4817b00dc06d80bd14f604da05ec0370032016c06d81f3017a1c340f987a90a720304087854501c6053a060c4390b7614ba02dc037018204dc02d8115025a19741ea40b980060bec0e68b7d23ee4254022810b0171016e01b812d0032016c077817b03a20bc473586eb224503be00180190122016e01b805b018300dc0778115018204b2077c037025a035c00c814118da043c4b28b5f151902f662a8114807702f43ee4037807600dc3bc80ef0031029e41880a707b903be00191090f52192429c883107ba03ae8c180df8366019206ac0030cca1522046c1170d42244203ed3b90005012e001865f0a9100ee01b808d007600dc00c866b169e01f402583dc808315f4020403b806e00ec046c85b1eb500ee01d808d027a00dc3bc8f5b01aa3f2c039c9dd0cb6279201dc003006e0064186866b04fa037c01d80731452011206fc003106609f400c866b061a00dc06f8003109e2d3c29c88311066063427484a70bd5037e39a9219109a01140c2916901fd03564e3865b139d023601b8779011a035204ac3051415023601b809500324d0c04640d590b64422062c593203900de0018019018a240c01b40c5818a0064069836b006d034e3bc8b4f22120eb41068a7b0a7a286a016c6710059032e97e89c8818b006433480c5019600dc068c00309d6157c481831300864cc423d84ad01e5032e00180c500322e1c0e98036818b00640588036817b08ec2bb936c8163000c27586690abe0c4c0218475214e10dc21980bd0162253a05ecc8520b20032054c003039a0bec318406d906606142d58864807f000c47786ad243100de4168b4e805b150c0014019805a00640368132803300b43bc8037017a085c001801901da00b4054803f0ef2038433e80c50aee000c99e87dc818b4e8c4ef40bd8006240c01f40a9817a00b40548f5b0ca223dc58f8982817b000c016803f01521de44ad87ab0c92))) (q (q (ReplayFast.packedGroup 6 0x2d400e804d003a020467d808d0ef2003c9d04081803a1de4007938c803b02b401780b5011a003c040801c815b002c3e880d3018e02b2069c0c7011a006406940c78032031c2a940ad811a1de4056811e81a708dc67d8208818f02b499a408d811a034c3bc8da7018d0236069869d00fa002c00c80d3015a4cd43ea808d04b5034e06987790fba004c00c80d506d6216c00788c10ef215dc9c5823a81ab034c46080130ef21f7400785771401034e00c81e101a31f54005404d809a034a048c02f0169006600587d10031000e048800281973c4c00140c79672000a062c84d000502f6233800281732f1400140b5a2a2000a059cf9f000502c64088002815b240c00140ab84ca000a053c0b3000500865098002802b0054010409da49a000a04dd3310005025690c8002811f213c001408b97f2000a03fcfc1000501d6127800280e33564001406f9716000a035c2f90005019615c800280c70d54001406186ae000a02ec34d000501561af800280a306cc0014043861a000a01ec2fb000500be1898002804f0c3c0014019804e0062016c06313bd009e47f80028033006406d814100a2002c00c80db007a1f540cc40198026009c00c8a41140a387c50b4019801e00b49b58019007603442bb8b4f03e60f740c38d86805b2984016800f005d00b60018caf00b9009e009802700c2285c55f8cfb01e6289a013c68309d6157c021847b07fa02c40f98027005a0152030ca610006099400780f3016a242a028ce1f022900f609680b108ea0b7c099403b81b2282a017c02f121500b6058802701e60d9a00ec3dd04b6006600183130c924f7c9b5400f8006002c1a68b390006002c073809b0032045400784608033000c005834d00320e5c40f80f88033000c007809b0016039c05d801300ea03f4001800b01ce026c007853907ba151c062821302e60552009c7d70015003e001800b061e0d3439a400b80060064005801d001e101401680130ef23c4c19787cd120a02246e493a48027004c016c00f003a00640ae82f5029d004e00587cd027a07cc00e800b007603b2007c003001e240c0168013028204dc62f81148027000c00e802d001e240c00c803d0e76004c12d865d135e0bac4ee40138026007400c8547230e0bac4d7403d800600b4007890300160244070933500b900b6007801905c202aa009c01d0ade0062007c1f3003a002c0768019001e039400980d1005a0064007801d00260344530802f81f602d2009c019003a003c07281f3001603b4009804d005b1cec4f686b10075004e04e800a801f000c657801307ba01d40018caf0026002c007936b07ba2982009c003001632bc49b80130aa60474001800b002624dc2a981f32202000c0058013195e00740768935075a032c8378094804f28343268a0a803b002c00c801d004e035c05e802d000603b43a6895e805b002c0768019003a009c06b80bd0aee02ec7db802d19323ff2016c00b103e0064013801d1f6e035c05e87cd014a26d409e80ef124603fc4bc40278006009c04d800b005e00b400181b30136192499a8a750c3a0194561823f095a10f44278061250a09dc1d08cdc805f000c04d802710b6002c016c0a704b5009e035800a803b000c005801905c22e2c00e8c1d000600740138691001642944998168804f000c00590a51266154c60281b900561f3401380db026609ac04740278006002c7bf8b8b00320b841ce8947102614e485289330aa601fa00ec00b11ce025a005c003003a009c00c800b080a00b4048802f106206d2017c003003200740058405139a00b60018019003a002c2028027005a2c5c5be9291018e00f405c802e807b006400e800b080a009c01682e104a100b603b825505ea0982005c003003a006401680e3001600f40d989030cca01940de9072807b006400e802d01ca009c01e80b500fe013639d86990cae4e1201ec00b0032007401680e5004e1cec1b5885b13da03d47c5400b8032007401680e31c8a009c39d800b05d626e43788a08805b000c00e802700320b8401691f722a207a4160402f8006009c00c82e122a20b02016c003004e00b44819335195e0932016c003004e082465782370a7a041200ec027003a00b4017882d01aa024a017c003003a009c04d80d50582000c013809b003a0354017814108c20452017c003013600742aa802f0cca03aa017c0030136009c1348003004e026c42d8a61000600740138153005a013404d802b005e040448885471c4e26ba017c003004e00740a9809b017600bc2a389f90d623ed43e9402f803a00ac0138153005a013405d88c503d6282c55c86b10fa6022c0178b790fba02b42bd879e805b000c00e8027012200f4416802d00e900f6001801d0122009c038401d804e007401e933500de0144418825a80df02ec0138141022a151c1434051804e007401e9335049a009c00c801d007a0b8403782c3004e4cd412d8051022e0004488406f800615540d9818d020e1b2431084a5095610442f1806f01ee084424541078006213c4af403d9cc6000a00ec003003a009c00c803d0412026c23080c58486281200ec003003a03144e68027266a093200ec003018a06cc013801905c232bc7f38fc101ee14c400e8539036903160138553018a09849d58208820b154c55f40c5800601c604d8791058100f610a82ed04c1) (ReplayFast.packedGroup 6 0x18f41db81e700e20f0c00985a900ce29b2009c001008e001a004c005000215841db81e7001218ac00980710785004e712800680130004002805903cd001e00280010b99001600080050012001c00e4011865e11a2002c00b0002001432c80bb0012001c7e581628013020c0044005800a012c004c00b00021654004857701761f7400082210faa000400580110b2a004c0044011800200144198011014a0eda008c00b0002008c2ca80090aee02ec01080010012007c2d485970046006c2ca84f107f60004012886f09d60014004801f0b5220cc00d85950176009c0188011165241545ee855b133601740194025800a1c144774023800a20b40138103003f00040058595001215dc05d8005003e175c010c8051cf5007e000800b00361654004857709e202ec0028539105a175c03c880518ea009c0c08029098e0e4c04c401b80160004004801b017d00760058001017d006e0008005197e0882004c0010012196405d87d3000e058c7e5800a8013002400d801d008a20cc002866b008609f405e809b0ebe1d540368c84803b00143e9801b001200fc477900500aa32145ee806c8037002400280270205002600285d7001201142d288330cd6010c13e80bd01361d843af8755190a061446340098b4a20cc013818d0aaa302c2f284e90eaa023c13d80e8800b000400287cd000e002452e800b0002196419b8468801b2fbc0054009807200042b080050f9a001c4da83d2800b000400580090b2a001400391d880131f5c00083c3001a002432c400581060012006c039000b0004006801f000a158439680010b520edc06e800103e615741db865900160d143808703003a1f743f0834700350076005800f0afa15ec3cf80010b52165c095401b8002002c00785a9019e205c424400d8002007c00d800d000a158439680010cb215740f983b70b2a0074010862b110216742cd81b70016003c2bb80231092033c7da402380160d1c3f040218aa200f47268f4d09950076000800b0b2a15dc278801d0ab9007e3eb800c8037000400680050cb215841db872d118218ac3eb801b0b3a166c000800b0b2a15740db884923b2003c0058373019d006e00088c1110218aa004c7d30011005e2ca80138cb241bc1e1400d8002002c2ca80050cb20f0c00483371eda1f4a004c001076e1cb40f140058002157400680050002017441983b70e5a15843ea809501920314003800903160dd444280170026065a00bc00100f5004e2d680431066401405b810912b201fa002c001001e002c006859509e215dc1e188330ac215740f983b70e5a010c13e80130b52165c489801b0b72008c0b380ab11de1a443858429002e0a44147800500921f8c020833b0f5d004e00085950026006a00ec001045e165200dc00109e207cc2ae85ed0033156c3bb40138016000413e80430b2a20cc2ae802302ce3f9c265805e801b1f5c000800d0ab616542b0855d0bda07cc3e780010fa6001c00685610aba17b40f98013023616e2009c5a5106623bc084858501bd00360008561076e1f4c00480010aba004c2d48f070b7200647f3883300d609f40b380c1009e016c0064019a00a01ac01087548027000403580c10ac616542ae801f006e16e2007c0010ccd002e0b78001801e000432480130032002c115882d01724b92005c0190016057400780848017002c03880190016004c02e800101b6196c01f81148033002c3e887790026003c0058019105a01c4001932280330064009800f105a006c5a78001001e02bc32b809113d5006e00c800f002620b400588df012500663bc800b003201c4009800f000620b499140198036000400e8073007631cc00c401d8036003c009882d0ef202a4991401b801e004c416800b11be006c5a780190002003c7db82ed0145006e005801300ba00fa00cc001001e260432d89788027007400c800f0016004c0a7807102ba31cc0a040138032000400d802511ee00ac0098779001e321c991809f013900ae000800f00a600ba012c01b0ef2003c012883126460004324808700310096009801900a21de40008649004a019430f809f07fa00d401584f10a2100ae00c800b0162006c041802b142e236401687f4806b00640058051004a0194058801b001e101400980010c9215cc2bb897b193a281c2a880351a2e083c07b8148806b006402880010c92009430f840f0826019405387c2804b0004324800b00c6018401a401b81160066026801b00322d3c00080250c9a00ba00dc00126d6154c4da80010aa609f4005805d26d619244198d65018a1bac1ba8ab900360002026c00101b6193409940198002003c057864d00ad000600587d1001e00040a781410a9602ec0268001001e053c0a0801900ea0202000c0191eb60b8405a8f5b0032003c045807700ae0224068800081130064007808908090006482808d0002024617a8986811701c4005407580160174007806b00ea02cc0458527168502364f389e9000227aa040cc7302b9013606b87aa80330064007814f0282152c530402f801e0282012c00f22c100763e8800a8033003c00e801903e6003c8858a61001600f47a68025001e132c418401d8d22298200cc0d1027a002c07381f31f6a004a007c019003a003c1158091018d003e00e800f005e03946cc402f803a230408e401d815a02340078019005e)) (q (ReplayFast.packedGroup 4 0x2fc0008163000e000400680030c56389c1db40038012002c00080bf0fae0004004800b017e00140018001078616540088001000e002c00783b70b521c5c03440118002001c00685950aba0044078400d801a000431e401181860012006c0010016002405f87d28013001c005800500021a74358807d0ab9001600580010b2a001407685770fa2000400580bb0012298c32c40058002001c00480050f4215841db877d16cd001600287d10016000400280ed0012005a002c0050002002c0068013149e004406540138faa001c00083b70ac2002432c86f10e5a2992006c0050002002c00381e701da157435881f30199002600085610012004c00680150f42000431e85f501da0004038855b048d00560068009000a01ac04b806f00a201fa006c0090fa2000400a800901da00342d484f70cf207cc2b080130c7a17d400c4015800a0004004800d0cf2154c00988ed0372208a006c015000a00042a9855d002618f4402800c802b001c00280010016154c2ae81f30ac2004c31e86ed0bea293c00480ed003618ac3e883c30b2a1a4c30486070bee081420580410029006e0378fe7053d004e3e68009800a00040f385610012001c000862b076e01c40f84009800a000400481e70002002c065874d0b2900260028001000e158400485b90fa6) (ReplayFast.packedGroup 0 0x1a002c0038001000602ec8338594800703b400080090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h64 h84 h106 h112 h122 h123 h125 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3247,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1003 84),Z4110,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1696,Z2553⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3610,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1220 57),Z1866,(R u84 Z2691 84)⟩,⟨⟨Z560,Z3953,Z560,Z560⟩,(R u84 Z1406 84),Z2121,Z2823⟩,⟨⟨Z771,Z4025,Z771,Z771⟩,Z1543,Z2348,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3301,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1065 6),Z4128,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1749,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z425,Z3866,Z425,Z425⟩,Z1283,(R u70 Z1938 70),Z2755⟩,⟨⟨Z596,Z3971,Z596,Z596⟩,Z1428,(R Z2193 u171 171),Z2849⟩,⟨⟨Z863,Z4058,Z863,Z863⟩,Z1570,Z2401,Z3052⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3328,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1118 7),Z4152,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,(R Z2643 u113 113)⟩,⟨⟨Z481,Z3915,Z481,Z481⟩,Z1327,(R u71 Z1991 71),Z2781⟩,⟨⟨(R u70 Z661 70),Z3989,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1493,Z2231,Z2887⟩,⟨⟨(R Z921 u20 20),Z4075,(R Z921 u20 20),(R Z921 u20 20)⟩,(R (R Z1612 u64 64) u160 160),(R u112 Z2463 112),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3424,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1158,Z1828,Z2675⟩,⟨⟨Z521,Z3933,Z521,Z521⟩,Z1375,Z2043,Z2801⟩,⟨⟨(R u7 Z706 7),Z4007,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,(R u112 Z2268 112),Z2911⟩,⟨⟨(R u84 Z982 84),Z4092,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1630,(R u112 Z2482 112),(R (R (R Z3181 u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,(R Z4114 u106 106),Z1022,Z1022⟩,Z1707,(R Z2563 u178 178)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3670,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1229 57),Z1883,Z2700⟩,⟨⟨Z569,(R Z3957 u106 106),Z569,Z569⟩,(R u84 Z1410 84),(R Z2138 u170 170),Z2835⟩,⟨⟨(R u112 Z778 112),Z4029,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1550,(R u112 Z2359 112),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3305,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,Z2604⟩,⟨⟨Z437,Z3900,Z437,Z437⟩,(R Z1293 u154 154),(R u70 Z1947 70),Z2759⟩,⟨⟨Z612,Z3975,Z612,Z612⟩,(R (R Z1454 u61 61) u157 157),Z2201,Z2855⟩,⟨⟨(R u84 Z875 84),Z4062,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1576,(R u112 Z2411 112),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3372,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1127 7),Z4156,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2647⟩,⟨⟨Z495,Z3919,Z495,Z495⟩,(R Z1344 u155 155),(R u71 Z2000 71),Z2785⟩,⟨⟨(R u70 Z670 70),(R Z3993 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2238,Z2895⟩,⟨⟨(R u84 Z929 84),(R Z4079 u106 106),(R u84 Z929 84),(R u84 Z929 84)⟩,Z1616,(R u112 Z2467 112),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1184 u20 20),Z1837,Z2679⟩,⟨⟨Z526,Z3937,Z526,Z526⟩,Z1381,(R u112 Z2051 112),Z2805⟩,⟨⟨(R u71 Z720 71),Z4011,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1525,Z2277,(R u57 Z2918 57)⟩,⟨⟨(R u84 Z986 84),Z4097,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1636,(R u112 Z2486 112),(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 Z3293 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1043,(R Z4119 u106 106),Z1043,Z1043⟩,Z1725,(R Z2567 u178 178)⟩,⟨⟨(R u1 Z370 1),Z3725,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),(R Z1901 u69 69),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z575,Z3961,Z575,Z575⟩,Z1414,(R Z2142 u170 170),Z2839⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1561,(R Z2380 u106 106),(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u112 Z3309 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1097 70),Z4137,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,(R Z2618 u179 179)⟩,⟨⟨Z450,Z3907,Z450,Z450⟩,Z1312,Z1952,Z2764⟩,⟨⟨(R Z627 u69 69),Z3979,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1482,(R (R Z2219 u105 105) u123 123),Z2859⟩,⟨⟨(R u84 Z884 84),(R Z4066 u106 106),(R u84 Z884 84),(R u84 Z884 84)⟩,Z1582,(R u112 Z2415 112),Z3095⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3378,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1142 71),Z4160,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1810,Z2652⟩,⟨⟨Z504,Z3925,Z504,Z504⟩,(R Z1348 u155 155),Z2005,Z2790⟩,⟨⟨(R u70 Z677 70),Z3997,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1510,(R u112 Z2254 112),Z2901⟩,⟨⟨Z937,Z4084,Z937,Z937⟩,Z1621,(R u112 Z2471 112),(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3498,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u84 Z1194 84),Z1846,(R u84 Z2683 84)⟩,⟨⟨Z537,Z3943,Z537,Z537⟩,Z1388,(R u57 Z2070 57),Z2811⟩,⟨⟨(R u71 Z729 71),Z4016,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1532,(R Z2324 u105 105),(R u57 Z2926 57)⟩,⟨⟨(R u84 Z993 84),Z4101,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1640,(R u57 Z2496 57),Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3297,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1054 u69 69),Z4123,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1744 u106 106),Z2586⟩,⟨⟨(R u65 Z399 65),Z3757,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1274,(R u6 Z1918 6),(R u125 Z2735 125)⟩,⟨⟨Z579,Z3967,Z579,Z579⟩,(R u84 Z1418 84),Z2175,Z2844⟩,⟨⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1565,Z2395,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1103 70),Z4148,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2630⟩,⟨⟨(R Z472 u106 106),Z3911,(R Z472 u106 106),(R Z472 u106 106)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1968 7),Z2771⟩,⟨⟨(R u6 Z641 6),Z3985,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1488,Z2223,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z898,Z4071,Z898,Z898⟩,Z1586,Z2425,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3385,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1152 71),Z4164,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1824 u164 164),Z2659⟩,⟨⟨Z512,Z3929,Z512,Z512⟩,(R (R Z1371 u89 89) u123 123),(R Z2035 u48 48),Z2794⟩,⟨⟨(R u7 Z694 7),Z4003,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,Z2258,Z2907⟩,⟨⟨(R u84 Z978 84),Z4088,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1626,(R u112 Z2476 112),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3545,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u84 Z1202 84),Z1850,Z2687⟩,⟨⟨(R Z552 u140 140),Z3949,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1402,(R u57 Z2078 57),Z2817⟩,⟨⟨Z739,Z4020,Z739,Z739⟩,Z1537,Z2336,(R u57 Z2947 57)⟩,⟨⟨(R u84 Z999 84),Z4106,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u65 Z1679 65),(R u57 Z2505 57),(R (R Z3236 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 Z3251 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1004,Z4111,Z1004,Z1004⟩,Z1701,Z2554⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3613,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1223 57),(R Z1874 u5 5),(R u84 Z2692 84)⟩,⟨⟨Z562,Z3954,Z562,Z562⟩,Z1407,Z2128,Z2824⟩,⟨⟨(R u112 Z772 112),Z4026,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1544,(R Z2351 u48 48),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u112 Z3302 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1069 6),Z4129,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,(R Z2593 u122 122)⟩,⟨⟨Z428,Z3868,Z428,Z428⟩,(R Z1290 u154 154),(R u70 Z1941 70),Z2756⟩,⟨⟨Z599,Z3972,Z599,Z599⟩,(R (R Z1450 u61 61) u157 157),(R Z2194 u171 171),Z2850⟩,⟨⟨(R Z866 u20 20),Z4059,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1571,(R Z2404 u48 48),Z3072⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3351,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1120 7),Z4153,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1794,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z484,Z3916,Z484,Z484⟩,Z1328,(R u71 Z1993 71),Z2782⟩,⟨⟨(R u70 Z664 70),Z3990,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,Z2232,Z2888⟩,⟨⟨(R u84 Z925 84),Z4076,(R u84 Z925 84),(R u84 Z925 84)⟩,(R (R Z1613 u64 64) u160 160),(R u112 Z2464 112),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3425,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1163,Z1831,Z2676⟩,⟨⟨Z522,Z3934,Z522,Z522⟩,Z1376,(R u112 Z2045 112),Z2802⟩,⟨⟨(R Z709 u143 143),Z4008,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1520,Z2269,(R u57 Z2914 57)⟩,⟨⟨(R u84 Z983 84),Z4093,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1632,(R u112 Z2483 112),(R (R Z3183 u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3262 u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1025 u5 5),(R Z4116 u106 106),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,(R Z2564 u178 178)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3689,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1231 57),Z1884,Z2701⟩,⟨⟨Z570,(R Z3958 u106 106),Z570,Z570⟩,Z1411,(R Z2139 u170 170),Z2836⟩,⟨⟨(R u112 Z781 112),Z4030,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1552,Z2365,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u112 Z3306 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1089 70),Z4134,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2607⟩,⟨⟨Z440,Z3902,Z440,Z440⟩,(R Z1294 u154 154),(R u70 Z1949 70),Z2760⟩,⟨⟨Z613,Z3976,Z613,Z613⟩,(R u125 Z1458 125),Z2205,Z2856⟩,⟨⟨Z878,Z4063,Z878,Z878⟩,Z1578,(R u112 Z2412 112),(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3373,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1129 7),Z4157,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2648⟩,⟨⟨Z496,Z3920,Z496,Z496⟩,(R Z1345 u155 155),(R u71 Z2002 71),Z2786⟩,⟨⟨(R u70 Z673 70),(R Z3994 u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,Z2239,Z2897⟩,⟨⟨(R u84 Z931 84),Z4080,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1617,(R u112 Z2468 112),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3488,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1186 u20 20),Z1839,(R u84 Z2680 84)⟩,⟨⟨Z527,Z3938,Z527,Z527⟩,Z1382,(R u112 Z2054 112),Z2806⟩,⟨⟨(R u71 Z721 71),Z4012,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1526,Z2278,(R u57 Z2920 57)⟩,⟨⟨(R u84 Z988 84),Z4098,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1637,(R u112 Z2487 112),(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3294,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1045,(R Z4120 u106 106),Z1045,Z1045⟩,Z1731,Z2579⟩,⟨⟨(R u1 Z382 1),Z3729,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1269,(R Z1902 u69 69),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z576,Z3962,Z576,Z576⟩,(R u84 Z1415 84),(R Z2143 u170 170),Z2840⟩,⟨⟨(R u1 Z806 1),Z4050,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1562,Z2382,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u112 Z3310 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1099 70),Z4138,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,(R Z2619 u179 179)⟩,⟨⟨Z453,Z3908,Z453,Z453⟩,(R (R Z1317 u89 89) u122 122),Z1958,Z2767⟩,⟨⟨(R Z630 u69 69),Z3980,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1483,(R (R Z2220 u105 105) u123 123),Z2860⟩,⟨⟨(R u84 Z886 84),Z4067,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1583,(R u112 Z2416 112),Z3096⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3380,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1144 71),Z4161,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1820 u164 164),Z2653⟩,⟨⟨Z506,Z3926,Z506,Z506⟩,Z1354,Z2011,Z2791⟩,⟨⟨(R u70 Z679 70),Z3998,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1511,(R u112 Z2255 112),Z2902⟩,⟨⟨Z939,Z4085,Z939,Z939⟩,Z1622,(R u112 Z2472 112),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3501,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u84 Z1196 84),Z1847,Z2684⟩,⟨⟨Z540,Z3944,Z540,Z540⟩,Z1391,(R u57 Z2072 57),Z2812⟩,⟨⟨(R u71 Z730 71),Z4017,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1533,Z2329,(R u57 Z2927 57)⟩,⟨⟨(R u84 Z994 84),(R Z4102 u106 106),(R u84 Z994 84),(R u84 Z994 84)⟩,(R u1 Z1644 1),(R u57 Z2497 57),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u112 Z3298 112),Z35,Z35⟩,⟨(R Z1055 u69 69),Z4125,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1745 u106 106),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3817,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1275,(R u6 Z1921 6),(R Z2749 u113 113)⟩,⟨⟨Z580,Z3968,Z580,Z580⟩,(R u84 Z1419 84),Z2177,Z2845⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4054,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1566,Z2396,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z4149,Z1105,Z1105⟩,Z1783,Z2639⟩,⟨⟨(R Z473 u106 106),Z3912,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1321 u122 122),(R u7 Z1976 7),Z2776⟩,⟨⟨(R u6 Z644 6),Z3986,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,Z2225,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z913,Z4072,Z913,Z913⟩,Z1587,Z2427,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1153 71),Z4165,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1825 u164 164),Z2661⟩,⟨⟨Z513,Z3930,Z513,Z513⟩,(R (R Z1372 u89 89) u123 123),Z2038,Z2796⟩,⟨⟨(R u7 Z695 7),Z4004,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,Z2259,Z2908⟩,⟨⟨(R u84 Z979 84),Z4089,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1627,(R u112 Z2478 112),Z3158⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3546,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1204,Z1851,(R u84 Z2688 84)⟩,⟨⟨(R Z553 u140 140),Z3950,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u84 Z1403 84),(R u57 Z2080 57),Z2818⟩,⟨⟨Z745,(R Z4021 u106 106),Z745,Z745⟩,Z1538,Z2337,(R u57 Z2948 57)⟩,⟨⟨(R u84 Z1000 84),Z4107,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2506 57),(R (R Z3237 u61 61) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3252 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,Z4112,Z1013,Z1013⟩,Z1704,Z2560⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1225 57),Z1879,(R u84 Z2693 84)⟩,⟨⟨Z563,Z3955,Z563,Z563⟩,Z1408,Z2130,Z2833⟩,⟨⟨(R u112 Z775 112),Z4027,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1547,(R u112 Z2357 112),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3303,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1073 6),Z4130,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,Z2594⟩,⟨⟨Z431,Z3896,Z431,Z431⟩,(R Z1291 u154 154),(R u70 Z1944 70),Z2757⟩,⟨⟨Z607,Z3973,Z607,Z607⟩,(R (R Z1451 u61 61) u157 157),(R Z2195 u171 171),Z2853⟩,⟨⟨(R Z868 u20 20),Z4060,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1572,(R u112 Z2409 112),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨Z189,Z3352,Z189,Z189⟩,⟨(R u7 Z1122 7),Z4154,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1795,(R Z2645 u123 123)⟩,⟨⟨Z490,(R Z3917 u106 106),Z490,Z490⟩,Z1330,(R u71 Z1994 71),Z2783⟩,⟨⟨(R u70 Z667 70),Z3991,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,Z2233,Z2889⟩,⟨⟨(R u84 Z926 84),Z4077,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1614,(R u112 Z2465 112),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3427,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1172,Z1832,(R u84 Z2677 84)⟩,⟨⟨Z524,Z3935,Z524,Z524⟩,Z1378,(R u112 Z2048 112),Z2803⟩,⟨⟨(R u71 Z714 71),Z4009,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1522,(R Z2273 u106 106),(R u57 Z2916 57)⟩,⟨⟨(R u84 Z984 84),Z4095,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1634,(R u112 Z2484 112),(R u125 Z3187 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3291,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R Z4117 u106 106),Z1031,Z1031⟩,Z1720,(R Z2565 u178 178)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3690,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1232 57),Z1889,Z2704⟩,⟨⟨Z572,Z3959,Z572,Z572⟩,(R u84 Z1412 84),(R Z2140 u170 170),Z2837⟩,⟨⟨(R u112 Z784 112),Z4031,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1553,(R u112 Z2369 112),(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u112 Z3307 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1091 70),Z4135,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1768,(R Z2615 u179 179)⟩,⟨⟨Z442,Z3903,Z442,Z442⟩,(R Z1295 u154 154),(R u70 Z1950 70),Z2761⟩,⟨⟨Z618,Z3977,Z618,Z618⟩,(R Z1475 u89 89),Z2214,Z2857⟩,⟨⟨Z880,Z4064,Z880,Z880⟩,Z1579,(R u112 Z2413 112),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3375,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1130 7),Z4158,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1802,Z2649⟩,⟨⟨Z501,Z3921,Z501,Z501⟩,(R Z1346 u155 155),(R u71 Z2003 71),Z2787⟩,⟨⟨(R u70 Z674 70),Z3995,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1508,Z2243,Z2899⟩,⟨⟨(R u84 Z933 84),Z4081,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1619,(R u112 Z2469 112),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3489,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1189 u20 20),Z1840,Z2681⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,Z1385,Z2060,Z2807⟩,⟨⟨(R u71 Z723 71),Z4013,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1528,(R u125 Z2305 125),(R u57 Z2921 57)⟩,⟨⟨(R u84 Z990 84),Z4099,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1638,(R u57 Z2490 57),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3295,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1051 u69 69),(R Z4121 u106 106),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1741 u106 106),Z2580⟩,⟨⟨(R Z391 u137 137),Z3746,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1271,(R Z1903 u69 69),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z577,Z3965,Z577,Z577⟩,(R u84 Z1416 84),Z2170,Z2841⟩,⟨⟨(R u1 Z808 1),Z4051,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1563,Z2393,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3312,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1100 70),Z4139,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,(R Z2620 u179 179)⟩,⟨⟨Z459,Z3909,Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1965 7),Z2768⟩,⟨⟨(R Z631 u69 69),Z3983,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1484,(R Z2221 u123 123),Z2862⟩,⟨⟨Z889,Z4068,Z889,Z889⟩,Z1584,(R u112 Z2418 112),Z3097⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3382,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1146 71),Z4162,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1821 u164 164),Z2655⟩,⟨⟨Z507,Z3927,Z507,Z507⟩,Z1365,Z2017,Z2792⟩,⟨⟨Z682,Z4001,Z682,Z682⟩,Z1512,(R u112 Z2256 112),Z2904⟩,⟨⟨Z942,Z4086,Z942,Z942⟩,Z1623,(R u112 Z2473 112),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3505,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1198,Z1848,Z2685⟩,⟨⟨(R Z549 u140 140),Z3947,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1394,(R u57 Z2074 57),Z2814⟩,⟨⟨(R u71 Z732 71),Z4018,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2334,(R u57 Z2928 57)⟩,⟨⟨(R u84 Z995 84),Z4103,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u65 Z1670 65),(R u57 Z2499 57),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3299,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1056 u69 69),Z4126,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3823,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1277,(R u6 Z1924 6),Z2753⟩,⟨⟨Z586,Z3969,Z586,Z586⟩,Z1420,Z2180,Z2846⟩,⟨⟨Z845,Z4056,Z845,Z845⟩,Z1567,Z2398,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨Z1110,Z4150,Z1110,Z1110⟩,Z1784,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z474,Z3913,Z474,Z474⟩,Z1322,(R u7 Z1978 7),Z2779⟩,⟨⟨(R u6 Z647 6),Z3987,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1491,Z2226,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z916,Z4073,Z916,Z916⟩,(R (R Z1609 u64 64) u160 160),Z2434,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1155 71),Z4166,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2664⟩,⟨⟨Z516,Z3931,Z516,Z516⟩,(R Z1373 u123 123),(R u112 Z2039 112),Z2797⟩,⟨⟨(R u7 Z703 7),Z4005,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,(R u112 Z2266 112),Z2909⟩,⟨⟨(R u84 Z980 84),Z4090,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1628,(R u112 Z2479 112),(R (R (R Z3179 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3581,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u84 Z1207 84),Z1852,(R u84 Z2689 84)⟩,⟨⟨Z554,Z3951,Z554,Z554⟩,Z1404,(R u57 Z2081 57),Z2820⟩,⟨⟨(R Z761 u48 48),Z4022,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1540,Z2339,(R u57 Z2949 57)⟩,⟨⟨(R u84 Z1001 84),Z4108,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1693,Z2541,(R u125 Z3239 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3253 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z4113 u106 106),Z1019,Z1019⟩,Z1705,(R Z2562 u178 178)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3645,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),Z1880,Z2694⟩,⟨⟨Z568,Z3956,Z568,Z568⟩,(R u84 Z1409 84),Z2132,Z2834⟩,⟨⟨Z777,Z4028,Z777,Z777⟩,Z1549,(R u112 Z2358 112),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u112 Z3304 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1074 6),Z4131,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,Z2601⟩,⟨⟨Z434,Z3898,Z434,Z434⟩,(R Z1292 u154 154),(R u70 Z1946 70),Z2758⟩,⟨⟨Z610,Z3974,Z610,Z610⟩,(R (R Z1452 u61 61) u157 157),(R Z2196 u171 171),Z2854⟩,⟨⟨(R u84 Z873 84),Z4061,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1573,(R u112 Z2410 112),(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3353,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1124 7),Z4155,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1798,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z493,(R Z3918 u106 106),Z493,Z493⟩,Z1336,(R u71 Z1997 71),Z2784⟩,⟨⟨(R u70 Z668 70),Z3992,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,Z2237,Z2891⟩,⟨⟨(R u84 Z928 84),Z4078,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1615,(R u112 Z2466 112),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1178,Z1836,Z2678⟩,⟨⟨Z525,Z3936,Z525,Z525⟩,Z1379,Z2049,Z2804⟩,⟨⟨(R u71 Z717 71),Z4010,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1523,Z2276,(R u57 Z2917 57)⟩,⟨⟨(R u84 Z985 84),Z4096,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1635,(R u112 Z2485 112),(R u125 Z3192 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3292,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,(R Z4118 u106 106),Z1041,Z1041⟩,Z1722,(R Z2566 u178 178)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3696,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),(R Z1900 u69 69),Z2707⟩,⟨⟨Z574,Z3960,Z574,Z574⟩,Z1413,(R Z2141 u170 170),Z2838⟩,⟨⟨Z786,Z4048,Z786,Z786⟩,Z1555,(R u112 Z2371 112),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3308,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1095 70),Z4136,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,(R Z2616 u179 179)⟩,⟨⟨Z448,Z3904,Z448,Z448⟩,Z1306,(R u70 Z1951 70),Z2762⟩,⟨⟨Z619,Z3978,Z619,Z619⟩,Z1481,(R (R Z2217 u105 105) u123 123),Z2858⟩,⟨⟨(R u84 Z882 84),Z4065,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1581,(R u112 Z2414 112),(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3376,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1139 71),Z4159,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1804,Z2650⟩,⟨⟨Z503,Z3922,Z503,Z503⟩,(R Z1347 u155 155),(R u71 Z2004 71),Z2788⟩,⟨⟨(R u70 Z676 70),Z3996,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,(R Z2245 u48 48),Z2900⟩,⟨⟨Z935,Z4083,Z935,Z935⟩,Z1620,(R u112 Z2470 112),(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3491,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1193,Z1841,(R u84 Z2682 84)⟩,⟨⟨Z534,Z3942,Z534,Z534⟩,Z1387,(R u57 Z2067 57),Z2808⟩,⟨⟨(R u71 Z726 71),Z4014,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1531,(R u125 Z2318 125),(R u57 Z2922 57)⟩,⟨⟨(R u84 Z992 84),Z4100,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1639,(R u57 Z2493 57),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u112 Z3296 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1053 u69 69),(R Z4122 u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1743 u106 106),Z2583⟩,⟨⟨(R u65 Z396 65),Z3756,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1272,(R u6 Z1914 6),(R u125 Z2728 125)⟩,⟨⟨Z578,Z3966,Z578,Z578⟩,Z1417,Z2171,Z2843⟩,⟨⟨(R u65 Z821 65),(R Z4052 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1564,Z2394,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1102 70),Z4147,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2627⟩,⟨⟨(R Z469 u106 106),Z3910,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1967 7),Z2770⟩,⟨⟨Z633,Z3984,Z633,Z633⟩,Z1485,(R (R Z2222 u105 105) u123 123),Z2866⟩,⟨⟨Z896,Z4070,Z896,Z896⟩,Z1585,Z2421,Z3098⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3384,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1150 71),Z4163,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1823 u164 164),Z2658⟩,⟨⟨Z510,Z3928,Z510,Z510⟩,(R (R Z1370 u89 89) u123 123),(R Z2033 u48 48),Z2793⟩,⟨⟨Z686,Z4002,Z686,Z686⟩,Z1513,Z2257,Z2906⟩,⟨⟨Z950,Z4087,Z950,Z950⟩,Z1624,(R u112 Z2474 112),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u84 Z1200 84),Z1849,(R u84 Z2686 84)⟩,⟨⟨(R Z551 u140 140),Z3948,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1400 u20 20),(R u57 Z2076 57),Z2815⟩,⟨⟨Z735,Z4019,Z735,Z735⟩,Z1535,Z2335,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨⟨(R u84 Z998 84),Z4104,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u65 Z1673 65),(R u57 Z2503 57),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 Z3300 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1057,Z4127,Z1057,Z1057⟩,Z1748,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z421,Z3854,Z421,Z421⟩,Z1280,(R u70 Z1935 70),Z2754⟩,⟨⟨Z590,Z3970,Z590,Z590⟩,(R u84 Z1421 84),(R Z2191 u171 171),Z2847⟩,⟨⟨Z854,Z4057,Z854,Z854⟩,Z1569,Z2399,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3321,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1116 7),Z4151,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z480,Z3914,Z480,Z480⟩,Z1323,(R u71 Z1988 71),Z2780⟩,⟨⟨(R u6 Z653 6),Z3988,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1492,Z2227,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z919 u20 20),Z4074,(R Z919 u20 20),(R Z919 u20 20)⟩,(R (R Z1610 u64 64) u160 160),(R u112 Z2462 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1156 71),Z4167,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,Z2674⟩,⟨⟨Z519,Z3932,Z519,Z519⟩,(R (R Z1374 u89 89) u123 123),(R u112 Z2042 112),Z2800⟩,⟨⟨(R u7 Z704 7),Z4006,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1518,(R u112 Z2267 112),Z2910⟩,⟨⟨(R u84 Z981 84),(R Z4091 u106 106),(R u84 Z981 84),(R u84 Z981 84)⟩,Z1629,(R u112 Z2480 112),(R (R (R Z3180 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z315,Z3582,Z315,Z315⟩,Z1213,Z1860,Z2690⟩,⟨⟨Z559,Z3952,Z559,Z559⟩,Z1405,(R u57 Z2083 57),Z2821⟩,⟨⟨(R u112 Z769 112),Z4023,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1541,Z2346,(R u57 Z2950 57)⟩,⟨⟨(R u84 Z1002 84),Z4109,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1695,Z2545,(R u125 Z3241 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
