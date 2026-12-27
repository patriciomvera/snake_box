import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (lf 89464347826477860678582280) (lf 55531042021443) (lf 57731273498697)) (node (node (lf 3422740499) (lf 3359103) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 7315529805) (lf 69826438324271)) (node (node (lf 50031738707987) (lf 16107601972) (lf 50031738707987) (lf 50031738707987)) (lf 35737953443865) (lf 12618104422856315822102) (lf 14093884496544902398014)) (node (node (lf 2617548835) (lf 126458467762266) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401632412) (lf 8523604055) (lf 3277083))) (node (node (node (lf 303109) (lf 3539287) (lf 303109) (lf 303109)) (lf 58827831861283) (lf 56629748359235) (lf 1080992019110461608)) (node (node (lf 83418980732527781374738436) (lf 1966215) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 7449747535) (lf 140203773452463)) (node (node (lf 6241361947) (lf 12482838586) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 5973385289) (lf 139654890193088)) (node (node (lf 55528357437477) (lf 139653412798566) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 1144036915261587614) (lf 3260715))) (node (node (node (lf 79791760533807327459983364) (lf 3457381) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234859) (lf 48933703852103) (lf 130857723322538)) (node (node (lf 47832446984211) (lf 105563317338136) (lf 47832446984211) (lf 47832446984211)) (lf 93091568007182266614972436) (lf 5436465225) (lf 974899)) (node (node (lf 1302559) (lf 16107700288) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 12765696389844702937114) (lf 3383707)) (node (lf 1368103) (lf 35738356228129) (lf 7181459491) (lf 3408183))) (node (node (node (lf 1695903) (lf 3244397) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 13745439023113) (lf 11274879016) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 1744981) (lf 16711884985)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 6241820701) (lf 3178773)) (node (lf 100617059360931) (lf 5033730115) (lf 1892455) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (lf 128104447385737) (lf 97926090784102505085681668) (lf 1621353597059530792)) (node (node (lf 1220755) (lf 3473791) (lf 1220755) (lf 1220755)) (lf 26941189365801) (lf 14027432139) (lf 132507192090855)) (node (node (lf 102815008792731) (lf 102266795671606) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974297) (lf 14564384919) (lf 17114718399)) (node (node (lf 3422904355) (lf 16913219674) (lf 3422904355) (lf 3422904355)) (lf 35738356244527) (lf 69825364451415) (lf 3211553))) (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (lf 102815948431523) (lf 47834057990211) (lf 61030211084387)) (node (node (lf 99516339658901) (lf 2064519) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 7449862223) (lf 9372026984762097385646)) (node (node (lf 6241361941) (lf 128655343566906) (lf 6241361941) (lf 6241361941)) (lf 7084382990303170461848) (lf 136903762043093) (lf 3187075)) (node (node (lf 125905424130211) (lf 139653681234026) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 1585318752055656480) (lf 3178801))) (node (node (node (lf 9887797121271134814212) (lf 3408231) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234853) (lf 57730333810761) (lf 1941613)) (node (node (lf 100615582834835) (lf 119856968712216) (lf 100615582834835) (lf 100615582834835)) (lf 101716973625493) (lf 131955422773392) (lf 13651140118578578866226)) (node (node (lf 4228112411) (lf 14227767368) (lf 4228112411) (lf 4228112411)) (lf 104466222637210) (lf 121510733373595) (lf 3178765)) (node (lf 56628003282983) (lf 11806208975238779568160) (lf 107598382910851810972958756) (lf 3522871))) (node (node (node (lf 270353) (lf 3309935) (lf 270353) (lf 270353)) (lf 4228259887) (lf 129206509461699) (lf 132507057823917)) (node (node (lf 84628054252200188107194376) (lf 16107503656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855785096552431766) (lf 12544308438262711230484) (lf 8523833435)) (node (node (lf 2214846489) (lf 16644735060) (lf 2214846489) (lf 2214846489)) (lf 103916399665309) (lf 139103053766813) (lf 3326229)) (node (lf 6715398561535624495238) (lf 6644392003) (lf 108203214755541699262988326) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 125908377247941) (lf 136905372803303)) (node (node (lf 1220629) (lf 1966085) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 14027432133) (lf 132507192058031)) (node (node (lf 120409073901723) (lf 119858981978166) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184567) (lf 999917878962077846) (lf 17114833137)) (node (node (lf 11476983971) (lf 16107995236) (lf 11476983971) (lf 11476983971)) (lf 69823350956079) (lf 69825364418591) (lf 3227943))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 127007486173379) (lf 59930564976683)) (node (node (lf 6641530511650192507012) (lf 2031633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638579237) (lf 16040730831) (lf 16175177961)) (node (node (lf 12684861595) (lf 139650460008506) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 136354006221012) (lf 3260675)) (node (node (lf 99517413531813) (lf 2064632) (lf 99517413531813) (lf 99517413531813)) (lf 7084410014100092207262) (lf 6913040483) (lf 3277107))) (node (node (node (lf 918828892453732484) (lf 3539303) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 1663051) (lf 1639370194458083372)) (node (node (lf 100615985488019) (lf 16107372568) (lf 100615985488019) (lf 100615985488019)) (lf 103366241058964) (lf 1745091) (lf 8523800679)) (node (node (lf 10805829783) (lf 15435874376) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 999920078253801626) (lf 3293453)) (node (lf 88858040197222780681601030) (lf 12953575613) (lf 130307766132933) (lf 3440955))) (node (node (node (lf 1319057) (lf 3424627) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 1053955576194228418) (lf 139104127590573)) (node (node (lf 7969714099905612644488) (lf 100067638165556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 14564368533) (lf 8255135803)) (node (node (lf 4362346521) (lf 125358687682646) (lf 4362346521) (lf 4362346521)) (lf 139101174472885) (lf 995415378645057692) (lf 3277079)) (node (lf 1384489) (lf 1614019) (lf 131407277777063) (lf 3162439)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (lf 32438613270563) (lf 8412670172895966150788) (lf 132506789388457)) (node (node (lf 46731190542357) (lf 2064389) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827363070096) (lf 1695823) (lf 131407411994799)) (node (node (lf 981886983818403986) (lf 16644489270) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288703129) (lf 48934106603545) (lf 16980582641)) (node (node (lf 29139809902627) (lf 128658296356966) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 140202699612319) (lf 3457321))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 1035945575395639430) (lf 109412288176132714901618730)) (node (node (lf 47830433718291) (lf 92369177608216) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 16040714439) (lf 958563)) (node (node (lf 12684861589) (lf 119859653066816) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665754) (lf 51133398212635) (lf 3449251)) (node (lf 6641602578041397330052) (lf 9371810785588483047582) (lf 7181492323) (lf 3473717))) (node (node (node (lf 1302663) (lf 3441003) (lf 1302663) (lf 1302663)) (lf 12685025453) (lf 58829979607107) (lf 132507057873069)) (node (node (lf 7896026202252887867526) (lf 98967321215016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 93696104730989123407855638) (lf 1761427) (lf 7986798647)) (node (node (lf 12819095707) (lf 2064456) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 6241869853) (lf 3244303)) (node (lf 127004935774371) (lf 12953559201) (lf 129757943210148) (lf 3277117))) (node (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 5167996997) (lf 1957999)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 121510330671253) (lf 139104060407996)) (node (node (lf 864779649745649808) (lf 16644751446) (lf 864779649745649808) (lf 864779649745649808)) (lf 139100905971869) (lf 6376087639) (lf 3490073)) (node (lf 57727649128485) (lf 1613893) (lf 127558852591782) (lf 3457353))))) (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (lf 89464347826477860678565896) (lf 46734412161093) (lf 57731273498665)) (node (node (lf 3422773267) (lf 3383707) (lf 3422773267) (lf 3422773267)) (lf 16040583343) (lf 6241755205) (lf 69826438291535)) (node (node (lf 10404224882845128286226) (lf 16644472884) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11511025036863824265240) (lf 12618104419557713690646) (lf 14093884496544365527102)) (node (node (lf 2885984291) (lf 128657491050586) (lf 2885984291) (lf 2885984291)) (lf 9298023808193998979228) (lf 6376054815) (lf 3391773))) (node (node (node (lf 565253) (lf 3359067) (lf 565253) (lf 565253)) (lf 10994520702001000833058) (lf 47834058006599) (lf 1117024664621465768)) (node (node (lf 83418980840616371454885892) (lf 2031623) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959873587) (lf 5302214727) (lf 9372026984762366017742)) (node (node (lf 2214830101) (lf 117660227125306) (lf 2214830101) (lf 2214830101)) (lf 136902151184553) (lf 5973385241) (lf 139654890127552)) (node (node (lf 55528894308389) (lf 16108044394) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 6376005665) (lf 3309867))) (node (node (node (lf 684626317392527492) (lf 3506533) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288703013) (lf 57729796874311) (lf 1071986469458493610)) (node (node (lf 47832447049751) (lf 10201137176) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025196665124454420) (lf 5436448841) (lf 1007715)) (node (node (lf 2214846491) (lf 16644571200) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 122610379350219) (lf 3178761)) (node (lf 30239321546787) (lf 35738356162593) (lf 1876069) (lf 3424567))) (node (node (node (lf 1695919) (lf 3309933) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 120410282221763) (lf 139104127639725)) (node (node (lf 84628054252200188107210772) (lf 117659019165736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104465954168998) (lf 51132995510293) (lf 136904835801273)) (node (node (lf 8191210140627843104918) (lf 126458065109076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 12839352759550854397980) (lf 3195157)) (node (lf 127005338427555) (lf 6644342851) (lf 61029808136231) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 97926681079912863791333380) (lf 132506789404901)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 13758980293) (lf 132507192090831)) (node (node (lf 102814874558611) (lf 105565330604086) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 119311441649815) (lf 17114587327)) (node (node (lf 87650737709102135901454371) (lf 139652607492186) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956091) (lf 69825364451407) (lf 3391779))) (node (node (node (lf 1613957) (lf 3539291) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 56630687883331) (lf 61030211084363)) (node (node (lf 117108525703317) (lf 17046757502) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 14027448523) (lf 16175194349)) (node (node (lf 6241624093) (lf 16107651130) (lf 6241624093) (lf 6241624093)) (lf 9150449853405433594024) (lf 119311441764505) (lf 3195139)) (node (node (lf 99517413499043) (lf 2031856) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 1585318752055590944) (lf 3211569))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (lf 7315365933) (lf 99135754527523827993837576) (lf 59930565189709)) (node (node (lf 100615985504407) (lf 125354526933016) (lf 100615985504407) (lf 100615985504407)) (lf 103366442524836) (lf 131955422757008) (lf 7852564565)) (node (node (lf 4228112407) (lf 14362001480) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 14967070923) (lf 3195149)) (node (lf 56628540153895) (lf 11806208975238779502624) (lf 107598678058756990325784612) (lf 3326265))) (node (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (lf 7449485359) (lf 129207314800843) (lf 139104396091597)) (node (node (lf 119307280507029) (lf 16644374568) (lf 119307280507029) (lf 119307280507029)) (lf 104465886920854) (lf 12544308436063486509076) (lf 8523833403)) (node (node (lf 4362346527) (lf 16913170516) (lf 4362346527) (lf 4362346527)) (lf 139100906021045) (lf 139103053717709) (lf 3162391)) (node (lf 8486285992611741450374) (lf 11880144576919061954627) (lf 108203214782563847118569510) (lf 3424579)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 954875284410613892) (lf 132506789404841)) (node (node (lf 29138736029715) (lf 1966213) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 14832738501) (lf 140203907735759)) (node (node (lf 120409073868947) (lf 125356540198966) (lf 120409073868947) (lf 120409073868947)) (lf 101717107875993) (lf 1777753) (lf 17114833089)) (node (node (lf 93469629776035) (lf 16644866148) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956063) (lf 122610245099727) (lf 3309863))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 127008023044291) (lf 109412288176133265261609034)) (node (node (lf 7822122132367603810436) (lf 2031761) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339638579221) (lf 13893198023) (lf 8892402629997261095088)) (node (node (lf 14832345243) (lf 12885491776) (lf 14832345243) (lf 14832345243)) (lf 33539064422427) (lf 119311374647448) (lf 3293443)) (node (node (lf 125905692598437) (lf 17047683198) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751548590) (lf 7181475939) (lf 3375413))) (node (node (node (lf 385055) (lf 3342697) (lf 385055) (lf 385055)) (lf 12684992683) (lf 58829979623499) (lf 132507057873125)) (node (node (lf 118209782145171) (lf 16644243480) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163456660) (lf 1745043) (lf 8523800663)) (node (node (lf 12819112095) (lf 15704342600) (lf 12819112095) (lf 12819112095)) (lf 35738222026797) (lf 1810525) (lf 3326221)) (node (lf 88859811084653856798556166) (lf 12953575609) (lf 128108474179749) (lf 3506491))) (node (node (node (lf 1450129) (lf 3506547) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 1053962173263995074) (lf 8855504637150434525356)) (node (node (lf 7969822186296669536392) (lf 105565196386356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813337) (lf 14832804037) (lf 16980484317)) (node (node (lf 87045020344130017658339344) (lf 126458199326806) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472877) (lf 1135028616763703452) (lf 3375385)) (node (lf 26940786663461) (lf 13624729795) (lf 128108608413863) (lf 3342663)))) (node (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (lf 58826892337187) (lf 1630279) (lf 136904835899561)) (node (node (lf 46732801155093) (lf 2064517) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 5436465227) (lf 140203773485263)) (node (node (lf 981886983952621714) (lf 16912924726) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184565) (lf 5973401673) (lf 16980582593)) (node (node (lf 55528088969251) (lf 16108011622) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672799) (lf 1144036915530088654) (lf 3506473))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 44535120453701) (lf 131407546245291)) (node (node (lf 30238650343447) (lf 98966247473176) (lf 30238650343447) (lf 30238650343447)) (lf 93089501971846011145191444) (lf 16040845519) (lf 958515)) (node (node (lf 14832345237) (lf 125357211287616) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550600218) (lf 12765696389844770185290) (lf 3482023)) (node (lf 8412490009117514285188) (lf 9371806279240076607646) (lf 6913024067) (lf 3506485))) (node (node (node (lf 1433735) (lf 3457387) (lf 1433735) (lf 1433735)) (lf 15906250925) (lf 12175256455500821782594) (lf 139104127639781)) (node (node (lf 7896026205551422750854) (lf 100066832859176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93696104703966975552176150) (lf 1794243) (lf 7986667575)) (node (node (lf 14966579355) (lf 17046683720) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 51133398294605) (lf 3260687)) (node (lf 100617059377319) (lf 12953460897) (lf 127558718357668) (lf 3350935))) (node (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 7315497035) (lf 69826438324327)) (node (node (lf 50029859676187) (lf 125356405981236) (lf 50029859676187) (lf 50029859676187)) (lf 35737953542185) (lf 990910679573102740) (lf 2089087)) (node (node (lf 864779649745617040) (lf 16913186902) (lf 864779649745617040) (lf 864779649745617040)) (lf 7084401006900703232156) (lf 8523604059) (lf 3522841)) (node (lf 89462576903014139050622984) (lf 46734143692867) (lf 1071984270166769830) (lf 3162443))))) (node (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (lf 97318121824421) (lf 55531042054213) (lf 57731273269289)) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 7315497029) (lf 69826438291503)) (node (node (lf 10404368998033204142098) (lf 16912908340) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719541) (lf 103367511432038939215052822) (lf 14093884494345342271550)) (node (node (lf 2886000675) (lf 16107913306) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 8523604047) (lf 3440925))) (node (node (node (lf 1122437) (lf 3391835) (lf 1122437) (lf 1122437)) (lf 10994736874783114616866) (lf 56630151028807) (lf 1117024664621449384)) (node (node (lf 99516071190675) (lf 2031751) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 7449731147) (lf 9372026984762366017710)) (node (node (lf 6241394717) (lf 119859250413626) (lf 6241394717) (lf 6241394717)) (lf 136902151184537) (lf 48933972287513) (lf 139654621692096)) (node (node (lf 55528894341157) (lf 16644915306) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 6241787937) (lf 3457325))) (node (node (node (lf 756683911430455428) (lf 3539301) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094042157) (lf 44535120453641) (lf 129758144315562)) (node (node (lf 84022336846697872777953286) (lf 116558433779736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93091568025198314593222676) (lf 12396576851988690042896) (lf 1007667)) (node (node (lf 2214846487) (lf 16913006656) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 14832853195) (lf 3211529)) (node (lf 56627600613411) (lf 96716463925156082222497824) (lf 107598678076773038304280644) (lf 3473719))) (node (node (node (lf 927837191354318982) (lf 3342701) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 129206375243971) (lf 139104396091621)) (node (node (lf 84628054252196339615170568) (lf 119858042454056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104465954168982) (lf 12544308438262711230532) (lf 136904768684216)) (node (node (lf 1318945) (lf 128657088397396) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 139103053766869) (lf 3227925)) (node (lf 127005875298467) (lf 5033746499) (lf 108203214782563847118798918) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 125907840311491) (lf 136904835916005)) (node (node (lf 1237139) (lf 3539327) (lf 1237139) (lf 1237139)) (lf 35737416605737) (lf 14832738507) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 12214403126) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 14967038103) (lf 140203706269886)) (node (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (lf 35738356211743) (lf 69825364451359) (lf 3522851))) (node (node (node (lf 73735) (lf 3178845) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 56630687948871) (lf 61030211084331)) (node (node (lf 117110136316053) (lf 1966097) (lf 117110136316053) (lf 117110136316053)) (lf 92484965266054652776169490) (lf 14027448519) (lf 16175194345)) (node (node (lf 85837127663781805736280084) (lf 16644522042) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9150449853405433495704) (lf 136903762043033) (lf 3219847)) (node (node (lf 125905692565667) (lf 2064624) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 1585318751787155488) (lf 3309873))) (node (node (node (lf 1679517) (lf 3457383) (lf 1679517) (lf 1679517)) (lf 90673421238059478307651620) (lf 99135754527527676485877768) (lf 59930565189677)) (node (node (lf 118208171548823) (lf 126454038577176) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524820) (lf 1761493) (lf 7852564533)) (node (node (lf 6375596055) (lf 14630469704) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 14967070875) (lf 3244301)) (node (lf 56628540137507) (lf 11806208975238511067168) (lf 107598678076771388835266596) (lf 3359035))) (node (node (node (lf 663569) (lf 3359091) (lf 663569) (lf 663569)) (lf 4228243495) (lf 129207314768067) (lf 139104396091565)) (node (node (lf 119307280490633) (lf 16912810024) (lf 119307280490633) (lf 119307280490633)) (lf 1515577) (lf 12544308438262509764628) (lf 8255266907)) (node (node (lf 2214830105) (lf 139652204838996) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 139103053717661) (lf 3211543)) (node (lf 8486322024707362447494) (lf 13356277955) (lf 108203214782563297027211302) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 1026932878448541828) (lf 136904835915945)) (node (node (lf 46732801122323) (lf 2031621) (lf 46732801122323) (lf 46732801122323)) (lf 7084346957107568115856) (lf 15906480325) (lf 140203773485287)) (node (node (lf 837756402579759250) (lf 126456051843126) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297257) (lf 5973401685) (lf 17114800369)) (node (node (lf 1351717) (lf 16913301604) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 122610245099679) (lf 3375401))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 127008023109831) (lf 109412288176133265261609002)) (node (node (lf 7822230220957683957892) (lf 2064401) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834789) (lf 16040714443) (lf 974965)) (node (node (lf 10805813397) (lf 116561118134336) (lf 10805813397) (lf 10805813397)) (lf 32439015923739) (lf 136354006220952) (lf 3326211)) (node (node (lf 125906229469349) (lf 17047715966) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751548574) (lf 6778806339) (lf 3391797))) (node (node (node (lf 647215) (lf 3359083) (lf 647215) (lf 647215)) (lf 15906218155) (lf 58829174300739) (lf 139104396091627)) (node (node (lf 118209782210711) (lf 16912678936) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 1794263) (lf 8523800631)) (node (node (lf 14966595743) (lf 1966152) (lf 14966595743) (lf 14966595743)) (lf 35738222026781) (lf 6241869909) (lf 3162383)) (node (lf 88859811120685952352403462) (lf 12953575585) (lf 130307497435301) (lf 3522875))) (node (node (node (lf 1712273) (lf 3539315) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 7969822190145161576584) (lf 12080185396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 14832803989) (lf 16980484285)) (node (node (lf 88521357631641) (lf 128657222615126) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472861) (lf 1135028616360984732) (lf 3408153)) (node (lf 26940786663433) (lf 1630403) (lf 130857454854342) (lf 3375433)))) (node (node (node (node (lf 73733) (lf 3473751) (lf 73733) (lf 73733)) (lf 58827831877675) (lf 43435608825923) (lf 136905372803241)) (node (node (lf 46732801187861) (lf 17046741118) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 5436465223) (lf 140203773485231)) (node (node (lf 2214830107) (lf 139650191573046) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 5973401625) (lf 16980517057)) (node (node (lf 55528894275619) (lf 16644882534) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405495) (lf 1144036915530088606) (lf 3522857))) (node (node (node (lf 40134926082057) (lf 3391845) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 48933166964805) (lf 130307900137643)) (node (node (lf 47830836387863) (lf 100065759117336) (lf 47830836387863) (lf 47830836387863)) (lf 93091568025198314593337380) (lf 8781650092566125297862) (lf 1007735)) (node (node (lf 14832607389) (lf 126456722931776) (lf 14832607389) (lf 14832607389)) (lf 94905178124557991190806554) (lf 12765696389844770185242) (lf 3514795)) (node (lf 8412526040113556504708) (lf 1581121) (lf 6913024035) (lf 3522869))) (node (node (node (lf 1695879) (lf 3178861) (lf 1695879) (lf 1695879)) (lf 12684992677) (lf 12175328513094859710530) (lf 130307900350669)) (node (node (lf 1253401) (lf 102265856147496) (lf 1253401) (lf 1253401)) (lf 93696104730989123407757334) (lf 1794195) (lf 16712016089)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 51133398294557) (lf 3293455)) (node (lf 127005338443943) (lf 1597507) (lf 129757741613220) (lf 3375425))) (node (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 5436448837) (lf 61030076833871)) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 1761367) (lf 14093884496544902529118)) (node (node (lf 864779649611399312) (lf 139652339056726) (lf 864779649611399312) (lf 864779649611399312)) (lf 9298023808194401697964) (lf 6376087583) (lf 3195163)) (node (lf 89464347826477860678582308) (lf 55530236715075) (lf 130857387475110) (lf 3244363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293521) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402121) (lf 55531042086981) (lf 57731139051561)) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 10404369013426501148690) (lf 139650057355316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107974313) (lf 14564384967) (lf 115457101795695841518534718)) (node (node (lf 6644097059) (lf 16644784218) (lf 6644097059) (lf 6644097059)) (lf 35738356244535) (lf 8523603999) (lf 3522845))) (node (node (node (lf 1220741) (lf 3440987) (lf 1220741) (lf 1220741)) (lf 129204361732267) (lf 56630687899719) (lf 1925227)) (node (node (lf 117110136283283) (lf 2064391) (lf 117110136283283) (lf 117110136283283)) (lf 3691405331) (lf 7449731143) (lf 9372026984762365821102)) (node (node (lf 4093878293) (lf 126456320278586) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 5973286937) (lf 3162371)) (node (node (lf 99517145063587) (lf 16913350762) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 1585318752055656528) (lf 3522861))) (node (node (node (lf 630829) (lf 3359079) (lf 630829) (lf 630829)) (lf 7315267629) (lf 48933703852101) (lf 130857655943338)) (node (node (lf 84023517546408279781031942) (lf 117657945423896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103916265447589) (lf 114912791199888) (lf 811059)) (node (node (lf 2080595991) (lf 139650862661696) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 14832853147) (lf 3227913)) (node (lf 30239724216359) (lf 11806208975238779568176) (lf 107598678076773038304280612) (lf 3506487))) (node (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (lf 3288719399) (lf 129207314784459) (lf 132507057823949)) (node (node (lf 84628054252200188107210760) (lf 128654135607336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101167352037526) (lf 12544200349672429617172) (lf 8523833451)) (node (node (lf 35736342749209) (lf 16107864148) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665325) (lf 139103053766861) (lf 3277077)) (node (lf 127005875364007) (lf 6644359235) (lf 108203214782563847118798886) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 125908377182403) (lf 128108608659625)) (node (node (lf 1269907) (lf 12885426181) (lf 1269907) (lf 1269907)) (lf 11215841098488869093392) (lf 15906480331) (lf 132507192058063)) (node (node (lf 102815008776339) (lf 117659958689846) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719513) (lf 14430036119) (lf 17114833145)) (node (node (lf 11476967587) (lf 128658162139236) (lf 11476967587) (lf 11476967587)) (lf 69823350956087) (lf 69825364418639) (lf 3211559))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 98531217785703672605851654) (lf 59930565173323)) (node (node (lf 117110136348821) (lf 1966225) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 14966989007) (lf 16175194289)) (node (node (lf 10537361557) (lf 16912957498) (lf 10537361557) (lf 10537361557)) (lf 9150449853405299277976) (lf 136903762026649) (lf 3227907)) (node (node (lf 125906229436579) (lf 17047617662) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 1585317652275527712) (lf 3227955))) (node (node (node (lf 1679533) (lf 3506535) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 99135754527527676485861384) (lf 1639370194860736556)) (node (node (lf 118209782161559) (lf 128653061865496) (lf 118209782161559) (lf 118209782161559)) (lf 101167217803412) (lf 1794261) (lf 7852433461)) (node (node (lf 6375858207) (lf 15301640264) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 14698504347) (lf 3260685)) (node (lf 56628540203047) (lf 11806208974138999439392) (lf 107598678076773038304034852) (lf 3391803))) (node (node (node (lf 1187977) (lf 3391859) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 981897982156300482) (lf 139104127590605)) (node (node (lf 6789122479188201341064) (lf 139649252048936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 14564368581) (lf 8255266875)) (node (node (lf 4362346525) (lf 119861129461846) (lf 4362346525) (lf 4362346525)) (lf 139100906021021) (lf 1135028616763703500) (lf 3227927)) (node (lf 8486322024707295297670) (lf 13624713411) (lf 131407277777095) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (lf 58827026571307) (lf 1026937276495052932) (lf 136905372803301)) (node (node (lf 29139004497941) (lf 2031749) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320592) (lf 8707854109071898132676) (lf 131407411994831)) (node (node (lf 981871590655615122) (lf 16107618358) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297241) (lf 48934106603593) (lf 17114800321)) (node (node (lf 24741763391523) (lf 139653278580836) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705583) (lf 140202699612367) (lf 3424553))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 963883583311200390) (lf 109412288167125515646877738)) (node (node (lf 1237015) (lf 2064529) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 14966972615) (lf 1007733)) (node (node (lf 12684894365) (lf 117660629778496) (lf 12684894365) (lf 12684894365)) (lf 94905178124558541550665770) (lf 1794139) (lf 3350935)) (node (lf 125906229502117) (lf 9371810785588751483038) (lf 6778806307) (lf 3424565))) (node (node (node (lf 9961593105864873607174) (lf 3391851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 58829979639883) (lf 132507057873101)) (node (node (lf 7895918115861830975622) (lf 139648178307096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93696104730989123407855654) (lf 1761475) (lf 7986798679)) (node (node (lf 10671579287) (lf 2031688) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 6241869901) (lf 3211535)) (node (lf 100616656707747) (lf 12953559225) (lf 129757943210180) (lf 3178813))) (node (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 5436448843) (lf 9298240007367613317292)) (node (node (lf 7969822190145161560200) (lf 116560312827956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 14295802005) (lf 16980353213)) (node (node (lf 106113677910169) (lf 16107880534) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971885) (lf 1826911) (lf 3424537)) (node (lf 26940786647049) (lf 1663171) (lf 130857454854310) (lf 3424585)))) (node (node (node (node (lf 172037) (lf 3490135) (lf 172037) (lf 172037)) (lf 58827831894059) (lf 47833655337027) (lf 1117024664621465828)) (node (node (lf 83417800140907063963435012) (lf 1966087) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 6376005711) (lf 140203773452495)) (node (node (lf 1946378261) (lf 105565599039546) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 48934106505241) (lf 16712081601)) (node (node (lf 29140078370853) (lf 16913317990) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 1144036915530023070) (lf 3162411))) (node (node (node (lf 79790579942186610048679940) (lf 3424613) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703019) (lf 40136939708425) (lf 130857723322570)) (node (node (lf 47832447000599) (lf 102264782405656) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025198314593337364) (lf 1712209) (lf 974947)) (node (node (lf 8117414157133615939732) (lf 128655746220096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 104576584825608357357895706) (lf 3547567)) (node (lf 8412526040113757855876) (lf 35738356260913) (lf 7181459523) (lf 3359031))) (node (node (node (lf 1433759) (lf 3195245) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 120410416455883) (lf 130307900350637)) (node (node (lf 18143619768341) (lf 105564391079976) (lf 18143619768341) (lf 18143619768341)) (lf 105015777091751) (lf 981902380739608722) (lf 16712016057)) (node (node (lf 14966579351) (lf 119860995244116) (lf 14966579351) (lf 14966579351)) (lf 11658630518499585654812) (lf 6241820749) (lf 3326223)) (node (lf 127005875314855) (lf 4765294659) (lf 1062977070777794724) (lf 3408193))) (node (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 6241787981) (lf 69826438324303)) (node (node (lf 50031738740763) (lf 128654940913716) (lf 50031738740763) (lf 50031738740763)) (lf 31339638497305) (lf 12618104422856315822150) (lf 14093884496544902529086)) (node (node (lf 1335331) (lf 125358956118106) (lf 1335331) (lf 1335331)) (lf 9298023808194401697948) (lf 6376054863) (lf 3244315)) (node (lf 89464347826474012186542088) (lf 46734412128323) (lf 1908841) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c1c14b2f88d61a5c31f485b90d6216a3dbc8790f6d215e43f8856965b197431f848b0bad2cae32b865900a12ca611683468eab1d5402b4b2784aa08e2592c27104de0b5a591c5870e011d46024882f0ea12c862c484fe8e571cac00347ef900a21f43f74b1f810e04bc05a4b1d83220d1a58dc679083617d258cc9f915212c5e1288346962b19ec37e4b13846a0d1a588c77301cd2c3e1a6834702621d5a519c65b0c8119a63348a328fe321ec3f84b0d83be0b8a585c2a3072a0ce2584c9c30dfe2c1e1c5890a960b2c1436a86db12f92c1648786d312392c0e4d086d312e52c060f282ea876b0134025867287670ed402f83b295ff16443804afd817e147c28140e382e2038a57dc437095a12e43594af9874a279257bc56d0ad6014257ac04d009e0dea579c161076d2bc628a84e495df0b3c1658139016527ae4f5802b0bb521a62d8886895db0bd4575c2a315d30e1c16b486f90de1b22573c1a90bb1274601c89d095cb148454749618d9e1b344b049fb834627ec4f84ae38aa20fdc23849998b6216cc4cc475590f61d524fdc9fb05792b861f78470952f1b2454b84fe95bf015c062875b10ce1dc256ec29d0579210627288410b952b5e36b8ad695b70a6c4eb480f90f2203a41fc879107d1dde43c877695b32b6444447f790f21fda3e4c7e90f912b6642685e491671b9c37f48af915e22ca56bc4ff0bca2b56426881c95a72a7c37e4ad18cf218fa567c38505c52b3630685f6959706d430785da95930e2c37f4ac7817e0bdc548838f15320b62562c0150032137a561c5b30b8d2b0616c89e105ad1d663ac8056957f182c2eb4abd944616a241bc839106d2aee16881950b8d2ae60b88a91156f16a440b8830956b02b407b4ab3862e03d2558c29b05792abe07c853c955b0cac056832c93e31b340d189f09557148c554c1710b512a9e04d82c0954b0e3c5268aa385ae2a8644387c390f21f0a54fc887109721e44254a9d8d96068c15e89fb13e52a6e445873d09c92a6640f88390f8d2a5e40c887f10dd2a5636b8427080a274e27f89d309c9291652284e89527068c15d4a918db602fc2804a8b95160afa547c40509c92a3618a83749517205c3d94a8989ba0452543c31505cd2a161a786f8950707942fe4a8183ca17e2504c38b14111f9e44683c90e7f1cfc3f34a7f8cf6179253ec2a305b129ee18582ca94f319ec2f348b787fa107c22548af915e1c6445b472b90fa1caa53bc16f0e971d2c02b4a7585360b62539c6390c6a11ec22d4a71813613aa3a4c74900911ca604d84e88e4f1ca43934a6f884e13fa434c4050b8a2104272468780ae1a1c3ae882f10d11fee10e82210a7a14ec07e810108b2114c4e4441990f61fea1bfc3ef091610621bec37f00960df2536c5b10b66267434489a486eb077c108437386ea0dca535c69103c617da52cc43514b129a6249841294cf256c303899694c7298c4c84a6585fe00f40744a6392aa181c4744a618af6261a4e6c5691399297e1b882cc94bb1ba45264a5b83ae0b9a3fcc86b0ff1296634785f494af07941734a55872a28a2529c1c105cd294629686e4949f1604526c6d514970e3c3804a498b0228a4523c9f909fd206e43c881a948b274c27f48179106205a521c8810df9290619086e4947f059407a4a399472225251ec1b5147718642ec475f884e1792250c49f09410d8e1b182ca8e6f015c39b875e9473226438c88908e731ce4273480d901a21fc4194a378da21a0c37e4a3586161b92519c66700a11e7639f879c8f2f21e43cb466d940a27ca335c66b0cd928c62d885e48b9f16c42f445c98b921ae42e74a2f873a0b92516c1df0bed28ae1d3834894531604513c6d30e01289637e8a238f2220c24e8c27f00c91ce640785af0e7220d2440c9d1110128863da87de8faf07044fb44a189421bf21afc7d706bd1ed643f87b4907b21fc41e466d8cda01423bcc8390ef117b633d85ec89531c0425486fe8efb21f43be4a1f86ca0d2250ec4ff094e1bf250dc36b06912866011801f09d51e6618582e48e771cec3cc4a178ce2014250ac60d0be9284e3c887b2942314a43724a0f83be0b9a506c60d0dc9282e3df87b2941315ec3804a07860a0b923dec73f0f790dce1b98050902713ac39ec73d102521b641d87418e8221b43644a0589d62106420886b1021280e1608a01902620e43dd49ff90fe20324fec31f0dc927ee4ec87b88f23220c44042c590ee1e4215dc2bb0d760b123e6c7410f9927e640d8879110d27de18582e693eb1e043d0c8670f41211e441884693e71b2c20285ca93e316c42e349ef84ca088a23cc3e108f2116c20587fb10f61fb24f6c5db0bb21254334805093d7176c2ec84950825279625c89e493d308d432349e783b218542fc4855910621524f2c28300c9278e2d9863893c3030c06089dc93bf1f14426c86b109927760e681cf1383270400349db812213a24ecc73b1081275e05f82d893ab072c16b49d3902e27463a0880a939f17742eb861b0371271e00381a5138d27362b3805093970dbc4e247578c82191c130848f00a11d2e3ab872d80921cb43a547278e4e001a4e4c007138f0124393887b0e911efe44187be938b198c330805093871b541ca86fe9383015c395887d0ead26fe3ab8056937b0fbc31f49bb83be17e24dcc1a7059d26de4b4851512f1) (q (ReplayFast.packedGroup 6 0xa2c0c18095020a228c3d0c77f0f021cbc3d085bf044927d608289f504490e662af874907321e1a1abc357033e2b722dfc5bf0f0d2dde04d8b3114420afa5bac35116e705ac1e44b71817e22e21acc29d06b22dbe04e82be96db004c007803896d718d423d863896d3197c2ee4b67807a113a5b2c60b0bb1047614e838b06a204723b2c0bf11a9047615f8339078e2cc41e4807b023a0a2c05087650eb11e9e34485f488ef1e9c44642898aaa0a74291828916c206640cf880b13fe1ebc3a088330a7a14ec2d380fd02020fa423b89c8940715842af872c8f13101440784e48513026c5018b60849b0fa444287cf111a1fec2e0845308ae18bc39587270e9226fc1ab819f051209320b9c3e913e216cc2db872b000e1e2440081730b5611dc24d845c96ab157c5aa4b638c0e27ca5b0c5230e51193e327804910c92d7e11287a10ecd2d763038956887b10f421d85a696b716fc3ea41c5839207144e04b598e922d5e2ab8b558986169a5a9c5db0bae097c0dc4203819e0b920c0c203040206040ea4b518396220a57ecafd122d2d3e00f802105810f9e28a88871116203c40d83e70f0d2d3640684e4969720dc2d34b498ff60cda5a3c1e9003206344f54b458a2a146c4a44b4393f21bf25a0ca2916622cfe39f888c967b109c56b4b3b8c2e176259cc39505b12cde2dc867b0faa221437e4b0f8ec20282583c4b9086d2bf6188894095f72a4448b43998f3e1c9c2df8224872f0e641cb874a8f0706841a9828d043a1e0a57cc10113912b1e3b2874c8fe31f3c29e87f10a7516f64b8857912fd0f9e41b84ff0b4e0f9c24e84e909ca025421d847d0b792b0614e87d4954b270c08147f189fe14043f881470faa040c14f872f0efd05160a2807f023a040a3c1c64d0f051fc62d885b7143d16f620587ed0fe21c9c2de842e953b21d453cc7d51109287e01984a3085e001c3f94a138abe101c27249f1871620a4509870093871df44df4925924a21e2414c3511051249637586e91249236e3758878915322a4455c57b0b0225ba454c97d0af2262a43dc2a305ad21e643d8878914b08d458748a18cd2014444ec4110bb9226e13e82810325225e0f185fc912708d45958640910716e43688a7890ff21e443d88750da2245243ec38b072a242a43dc70110ea2c1a43cc91f149a242243bc5b30b8921d636a83950e01167602f85a08b371674030859a90e7017402c85a090e31ab4358863e90df057c06b406f91a6149c4ab402580de0092435c86b11b60bdc45c486b86020bd445e486981a60b9241cc0151071219e4bc851d11a5217e01d80390bf9208e0c788229073029c417c2cf059a09740dd4829853a0bec0d182bc904b05c418083ce904709440dc481f8c0627c2403c6cb10d11f6e28b89c289931b44264401b9126006a139c89b103d01ce44b880680cf22743ed4065873a287a01ac27300e50096012803480870094021404180ce010201fc067007d01060168040807f00b401f401380260192008c01100c9003e00780648037228400d481f9152006a403c8a500351f6e455801a80b7016c00d405980b2006a01dc03b003500e601c801a80bb017400d4037806e006a024c7db0091001e3ed80068f971f6c3e547698fb61da202bc82f00ad1cce41787328fff20bc403474f90ce1d3a39ac8670e691cc643387308fd7219c3ff478590ee1e12397c8770e5d1dbe43b876e8ecb21dc3b2474790ee1d1a3f4c87d10bd1d8e43e87628f3f21ec3cf476b90f61daa3c3c8790f0d0fae43c83ea8fab21fc437418b90fe062a096c87f02591f3e43f88248f6321fc3e747af9106208a126c7e904991d763f4875c8eb71fa43ad47a78fd21f523bdc7e90ef51e9641c88288f1b20e440f478390d61e0a364c8750d911e2e43986c88f0f21c436443eb8fd60faa156c7b105591e163d782ac849b1e9c12647838f4a09320c5c78b03151d763c6818a825b1e0c096475b8f0e04b23a9c7850259015e3ae80568e9f1d6c02b40498ea601223a6c74d00911cd63a78048800f1cd400347338e66001a398c731000d1cbe3978006952b1b6456047fb8dde1fea534c6db158d29563038a9c93f71b5455249f18d9a27ea420c6cb108121a6300886893c300bc4f049dd806227724f7c03b15f5270e3658a948bdb1b6c57e44cb8dd62952264c5b90bd9131e01d8af8898b180c4f8428f80d60a3a0b9c06902e5028600f80a08147007c05144798dd6270a063c02f018d031601780c483a700c40e941d1806207420eac03103a910be019842e8817008c2054439804611e2204c0230811010600e8040807f007401f436380da131204fc01f013d093e18d836280e701cc127402b805629a203ac075099110de01d8436882f00ec21c40458056105a01ac03500890a6603a84ca816301d42634027804e02c2059c027016502d601380b4852b01cc14a417b80e60a62038c07102f505f6038817c808700d402149e5847e27ba209c03b13c9035e01b80d681b300dc06c41ed807207b20f4c03903d1036e01b80da852f00ac20941bf80e60a5a014c029037d05e6038817883df00e40f741eb807207aa20ac02b082906f601481bc837700a40dd41b9805206e258fc027163d2b862458ae086ff00ac1bf4b358c361b92599c1a7036208e2127c24f052d2cc60b882fd079115d609e85750707) (ReplayFast.packedGroup 6 0x1b4c3dc430f861e033c517427f84fe07aa136c6df05c5099e1368267078d30a615387d4984f16bc24f8362984b0dac1684c238a322a4260ccc1904e530861ad819f0579090e1ad82bd04860f1a3a3c233069900fe3a3803e983f0a0c1dc4c1b84660ea41a64b6f84720d2a1c6c6db05360bbc1c680c305b1163e367835d16dd108e2c7842309fd00360a880da801718543724009801a002c0048c1b00e53076200872e98370034005800904e60024006800b18331c6400d444f81361b3c2274a01834628023f6c1e90bf91d0e33f875488131fb43a18041013610221cdc07b020502ee36a839b01760b6260bc57b0dd21c0429e838501f20d223ecc7350fb1282e16c8a0b057d11fe1b882d0824b11f423f84e4824704ac1e48125024613a2095c12b024e13a260ac6790e09304e119864098230e3c16b4ac98dd62b22607c5f5181b17e434881e8981716d42db8726889f068c22782c09813083c1098275037d280620286cf14020b02545c6cf0a32026c5458a90980f1b6c4eb4c0581ee03cc0a881789807195431f47298a2a05c43948c01901a16a25ffc405034621025fec407080227225fdc1650b512fe62dc8ad697ef05540bc4bf58b02236a537c6d714dd2b0e0d28ac297e70c845f8c0ad0599140e36b850315ab2b542f44201839602fc36b84270c0a00f42f6881d10421cec3bd87c90402039c1e182dc97df10ac21689c097db0ddc1bc805097d71f243644be98a3229c25f3c34904a60d325f2c349069609ec5934be3836a17625f0c5c717bf1b1c15e4bdd8b6e0a7c3c349c7833a271a5edc1c1159d2f662db829f0fa92f5e18582e2829f053c4df4bd58022004c01b4bd38d1217da5e8c411157d162e2c586fc979f039c3bd8820979b13ac5e5c73d0f15280650084ea942f19bc50b4bc98ab613925d2c2fb12852e3e28d8a6e970b184437247a18f4224145ba8b838e322402542c55315092dde180817107992dd63d0890295b3072c43d4a0987162e923d0c055136a1e844f8c719135d1d1e3a3874c8f4301544d94399937a0a5a1acc16f025216a21abc41f09fd089626684cf115107ce341842515b228da0ccc2fd16ed01560cc805511da1c64474419980aa08943d0896b175a251439181990af616045c1898883330bec1c58b7711aa0d4444c88b5114e1bac14e89f10e0226544438885111a185c3db87c30f621cfc1ab835915ba0afc19c8337078e066403d828b03e60e6443d83e7123625ec18b8a508f431c6c38c87a10dd60a744b38985113e22444568941141215ec2aa838b06a222144f887b10f9e264419b87fb0a7608544d184510cb619123d0c537170a221c442888d0f621cfc3d04ab3819e14b455947a18f6e1bac14e8967113e22444a0838b06a20bec5ba83c7057e2b7419c833706ae0a2c03d81990f422e3a5c2c6eb12820e2c51484d512ed29863068b84844b1bac14e84e1099e29844538899131215ec5e4894507160d4417d8701110e221444687b70f621cfc56e82bf06ae0cdc19c8bc1078e066407e8101051608925e4c4cf14c201545d6c71f13592d6e3d7883094c3138402a871b0e322eb45308887110a22343db873f0f621bac14e889f112225041c5835105f60f241e382bf15ba0ce419b835702de0a2c03d8199044b02843b0879f0e4e2d6c1124a6194c20152504c6eb130a28244a04bc387161c025d6c0550e321c6c530888d0e7e2f044a04bab8e322d7e38d894094c31c6453086eb0e022d3e2bd898494c31c6438d838b12810a26266897a823b194c2eb405591d626c408e8054849b17740fcc8230c8905ce2b0809d09d1015602a8bad12d222c44518895136223ac4458837110a1f3c44387b7101e1bac14e835903f229844c3855505121f5429d853d08a2040407f824d02e626944c9865b0c8a208c2ee83f916fa13920fccbad00aa26c447586eb12d214dc5d48b4e80ab2e5c5d684cf11d626c44c38bc31792267402a811d85f62eaa02ac6eb1162228c4d884e1111a1cfc44287b1110e212c3db829d06ae26ac38e894307160d445ba811d06720cdc1e38add057e015407e8101033207e40f980a111062d7a5e4c8eb110e1edc37589ab0e3a250c1a882fb13e22b744c98195178f182c33285d8977b15645de4bc5934a16cc4c94bc3911a1cfc5d58bc187162efe1a88b30977b03f429e4bbb8f9e15025dcc5ad08fe16a25dbc1e70bf92ebe3d887de975b2ebc5308bac976b15544c34bb38cb61be25d8c65b0bb92dde14e8b76975f2e245d6c6eb0e020e2c4d88bab92862ea638e89aa974f1c744a1444d8982108c2264b3985462ce2244c48901612e960b883c89747051c03f8104974316c430185ca973f00440394ac7958e02825cec0790a012e6e33d899c973313042d64b978b022e562668978972714a429788c6972301fc2804b8f853a0d6415f809502092e3604a84e8943b163c50e4b8b8b1e291c51b4b898b022e1e26a897896f316145bc4a658b6e16d439547b98b021402227c7bb0ef21cf43dc87f90136148c01e8405151e29942d2844e970b285421989ea970713544bd4b81852e17725bbc35116ed2dfe4a3838712392df6290895684d709ac13781fc87ff0ffc2724b7b8716250a5bcc4a10b4d2d3e4a188870f6e0d5c1ac829d169e223439f88850f620e2c1a88b75078e0ce419b8add057e))) (q (q (ReplayFast.packedGroup 6 0x190a67ec57914dd33ee09b8bf099f30c4c1014cf784be0b425cfc8af00262e7a67ac72b0e5a0a7c6104c5f915e06d45f185db092a317a631c9af17df0e3c4a044a7915e318a1dfc8af138a19021afc8af06de0db41a08051139a119c2a8426b915e0b9c2fc8bef0bed093e1c78395128a093c497414b85e2072c36c86030b621b340d185cb1076211442387bf0f3a1ef464f85e905ae0b6c13581fd057a0b04253814b048a0efc093875506bd33ce14081e895b71b1456d4cf1871e1c12677cce919db1374675c4db04e529a6362858114d133a64da8ce78dd2262211bc6450c7e09f411b4763818a027c3b1876c909f213c3c6851b0b0229ba672c1cb0c0a17a2234c01908d208e2671c6150bed338606982ea99bf06a444d4cdd802e035a667c157199d336e30585f6944704341a544ab944628a2244c4ab0911336610a863499af079c2fb4cd58faa22143834cd384ba0d1a343c67b10a112963c887af0e021bf429d8271094a1a1a668c5150af2169a667c08b0229315e300895497ab22bc0078bd4987b148c0b88c0116c1076e0ed82e2952b0c541a6819103d51b2628a8a970d9210b421587c915292fd645780110026003c1394bef82ba104a5b6c281115e2db23f8c6cd0fe12b6e3608bee889f0bfc22742018a3e0802561c3bd17e901561578054838b1b440e24a8b85362a2a53fc2f315b51a963268ac28d471b4453f45738d46018c352456f8ade01342b94bef8d8e315a4ebc6db13ad113e303844e8043008461e49c78042271a5c7c6d7171d080617a82008e531b3c394403380662fba5fac6d317e92cde15787a080ab1bec02a4a8f8d962a3a0e2c6e7166d00c601881c498b71b5c62d4a1d8da62872545c2f315150666367819891b70cc446d4b098dd62c22642c6d319092a9e3678aa697871bac5e14c118daa304256dc6db15b5108e369842298430bec6104bdd8d9a2f725e8c66717a12b0e3668ac297b31b345ec4b618d9e2d825dec6f117792d562908b54889b146c2264a1f87ca287a53fc5b914fd31a633d8c6898571b4c6154c2d8da630b261dc6cd1875053e036814e971b1b3c5c648758dd621d2414c6cd10512c2e3758b0a9887063c6214c35811630d2666c8af001e004c008885e93a322bc4e84b6d80222db2665c96b136a1ee44bd4cc98ef62052361c6c30df9331e00a81af15dd294e3bb879701ce294c0ff4ab185de2ac2662c1e90bf1330e1f884cd052d29de0b58a76948314b45204cc1886e17e265fc50513f228a265ec0cf06120b9a013c015004d32ee5778c7f002a31aa51bc585146d32e6056831d059d32de1c78c50996b063c0dd47d986d61be21b0c7d906c132ce11a8640996302b41684caf83ae0b8a53ec38714f92f8641e87b517c109a61e483cf04d20a3a656c015031a2bba655c7cf0a75105627d84d1082932a62978b84994f091c12583ce994b121c24085ae973316145cc4ca38e8a0102650c1bb0595327e2d885e6993b00a40c94c9b8af61bf23dcc5150f7132660c681ba992f1b343d0485185ea1b541c785b10c06072c2f38851109a1f244448c110d8a1bfa64ac8871036140252ec57b14b9324e5348a910d8a324640d8887149d323e2c48a6e991b1c040a585009917090c3a54c8983823142643c3b903220d32642c0bd0b22140250ec8170f222872641c1af05a126ee30789ba93af1e443df87010d8a275a640c39107261d0a63fc2cf010a2bba63ec247078d31ee402836298f305c455e4c77953e1bfa63ac777012203a2639c83d103131c653c8c2a855b1cc41564c6f86d60d1a636c90912622d444944c6b85ce09fc1724c698da222ca633c2350c89317e16782cb0272317a632c2cb18c70d9c1b4805098c30b3c16585d90bb604e424a8c5f84c2014262ec61513f9316e40b84fe98b314f43d2888a94cb147c59e41498f9e1b2c374853b0a7a1c04252814900f6047c138874f0eb226fc3c0872f14ca040c15487d4954b150429d814902422a92574c945125e2ba448d4c5798520a943974c55814e02bc08b4c538a2a1b3c04e8c4f101a13a23f5c45d0fd61e02437c08d10dd314614d82ef05ad313e0b785610b51313617182e702ba035a5efc6b917bd312e56c86db05ae0b640e580bf11992b664b989230db22b625f6c2cf01122bba1efc3df09fd00260048bec97ab00245ea4a178012285a5b6c00916d9228600488a09127002444948a58012229202dc00900b521ce004887280b3002402c4037801200da02ec00900b900e600480388077002401d485f8012217a57bc00915ed19a60048668965700245954aef80122bba335c0090cd50dce0048372939b00244e649ed801227b24e7c009139d014600480508eaf00243ab49c5801227124e5c0091395312624a8414988f1ba42c486fc988b122c237425984b206fa5a4c7b10f9e2d22621c251046d127e0998116829f127c0a74c41859a0b4418f81ba987f16042d349c7880e10044e3426b839209ac2f34c3d8342066c4e4412b89d6068c61d840105820aec36382a10256171c397824b0e9930ee0ce829f058130e604d8a00986f1a646094c3582ae035a502c613145928063668607080a28145004c3386b6069415d4c318af213fa617c28d034207f2500c1a314021b1c4f94a53816e294a616c5890a0130ae37485890e0128be2bc85008f73) (ReplayFast.packedGroup 6 0xe2c49f4dab834624126d4c7111361369e4cd867b13452dbe1d18b6e9b4b08b43224da392f6241448d8a7f11a935966b2822d0c82191423586a89b3705745ea436d86da00aa6cbcd691369363e498896d1b1e241a0f6c4db03d904f609d813d05a107b626781ec9b230c1c1674d7b924602fc45f41ed805607b26a2c30905950ec618482ce86db15944d841ed876235140f68d9717660db41b7833f00a2122c322437f894e0b420f6c4cf1a8a0ec40f6837f1a9e13746bd8d910c7e12ec00982730c8a0cfc37c4d91850626f402d4d7b8aa20d143224d45899e0ec40f684db07a11c2e26e805887a3366414b804f046d0ec60f68d7b1b220ec46b78d970df20db41b7836500a2122c20684dd1a8a00e401b870b07720b9c36f8d9a87630ec41e88d9698db25ac367890491bb249c63688dc9b4335ac4d94d9f853212f26cec6a719992dd65ba892c9b3713740394d9989160fbc14b4d9783da33b256cc90f15b2238a1d8cd9103da0ec46b783b69b2b24b4481829d067131fe63f82e69b2726cc4d2895712f226746348427153e1a8a1d8c4cf0e160ec26c8c06115c2353a6c7c6cf0f41362e4da86d1133d0ec60f68d8b09b613746b780590761363603183b09b1707b41d784db09ba362c2a88115009a0a5a6bdc4cf1af5362e57083ef00b92ebe360892d1286234c19c8baf141136264ca86cd1209361e1f684369b0b269c33d899e9b070c7416647ed8c2a1fb26c0c4dd04e535fe01b8c6a9afb246417789429af7136c0224d7989b6137402e4d778d96264a6bacd750dd61b9c4944d7592621bbc4d44d719ae226ca6b9c99d0da226ca6b8c6d312f135be26d84dd00b5245648a891d0db226820f6c4cf03d935b636685ca9ad71b5448c4d4b845e064a0f6c1ed1a9535a6375892e9acf354c3804d65850609ec3204d638d2626d248ac6d10daa24526b0c9950d9625aa6a5c019008a0a5c2e9848b1a96353e0b081590aa1352e00889d104f6064a64bc995192e24126a1c9570a3625e20f6c4cf003207b422f82969a1f03cc07a81350169341e6838978877724ac4a08901033223420f6cd4b03da018c0308d43076e0eec38d8b9b8c2e26b2441c9651106258a1ddc1ed1a9601840318d430776174c5cd8d4f097618fc6874d5986e61be2687c019052e343c6ac4d4f80c200542a881150262353a6acc193009e08ea5cdc06103da018c6a18b9b076d350e6a585d303da018400c80150b2e04540268b809a0f1b5c4ce43d187a21be22cbc5970aa12e6e38e89b083db133c0f64b039ab226644be46938dce269a18cc31917e1164e5cd89a483db07b400c85930c2e01122c9c1ed003217fc6a585d30c160a5c2458c670d26341c2bb859313621be419f819303822c0a349c5970d2613546a14b03936626644d28b03133907b626781ec9a330c7c68c4d5f863e0b2a0a5c995114e22d44cf88ed1236241414d814a9aaf26d42c0897a9aa726bc2c0897683db354c0f68019002a17fc6a5860d0c360a5c6ab8025009a122c2bb859318ce26b438d87d917ee02d436e86df01ee35245fcc977135e266c4d18d5b0cf62fe26aec9af1336220c4d14d5b9336109c4aa4b038dce220a4ccc6d1160526364cc898f0b7226326acc6d71605355e26a85d303da006414b8d430916319c2a88573068a17c40c94d558b0225e26a9c1ed1362354637c83650e49341e68389b09a9f1be44d84d4d8fb226c20f6c06300320e9c2cb8d07136235342e9860d0c3607b42678193052e0d1424585509a9b133c6a5c019008935266a485150a3a23126a4c95d0a46231a6a3cd470db61b644b94d47921e1b5c48a4d079a8a117c6834d458aa20d0437c4d438ba6006414b848b0922154425e8345082e17cc0c94d41899e011269fc36f00a134f6248829693bb277416b4b9f801e2e7a595c6410cae2cac511c4a7144534ee0ae8157069934e607b8b35004905a60d182fb03fd05360b485a9029a039a69bc60f1a6b06a44f54d3383620b4a698c60f0bed2be607e8af89a5f15545b04d2d886600ea695c5fd0d1e1a4400846998d321a5c5ea4cd999b20d1a694c3071619349e1838a0e818f01e40634d258422083c12b81be9a472bbc059804b037512b62568436852b0a544f74d21835e0b3a350c69f0d422f5268fc9a111de241c5658996944b28942d547438d021d0a68ec36b0fb20b34054866a9a3712540284b29878e288415e4ad386da2ca2129c2530475220e33d8ad31105345e2668d1712f534660d382ca9a2f13344bc8d158e3225da583c5f7160e17e2689c1af0bb908c611880109a2306ac1bb82d09a1f07940eb8622913b343c1bb83791139343e1688d0b09ea285c37c4d0d8696056408b4d0b815e0b42684c5dd082213cc683c6f91a0b0dbc1b680509a070dbc50b489d80a2285c44e4aad85962ab4168439d873a0b8a63ec24b18f9340617a82a503863042632c11700a205641b68229068d22be4578c6498c322bc6304009915e002250bc8af142d228645788a0912722bc44948a5915e2292008c8af0021003e457800e802722bc0094af7915e2bda334c8af0cd1131e45784c6965722bc595466b915e19aa1b9c8af06e5273645789cc93db22bc4f64043915e010a209c8af0825014645780508eaf22bc3ab49c5915e27124e5c8af139533fe1a58347093f056424f46438caa)) (q (ReplayFast.packedGroup 6 0x27d61c38c0684cb0f1c1e48265028627d26fec1b107a137ee4a083511201352e0a9815d01e9187e4ce8d4b0c3d01b66d4806c8c3f2bb448c43a98752229402d459994de267a036c59900da187a6fcc7e718d12b063758ac09beb37d437c4df786d61f646facd83015227126f9c1b100a137b611a8192974f04d409b82cc80db01b44d946578cae37ba5c4c1bb031e37b25c3c6b10df12df613d834895132a242a84b158f920b72444c2150c7116be00a80b280db133c036895712d226944ce8d730a4222240398887103616ba039c6e7162901b64ab899d171226c46b984cf12d201b4039888710362df42d7ca6f170d01ce4968bc3174d01b632a84db09ba01cc11a86ad0c8101a603680690b5d0ae615c84ea9be31a340084def88ce319a6f6ca2308ce1912511ca2300a137a61808a08900b20146f445e58d0610b42f24deb874a0e8c5cf4de9937e0d8c0b585aa9bc7129c6f1406b80d201ac1e64d3f9bc62b4c69f4de780121be26f2c80306c5378e1a48347021a37820e4c1c90d0a327a6f0c22d00a12dce233849686c31cb41b08b73137d32d61288cb49bb70d741e44b7b816e0b9a2ccc599136508de11b81b7139a2eca11bc25d0cb606bc0048467046d16662cc89aa911313546db485b90b622222ccc9b10ba219942cc8ddb16f617740db81af139a08dc5d9846700112dee4d886650b321c742ff8b7a9bb726c433285990e3a17442ff8b7b0cca376c2ee4ddd819200da2e8c5d102292dfe2a8863d0695220e44189b291bb2564213897a8b3304544d885990bba36ac6ed84db16fe27345d9836f00a2119c26e88dc96ff09746b28b7f1765376e30c86ad1ba7208c3204d55874a0e8c0084599936635cc2ff899d134a255c33d86e709aa35544bc85990df936ae3ec81b7139936966338235032611ac32082810d51367626d870a98271a346094cd399a606e256bc67b15ad364e1a4834b04f608e26a8cd51139921f643e8930865700941954d518a8e2f9a6a5c99d0db2246208ac4cf022a124c26d82969a7316c43af4b7f9b4a15245f34a8b807600dc288497592ce24043678b7e92c3363c5bf88f792c223dc36588fa822b136c08a4965862e213a47fc4bb0d4d239e4b38977122e2a2c46848cf960615da28cc95311ce25d447f8965119e30e428b8519118524a649486fc9703109c28b8ad6962f0d943804883910624624d0c8350b51166644385b910961d7a1a1c3430c8915de6d386fc83db04441a641e1896e12ec2fe4115899e011426781e109ba045430b8d9903da319c00d41ed83c2133c2e98b81009a135458b8d990c36185c26e81150b3207b42ff8d4b0e361c3c36e86df13462d1405a89a1022215442bb8bf8934305e469c80d705ca251c4cd8de1110e0d946344947934223bc4ad897d123a251c10088d69a9b137400d4d4b9736078258bc60d0089078626781e10089249e6d588ec8b2f016c02e80591b390d96631891683c307844d884dd00e6045437c84cf1b32182c2e981ed18ce35442cb834d032615342f8870c83c326c426e807309aa133c4db81150df20d9414b84911b32174c2ff8c6713561c4435681e10aee26744ab8979136626942dc867b1679078626a84170aa212f408881e109aa249a570c235069925ce2538b1706fd1666267859891070e3c4a145998056166402241e1802207846a5468792e6238c49b89750d0e243a2ccc1150fb22e6c4414597868608bc57085970b31352e6a580108b3316640084927936624644a1838f1b252376633805d0c7e370c35448839a9a04562678114909f374c06b459d80c616721b6c05917e9045602284cf1bb60db430d860d0c2e174c6ee81ed07f217fc5c0802b1b320134027871b022a1be436f837b09aa0b3c5a28b030122220c4d78de31242249c46e884f1245378e6d38b09110e266c6f0c84b13461a8c667cd5b12ed220e5818d750f322f5c05b8ccf038215442bb89af1b4e220c37e8887101e206c42584eb0a021ae42f389729bbf13743114ddd9bba1c3c1b64ddd899e376c0224b45968a252c290895c9bb72e6c1b6462385a20b2c19080b286db0db431144ab9a8625e42558c3e9a83255c4d98d4312f236dc51489f914dd2bb60e58aec8c4735046e889b10df2188c305860f0e4a35641b88411125a25a448186cf0f4213546b846239ba2188c4d889b30bfe26ac38e8b7b89aa2dea311cd410c46376630589aa8c4735046e886230c32133c08a4dd797862502311c62310e2133c6cc4dd592420e2c49949298e0224a433d8dd496ff24ac02a89008117022c01b493196fe24c25bdc92d16f6364a6eac927071624f26e9c15f02ae15421e8c307059504566cc829707a218fc3228dc3009a005408a80610d512b863868ae10aa137464d88dcf8e2226aa6e6c95511a2245c6ad85ec86570cac0774ad99246243c49b838715b1372e4b1895d171e252244dc89b1add37264a08387122d371e1518918999b333444b885e9b8b073c06080328463021401b4115822a08c425d85509b8718fc13e864494e325ac4828a7111a9370602f86a89b7f06c41654dbd9afa240a570c4b515c136ee4c986cd120536e648f838f121136de6aa89b288ef11dc19b4db5845619126d9c97b133e29bc4ac4db1953e1c1a6d7c92f072a246a006c0f7107200340794dad925e0e2c4a249299252) (ReplayFast.packedGroup 6 0xd6c40b873d0f3a1ef427f8a13154e178c3968ca302d104ae1c28d3f09b619846f78d4c8083180c0d182fb0a2a16c4456889f112220fc40787970f6e1f0c40d884b1ada284c09587b90bca100404a809b016e0d8467a88d1122e1d1418b804105ce07040b4403f80660ea41d58d5318a614544cd85b1115a224458188f703e2168441a8d5b18ae255427f840516aa206440e883d13fe1fe42e289f313ba112c124803e8b43206c24ccb8f12a90eae019896686c30a6c1c782ef06c10ea63878272871b10144aa4273806626b20e6c1cd04e62fd41d5838c84e709cc0898c1a871b04445708d9c84e71a7411983a908da191a0e6c46b0d3627a46bc40338e322414019871511ee277c4da8995039a1a4c235868b13d233ba0e6c94512d625ec6ab8c53133e16c428a88b5114e22644da84991606277c29b8e1b0abe13740ad8d85134e1bf40e28887110a0a7c150881b10ae39920adc46b0d16136c4f4805c806724144ef8715006616742d0815b02be05840e688f7136a267c4ca85b10d921a4c5708cee839b0b9454a82ea8067241438a8b0311ee277c4bd89b5133e25ac4a289951aae29c436286930066246c26d84dd04e635544528df115c100ce6298515116a229c44c838f05de00cc2a9855f09ba136c139817f046a04943f088871c8e1c1433c8683112619040868b7f069e282c1e481cd02d61ecc645412585de1f0c40d838d18a20b646e284fe80670bbc1c785150fb600cc41a88870b4e160c72387050d061d544018363024a202c3df81cd000a0d82019c80f0f86206c5c6838d18a213fc0e7803294e325ac4a2897b1aae314c4cf85b1136a2c0c4ef86c91c36137453888871c5a269c7338cea94e313744b5855f0b6225ec28a88b5114e226440787b710362f743c38ccb09fe0a8405b842b0e4e1d2426d82731aaa0b9417683171866138c5384df1822237c2733c7010dfa0e1433c88a49ccb13fc215872f0ffa1d3422d864d0c651b264bd899f12d6251448d8899114e22d46ab838f05de0a6c3644e618dd626d24efc9df18e2398254ec6eb05462a72730c9df125a39844a189b3133a1bac731c38b1a8117460da8e3303dd08de32d82371c9617442ee4e6193be37420f7c213041e09d40f74ba38b6e302c39787490efe0d4c5d18b0a9cbf1c644824e5d93361c644cf4e5b95222a644fa4e598ec2027a72bc1c117ad07363df8817071a314427f8033839a00ca72ac9f919f929fe54c8a7e9c0b38144954e538e1e389a726c70f1359381638c892e9a731c644b541738d9e05ca638cba9136104ae367812a94171b3c5054be98df631c208cc01502312e2e3748b8a885b1b5c2164aef89aa2bba069c01501a528663008d3883931b440e449dd8d9e2fa21b0c6d705b2030c06089dc80d701ac1b04149803e0522095ca1902551b2636d86c8894b1ba425243e78d9e0f9a5d7c6bd175d282e36d8a0a9acf1bec58b4c719606359a4edc6bb13b517b636d85ec98cb146c70248cf8df6233a538cc6d14e10466632811897171b4c638442d885a2e2a0f9c6d103e52b6e35d8ada98a715846294e478da23932716c6d31c8d179636985e49a731b5c69c41c98c060722509c6cb142525ce02789729873149461c4d37803234da3afc6d70ebd339636c8ce499a315546684a698a3a29a2561c331158501ce368807299fb145c53743a98d3a0ea2622c51b19f92ce636a8b3890fb0cc443e4a5f877a38b24ccc30514bd11a6031846890df1bec4cc450d8a1a21ba1f7c3ef1889394632d85d88b07160c727c16b0b5139361c886850e09391e2c080729c770a3c1e549df89aa277a6eacdd5126623d40cc88c29c5724cc47a8bc11185277e715871b1c76277c5a2892b13361bac7234e1f8cb6175c70f85d89c97196c11b85d89c93136c01b4e47925625dc4a0895507163812722c4dd09b6389470381a9006e0b9a4efc9df1c7626ba721c88715f7206c57d4d5f836a357a57dcd4912ee23446a98afa9c831b2c2744e3f836e17621ddc9af125625041c583ba9c7b06cc2ec444f932224044688955089e23a271dc7191c55277e3878e2a8bd7277c2f54e398c0a23b2715c4d51c5538de4aa860511d138d624785d69c6706bc6304e318926175a715c9ad0e3e38aa717cd9903f138b617982f7117538ae4cf896b12f6145471389b51ad236b470289589c530c7c62f4e278e2a26b2712c4db13d5388e3b880c49c4306bc4f54e1f9b3231366e18c430c89301e603870c93eb0a8c17b89f498730bfc61c42f385de0bcc4604ac195822212577c4dd09b631347038aee9c3b021c09780b293b7276c1664e1b92f6355c3ed89589c3316c42028bca9c2f355c6d943bb8776259a069c0d318d5385630d85d10616137426d8d7f035e331c69085dd0152285a709cb3f17812f2e5e584e49c23097c1654e0f833a09924bac975135d37060308dc09c1b24bc4b589b511aa25144828e0b9b5a0662704c03713ed2c560ca8091059d003605683210a5e00322f6c5ed017e0be458a88208cdb101416682cb012206543364e07831a00e2702c6d1084e29224a9c9530cf6256a701c92f0546246a036c06d135538064e685450cc636d26ffc3870331282e06080951415341e68387869b2312d42384aed9336250448b8aed11d10dee50b86f90bba09741bd4d8d836a3642603c0611b19)))) (q (q (q (ReplayFast.packedGroup 6 0x1462227c44f12cd239e6a988e71201112e2c0844a868734fc33084670df20d0c2a84b89862a2c32523cb890065112e523844a9713137426d8b3296ff17e45b685f49667185421b89e716651e1626a87850e452cf621b8b8913d51e16019860d0f0a2cf425c4b7d896a12cc2fa4b3d89ba136c7038e24897317dc25c85f8931f263c68185d68f0b00cc3068b3d1aa21e1408a8b7c8f0b13745bf810d142e17642eb87851b0e2e2670385f896ff1544571848b1c692df632d8e511c5e175a59ec0330c1a34dc26e84db166710dc01c85f894eb076c5ea8a7483b70c540ed4b2b8b7218d2576c29b14f1263e2ed8823068d146628c898e95b70d241a3810d022632d43114aa7817e2302551ca8706992a5600c8b52950f137411784db00b529d618a8a8713a20b9252dc3271669254e04d82c28cef0134025867692a31e4443c89b4929f267c4ca85b114b5243630e89ce91c32df41a54851929e25444a988e110a22432539c96b11aa24144ca88ed18722562538c0d517a9296e30089f29447282c2d449499446252429188c29447148429388c4941705c446a49dd95da24aa4e7c32714a1174630d831f0ba124866ea892091ef27dc4e88798908b38dc4cd481f870a31a23dfc6490dea33620edc3a303b51ef637c84971a091e761778a748f0b175c37c840d1a091d162b489cd142e38f2019c4d500651c2e12e80288d93097c0144693819e296a341c03700720b9a32fcaa30dfd12665998cb4883316c4300866c839b2204274403380661c7c0e642ad992a01ca0e6c03302b71c6c4d64033806625ec0198d148257203c3c384e5054e0a9460e4033839a1c644b581cd0e2a197c09581cd0e32056c01989b51b0a1262019c033039a1c640ad812b1ac2277c198899f05aa14dc4c682af0a2a1064156465f839a1c6438a896b039a1c644cf8033039a1c640ad865f025635844ef83310a6e26344ca86830a2a358c6a38945113226d46ab88a7134e246c5278d85085a07144438885101e206c42b8a1309fe18cc215845b15b61ff2341cd470a2a265420c85151ac6251444c89b51aae22d445389a7149e0714326864b110e2214445881b106e13fc627842b15b61d3232fc1cd0e32267c29b89df066200cc095815b039a1c646b082d50e2a18744fe85130832263415782ad9ac62c0c44c89b51aae229c4d38d85038a38b444388851036215c3dc84ff0c6a02042158189055910664ca898d055e358c5818945113226d46ab88b5134e361421686fd038a19343258887110a222c40d8857106e1ee427f8c4f010210ac3a687490f0a10640c48a72839b39340e64657854e1cba0e6c723039a277c019836b0cbe195c4d7465f802a15a44e681ab0c45195e09581cd0066277c1b5858102b6259c28a801516061f641da8623031e31bc1c28657110e206c32f46578b02195a32fcd5b09fd073626e81cc8caf369c38241cd89b6006a0adc9df006607340ad836d846a0db4595868b002204441a58657094d19761d280d10f31056e26e815a8933267c4a28995136a23b4428891a82b7277c0e6871902b50db634682331655056e26d815b00b60db20e6c9df09321c3c0e644998256277c01984990e4608d400a836b18de34641a5810d138a188c6b28b888933277c0198ced09320dac32f8c2505960c8432e465f8932197c0dd825f1aca2b4a32fc36b063e06c416689cd1bee197670e8a1b09b635bc32f449989ba136c01c8e08825704ac38a84988733013402586748257277c019812b0732126430b86830d86197400c81af13da013409e8369021a288c1a4822f077201842388d4e8cbb1b0c32e86928d87012c0db89ec8d27129c028810d1b251976333865d0bad1a0e30b830b1c660c2c2f184dd1c9231aa24cc9df006604ac4d6439993be00cc09583990932185c1b08653182617640d7865d1bc6136c32fc70b077119762068d80893300cc4ef812b093233b22f2c3210b41178e30d8e288b43129c45782cd036e02a40284499835e08d46d2865f0cba288a1ccc30b09ba136c39186170ca638cc5f18d7e82570dac387811502560e6437985691b56377a1ccc36b0fb2285c3378671021a288c50d8be5045e0ee40b0806115c504ae08a836b0616385471982cb1b56285c0868be4822b196c6d585dd022a1762019c03312f63454019ce5d13be00cc09584991c4e277c019812b093219e44d689b50c2e361459683610ca60e6224cc6790e321c3c4d78da70cb618fc3208d99045a08d44e7412b82560eae4a28719128109ce5f382388257394c1d5803f04e6221c4ef85a1025626d471c84988b43256413988870256277a1d5c03304e6221c4ef8e530dae04ac1d585a1062a246a2d0c61b1c8a246a095c6d70e3226bc6a98e2d0e0a04ac4d144c593e226d224cc5150dae16043618b3c8897160467843ab936a355c67843a991da18144ac43618c2e0472139ce53007e206c13987191aa61262139c5151036385a01fcd3912cd00ce01989010066264401f8033128105b60b685a8807f00cc01f8976808305ac2d6403f87560ea4139803311ee277c4cd8d530b6200fc47481a30c06010467e8c7313e5010617d8d5318a614544568891135e266c58180410fc220d44438e2d134604ac5f487050d8a0d8463e864f0902121c61f43618c06068c17d8515098a207c41d8843108a) (ReplayFast.packedGroup 6 0x1ba440e8c65109a0e1472b85e883430c5c2bc84fd0c4e304c4ff87f30dca17fc4d6870f034223a400589550a362fe20d0cc1313fe1fcc18b883d0dca17fc4d6870f135e1b4c2d98be90342171c2e486cb07f2259c5f980ad0dee13ea0d0cc1313fe1fcc18b89ad0e1e26bc369871b0b861f3c3768627093206540d082cb17ce11d40044c139826306e72689ae9827221440c86ed0af21b4c38083850f32255405b851b0a01283e18b8955188a146c4cd8a2f016e283a603c6cb0cd912662ac857909312fa618585c30c4e26b4325864d0af21bb44ff87cf0fe61c6c3878be70ab212665de853d125603e41b588e1069612641654be7935e25042bc86ed1122227c45681f10e922f5440d88870e02320437e4bd5861600944aa851b145e02dc3cc80f51a960d7a3f9c5130a5e25544b384050d9615542724471962a13aa217cb7d08e1001639b87f30a0213fc56f8005085d2dde3758819110a140443a8a29178602dc48c8385140e250a457c985145e25da1c4c28b07122dda033c0af115e0b440d784d109a6019a457c04d001226d23c7c0af064214bc67d80f68aff0b3445780af04be0142214c4cf01e1074e0e9878f0f261cac02b857f085213fa5bfc2f711a52da63078be28bbf0fe42ff85de8d3f1c5c34f4b3d80261652136c1e504da2a0258fc13d0c452bee7298dd095c71c3c6e84adb8c1617d2551c1af09592a5e1288238813302642744a8783be34c2473c0cb11cd29ae0ec84b8948f25a44f4c957080a264a377c3530e59129e37785b3152d00be0178ade887b255421e84a6932f379c0048cf68907120c23e85a692cb269c2d98994927f06dc5b448e786120b9245cc02501dd06b60d685d89137285c02886f904ba1762439c16f0791216e1bf836704a20d2a1f9c3f30be91a7e34f8c068f7f077c692479d986a0baa3c2c2fb117119662978a5a8403234448b820111d1165621b8b7e8aeb27ac5a981b9009e0a5a2a6c1df062a12ee1358b0c896f2df41f98b7e8967348c417416181e21c540b0435f974e05e20b0ce4d01e1057e3e1879c81e3057c38f80f082bf056c078c029006603c4308871903da0d7c53580110b2a04440b0815f069a2b84580878486bf00cc1af80f0845f25141c7891a83db12dc25d85f481e300a401980f109ba12cc00c84d50a9a08bc02f816115c21a9c21b81ec8967137401484db09aa21ca253c4ff12ed08be008822f069a0a0c21b889684e709cc1a6444f84ee09d42fb438384f209f42fb40f1805200cc0f0806300c235e42a681e5190d02d64c888d111d230e44aa406b845a19643204029806600a430880f1096629ac03580610972079438f83b880d702d401980290c2212cc00c871901e20e142278d550742044426a8383086e0abc0bf8611066217d44f385f90cf206441a5834f094e11d44da8b051ac61bfc443888b111a206c41b873f1aae25ec44c88b5114e25ac48d88ed128a332c2ba8c4f09fe0bd41e380c105160a34035874908521c9a1c1c4b301e2355401487190066184422783a109aa044405a838306961e160c887850bf115d642d896a870715d4571836d809a0e0a05ac4b300521c64019861101e20e141b686890f4e02d42fb841b089e35540e083a109aa1efa42dc51512f51efe4bd896b0a2a2c146ab891b120a251427f8a9918a112ce019802906bf18442564029805226b205ac46b0d2e27a2014c71b01e21efc019835f09aa02d403180610772079425c85ff0c2a1834259885b068a0d042a381930df21b7c12f802912ce26445a286cb134616cc336895490b7216c2a844b3896a12cc541485b8ace2734682822984520d2a3dfcd79016b02d44d644ad89b6137401d444f96fe274420985f6816b03c401984dd095a00646aa84d506be1ef42278615004a10dc66685fd022205740a9819106960d3c1b7836b01691ef614186a6889f00cc07884ad09aa00641af844e89631b9c319885b11650d7e1af8e01046a1be41a5810d138912b626e84ad09b635bc01b803900b21c6c1dc86df05cd03c626a80f10e321374019861109621a3c25c85f50862017445281e50e3e1e1620d89b51ac614665a285188d932654275840512b114665828d5712f6251448d8c9109fd12c6019861109620064535801102220d340c88cc081b303640be8162896313740198611095b136c01dc039007617e2227c4370b2d03c60ad80f08687183459e40f189aa03c46a889ac81e3136c4d6803306861b2426e878500ba011407884ad09661ef42a8844f06d6346456d444f80c20ed40bc8b1f096218542f980250dba1b7c07b82e3089e240414d8916896312e437a8b1c81e313741a1805d0f0a00cc4f380f106d62b6a078c34300c2137401986c900ba24fc06d889b13ce00943c2804511ce19e425a84b10aa21ef40868b1f02f21b740788519089e1b1436387bf15f62162473c34300c21374019805d127e036c44d89e7004a17f458e834f06de05e405ac0b50dba03c4473490792da256c48388ef11ae30e44cb493f83ca2a0c58082e3096a259244dc03309ba0d0c02e8785008a12e45be85f5163a12c437a87bc8d93137434b84db114a01722cbc5f90bea0a0435343438e463544019834309ba291c3c2807509b610dc022859703da1a9c5518a871136153c3de8c6f0d9107b62fe8ccd032207b228cc93f10d6)) (q (ReplayFast.packedGroup 6 0x1c5401c871f128a25ac4da899512b201c43698af1101620444ff8791102e1ebc4ec8833178613fc2d3892f0836110c0b087a719d226244b289a70dfa14ec31585c481c7038c5c285291952144c38c87150e3e02c44bd40e38cd2038a0b2c6d3197d038e38f802900722e1438a8719195214a426780e31152144c0fa8971126e238c5c9894b0bda0c0401e81710c0e05920fac71f0e32251438f802900722e1438a8719195214a426780e3115233a428981f514461b4c41a88310eee206c3c88701070a2f5c3cc81e5016e20bc61680910ec907d64778a6711ae256c1808171007a16a40b2c8350eee294c58a80e881c7144c4a2886b03e902c646a8945049e246a01cc165099e02c4185802902ca1b2441c8611146a14a465487190e2a1c7c67488a912f626d4071826b03ca134401c40e38da628d4289830b17ae1e640f280b7105e024407187730f22205c37e8b1b0a09038e46a88ed01c625123b2c8c912722394071c30101c51b2605886698c2215320b2c0b10e32184451a88fb02ca14b4227c4db095a0b760f28b0682cb02c4185871915de23ea042c82f010a12ca058c0b10e3218444fe81650a52135447d416581621c6430889fd0e2a00a438f8b0505ba14bc6b088fb02c224bc730891b136a14646ab841b02c9112e26d84dd0076076458342dd8e32246c308871f01621c5438c89fd0a2625ec46a8945049f26d46ab8c9281631c5405841f591aa23b44a2891b131225644bd8171183a00f405f8bce816319a438c871f01622e14176832111aa23b44a2891b099a26d436a8171071e355c4bd89d70a3a02fc5348a290fba1dcc44383cd01ce1f0c0fa82dc81631c7c33487190a2614bc29480b111aa23b44a2891b136a355c4bd8959049e05c417b803d017e275c58840b18cd214a458285130c221c7c38c80290d92006460781bb083610c4027825f0162113c33c8945123626d4225897a8d932c1c64c818d04ae097c4f78c0e8d870fb460746698e2a124638c80ef8c2203bc520871f0922197647d85e591aa251448d896b136a26240b885230af62af452e449189aa03ba0b2c7a712ca2a72077c49102c200a438c8ce911f61c7c6b088a9128a03bc4b8895d12fa243c5268b4512961e2444340ef8e3e12440b088a90e3217944a28ce9160a26d448d8a4f11aa222c41b88871036203c47d80291ac20c845a280250a0216a405b816501de0244364896a8bcb12440b0871919d223ec38f88a9128a03746a48b0502e216a441887910bca25f4525890e8bcb03746a48ab9123515be2aa8ab8892300a4308871f0e3226d44bd8b45160a35a46b083610b0228a4443881b09fe106c3d3891b12ca2a74497438186960d1c0ac8c1e86ff0e141a38361926221f46dc417590f635ec16e407192b210144ca406792220e3c49c4029805206bc5b286670ca619943088e3306420c2c4f680190e3e1c543558d6300ce133453040678bc62c144f580af00ce0b441bf8225069e21e4446873f117100a630880710cba00a451a830b0a9a0d8450a8cdb08660fb421881e70a6600942eb8b3d02ea19a21b0c0710d562e9a014c071070210cc038838107da2b2c30885d70d56336c0f481c10e321c5420d865d0b861c7c15785e106c22e1417683210b3a15bc01484908adf2d14582856e8703184456d8c8107010d8630880710cba14cc3708b450e2a2c1438c80170e3e2b2c1b085d7004a358c33486670d5602a42f28cdb03d2017c06d80ef02ca136c47d88a90b522544418465d89a201c22f6c8c7155224da2b7c9b512f615bc48888e512722534464838f0bd915be2c484ff10421f244a2891b071e1d9416e44918922256c68f891d12fa235c49885ec892325ec48d895911aa23b46d685ec8703303456d4071990e184401d85e30d861c7c38c84d301120234038866900a2175c2488381089e1a3c348843719890e0651a830b0a660b342b7865d070101c6308803b09a601340388adb0d560a5e14b85d69173235447689451bd224ba038c7190c2200ec26984dd190e1c54677808f011a02242f1871f0836322c2b78071059e0c2c64a456f86420d7c45c40718ade01c409f82c70a66283264ac5191369322e6438061086d321e30884d900752f8e66480e8974f18442eb86910d1e2f8c36183ed081a004c2fc802500a207a451a830b174e322c26b8c869917032c6454175819605d4645c0a901dd321e268853299031aac5f1444f8bee1acc22781e898e718744fe415f949a0e3c0af888696132c246dc86fe93071b9c3748982977f36fc0284b3f967e2efa60ec0bf0db614745174c13898a26ca5f4c0cf1a1d2f9e55983d504052f560db8050976b06345834425884210944e0416d8ab205b2513cbb512d1283e26b8e07059523ee4c4855512d5207647d897f0bd3155461e44df8e4e0d743a444998b821f520d0c5550af2266c3ed895481d726b40d089a3062e15e42e1849901d61c3c38d89af12821ba436984df110e206c5ea44df8e022f0c37e8385125619e44528ad306d63282075c4990342268c18b857909fa14dc2e1852f0fe625544b3880b0aaa1e443ed899b158a20bc05280a901d6137c4e2879907ee0e1431f8695135e1ba451344998af2255424c852f12ce15543ed899b0b9318542a6449992aa0c5c27e86e5001617fc3878b031336356c4d78a0f0b62) (ReplayFast.packedGroup 6 0xd2c1a3815907711fae2c185a70206126c3f5491d85361b3c36d86e914ba2324629815f110e22141f384010182206c20287f0903b221c52e47c9903a24743e4481d9196207449d491d920210144688941013605c460084e6922304cc02848e790d221420f5c30b18d6017c0ae81eb17ad239611a834a8b7716ec3ea48e382a204fa225c61508950e861d0834691af0e8400948758e3a1c6c4d5486f936625e4008898690a3135c02c483989ba0a4e26d8058841b0224059405d8c260a4c106405b89a2016602c805d00b6004a382c9b311a6261c48c892d12f2162458c88748e0713ec26685348d1f077c3098bd28d0f1b2c70c46838d221a3c00946618b12262231ec8c711c6252c4ae8c3912e1175618482028aff199451e456f831a07a2209cc2b13f230b20cec19d0d9a000c61d82bd024e2b1a01dca870076077c4dd841302ba0b9a214c6d7186109c637e82710e0110662c48b80882b162456b43af875e004a1facaf709ea34420e6c03509a6073211cc063077107360e68035011208e213cc6cb0831097e20288c284031b4412f8700839b073401a801506d6080413c804b1766196c00b8089059a1b7c01585d684f3023c01a404b86d60d2c6c9804b009e09542b887d88473073401a801506d63104027804b0ae2265a100c4d3006907363878428806b1c64387820906d61a0c3ec803502c208045d5823905960b3404880b31c3a01341da834b069218ec11a863d196a30640e683a514ea135c1fa859b1b3d07361c2816109ae25dc4548d49039a24744b6898b0ade235a0e6c96704f22444489855518561b2c0e6427991ca234211cc201006a058434187d90e321c3c38d820906d60c7c18586df04720b443118e1d076a0d2c470863b046a07a42fb8c1909ae251c45489151c862c5c12fc6e9130908e61b5825f196a06ec637834b0702127c00c8159009a0ed41dc864700c611ba100c2010d061f64338865b06d600d41048e1d1b26006466381af0dbe27aa100c20906d6357c34187d90cb600d40b087190e1e0b34612830b0dbe06bc60c84d707ea352445486ef108a2fe201ac6830fb20dac01a8a170cde02bc2bf8c250dc2175427d40358e061a0c3ec8705006a08e45d587d90e321c3c38d820904f21334267892109a220e436f8a35160e26bc4c8899b0d0e08044284279938a1984057841484730dac13c8191164e310405789c4806b1c6438d803504120dac37086dd059615fc021818f196a198411c827904211c1634187d906d631bc1a581590e0a0b342678c548e0b0d2c0ac86e109a2133c62a8c4909f51c0e34187d900960954267849e8d071c3c104836b0de61c0c67f868315ee094427a82d08d072c7c0c7825118321c1409d8683059a1b7c1f885d68e0b02cc02882cd1882124c36f85d68e0715940784683809604ec620420986d60c8416680a505962fc40b080a9093e063c60c825100a21c6c3878209087a1a0c4548b050e06017c11c89c508ca18fc33c87050dfa1af437480668e0b221c407836b06420b340548bf102c2029424f82cb031e094438d870f04121c0c02f8239138a306402887d90926018438c84650c7e1aa438286dd0bae154c341809112721fcc4c847058016283465a4703822e23841dc83488d070c8416680a517e2058429684d700ba01642cf8a8a893f0dac498443d8e1e27c2104c7190e1e26bc1b58321059a02a41658bf102c202944a6825100a2063c341870f0e360824454843d10de32d40ed8239138a37d4232863f0cf2127c1a483850d7b1c1435e8702893f127c4738116929b0dac637834b074a045a437c36b06420b3405280a917e2058416585a11abe06bc0db8a170d061f64206848d0bae18344378c6b0196045c1a48b6f070a305431f443d86420dac5f881610e360b2c16680a504121c3c454871901520244443888b101e206c41b894d0b4206bc50b8b450d061f6420685530bae18344378dcb087a139a4a6c36b0e360c8416582090e322fc40b0898512ee03ac4c8493992be25fc4b785151c81082652087650412009241cc36b05960b3441c8cb5015e24c66868c6e92430dac18f8d191b7e0b342bf80a7015e19845f2811700be056411c8c6e91eb2c1c1fa85f8840f29043b28cbd040e0092477c57b1785120e24184e4849b196c12647f7938a1be2009c00f173d00463698c2d0b122d0a007c0110026003c3fb801a91cb02fc5348c910f71232654d8a5c917f18443d347f78e322fd2226c7f7103611341ab89c091730c7c07140ef9172197401980f11c1a317445c865d01e2383401980ef0e4522e626680b090fb1c54058c97b11aa147405848219c062ba23e4c95b11ea24cc27088c3124203c44a687898aaa15ec61e408583ca02120a4c6e902921bf2248c0e3061612423b2c3211566080c0a9835e8ddf285467985f8807726ec21981df0c1e12e45438ce100762c0466f8a708d93124c168813d09f215c20bac923117e05d453487c3110e28a233ec315166919a622b867d0c6517b62c08afb123914165a5888a86d306441dc8b1d069a0da408b40e38e2a1c6407181f509aa14121aac3550ddd141638a87191aae038a0fac9b50af62622071c71901c625ac0fa80290e32038c3088b8500721c7c6b08513128a25ec52088d500e2093e0b88b4d0b5107d6014871901c635843088b850a26))) (q (q (ReplayFast.packedGroup 6 0x16a424d8143113e23a417f803d01ca02dc34587a104e2270c0a2468b8daa1b4448b8afd14ae266a12dc57b0aaa1ba4266894909ae2144191868b04b6202c3c887af0a761144283899111e62552283c85113ce141c00548f38af61554374899b1272201c37e85770c922b4246cc8c911b224023e4c5550af61f2246cc4cd1ca6232426a89af12822614468878912cd232672984cd09aa1c7c38c896b0e32241447d894511aa07d461e425b9292012c5b084e504b6232a3c2c8c911821e1445d48c991920bfc17e88de919323cc18088d8909b261437689a28ec71bb44c4469d928a235448d890512d637fc497417b850a064c12b817a891b1a6c34e801286f70764671402b8ba61c6432d87630c1a1334019884d0e1e1c6c42884d709b200ac6cc8bb1104625b4320846f0d520134246805f0506045c570837a8057135c428865b049a319c661802b15ea2eca426c4cd0ec61b7c08a47638ba613340fcc65b0bae394470f8d99039a07e22e9c4d70ba51b260488d8c8d17186c69a42f394be0bcc479463d8c36273c02185d08bcb15ec03945d3899a186c26c8d3500b1141646689811a5e23f2281c6cd053a1e2a27ac42715aa29ba273c39510f5137e1c3887a887f148424941698d9a1f14426873b0f8220f42d881cb19ca068c0b4843f174112c61b08923118e23e449b890f167e2932249c555119110362aa8bca81a318f447c403781a200da1a9c36b184a0d2c043812f093d097e61d8c3309be0aea12dc25f118908de4d7892b130a25dc2c48bc28433012c27a86f8840f18fc4d241bf8d262142082c6bb0d6a1adc19c8337172204143bf87810e5e086439a418b8a0a2f0a08ec0bf05f22a4454c8b3880db106c03640ed863e06d45b4821304b603b208accc710a103b60da8c0881bf0064710406d8cf22852025c04b135a26ac03680ed01be2612076cafb09aa354a06fc57b01d901b602589ad13561c6c03682d30d96012c4c886cf120226ac4d688d10a46037c3068033130a15540e6892b0d6a023c076c70f135d037e16986cb009626443678901135601b406f8cc70dca214429940df85a61b2c0258991135601b44688523135a1b3c48081cd12560c6c1858941122e396c53a8976811f250463c8bc280db012c16989ad0d9e24044d581cd12561b2c4c886b50e361c3c4a089af1786221c3e1881b00da29044bb85150a0213fc05b8077883629044bb83211c661c3c38d81cd1ab6283450a85f90ce20a040df8e1f0b2e01841db87990dde2da40da82130dea03b2036c60d0c36266c4aa89dd19fa081c4bb404b80960b4c3658d610e32264a025c04b05a631b44d88029133e00cc30b89590e3e1c5447d89b50a4207d403685e3061638cc51a8945133e23b43028c61032a31ac05b807712f614b446a8171007a0c0452989a080ef1ae435b842718ca2f6c281406d936a251463689b10d6e246c2f2838f148231944bd404b80960b4c36787191205012e38c8665009601b455f899c80db178436481af036a23ac02580770e3a065433285d700da1c444a1818b136501de16986b7023a1c44305806d10e226cc4ce8987144e255c228857b0a4214ec413881b191e21444bc404b8d92174c08a899d00961a2411b404b8cca1c740db85d30e2226cc0da88eb128606bc4d2804b1232220c03b89cd1bce103426e805880ef0bd4451889511621aec35a86b7130e289c2bd8a5d110e22143e187cf1a02304416c853b0a7a071c0a3807f08b2115c4e0404b85a626cc1fc86cf0d6a0b5425683f110a2261c513805912f236dc4db8077011e012c49688ef16ee221c44589ff0f9e206c41b84e7177a30b42c185a901be1d8a08ac6650e3a1b240db8711136606d44758943035e06542f081150926062c4e684d50fb2277a0c5c2d3134a19ec451889511621b2c35d86b90d6e261c513857b00e622143d887cf0a7614f4229845908ae03e4025892d07161fec08080ff066e00c41a9818b0961124e2e981b70cca08dc34584931c960fbc626449386d61f646f583490926244211bc665165a26f40158de6822b26cc4a186bb0d6a1adc48c888303960bd4608865f0f8619ec44389a514ba261c08a82368d93199454d8d990bb2199454d87190e2226cc5b2899d0e3a250c451889511621aec35b806d10e2261c51386c9134a15ec1a7836b00e624b4442838b16912a6e33285dc952b02a4545c30905991b2636486f8896303f457c804908b2219432884b08ce319c471f4a7590a2135c7104969883626ea169c03f12d103b607682d294e32f5416541658b0202dc0b24a678ca62cea530c5791cb5292e30a89ce94470654529475f8d721ad43af8a9f188d275e3d287d289631ad435c84b08977077c30984ba932f0064583497f87de12d432040a381ce03a403c80a292fb12e42fc8b071b0e2a522f8c019002a381c2f885d88d1b1a2c346801292e31b2c61982c118760aec150835d17f925be0a9815105d508e6030823890f70a8c5f5887a92db190425a864492bf1904323848f08dd25765768a4c90a31364428474787461d1a4adc52f064202b4079495186162bba4a6c06100c60eda4a5cae51016250449587911785251e0ad86fb1202073439149398da2266a473c161135e2614374893913361b441008577162e0e1473388e692731b3c443880f1263255457289909243) (ReplayFast.packedGroup 6 0x2ae17280f501e6352c055817882ef00d472689671aa6250406f88e905f6068c36689af12ee037444f88910536318c0bb835d099e26143748a5d1716057c44385b50b6e03043db8727161e0b020bbc1a30d9a2ac43d9879102ab29740a1c4cf130904a61c6803512ee13843668941055e39344d7811501ba22b444f889109ca13ac09480951aa6284c2aa898501e224ac375829d1bf60e2c5e18a49110e22144aa841f10362f743c387b10f721cc419c81471746388a066c9a3008a16cc2068984806b09b452580350642050a01aca4b11d21334025885109aa1364136852d141a26440aa80cd0a1e00d42fe8897031a06440a18a0f059e04e43ab884d134616cc726815b022a070448b894105ea0da4631887b1255050e26684d509ae13640ad8e4d028500d605b84cd11d2135426b84d9122e19e43508699006a056c0a1403582b6268c4d781151282318c17a88b3110e1f0c53e89ad006a24aa0aac955099a259c2968a0d1322101452580250dca012c26a898509b209b448b8d0f01e603d4054837b02aa144421a85ef02ee25041af8d4b0e1a148424989ae82ef0f641ea817707b6188c0098cb50509055626a815517ee078438b859e86f713642f98a0f0a220f645fb4115935626bc36886d30daa266c4bb8917022a09b618b81e7819e295c4284115935e1b4c4bb89ab00d226bc36a891703ce1b4c4bb89ab06160dec4b3895511a2149408a89ab135e1b444cd86d5122e1724185837b12ce255435f86b51322298c33683711359079e4688955135e1b444cd86d5122e26ac2e488e9007a0c2c136837b12ce14944a08301070605c4031805f03ce0a0c47b8c7f016e06540738775159a20f41de4383935e1b444cd86d5122e1b4c4bb89ab04da0e0c1db80d513ee0fce0f28850877b255435f899114c627ca1c1c9ab039a26b2136c9af0daa245c3698977135609b41de85090f3109b61c1837b135e1b5448b86d312ee1b444cd89ab00d2317451a830b0c1a21a413684b2870726bc36a89170da2266c4d58383077a28d42f98bd6877b26bc369897700d226aa1c1c9af0da2266c369897708660dec4b386d5122e26ac2858b010f3234b4480886905fe1b8c2ba80b486f726bc3698343899a25da17fc2ff12ce05d44c28555135e1ba42968a5b13220abc02589311016292c4cd85b10da21d0414d80e5122d0bfe0ad896711a2148c15789af077605844c285d30f910bce0568c0485270bcc45e88f105fa242a0fcc5ed121d05d626780d081bf14bc06cc3270015034626e84db09aa00cc30a805914d62cca022c4cf008a2734068837701b1034638d80d115f61c6426780f10775034638d8045139a03441bb84cf01b3136c26e8b1f03560162068c719099e00cc57d80f101a2135406c860d089d03664d189af009603644a0892b1322354c4808bc30b662b0206cc6d312ed03460228719099e00cc57d80f101a2292c30a8745135e2bec06c40d192ea26bc36a8916808b133c02280d109aa0c5c38c803315f603c426d84dd00b2079417382e30196037c38d894c81bf10dc3de8ccc81a31354267803308962bec5828719099e00cc078804b087a0364306892b01a21e8206cc92b13222c1402589a3122e354c2d98a9c81a3037c25640b3862a002a022c4dd0e36133c0198afb01e2011430680b3142e226c37c85d915462bd2059c4cf0066011430680d115f603c402580b301b200640fc81ed097215440e081e51c0e13540978131160a0d841688d8f0f421e1448f8175121107e626a84cf0066011406c80190685036630684ac8167133c019860d095a183400c8d34808b1c64267803301a22bec078804501660ed437c81310aa2143426a84db0b3a016447f8af316022c141bd896081672bec26780f10e32011401980d109aa02cc42781f909b6258402c8b051602353c1db40b38e32133c019861515f603c426a81f9095a29ac0ec86a719c5011638c8045009a0ed46f340458526133c059803309aa011416682d10dbe06344cb4045899e02cc0688d1100a2133c00c804501b107e657d805f0b3a2a2206cc6f50e32133c57d80f1092e01d403084af1511034638c84cf00662bec07882ff0df21c6c06881f9009a118c57a80b300b203640bdc31f1371036638c8afb099e00cc06881f908be118c02c82ff0df203c438d8af509aa153c2a5804d028a254458283b301b2004c1c181e3077a05ea068c2ff0dbe1c6426780330c1a185437c8afb0e3603c40a280d11bce0de4231845f0166016416784d5031a2bbc21b85fd160a0ef633c89f11c862c2217fc719099e00cc57d848f03f21854306867304c21b7c70880d18e32133c57d80f112c2241c36984d501a107e60fc83f3085d096e21985f483f312d43538d9100be12da0afc6d502bd05160a28afb1aea133c0b04145828a1c3c3b189a6828b260c4d486ed1315050e3918143135e250430689eb1c0e2b344b381f909721ef4025898512aa245c29086d5092625d41fc898e8287259c4a089af0096050c2aa89848287261448b893111022972072c06910a20c5c07286930049039629684cd09b20c5c5f440699ca601a446489ae80d313344648967119201a426a898480d321442668e531192240446c83bd04b62524025895511a215ec2aa86e9013634bc405881513fe1e443d7877b106614ec29e80690b4e)) (q (ReplayFast.packedGroup 6 0x73470282a30d8e369c306899112aa101402586150bfe078447489170a4a0c2c603834f06e2250418084710fbe2822238c83d13fe11c42e540cd9836259c0258da70c1a26444d6814503c225542928405019902d660d8da70c2a18344b3800b0169162e0f089850b1625da2c8c555126116360f0898512ee24042c5c91714fe30722c1c95513360ef44bb42f3864214bc3c782f28af318342eb45518d1219022a7c1790eaa1d0c2c5454b96a6176c2eb818d0d562b3227ccaf706ee2bdc0db82d115ee06dc2b68a1709f21772291c9030a33397c4804511930a0784697890085070a0c6cd450d8e322652285c5b1080a204c28145099b9a25da282cb4712f9137e0e584de89eb08541a544dd8c2a28b226dc393164513661848bf089af0a3c1e644d38c26077c2fd44b98d0627442fd40e38616038a25bcaa109951266152849889671644646415791f61f6a045c08b02ae0052045c08b02ae005a258c5a70b52120453b44af84d60b8a1ecce05125905e62c683930e0100ee18a803a81bf037c06d40f38616037c29780ad17e60094079878f156a032c1ec8178895b016c18581e505c627dc24fc15d01ad125e0c681b88083161c02040d38a5a034a248c6c909d1123e2bc8ab71889118e28d8c6517b6105222fca69149e14742c08b18889f14bc372440b88161fbc1b1444b913a06bc02d443387262bfa217c43b08821392214c1e500b510562d883bc881b2f8c27440ab803e02aa092c6d9024904ae365812a81a709b406944038df612c21f3c6fb0a310f8636a895c87b704546ae43d58a2a29221dec6d709e90ec62dc8414871b1b5432f42ad8da20ab20b4c60702d10e0e00c86c286f71b5454e43698b7219a21afc6d913a90bfe3698b2085831b2c57241298d9e254a053c0a702510a163698c46846f22e42484117899e2bba053ce011071016605380588217042c02c410f821e0162052c0a500b1044e08980588113022402c4087810e0162046c08d00b1005e00b8116802b005408b411b802a046a06bc01501ad08be07b896c8413155472742019bae24aa0f0c00b11a10686282896282ef08bc4da415382a604fa0adca0b1289055643588c111be0be4485415192f615e44c4405b89a6016a0a1c589121e0e3c49b40f78cb6194c4d640f5910e1f0c6d78da280ef04ec57b8565014e094424f403589fa006e57d8d528017056c00d896712aa00d429689770096002c01989850aaa266c2138513085220644ff8af108060fec2bc881b110e20d43e786d7148a250460d85790aaa1b5c374853d0a76313c0398dd700f61faa01ac00b003600cc4c28967009625544d680f11c9a26bc01a8917062e15542bd871b00ee19f44c881a1129625dc473894680ef26b401a8917062e1c6c72689af0016006c01989850af6259c2aa89550a4203c4025899b004a034c4bb8427191e291440d8091106a2fec07b40359c9a26bc07889ad0016006c019898512ce012c4aa899b05aa1c6c4a0836500ee148452e849312ee221c20280350f862644480863d04122772078c9ad0e1e0452069c0cf062e009406987651a1d00d614d89af022a261417f857b11d20804178803480ef162472a8c2a803726b438d89ad099e261400d890101e2245c07a88e905e20a6c005899b122e1b6438789af0dd215ec03b412989a215ac57b86631b6a08ac4b6846e81eb006c480865913221b34005899b0b6203c448b829b135a13342678977130a1c6c38789af06ca2e2a00dc0f1015a036c26984d102f6006a06dc02512b60c842978ab502a2134c26680da81e30d0c0ad8e4d0016134c29783170dca17fc4a089af13361b5c27e89551aa6146c26789850dd231146328bf910360e2c443892b1cce016a064c0ad076102ae29e853b023e0f844e44077935e266c48b8365162e00d655089d4801b1ba44ae400b806a25dc005851b12a9002e4d68077001a037c29784e1006a3934005880b102e045438d80f5132205dc48b8317004a02ac05b84cf115d01de01a8e4d1aa6002c4ff883310161ebc40b8791135e04544bb80dd115a227c4b387b9135a1c6c4a089551786108c49580f1130a1ba42aa8a5d0a7a09c42c18b9115bd002e0648e4d006a354c00586dd025226444d6800d120239344d78115006a25dc38d8209128224ac70f86eb07162f0c0228a49110e261403b881b016e30b2094c00b0dba00d4064800d12ce012c7268d5312aa26bc08a897701ba227c44884050fe6139427589850ac226b4078871b008a24ac4a086eb07162f0c52488870836206c2fa85f90f722e7434b809f16da1d840a0876b18162a74062400b819200344b3804b120225541908a0d00162644012840509d626b4048871b180a03ae1bc82cc801b2404190803512ee14bc06f84cf141a00944c2899101d60032064c15b1c9a00d4064899101ea04a44d78977130a16244b3804b132218344a082af113e22442aa84e507f2050c198891d122e17245628b52828726142aa89af12ee16243748115113e22444958237053a0f9a094c60d1c9a03c43918e1f008903d64a082af1c9a26bc01a852f01be283418b89170536283417680f5038230443e1888702a903d6306897c819339344d78115006a25dc09489670a5e037c0bb8917062e009405580b7019213440a186e9145e004440d8679110e217c51481e5159d) (ReplayFast.packedGroup 6 0x1e2619b85390d411e16225804a874b028c4d5427380260e9413945eb8da20b9c17281c10bd51de6267804a8eeb06ac0d883091bba31aa3b1cafb1b6d086e4bc889511a6219c10d886e8ec31cc43c0475d86ba21ca3acc719133616c428645eb870a17aa3abc7270d4d143628689908eab1c3435346539b0a0d7a2f5cdb1193d119632984648b6b17ac2da421b8ca617ac10d44b18ca617ac25840ab8ca617ac05543558bd60d520cec5eb0339041632985eb0209097e2f5865304bd109632985eb08491d462f5865312e1052632985eb0291001632985eb00091d3e32985eb17f9074e32985eb03a500be2f5802e824b17ac092464f8bd6193a095c65302551d3632985eb10091d2e32985eb15f11d0e32985eb0e85129632985eb09491d2632985eb1549008632985eb00411d1632985eb138d053e329814e8e6f17ac50143978bd6194c1cb47338ca61cca003c653000d1cc632987308e57194c395472f8ca61cba393c6530e4d1cd632985eb137d1cb632985eb0eb11c362f586530ea91b8e32985eb0e6d1b6e32985eb0e9d015e32985eb00ad1b5e2f587348d9f17ac3a840498bd60122364c5eb0e991b0e2f5872c8d4f17ac3a446a58ca61fc2018c5eb00611a8632985eb0ff51a762f589e08d33117c45d46938cf21af2345ca9f143119ce213851714890d7e476891b133e256446e860506bd19c64ca896b12ca01c42e5466d831a006417382e302ba253421b8d2a8237056408d449f85ce127c1714669932a256446a896b00e21494420466183c229844bb465f9b8e24b2329c6531145195e18986928ca7227c38c88a688cb0a9432b426b83be34a4183826a821f08d4116810f02121194028447980be01841928920819b2e3406080cc83f3261438c898681eb381407a847903f21bf231ec65d02c21a72311c06702c22c22016cb4511f6012c4bd8151123625ac36d807113a500762f5801d005a1d2a2fec851031a17622f9c10b00a117be37387008bdb32e40d3805a8bd722c445a8719115917061858c608aa3194c2a8448b9ca219c432d85d7189a122c6cc8af71bcd16de4c282ff12ed0c3661385a8835317640d4805a80bb36846b9830d03be01722dac8a3112a27022bec21503222b3c19b435f8db20d7c0e585ea86470c8c59a427f997a09fc10142098afa08222cfcb0110a1155e00c84348273097409c805080cf1bf403386fe83930724342839118ed153e67481611b2d050e4688941122e27d44bb40678286019a226ce510cb6208c2eb897f0c89047647488d1122e04744bb44458d7e2952073c1710602039a1bac4d100b608d421a896d06e9110e0ac8014886b190432284b508dd0dd61b68324868719844bd4325868e0b761d283a3002509de50f853a843702f405c89c0833f13741ba82770f7d065e26684d105ba016a0c0c317089d03c62ed818d16a50386192844e8147306c0f089ad0146245c070897708be2d7a070c9ad008a261426689670aaa15ec070800b01e224ac0e6806881e3078437d81150e36023a070c44503c1028e4d68045130a1bec08a81e11b4e028c33c81450e3625040b8857b032e24040cd892b01c203c41c283a3074a1c04009888b043620dc37285a905be14742fd843512ed03c607089ad03c21bec08a8045130a369c38d894101e2065c480819b125615ec0b88679028a13344bb851d0b5220d4419881b0f9e1bec08a8977115e0bfc05b853d08362c0407c8bb704e503860f086fb022a26b402289851b4e1c6c4a080f1032e240417e857b02e20b544d1867f0d0222b4448889f0bc205142ac85570686153c0bc870110061d2402b838506b61e4c5c488e9051a067c41287e10fca1e5c3db881b106e0aec26689770a3a0bfc61685ad01c20d8c2218180868707841a184458a4e25521a1cda7043602cc443881b107e26b40788045130a155c2ac819712020d0c4d68045130a268c33f868103c222b4448889f1b4e19e417f8c8508361d5450a87491322298c352421b911620dc443881b0df6065c48089ad008a26146d380f10af6078438d894102e2268c3408115115a224444f8679028a144c29485ad12ee22bc4aa82ff190a02e420d8443088a28542268bdd1321066e70988ee832f26b402289850df6369c05180f10af61c6c4a089a30cfe1a0408a81e1115a224444f8145039a28d470285130a520e2c477808f12ee2554443888d0ab2155c209881b016a02dc05c83570eaa26fc69389f70e561d2447481c10b82086c15481970eb903c605189ad0e36250402289850df604540f0896701e2073451a8e050a2615542bd808e81e324044d68045130a259c3c481e0819b202c40b8c2c816b1b4c21989f91909028e4d68b5f1836078405a80a3122e117c1a140a39836268c0f086fb02e2369c4aa8527135a01144c2857b0c2a23a4180803d022a22b4448889f0cfe1a0405a84e1028a03c44bb859d017a1d543b0819b0f361cec3cb8779106e1f8c066816d16ae2094051835b0e91066e60d89a30d02227c33f88ad03c226b402289851b4e18544748955007a0c0429381710b3a02f402b8793017202dc16a857b0df60454448860d132217842ff814503020334226819b17ba07fc3eb8900819b20d444380cc8b3b2f3c61640f1899a02d2066c57b0a4e0a342a7816d16b102d660d896701e203344d680b51202))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c34f804b0d6a1adc262872301c203d21b9c6970c8d0d966c4804b01e2103c21b8a150cf210440e086b50d6e1bbc0c885f109de1b9417683650d2a131439180e107ae0f4c1a380f486cb362450a86b50b2e19d438b870904c20d1c410435380c6017c2ca4329809613346c485370d6a25644bd81510a3613fc20d8a1506331aac6c442f983b236240cf804b0cb226b438f84dd1b12012c294803b0fdd078e0ec8d89033e012c17c83190f36078c32c84dd1359078e0cf81d91b121e6c02580f100b6065c0c681e3032226b46c4871f0d561c544f68a151242361c098823906990c660ec819f110e26b4702871f0d6a2514477871509890be60ec8d8900961e6c3eb879b12f909ae48086cd0a1907660258197033e1c6c02584cd033e09ac47a81c10fae14bc26781d90d761adc0aa82f90a321b3438785bd122624ec4fd84c485f3012c266819f04d6016c47a818d09e21b84167426b80961334267819f0e321ad438786e5098a089438d826b039a0c8470289250287221c3e1814284d709ac372871b020a0ca2135c04b03b713343eb41d9833e1c6402586bb0d6e1e143bc81d9032e016c26684ef11ea1f5c0c8870f0dca07040c6844d098a1c6c17685d901461bd41bf838d122d076602581db0bb5067e0cf8dbb009626c402d84cd11ea06345e389aa8387065c025419f9362012c02d84cf099a09ac0e1800905a2342c10c805104aa064c0ec81e5155a1c4c0cf41c384d6070c02584cd12f2133c4c3805b13621e144c986bb0d6a11d42b58319038207640c881e511d60d4c48c892d06ca13ec05688d3017e0be416d87c70f1a30721b2c91911d6012c2668979099e261c02d817f112a00d435d86b50d6e144c278847f05a20b3c4a1834f05da2bac1c387c10f8a1f1c3b189570f621cec3c68339185e0d5c3a54319809613342688b0684d7012c0edc4cd09a21ef20e1c04b099a134402d8bb5009613dc267898700b605fc266845113621e144c988950d761ad435b847f05a230941678943069e002449682ed08ea12540cb89970fae24640e0819111d60e1c57586450f821f144d287b10f0611643a5833881670bd44ab89790d6a1adc3b184ab149e126c44387c3103602ca0cfc987123225e44d9804b0d6e1c7418c88d310ce02fc382841310de0e1456983a4824324644d986b50d6e1be43ec837110f2250c441888705ea1f0c40d842301670d5c0e14035833e00d405981210cca26aa090c04b0bfe00d4059812115ee06b402d4121806a02cc2ff804b02421be40e3cd050822175a090c035016617fc2288121189a3942090c04b0166067c4d286f9069e00d42ff85d708220dcc2678987033e250c0598121033e24b40e388950d761ad435b838b11de15ec44287b10f9e1e246ca41c7806a1e14059419f806a02cc3c280b3006a071c38d804b0cb2133438c86b50d6e2eac3cc84c503b6381434c865b0146011456488a9111a1cfc715819f0a2619f428d8402833f012c05985ff0f3213140ed8e05006a071c38d86590d6a2eac38c86990cb6028c564888d0e7e38ac443881b099a0114454804304d60d9418a819f13351a660ed8e05009602cc01a81c70e361e642628bab0cb2133438c86b50ef222a45e18887111a206c39f8e2b04d6012c33e851306ca266c277857886cb29bc4bb41db809602cc2ff8035038e1c6c32c80430e320d940ed83151a4a075c02d43658ef20d922c5c04b0cb6319c02d4365816600d40e38799098a012c266865917560d94478869911f10d9602580b3099a1c6c38c83650b1509ae1358e048f331c3c059426b920237242c541c781661c6c02580b30bfe1c6401a81c7108a09ac50887c90dc9180e7028bc111a109ae02581970651071e05981058e32002a01ac0b3006a36ec28687190d9a240201ac0b3006a0414090cdcf136504160598035132604145ae88ea820b02cc01a81c70f3609ac1a7836b001224b423a83a911a6250c1c58979112a1aec35a86b70ec6219c0b88a29016a221c442888b10361ec441b84ff067216a41f28539024204121d4c5ed009509ae0598035038e250c3cd8993009609ac16cc0ad1b0509ae4bc85ff11a6255c300899d04d6117c48c41c781662ea401ac04b099a00d208ec8e90c06266a01ac5ff0e36012c38c850d006a14bc62b8a6300860c7c38784c503c225044bb899b08be067c48b4035839a38142ff87190e1e1b944fe8a35098a0c844bb81e1006a147408e41c38d761ad416b82d90386071c06080c30b690c8e52e8aa1182102ce4d880b3133e1f8c1d4899f0f32012c32c867d06451f8e4d880b3133e012c294852f12b2181447689ad0e3e21f44bd804b0d6e0c5438a89b518ca0e14657805a8f3326543008958816726c40598d89132a256430388ed117226b2059c9b10bfe012c3cc86590fc602cc191c323135a1fbe38a80ee8fd7133c4c447e3809614a43ebc7d700b51376021871f0e2a02c454686af09b91f5e0ec89968f9325f427780f08f331e6448285ff00961ad44d6871f0e2a25144da86ab0bee07043df81e5123632dc26787c3103a26223dfc05b00951aae025854b081e1aac5b2879b0f7b2c1c0c6805a8f3713340254799805226b20e7c6bb0d721ad459281cf0bcd0ebe1838c5e875b0eb41d7402789f6009c02d479794b21a0c66b80128f1f1ec43e786a1066d) (q (ReplayFast.packedGroup 6 0x13342258dd90fae1132059c427076100d60b8830101ce031c0744027806a012c05980bb004e05ec0e380f112360724266895911aa149c6c4899f0d721adc4bd8715098a355c1de81c117ae05461c28c6481e3071c013891b02f6009c05d80b308a2012c3df84cd02a203dc6338db50c7e370c3228c4d0322299c2ee841109ee13cc02881cf093e0c441be80f105d630d447180d681e303c434d83ac839f0c2c6904151809602ec26684cf02f6009c059803511aa267c4ac89a712f623744c4851f0762131438a80a30d7223544cf895912f60544532405980b207ac66e41c7838e072601389ac838f02ec38f817b004e02ec0e382d510f9071e05d804b0a520b540bd80270fdd070e38f894482f7012c05d81c3062e009c2978035016605ec52d88ed0096133426786b912b205444cf897b1236146c0e583bc838702ec013817b00962e6c227419f8642067a0bdc04b1b1202b40bd8d89009626b438f802505e505ee0bd805a804f02ec38d80270e3202cc135894113360734702870f098a0e2c38c804b0d6e13344bb8c6512a9064e38c80f5899a333a078cdc1076d009e05d80f1004e1c643cd84510ef203d405d80b3115200d40b6c1e112aa149c5fc40f58096196c5d9864515ee08ac02d40278f3603c422880bb0ef21c6401386dd01ea196c09040f58a2622a4059803517f1009e1a7879b01e2114405d8779009622a426287850d761ad435b86f501ea186c013871b049a18fc32286df082219e410a86fd1a0a016c4428e050f6215f41b08336804f02ec3cd80f10ef222a43c280b30dee1c6448084c50d6e1c6c467888d0e7e250400587190096180c682836f0822009a07ac0bb0dea1e6c07884510ef2012c45484c50f0a1c6405986b70e360484467890101ea22340c0873f1282071c30140f581761c6c35b80f1098a1c643cd877911521ad46b3810501e904866e186451ca2162c62140f58166221c40d850881e31c3c05dcdd113661de44c380b3133a00d4228804b12ae03d405d8dbb13621de44c380b3133a00d4025865b01e103d609086790cf6081a078c6651b4e048205dc04b136226ac388871d128602ec37b86f5099a03d205dc04b01e20b6401a8779130e26c44d58711136615ec35c80b3133a1adc4ab81f30e3a250c07888d300de05b448c80bb103905b602583071bfa0b3457b80af0cd61be205dc84b0f86250c0b889b30af6225401a86bb1232220c52e82f7039e222c44680bb106e1cfc39a8bb902da0f241e682450d85046e0568af70dee046a090c75f172903c64d88dcf18e2250c4d989b101e20dac496838b00961334059899d0d6e3502078c9b318e2250c02580f11362070c266805b02fe23ac4c98779130e02cc4ce86b50d6e1be40e489ab0caa26940c9845908ae04820e1c3f500b5064e02586bb09b22fc448c82ed027f072c19141218cf6086a07ac9b1136602cc4ce86b70fb2398c49640f18f0a26c2059c0f501e202cc6ec8dba81eb02cc078860d0c2209aa059c0f101ea1b7402584cd016614d407a40b381ea012c29789b101e203d4289804b0a5e14ac3b1878501660ea44ab8979009623ac31287110e3a2e1c358812106ee0dac18480c90cda06ea059c785009602b42a9856b15ee002408d88eb0c4a1c4438e89b3128602cc26c891881670e3c059411b863a34ca07ac0f101ea070c3c2811b027e012c05684cf00b6134426685ed1a222bdc27d88eb12f2255c62486250e2222a46a18120827f012c056830909b226641bc85ed004a301208dc0f500962e5407a84fd10ce086427e81c301ea03c402586b702360dac09f84290ef2261c0c98b8703b226cc4378413074a0e14589805a83b30e9c3ce8a2a83270dac27e804b0d6a1adc2a9856b15ee1d8c51788190f9e14f407c834b03c6216a09fc1c302360dac27e80f511a6012c35b8919027e154c2b28af7130e1d8c60e88190f9e14f407c822900b504fe07a81c302360dac0f480f0823713f407a88d3038624b43bc811b123204fc4a187631cb504fe3898704823703d40e18779130e086427e88d300961ad4214811b0aa615ac57b80090ec628bc40d88351bfa07b417183051552250a08dc11b1a52349c0ae823a823703d40e184510ef203c40258429023607b417582e30476017c4b781d900b6064c16482c7035613ec37c813f1a3508ee11d804a83db012c0f6815d0477035c02d41ed81e2012c21481c301ea07b208dcc3502360baa10cc0f511a6070c078804b016e02fc48c84291a4e0bac0f6c2e703da1e14025805b03260b1c0d58af7170e189208dc04b0236016a0f6c0f508a2070c3c280f1009632d413d81d906d630940f18af703d32e1c4d541e386d607a20ecc785196a012c0ec82d1015e078c02881e984aa08620f1c04b009e15ac3fb823a83b3094c4388624838703d44d8419f815a348402d40f581e218444d680f10c2a012c01286110e360bcc3cd84ad0e360734702891703c225dc00d894112aa146c72d40f1833e076407880f50dca26b4190831b146a1fba07ac0f103b2067c025852901ea016c47a84f1031a0b3a07ac04b0a5e14a418d830b15f602c2078c1d900961fac0ec8d8905f21e6c4be879b08a2067c0ec81e310360be419487c30a6e362402580f10822103c1a981c30ade07a41b285d9032201840f68373014619d41cc8261002a) (ReplayFast.packedGroup 6 0xa44ca89590c0e02e4018804b0ce2210c39e896b11f60b0205ec8fb0cd102e601880331c4e00a401680d10172058470289b514e609b44bd86d3192d02e60168031006601b607189ac805b00c4713802d006602e448d8031005a05847028029017a389c4da86d5192d00b603680d91c4e14b46ab803112f600a44ca8959017a23b430389b512361b542a7896b11f600b43ed841b133e26b411b8611120a249c3d3829b01dd0366018806d0a6613540188e27027d02f60188e27017a036409fcbad0cb9036601880d0817b01b44ac803112d600a44ca8e270a5a25ec6ab80bd133e00cc0ab40bd80da14b40188513005225ac03889ad0c2a00c471389b512361b542a78237120a0a6c05e871f0f4e106c1f340bd9c4e00c42a7896b009600a40ba8965016323ec5e5406d80da02c405e80d911d902f671389b5123600a4018896b00e2256402580bd02c203c45d6843f128903be025896510da19c205ec0bd03e2389c4da891b0daa00c40258b371c09039e0188e27017102f64828e27016200c405cc237135902c64ac803112d6148448d80b111da02e44828c73135902e6018896b1c4e00cc0148995133e26d436a89590a9e0a6c47d8686816300c44b58e27005226544cf85b100da26d448d86d500e2153c02581f1039602c4482814b05e2139a058ce27006200cc078802912d601c402589b506421b94310871f09262512036ce27016100e671380310a9e25ac0258029132a267c2d88bcc806301b401c85291c4e00c4058c9ad0e3e03ba036c031135a00e4713871f016100c671389b500da00e446a80310a4e2562036c4cf19cd00c614489ad038601b44cf8029132a25643008e27136a16042d881f309fa237401c8043135a235444c802111da187405c81c1006102e618a84fd093e076410781bd13ee2f5c1c28164806301b44cf8029132a25643008e27136a160420a402182e218042c08301007a316c41887950ee61fd45dc80e701d222dc05c80bd06b200c401081fe81c31d0c35340db89421c346f2406d935a01b448d8611032d01b616a8bad135a00e471387ef0a5202c2034c4b7167100ee452805a807300e40e4861d135900e6267803b00720c5c0c084cd1c4e33a44cf85ff005226544da897b0686118c4ac403b975a00e40c08e270c221c8a01ccbad0072036c4a288ed1236267c0e58e27136a1b540148995120a32dc0b48958807300e430889ac80730a2448d844f0642241414d80291b120bb471380e102ee251447689b5135a1fac09f8b8b0646267c4b281c117a500a603684cf175a00a40ad803b12f6256428d8e271aae26d40788039091e16a4034899e8073389c0788bad0052056c01d80b111aa25ec4ac851b173625144da817b075e1c8c1858e33007223b46358301007a02dc2ce417b9c4e01b45d68029007602c40cd817b1359066e71380f1136a00ec4bd86d3175a251401488d5120a066c497806d0162256428d8d57133e36cc40d88871c5a269c07b837480db389c5d6803b005202c446a8b9b1aae25144bd896b0a6628d44828729042223ea014c03b12f6256428d8e27175a2e6c4da86d30052246c0c08723009625ac03682370a9a152c3d0897d07f224bc0f281610aea03c447d83ed09ca285440586790f220a12036ce270a9e00ec4b5804b12f6256428d8bad1aae25144da86d3133e00cc2cc8c65085a03c447d881910360e2c1c983910ce61f3c41a87350a7a1df41ac839a8053389c5d68b9b0076355c4a289b512f61b4c4ac82d5071e00a4482806d11da07242a78a4d07ce3194443841b133e1f0c64485f88053389c5d6803b12f625644da819f0e46153c0148c65133d01b65d6894505ea07c416a8b9b0076389c4da8905053601b44cf897d0e46152c0e0838306460d4c4c484cf0a0901b6482829b175a251417a81f11c4e26d41c782d5007617844d6835f0ca619e407b8dd314cd01a641a883110361e4417f806d050900ee4d68219005200ec0344211928a389c4da821312d500ee4d682190052241401d861712b2389c4da826d14a21c7c48d82ed0a96251414d83f909aa03c419181c119b60c6421f8210843300ec47689ad0c2e389c4da899f04322904528871f120a0bb418b894512360a6c09f84d5131108664d6871f11aa26b44a2815b0432086c26680328437256401d88ed133e181426689ad0c2e389c0fa803b11da0c044ac803d0a4e25ac47d8aab187a20d448285c10616288a01dc9ad0c2e2564713890d0e3e23544a285270076086418a8a11009625ac01988fb03ea2aac61e8835120a203c24842199c4e1fbc29480330cb900ee71389ad0e3e2434014803b0fde14a431e421382c2382c70240e7807a039a108c4cd12d5081e3338e3083f304c40454095812a02743ab41ef8b02078e57d84c4806b00f41c481e3006907b61288af6823315ac57b85651a0a046411441e98626377417341e38ede1cb20ecc20f04ae08420e8c2351939073e2908bfe83930c9c22741c78f22293a0bdc617032d04ee4118cd281db06d430d831f041e084c13a80ed04b229ec0f7412190362e3a078c1f9131103ae09d80ea81771cb416281d080eb01d4078871b017501d632d8565165e03c438e8d5900ea10445b940f18cb603c4306857902422df426783ee81e326c43928bc70aa2063c02d40c7976a176205dc9b10096))) (q (q (ReplayFast.packedGroup 6 0x584078870f098a1ba400d81810daa073438c8e670077221c40781f28043006c010803b0cf2133426780f100b62c4c570813101f200a438d870f138a1314582822518ce1ba403384511776221205dcc1105b62a9c49b403b8076008602d811d01760d1426784d10886013421a8159003600844af82390e2a1c3c07b40bb870a006c26780bb00b608d447284cd02da155c4b681bd06da1c642c6416d80b623944e5802881ef03dc33b41358e3200a208ec71b005102ee0e680288043123460f401b8036133c010408b808a00a2010ce530036016c0148719003604740108225099a022c0b680bb046a08bc09a8a32817702ec014416d862a196424f40bb8e3221140b6408b8c1a065a010c11d003600a438c8021099a065c00586df093d008608e801b00521c6401084cd062a002c24f4021898a03c42bd8e5d00521c6c38c8941023a00a426280f10dd21c6436881910176022c01040bb910a215c00d8119039a1be405d866303a1022e1b7834101160baa0c8ce670aed008608e8029039a0084472870b1bd9008601481cd0e3203c426286e90aee221444688570e7e02ec1a7836f00420d341c2890116620782010c01b099a008205dc98d0036046438c86f9076a02ea08ec0290e3203c426286e9003607040f2819103ae08942668b030432047410d8e67033e22144e587cf1626239417082df01f2150422886470cf239742f5850c843704740148719098a1ba41ed411d80521c6408e850c8433006c01484cd0b3606440c681e500321c6410c8d090ae6105c37a866f064a0a6423984bc8433006c07b805b046a067a109c0270a75069e28d8527118d04d60d386a88037006c01441218242221a00dc13502c21c6c0e6871901e2259c4a081e11202006c2f441a78746069a0abc157185507ce2888966826b07340724115910e03d64078590816b05ac1c983c88043263438d80450e1e22a45818719028a304c2bb888510ae02d40e6805b017603c416a8191067e0b8c18a8991023a008205dc7190146051402286f90c9202ec10a8635134502ee09a8346816b046402d402198261ba438c853713222d3c4488901128204544aa81e10a4e1d644cd81f301ea25dc2db858314ca008440c826f17b202d405d421188b2114c3ab420f86ba0afa105c34f1a0a0f3c23a816f0d4d07fe1738cad18d507e63618c7a83eb002454a8bbe83b30c240048a9514e105260a4845a839f1be41a3822d15ed0726150872e83870c1417141198ada04620dfc30914363874612410f846608b4087801308c211a42f941bd873e235a0d3c27d05021d1c1a381f905d5067e32286411b8212d45b6419b9232060648d8719122d05f618f850682f700a44d841778986168c1aa83c882d302a44f6416788a6156c29d41658cae21420adc2a10205055e4fc82fe8297059c1c98df882931cbc3fe413f880a181c43b413588860d2a077c1e115562502073c607039d038e3c886bc81b301ec08f810281a71df439a40d18f221ebc60b40bd89c22524270804b00521c644aa86610ba626442028493087902e636c86868167252446188c51196155434340b1826a05f2038c45908a608743ab406d8da6206440d89ff110e13942748401029100e62038bc8806322143e78887101e1574274811f0a7900a601489ac805b1b4c272880b0f22205c3d7817904e230b429e807f005d00a6016807100da009401c80b912b200c44b58029132a389c11b899f0e3e23ec3b281f50fb625ea038c02d135a039405880b9005200c44b5807112b2012c4ca8e27136a25ec1a186d30a2e23ec3ed89d3133e106c45f406d805a17244cf89ad007202e44ac803112d600a44ca8e2711f607d43ed890d12f500e6018896b1c4e00b4014807112b2153c0258995136a226446a80430a4a01b44828a731872026c275880b1022205442389d90e7e17246c5899f0072253c2d886010a160a7c1508195034a0ad4158892f016607042e785e7135a1084342871f0e5610944a287ab02ce0e4c14783c481670c54171820b073a0e1414383c7128901b6016806d005a0c2c0188bed01722564018899f0052265430085b1032a02f2058c03112d6389c016802900e225640258995136a269c4b280b1125e0344476860701b2267c06988d514e61494185847104f232ec4428367193202ca069c03112d600a44b28e27017203c44ca895901a223b430380d9133e26d46c2841912f600b4058892f061e034a06cc0d1006200b401480e714e60364136897a81b32564018896b0a2e00a44ca80d111da181c4b280b9120a23ec5ff40d1805a1724068802d0052259471380b901e22564018896b132a26d44cf8d850c021064072897a81a300b418a802912ca269c018896b1c4e02e4078807112b2012c4ca89b501ce362c4cf8d850c0210644bd80d111aa14942388849110a327c0e080b3903e0b8a058c02912ca02e4016803112d625644ca8e27136a02cc4bd8343016201b44cf8d850c022e02058c959006225ac059897b0a2e389c4da86d3017200a44b280710a9e012c482829d016102ce01680e5005a02cc476803101a203640d3885081b30c545f640d1805a0c540df40b3805a25640188029132a07c4303802501a20654493830b016625ec0738cbb17ce034a059c9a7006225ac71380b901e200b44ac89b50a2e02cc036899e81a3) (ReplayFast.packedGroup 6 0x10ca008c6e9002106f6011874e834f013c42d41a1861207d203ac0750095067e36a8cb683271bb41b441918aaa0b020c3c6b70425029e053805a80b30164609418187da34f20bec683140905de067831305cd05d6375870082db0d4423b400b8016164a0b0c00b1b7905760058dba82b3002c3b1415580161c0a02ec00b00b9054e005865e829b002c2da414580162f120a1c00b148d04d600589e88263002c30f41258016341a08ec00b0655045e0058882822b002c6b5410f80163682085c00b1af904260058d72820b002c6b8410380163652080c00b175d03de0058d7681eb002c5ba40f380162e92077c00b172d01be005806e81db002c53640e5801614c206fc00b0659035e005832e819b002c47540bf8016250a05ec00b0e4902ee00589a48173002c39040b38016255a051c00b12f1023e00588d2811b002c4c9408b801626aa044c4db04e21c32017c271005d01fe0058d4280cf14040408b910f161e9429e4063818a10ac398877080b3002c6d4404588a214fa021c00b133900fe005891916fe250a01dc2a1042100d6320810f0c7d00a63748540801b002c44a892d134a040407e8210801704741d581e3005204d44bb800b001a381409a835100420782019c81b0065002e09a800b120100ce09281d2805300a40c0800b001a3814266804b00661b6401a8e530f4100d62e98e53099a00cc2f0813500fd00ce72e84cd009600cc72980290302002c00680631c0900ce266800b001a04d47298a4b077500ae57d8c12805300a400580e4805304d40058901026a002c0068e05128207846fd897718360086375838b1681006e26780f0801704d4005801b004204d40198e53099a01fa010c1350042006c7298b03001a05142628029005624a4443881b02ea03c44aa81a712ee323c4cd403380520c7c021861b1c6603b2015c08b115500a6014870f0056008402280f100361c640a284c5122a15ec01a84cd007500ae38c801b1336008402280f10e1e00cc00d8719108a112c01540338042011400d87190e1e131401a86d11cb900ae01080a30616006c4c6800d098a15ec3688201110e212c2f381c113ee2f5c0ae84cd01ae0162010c00d1c0a02240c082a30036019c01980f10de200844a4803f0aaa00ac04780b305ee0232015c0210086019c00d8033011200a40068e0501e21bc401585d10e1e22a401d408d8036019c01980f1007e1554010894901120034702818105461bc404680b3927a24cc05c893a811b006c0108067006603c4044803f0052012c046408f81e2233436c80b2811b06040068e050e321bc405e8e5d0db21d6426f88e8807f019c01f4089826a006c03380891ca601fa044c30b0036019c0108cc70bc607fc0f5802900563374046407f806603c4262857b001a012c4b3899b0da204541004067899a006c01487190e1e00342628b03044a0804443881b0e1e131438c81e1032625dc267851d0b6d00ee262800d06c2055401d8aa110fd006e03f8029003618342258a74806b03c42bd8949001a38144b38555011e234200dc07f099a01fc0be80290e32264403f895512ce1014025894100ce298c00d88e909aa03c42aa859103c200f42938891128200347028811102a27fc3fc877b0e7e20cc5b3814d071203bc2608735006a0e1c0bb407f80521c644bb8067805213f4033810501121834299807e8113019c38c808901e2012c0f789670aaa03bc07a883480ff1c64372870f00fd022657d8067011208dc005408980ce2bec11b807f098a1b4c0f784fd001a381408b8e4311b501fe262800d1c0a0bb4185818100d202fc0f04067826a01fc0c0800d00ce13f470280290e1e13140a184ca80ff019c27e84ac80cf03cc06f4059905e01646354063898a1b543d0403b801a38140c082a318962ce45b88ad88037078418088e8801b00345d58028801f063c54b400d83c6003c006801b03020e3c0148719039a01142c64021820a00a2007c4cd00521c3c26280290e361c644a080290e32073400681450146006c0c086d5071e003c37f400d8052019c428871b039a1c64010816101e2006c0c0800d0e1e131401d838f0b1900ee2aa8934801f058401d400d8e1e02ec044802102c203c4025801b03020cc42628b05001a00840b080f1098a1ba400d8b05030202ec14d80630112003c38d806700960cc449a8937127a14540668c3700fe206444282ff0c46106c33c80f680ff145444786e913fe1f54578817307f20f8c2bc893b151e01b4352400d8dd20a6c1778a4d02be00344fd8887110a28e40c387b70f9e14f429d807f028e0fa4397877f01b2083c08140bb839a2e0a031c0890042058438d81cd0e32006c480871903020a6c3878062811300840b0870f1151018e0c086d90bc203c402584c501761ba42dd88851acd003e38d870f1396006c007863b0701003e03389cb138a214438d870f039a1c6401081610036003c031823902b2042c1a4400f8de627144e58067004204c4119800f021205b41a4808902a505b638d870f039a1c640b0801b10a205661ee84c501e206040ac80bb053624020acc18101ee106c5a2897717de055a05dc8a901e2131437481810daa002c6b38d490526221c40787c31036068451c897701761404216869c826300840b0895f07ee191a07bc7ed0be9019e010816101e21c3c262857b0042)) (q (ReplayFast.packedGroup 6 0x192c045800d0086170c07b81c51825003605d803b0e3a304c00582a905561b042e180f7017616cc51c80bf1592003444588370052015a030c5610131015e60980bf0716010c05d86e700a706742708a3901462d140f18c4f08561d5a01dc29d0a460cc40a986c10b8603dc2708c130b6628e438e80bf001a00ec44388851116223440d88370e7e00a40298309033a07cc0518b4503ca2dec2804053982602fc1c5829d0a460aa419881530556138451c8949011e313c55581710d9e06f42a985ad0f5a1be425f834f14120f2c1768301050e031c06680fb0bfe349c4a682830d6500ee5e18029833a0562006c6c10af61554477823b11090006045817b0e3a0b4c000801a800702ec021800b0d1638b2000c0bf02f60b4c05d8afb1826022c326864b0c9215ec006802900060e4435e888b106e015c130803b0142098c0098c130af602fc1c886bd110a1f3c1698057030e223439f888707b202ec37385b3011e00040a087d906d632c457b825103a1000604782630026061c1ec80bf05a602ec51c82dd0306032c291800105da03cc17480cd03ae2abc139403b982615ec05f83910d7a22143e78187111a1cfc4458837110e212c1ec82d30dce16cc51c8061023e023c0ad81830a46000407980cd02fa010c0598a190c02028c64f81c102ed00063db85b300021d7436b87810076014a0c1c36b09b1056e04782d3182608e40a087d906d632c40f68c6e8283066c2bd80bf07c2148a08fc0bf014303741364057982615ec1c886bd110a1f3c44383d901761b9c2e18a390aa615643ec86d70a4605743c082610ab216cc0298bdd007700ec3c3405380a615040ad8786800700a42e1817b05a600341ec8afb182615ec05f80bb0dce193432585b31472192402b845704c21bf444388850f6e215c31c811f0aa6156437c87d90dae1b3c1a7852302ba1d9c3d1822300060a7c0c182bd05860bf4050411f81761b9c2bd86fd110a1f3c22b853a80af00a4169800d07b22bec609857b017e05ec05d864d0c9628e4324805700860424039888b111a20dc39f811f09621b9c2bd807314720964512888710960504059425982de05ac3aa41418c021104518411f817e28e42a985590df21f6436786c3069e148c3d68735072605ac05a83cb01e60a3a02bc17b001a0f6457d8c130af602fc05d86e70116193432585b31472192408f814102de015c1c986e31012096425888310f22098437e4259899a304c05181050a360d8c51240fb819a09a41768b0c80af02fc0b78c130af628e435e8887110a222c446883f0f9e20dc39f8187096216ac07d80570dc61eb44048363088e112403785cb032a09ac291835d034638ea07dcc130af603ec29e41418c92047c2bd80bf14721b3c36187ad0e6a05041c9816b0d061af444388851116223441f87cf106e1cfc0c384b10e9a16ac29384470892023c2e5819504b209ae1b58cb084b302fc291810b0346135a08fc57b017e28e42a985590df21f64361834f0e6a05041c9816b0d061af408587e680530b4c57d8c130af602ec326864b0c56047c12c80290f9e22146158d1684b318ac60986810cfe15ec05f86e714720e4c3a186a70ab214fc3e788330962133403f411f817618ac57d8c130d02002c33f867902f60b4c00683d90af602fc373808b0c9a192c51c80f904b20e141c98a1b0e86148c08587a90d4e15640b7835d023e14ec413882b0f6e1cfc549826884b303e4609857b017e0b4c51c864904c21c04442888b111a1f3c41b873f04b21f642a98af70962069c056806e84b302fc51c852304b2042e291810b01e6281406642598af61d74361873504b202d2130c4cd02090966542853a801b2bec609857b017e02ec373864d0c9628e41c5800d110a23bc35e86c10cfe1a04316862b04d6087e19b833d06aa0962006cafb182602fc1c583310af605ec05d86e70c9a192c2d98a390c921ec43e780fd043e18c4130853d001a0cdc1a7826e84c3154c29c86f9069e0cea10fcafb182602fc1c5857b147202ec325864d01fa1af444388570f9e1ec437385b30c7214ec2ac8541066a0ccc10f80b281fb1f3c2bd867f0d0218ac07e855904c109be0138c130af602ec37380bf07161ec41bd819b0d7a222c41b87cf066214f4006833706a2148c26c808f04db01bc55440fd8dce19fc340862b0a7e03fc07e875484d71f4c3d28bbd04c300a4361825981fe1cd212ac7cf1779087e325864d0d8616cc19b83390c62087c11080ff0e961cd41fe841d07d5094e14e838b0dce094c44286bd0c5a18ac19b89d70a75094e14e878e848b1484059400d87b20aa4006423b8dda1f3c11d84590a7508ee3e787d50a7a0aa43a5423783360bd4066423583ca12ba016c6e9005901b62c4806c80030a7c0004035996600d20b3c6ed02cd08ce29b8570802b14dc00a40178a6e005a089c53708dd03c608980f0845f150c07842298ad203c210dc54901e1043608680f08223044407842198a8e03c2109c54501e108462b280f0841f159c078420188d603c20ffc46d01e107d623380f083e720e4078419d89aa03c2016c5890059031e3658470800300040ce40198032031a0f7c6d30965008e011875083d71b345f041e38da60f520f0c11510f104fe23e840a812b1b2c09f401f803e02520e9c30904fd07461d0847882f31ba40bc41cd8da6) (ReplayFast.packedGroup 6 0x37405f86c10d761b14324881b0a02020401287d900ca154c61f8831038e00ba012c081016e1aec051808702b2138406e80bf0d820f640a982a307162f0c184802f111a313c39f817b017e023451c808b009215fc123824b01ca009451f83ca80cb206c27f849d101e1f642a984e5085e0f7c09f4019800205ec0ac80a3002e02fc36086bb0d8a023432482af053a0a6c1ec819b00ca200c42e808b0e22304c0438651013a0064443888d101e206c39f84ff093a0d8c21d842f09d616941598ca68033022c0518a290dfa0e1433c800b150e182c5b280190275027614d82a10e22304c017815901461b043628cd10082027440d88870dfa002c305801903e50276150829f05361b0451c8501018a1db43958357016500be05186c5106a20c440d8791143a07bc01740878902121c2428c3f101a2bc2032c29b02b2005c05f80a318a60a8414f817b0d821b1400080bb14721c9c032835b048e022c04387111825021e04387dd013a0e4c0b583ca813b1dac062874316861ee2043c791143a0222032c0a30d7628e457d8c130092120424383ff101a30fa024c04910ca1942017c6c10d8a028c0ac802f0a01017e37c817a803f17fc30580ea802f21d40bd4015845207cc2d78c82801b1b04362857b18b21bf2000c17b01161c7403286c1001a000405d8afb18261b9c045817b0c9a192c2d98a390c9202fc00b801505360a7c1508023110e2214446880f1036215c39f805f056e0acc04e809b003e02d41e386d70d9e1a9c3a187710f4603144f287b90c72028c22c819c80bf170c07b805f0ac206f412284ea80bf170c07b805e80470abc05f86e7147231a445984db09521c0402b802300861a0412c857b0d4e1df439b8085013a0d74083812d0fbd005632480bb0c9619340bd8afb000200340328017017e13841ec8c130a461f640698015184a04f41068c25012219243ec85530dce0c240cd8087110e28a452e80e7833a028a043c5c301ee021a011c6e711661a04073401587b2148c1b584e10b8602ec60986e70b660b2401180fd0266005407d83070376013c119821881f7005409980f90aa602fc609819b01f60144107857b18b2297207dc0bf182625cc0d883b904c603ea00ac133002a06ac08fc20f00a103ee0cd82a7054a033409981950d82170c2708a390376013c11980fb01e1034e00683d90b8605ec32487d90176192c3268afb0002019400b80d3182503f61a588e1001d03ee1ee872b01ce221c41f814081d72d4402140e789b612a439a40d381d60dac16586e701a6083c02881ab03e5034e16680910aa61b0407b857b0e02221c043c80f00bf04d4276402380be003c0e8401787b2304c2e180bb070a045c06980230a461f641b5830918de286c09982cb059a32d4007818f0342017c0438017041d008e05f839307220e1427086c10dce16cc51c829f054203ec5a28cf90406033417681a301fa19fc2c286fd110e221440787b710ae039c2e180f70ac2027401184ec81fb28e439a8737018d03ee1c9839101f6096438686db0e6a1a9c3c0873702e602741ae89ff101e1d4c41981070af6313a07dc6e70cfe161437e8887110a203c42b817301cf1b3c35387a30e4e088c22a89e281a702fc1c98391070a138436083d90b8603dc3738a39011e2524071852301360a7c150801d0e6e158439a81bd0cfe161452184ea803b0e4c1c88c3d003a15ec2c280d3020d007604d82fd02e20e4c1c88c3d16c210342c28815003a0d743ad40e386d631bc50d8e1d059a0b441838cb4814306fc65d406582f6003400080bb15f602841228555182615ec1ec85c301ee1b9c32685b31472038440589ff0f221ebc3a088330a7614f4087862b08ae03e403280bf0d7a0e4425840e1832202ca050c5c3000203dc27080bb15f6304c373808b02f6193432585b3147206740518159168a04143c38835110e1c7405f81cd189e038437e4085817e148c3738a390dfe12a402b86790d020964353810b1bb50176063810e80af1b9c26d87430dfd003657d8c13001a056401dc57b0339003632480bb0c9619342e1817b01162bec000800d01ee16cc01d805700ba148c050871d017e138460980851472032c047819d0aaa2aac419883101fa038a065c3f3197902161c2838b1a52175405f8305140e02140e140a189c2304c37380a3168a04143c5878d0a0202dc05083850716281c05f40a18dce1e1c443817480bb015c2e180f709c2304c373864d0c9616cc51c80a100ba19fc34080cb01462d1408287870a061f4439e878d02e6140436183970e6a051c19e40cb8196039c37387b30f9a047c19b40e78e3a039a02ec0a100ae304c326864b01f6032c2e180f718261b9c2d98cd501c620ec40587b301ce04a402e8165019a05065b180b28253170c07b84e1011e252404d813509d503ee2e180f709c2304c37385b31472028c5a28105094e1e1c2818cd510b21cf44f1817309460e5a050cc130142032e1c580fa814318b402b8c130dce16cc05080cb023f0d4407dc71d017d032e08285c301ee304c06580e700ba2b7409482ed03ce023a073c0bf033220a404781650199032e07187b2818f059406680e7016501760ca81a300ba0332050c5c301ee335202bc057182502660cd8395066202fc0b681e080af170c07b85b306f6066a01dc17b0176193457d80010c92)))) (q (q (q (ReplayFast.packedGroup 6 0x65400780a103be26ec1f6803703d20bac0478385098e06641ec40a1811a192405f8b690a461bec087811702c222cc44387b7057a0d3c1a8892107b1025e30786b30bae060456d40938c1e1a440ee82910bf61acc0c085d680e7010c0ce806182b2071202bc71d02f500ce05d8019003a012c02185b90df604243738787110e17940148072803b00740bd4027881e175a012c0a302b202d200ec8750039008e3078e3c803b02ec00e804301de02cc26680b50145007600e808f02f6000404686fb003202ec3248023017a2f443058d050bae13cc37c40238896148c05f8a3907b20d440118553042215ec1294023817e0f64225852306a20e2c37386fb1472192437c80bd15ea2f1c30581391136133409b80a302b2041403f81971452066c0b08887110a22340af80c301821f0c3d8873f016e314419b811d04ce08840f88032804302cc51c80a300fe0d5c5ab874a803b05ec000808d01a6008c05f817102f602ec37386fb003200040468a3905fa00841ec8025194e01845988385022e00740678887110a2234021800b0f6e215c2dc80570092025c3ad82bf01f2009c444834c80af11d402b8b6a80c300841ec80bb000202fc0b886e71472018407d40258176000404680bf02e2037451c87dd0fca1e4441b801d004a03ec0378ca4803b1bec05d8117019e007402140258dce2d0468b4021817e0d440108d16804702fc000801901761b9c012852305fa121c0b884e1147203ec05080490492090465380230fc21f7c3ee80930f6e1f3c42b8791057a2f7c35a802709b618e4340867f0e8620b42b1857b11de1d2438040a18ab2006a00ec0ef00e50066000801d00320096012808c8033007407280cd15f6304c00b80bf0032023c0b886c10d8e1aec36280bb1472192429187a1053e0a841ec80610142154c03781070086017c11280f680bf0d3c02f41078a460a6c0cd801715f6000404680cf003903de180867b00e637e40a58887110a22341c887770f6e215c39f8ca7079e03dc04b86c90d4e1cbc3cf870d0446115431c40f781d207dc15d40a181761b1400b80bf0032023c0b88afb1826007436080e50d761e841ec80610a460a6c0cd82a1053e0334000808d14720284067804301f601bc07b40fb86b60d7402440f7860205c46fc814b072203dc41887dd0b52329c0a787e90ca103de3c8884701b6181421286a28143023c05f81711826033c00582251449018632484750902121c23d817b1a0a1be4108857b0b562d6c29d401d8032023c00b80bf01ca03341808afb02e21b0435d800101760b4c4a480610a461e8404d8023003a120424384850e71008e124824b194e288415d401d982602fc15086bb147201242b0801d0045018657d8017017a0004046801912920b4c00b80bf011e192405081af00c2182c2eb83f90d7603ac127855503e503ae428815880c300644a482d3011e005c05f80e5019a0c0457d8c1302e21aec00080bb1472010c0758df918d2092c443888b101e20dc6528061009103ae57d8c130016000404680a1036e005c05f8649070a0e2c1ec817b0fb2286c2a980f90266003408f40a18002023400c8949011e005c05f80e5019a0c0457d8c1302e202ec3248b65008602cc01e80eb014205ea075cdf918d20d3c4438c7505a1028660980bf070a0e2c08b80a107b1039657d80170002023432480e5017a18640d440e5800205ec57d8c13002e02fc00c808f02e2023451c864905a625240728523053a0bf404d83d901d606540d980f70df20d3c68282bb08ea1eec3da873d0fbe05cc653804881ef154c61e857b0452047a075ca3b0179039600c894905a600040bd8afb1826005c05f808f02e21b0435d808d017628e43248b69036a010c00580e507b2054c1c58ac91b1a0f44443888d01220d3c004880f0e7e0f2c23a84e9048e158402440e598261f641b58c250aa60f44048811709d22204634409d88960dac16682cb1c3a03f200ccafb00320b4c26680a3013a00641698c1301de005c000808d017602cc05a80cf0085034e2258522819f02f43058196816b0484716409d80320b4c000808d03360a6c2918025889605ea00cc24500320094032c55503390096000817b15f6304c00c8017017e1b04362808d017619240328025047a091c12482410116027405a880b0f2200ec38040b581161aec32484e507f22afc35d84e507f213a40488649008631a4446873f18fa0bb415985231a26276c167836b036a074c0a9409d982602fc36386bb0d8a02ec1c2811707220e4c1018cf9019e175417680cd05d6148c0e08497053e0a845e3804300160274405879509ca177c0fe409d8f22211c42a8a37099218e41f2814c80cb1aec240848509ca27fc419803b0b4d015e10a8d05068d009660980dd017e009401186c10d7628e4328804910ba218c43288610fd205bc02b87ff0f96221c445888d101e20dc39f84e909ca313c18681270b0e16141fd83c907961cd4232828b0605008e60986c114720a7415080bd00460124443880f02e5009660980bf14720e141c5811707220e4c2ea852305420a7c36386c50ca2012442e81730f3e1c9c3a1870d1016088c22a88550c71006601580dd0032148c000817b02b2028c00b80bf0d821b140468649004a221c5278bc30dfa066c1ec808b001607643ec860b040d00960bd81590146) (ReplayFast.packedGroup 6 0xfc08488ef110a1ec419b82150c8a19044b686ad004e175c2088112807f196c6098523017e01d43448bc70c16042c31f819509120092011c4cd1826008400d857b0dd200f405e80230086042432d80b30006028c03f8427188a055c40d8385110e326c01f8e6715a619e4682836f114206e430c8b2c80431334010402587160d4414e82bd16521ecc14387910d261aca010cc13017e00941ec838b0006148c1a8829d01761b9c08280a302b228a444388851116206c3d8883702060cdc10e82210042006a012cc13017a008c0598043099a009405d405b9a760baa022c29f0391008e01e860b0cca009c5e38bd10006033c68286f915ee0464011825704a2214409d81d113de08e425c403d95f600f201fc701070a073a01ec003007a304c26681050036057437480bf0166028c1ec838b0f42319402181db0c26022a01ecc1300b6133400d80030dd202fc0598523014600fc176801705f6022c0668caf097600f201fc08d099a028c00185230166016c08c817f00fe0414112801b02ba00fc0458045110e206c17f8a6f0836010c0cb86ad1505011626680a300361ba403f805b193630ac7338679070a003c0058197160228142ff86b1016e033402f8c2d034607ac40c403f817e28e43748117033628a4209815705360304443888b111a107c3db88370e7e1cbc1218b570eba1b2201ec1510085004606181110d19000e00880bf008a000c1a7836b15f60f64609838b0dd613340518159020a01fc5148887111a206c39f8a09011e0324184805b0a0206345bd4003808a000c26c844b09a2029c37c87f7189202bc0aa40038116000c05f804515ee0ddc26c808f02e237f406684f9028a02341088553001e00443888c130af6023c059806f007a181c2d48835106620fc3bb87cf01d2061c0488aba8007011403480c903060c2426c844b099a097405180b300fe022c04683d9008a02fc3888c130006006c01f80b71a4e03b2034c08b01761c4460986e7017e023c0b88a39002202cc0378069069e0dac00483d908ea0e2c50487df0fba1f943d88791106e2e6400d857b04aa23bc35e86c102021a0419b80ff0e1a0874353406988961be4034866a808b011457d80bc80d302bc0aa83f11891011603b8627033602fc00887110caa043c609811701d602b4034855304222bdc2b686f702361ba452e857b047a0334443888511161f0c40d87b10f9e20dc680804502a60f640988689077e085419e84cd0041011611681a7070203e4022864280d3066c3ec86f9099a054c1ec834f014605643758ac300d2221c442888b111a03043e1881b0f6220dc39f82d716160cdc1e483c7030a05bc11f802104c903ae3888c13017e023c0cd845f1a2d01de03b8ae3182501de04580bb0dce066c05f838f0896051403b855304222bdc52e857b110a1f3c0c384cd0146117c5c5808f0a7a054c05680f9034d01de266844b00ee19ac35886f501460234059800300b623d40c68d0a80ef02ec37380bf033613340518a4f110a1ec4443881b0f8605641c78115147200443ec8de70df2054c1ec8475069e3044059807f16160cdc1ab8185043a1d2c00d403f8716104a008c03f08960bb400880b701d6032426c825d00ee03b664c82e680ef00fc176807681d70bb401f80bf011e0c04075401195c60042075c0cd00ef133402d85ed03ae127a008cd17182602fc01f82ed09fa006c03f84fd0022104c1c2838b07b20dac0c1834918de0b341658c35025e32d403b8d270fee002a01fc03f0bda039611b80be80e31bb4313800f147218cc038863480670e2c37387070066221410e885716550356076864081a718dc31a867f08b5030e08680b9112603c205cc1ff0c7d028663381f280cb1a5c0324097812e18fa035c63f00d6025e0fa8050802f005c0b040938b62010a043c8e503e50196100863e80b334141a440558c161a0c5028adb19ae361c218829480671b9c1c58707110a1f3c0b3823a80570c242d0401f8c32007c066401d9476023200ccaab017d00060008058801f00ac000c001011a1924019800f0a4600640d78b65011500660458001003202ec00e82d30066003c29180650c92023401d804b0c16175c1fc80eb10a21bec08284e500aa202a032c6fb011a19242a9855502f61be41b880bd16ca01260d781f280770914169403786d61f6407e8207026608ca007c08b0002023437d803707b2003c0668033003a02ec00c860b010e296401d810f0f2e0b7406a859e807700cc00080bb0032007400780cd010e00ec066808705a6012c37380550f66019444388850f0e1f3c3178093090e158402440938a760672032c04b00aa1ecc405808d0c16033416986e70dfa19e412d80b30126148403240878df60b4c02580a302b204145a2808700aa202c3d9806582e6012651c817b00921c7461080be80ab1b9c3c887410c521bf201bc00f003a0b4c02586fb00aa0414032801d0096003c37d8055020a00dc0ce4093811a192423a8296806f00cc000808d006e182c0454037947202ec2bd8037017e1bec007801d00960154019810f020a214402b83d30469015e4288a810a1e2c0201bc35104a5003e045805700660004046860f001e1abc2fb8205178e05ea007c0bf0c920004046801d0066024c5b485230c1e0b4c02580bb0df6006404b86790d0602e45e38ae70bae)) (q (ReplayFast.packedGroup 6 0x223410a87b70f621cfc06a8ab10b1e090c5858c291c1d002e05e80010caa004c00080bd0caa00440074005982602f4000800b07b2023400280430b62066c001804b00520dea00ec6550d1218fc1098de7009a008a00dc6550d121a3c31f87a103ea084c6f340158caa0044007801383ea0282007cd05010d0036114805080171954008836b0fb20d2c114820f1bc1001605e80010caa1a240328c03017219040fa80091bce08a4117821b003601ac1158251044e0ecc1688013014a08c405881628003000c1698245017602f4001800105a6304c05f8a39000a012c00a857b0aaa0034291801d0212010c00585e5001e0714442888b00b6007e41b8208803b000c16980150aaa304c2bd80bf017a0014000804b0cca00740068523187a023c16a80bb0dce2f1c3058abf032a0fe4272880b13fe1ebc419853b0b4e115c25f802d014629640b280cd01e600941ec82dd00ad00361698555182615ec05d86e70096007c0848043001616e42f2800f038a003444283d901f2215c1b584f50c69007e16985550af602ec3738a390cca012c5e3860b157e00dc1fc83d909ca0e2c40587910f9a1ebc47786bd02ce1a8436086810cfe087a00ec555182615ec05d86e7017e28e40878117033617bc2498887110a222c1fc880f0f9e215c24c8837157e13a429e81670a760824021800b00f602ac22b84590b7218d439582170e69005605d8c130dce02f4001800105a602fc002804b003a00541ec838b003e148c14e80731826067408280a30f4225a40f1401f98260f641c580bb0dce007c0848043001616e46348887110a222c42b88370c6a088410e8029101e007c021838b05a6012c3c382ab00a6157c241401f80922f1a00ac01d0176304c37380bd000600041698a39000a170c02580150a46007c0848043001606742dc80a302b201847168887110a02d4216880f1036215c27f8633085610e40228af10ffa157c22d401f833a009a00ac01d017a000c002866506d61f64107802b0029007605f80bd000a19942e180030096043c02f88870f6e007c1ec81530042148c00b87a106a20af40ca801c8043043c05d8c130dce000c169805f110e012c00f81530b7e0f6400280bd0336223439f881b0f86203c08b80bf147219941578a3d019a03940988d0114fa2afc0ce83f9014605640918a91018201a200fc005017a02ec0cd8c1300be221c3e187b7101e221408786e700060b4c05f804b003e148c00b819f0536008406681cb008600bc3ea401f800a02f405d819b1826017c443884b003e013c04e802101bd017e0cd80bb18261b9c05f8a4f01cd016e3e786ed0a76015422c80450efd01564ff806e809f19943ec8229041e01440db81691849009e3328027178d00be3328bc7157e06541fc8bdf150a1392013cabf0c1607cc0f281ad031e2a042fb8055098e016a010c6650c322b9c0f9400580060b4c122800305a600142aa8c130af602ec0468145017a000405f804b004e00bc01081050076148c61e805d011d00ee609857b000600ec065808e80770b4c2aa80bf0096050c127402f8aaa15ec05d86e71472010c00585e5038a201c0068887110a222c0188083101e215c41b8a1309ca064c59582090b4e10040fc8189042e0532010c00300960b4c046802705aa1554609857b0dce02fc51c85e10042148c61e808f018e028c03684ff00ce00bc4438885101e2f743e7819104ed00be2bd86e709b61bf4138867f009d008600182d30aaa304c2bd86e7011a02fc02582af0042221c442888b0062203c3c387cf106e284c0c884e90a76006403840278aaa304c2bd86e7017e28e40878117033617bc1bd8887110a222c407812b0f9e20dc274877f0a7a082406c4005800600ec60980050016010c084808d028a02ec05e800300020b4c025819d0dce28e4051815900c20ab4716842d0102221c442880f1036215c50984ff165618cc21581890291001600182d3048a00140ce8104800b00a40a280bb017a00040ce85e118261b9c046800305a602fc05e804b014601d4291807d07c2009c40c888503de1ee427f86fd0bde09c420d86790cfe0e1436d810b09a6017c3b880cd01ba031400280791401009e05180bf18a61b9c1f08a39107a27fc3da88570faa2f640138a13054210042028745037a011400387330e4e1cac2e387fd10a61e4c30480d301e60a3410b825f03aa138c04d8409005e07ec3a68a1d0f2901d60518c130dce023400182d3017e012c0108887107e206c3c387b9016e01d4693807680eb000c16980bd0336054c611808f00ea01da03ec52318261b9c05f81170336005c14d87d50e821f7c442880b0f66090c509808480ef02cc04a80cc80431b9c526819b178617bc1ec8385004101d61b5831d1b06347416580a9041e37ca038c5a700fa115c1b1809f0ed22022037c7cf09d2036429e40698e4e3964275405f8f7213fc05b841b05ca134c06b402186d60082027c2d30aaa012c5a280a3187a01b40028405005900fe443880f01c100f632d86410c7e208c6cc8bb080670694327400f817616e41c586e7001e28e40198cd50e0e157415482ab110a215c0384027907a27fc3ea82b90b99008e4e2801b009e379a010cc6f1a52038c65a8d448037271404b400395c6304c0018523017e00f4010865b017a008c1ec829d06a21bac1c5801b0af6) (ReplayFast.packedGroup 4 0xb4c2aa8c130af6001c025836b01a2202c41884e900320244545808e800f00040038005017a1954001804b017e304c169819b0af6155452e86e9110a1f3c29d845110e2175c1fc843f0165001e0028003017e304c169808d033600fc52e4005800202f4001804b000a0054003819d0016041407a400b802a186470f40098d12336a003c655091621c40fa8d991bce24fc00640058002189c05e8003009628e405f8c1305a60234002801507b20e2c00385230052002407980cd0d1e042402181750b62221c445883f106e02cc09a852116aa180462785cb00661712004c01507b20d4414e8c1307161bac0048109008605d42d88a78801302cc00a83d9053a1a3c00d84450199001e05e8001000a00541ec82d5011a304c05f8003003a042402185b10052002423a819d071605d44458837110e010c37582d31472012c5a280a3024a078c632842d05560aa4215800710120d8c02085ad02e205d4443881b00861bac1698a3900962d14051812503c6140415582a900c5002660980bd0002001400e8109002a0f6405f838b02ea222c41b800305a619540048de70aa608a400c8051011e0c24165877503fe3132002c08d00060b4c60980bf017a000432a86270096043c08b819b000a148c00b829b0052002c1ec86eb06a205d404c8887110a))) (q (q (ReplayFast.packedGroup 3 0x11c01c880b01a20f04105400f93fe2e3400740118aaa1ba42bd8191101620444ff879113b220cc0bc827116f216a45ab84a504b216c430081a513e5003e4ff84e508022f643b08054801b00d402c400b965a186401e400980060b4c12280bd00021954006800b0212041430585fd0011002e000800d000a000c1698c130dd215542bd80bf017a002c1ec848b11de21c44428451195500360028007011a0034084803b02090036002800305a6304c37485550af602fc15780010c4e012c00583d911de062c4438885111600c440787cf106e13a42728a130a7a14ec00c840100f6126c22e809f0ed22002005c0050006) (ReplayFast.packedGroup 2 0x1864126400b8caa1bf43808679070a002c006400f8a46304c2bd8555187a023c00786bf00ba0412007cc130dd2148c51c86270022003c1ec87a111de0a74347888501261f52007c5550dd215ec1988013110a222c00f800e80270cc42aa86e90af605e41388701001e1f7c4198b790b52169c04483c301b6)) (q (ReplayFast.packedGroup 1 0xb4c2aa8c130dd215ec025800f011a00340058109178e1a3c411855080171ba42bd88ef00160f62006c655110e221440787cf09ca14ec1fc84510bae) (ReplayFast.packedGroup 0 0x5ec43a8afb000602f40008005000e002405f82d3048a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  intro h48 h56 h60 h62 h100 h105 h122 h123 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,Z976,Z1701,Z2650⟩,⟨⟨(R u1 Z382 1),Z3880,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1155 71),(R u6 Z1921 6),Z2821⟩,⟨⟨Z599,(R Z4059 u56 56),Z599,Z599⟩,Z1392,(R Z2193 u41 41),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z795 1),Z4134,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1531,(R u48 Z2388 48),Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3724,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1022,Z1749,(R Z2696 u100 100)⟩,⟨⟨Z443,(R Z3972 u56 56),Z443,Z443⟩,(R u57 Z1226 57),(R u7 Z1968 7),Z2850⟩,⟨⟨(R u6 Z642 6),(R Z4078 u100 100),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,(R u48 Z2234 48),(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨Z858,Z4157,Z858,Z858⟩,Z1563,(R Z2433 u112 112),Z3522⟩⟩,⟨⟨⟨Z163,Z3780,Z163,Z163⟩,(R u6 Z1067 6),Z1804,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z490,Z4019,Z490,Z490⟩,Z1293,(R u48 Z2016 48),(R u57 Z2922 57)⟩,⟨⟨Z686,(R Z4098 u56 56),Z686,Z686⟩,Z1457,(R Z2302 u41 41),Z3341⟩,⟨Z898,Z1593,(R u57 Z2506 57),Z3574⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3813,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),Z1881,Z2787⟩,⟨⟨Z529,(R Z4036 u100 100),Z529,Z529⟩,Z1365,Z2117,(R u128 Z3097 128)⟩,⟨⟨(R u71 Z732 71),Z4116,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1506 u62 62),(R u48 Z2342 48),Z3412⟩,⟨Z935,(R u1 Z1647 1),Z2594,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,Z993,Z1715,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3884,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1164,(R u70 Z1935 70),Z2833⟩,⟨⟨Z609,Z4063,Z609,Z609⟩,Z1404,(R u105 Z2200 105),(R u128 Z3246 128)⟩,⟨⟨(R u1 Z809 1),(R Z4138 u62 62),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1536,Z2394,Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3739,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1035,Z1757,Z2701⟩,⟨⟨Z459,(R Z3976 u62 62),Z459,Z459⟩,(R u57 Z1234 57),(R u7 Z1978 7),Z2857⟩,⟨⟨(R u6 Z651 6),Z4085,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1422,Z2252,Z3318⟩,⟨⟨Z875,Z4161,Z875,Z875⟩,Z1575,(R (R u48 Z2458 48) u64 64),Z3545⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3786,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1076 6),Z1816,Z2753⟩,⟨⟨Z503,Z4023,Z503,Z503⟩,Z1309,(R (R Z2062 u100 100) u112 112),(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨(R u7 Z700 7),(R Z4102 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1477 u89 89) u125 125),Z2311,Z3372⟩,⟨Z905,(R Z1610 u64 64),Z2564,Z3579⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3824,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1118 7),Z1890,Z2792⟩,⟨⟨Z553,(R Z4044 u56 56),Z553,Z553⟩,(R Z1373 u123 123),(R Z2140 u41 41),(R u57 Z3117 57)⟩,⟨⟨(R u48 Z746 48),(R Z4120 u60 60),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1513,Z2365,Z3420⟩,⟨Z945,(R u1 Z1659 1),Z2618,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z1736,Z2678⟩,⟨⟨Z421,(R Z3931 u56 56),Z421,Z421⟩,Z1196,(R u70 Z1944 70),Z2839⟩,⟨⟨Z622,Z4068,Z622,Z622⟩,Z1408,(R Z2221 u123 123),(R u128 Z3292 128)⟩,⟨⟨(R u65 Z830 65),(R Z4149 u56 56),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1543,Z2401,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z1784,Z2710⟩,⟨⟨Z468,(R Z4009 u60 60),Z468,Z468⟩,Z1271,(R u71 Z1994 71),(R u128 Z2896 128)⟩,⟨⟨(R u70 Z667 70),Z4089,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R (R Z2270 u100 100) u112 112),Z3323⟩,⟨⟨Z882,(R (R Z4165 u60 60) u62 62),Z882,Z882⟩,Z1581,(R u57 Z2490 57),Z3559⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3792,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),Z1852,(R (R Z2779 u56 56) u62 62)⟩,⟨⟨Z512,(R Z4028 u56 56),Z512,Z512⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2098 105) 121),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z717 71),(R Z4107 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,(R Z2326 u125 125),Z3378⟩,⟨Z919,(R u128 Z1617 128),Z2579,Z3593⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3837,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R Z1901 u69 69),Z2797⟩,⟨⟨Z575,Z4048,Z575,Z575⟩,Z1377,(R u105 Z2147 105),(R u57 Z3124 57)⟩,⟨⟨(R u48 Z758 48),Z4125,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1520,(R Z2377 u112 112),Z3427⟩,⟨Z951,(R u105 (R u65 Z1675 65) 105),Z2627,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1009,Z1744,Z2686⟩,⟨⟨Z434,(R Z3935 u62 62),Z434,Z434⟩,Z1215,Z1958,Z2845⟩,⟨⟨(R Z631 u69 69),(R Z4074 u60 60),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1413,Z2227,(R u128 Z3301 128)⟩,⟨⟨Z847,Z4153,Z847,Z847⟩,Z1550,Z2424,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),(R Z1796 u100 100),Z2726⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,Z1277,(R u71 Z2003 71),(R u57 Z2916 57)⟩,⟨⟨(R u70 Z676 70),Z4093,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1451,Z2285,Z3333⟩,⟨Z892,Z1585,(R u57 Z2499 57),Z3568⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3805,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1097 70),Z1869,Z2783⟩,⟨⟨Z524,Z4032,Z524,Z524⟩,Z1345,(R u121 (R u105 Z2106 105) 121),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z726 71),(R (R Z4111 u62 62) u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R u48 Z2333 48),Z3385⟩,⟨Z928,(R u128 Z1629 128),(R (R Z2589 u113 113) u122 122),Z3602⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3861,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R u6 Z1912 6),Z2806⟩,⟨⟨Z580,Z4053,Z580,Z580⟩,Z1383,Z2161,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z789 u112 112),(R Z4129 u60 60),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1526,(R u48 Z2383 48),Z3437⟩,⟨Z964,Z1693,(R (R Z2644 u113 113) u123 123),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,Z977,Z1704,Z2651⟩,⟨⟨(R u1 Z385 1),Z3881,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1156 71),(R u6 Z1923 6),Z2823⟩,⟨⟨(R Z601 u5 5),(R Z4060 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1399 u60 60),(R Z2194 u41 41),(R Z3235 u64 64)⟩,⟨⟨(R u1 Z798 1),Z4135,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1533,(R u48 Z2389 48),Z3452⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3733,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1025 u5 5),Z1751,(R Z2698 u100 100)⟩,⟨⟨Z446,(R Z3973 u60 60),Z446,Z446⟩,(R u57 Z1229 57),(R u7 Z1971 7),Z2853⟩,⟨⟨(R u6 Z644 6),Z4080,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1419,(R u48 Z2236 48),(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z860,(R Z4158 u56 56),Z860,Z860⟩,Z1571,(R u48 Z2444 48),Z3524⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3782,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1069 6),Z1805,(R Z2750 u125 125)⟩,⟨⟨Z493,(R Z4020 u100 100),Z493,Z493⟩,Z1294,(R u48 Z2022 48),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z688 7),(R Z4099 u60 60),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,Z2304,Z3351⟩,⟨Z900,Z1595,Z2541,Z3575⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3816,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z1883,Z2788⟩,⟨⟨Z550,Z4038,Z550,Z550⟩,(R (R Z1370 u89 89) u123 123),Z2135,Z3098⟩,⟨⟨Z735,Z4117,Z735,Z735⟩,Z1508,(R Z2354 u62 62),Z3413⟩,⟨Z937,(R u1 Z1650 1),Z2613,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,Z1716,Z2674⟩,⟨⟨(R u65 Z405 65),Z3885,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1168,(R u70 Z1938 70),Z2835⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,Z1405,Z2205,(R u128 Z3247 128)⟩,⟨⟨Z814,Z4139,Z814,Z814⟩,Z1538,Z2396,Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3741,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1037,Z1760,Z2703⟩,⟨⟨Z460,Z3978,Z460,Z460⟩,(R u57 Z1235 57),(R u71 Z1988 71),(R u128 Z2887 128)⟩,⟨⟨(R u6 Z653 6),(R Z4086 u56 56),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1423,Z2253,Z3319⟩,⟨⟨Z876,(R (R Z4162 u56 56) u60 60),Z876,Z876⟩,Z1576,(R (R u48 Z2459 48) u64 64),Z3546⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1077 6),Z1823,Z2759⟩,⟨⟨Z506,Z4025,Z506,Z506⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2063 u100 100) u112 112),(R u57 Z2954 57)⟩,⟨⟨(R u7 Z703 7),(R Z4103 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2313 105),Z3373⟩,⟨Z907,(R Z1611 u64 64),Z2565,Z3587⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3830,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1120 7),Z1892,Z2793⟩,⟨⟨Z557,(R Z4045 u60 60),Z557,Z557⟩,(R (R Z1374 u89 89) u123 123),(R Z2141 u41 41),(R u57 Z3118 57)⟩,⟨⟨(R u48 Z749 48),(R Z4121 u62 62),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1514,Z2372,Z3422⟩,⟨Z947,(R Z1661 u41 41),Z2619,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,(R Z1741 u100 100),Z2680⟩,⟨⟨Z424,(R Z3932 u56 56),Z424,Z424⟩,Z1207,(R u70 Z1949 70),Z2840⟩,⟨⟨Z625,Z4070,Z625,Z625⟩,Z1409,Z2223,(R u128 Z3294 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4150 u60 60),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1544,Z2419,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1045,Z1786,Z2721⟩,⟨⟨Z469,(R Z4010 u60 60),Z469,Z469⟩,Z1272,(R u71 Z1997 71),Z2908⟩,⟨⟨(R u70 Z668 70),(R Z4090 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1436,(R (R Z2271 u100 100) u112 112),Z3325⟩,⟨⟨Z884,(R Z4166 u60 60),Z884,Z884⟩,Z1582,(R u57 Z2493 57),Z3563⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3800,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1860,Z2780⟩,⟨⟨Z516,(R Z4029 u60 60),Z516,Z516⟩,(R Z1321 u122 122),(R u121 (R u105 Z2100 105) 121),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z720 71),(R Z4108 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1483,Z2329,Z3380⟩,⟨Z921,(R u128 Z1620 128),Z2583,Z3595⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3840,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R Z1903 u69 69),Z2802⟩,⟨⟨Z577,Z4050,Z577,Z577⟩,Z1378,(R u105 Z2148 105),(R u128 Z3198 128)⟩,⟨⟨Z760,Z4126,Z760,Z760⟩,Z1522,(R Z2378 u112 112),Z3432⟩,⟨Z952,(R u65 Z1679 65),Z2630,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1011,Z1746,Z2688⟩,⟨⟨Z437,(R Z3936 u62 62),Z437,Z437⟩,(R u57 Z1220 57),(R u7 Z1962 7),Z2846⟩,⟨⟨(R Z632 u69 69),(R Z4075 u62 62),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1414,(R u48 Z2228 48),(R u128 Z3303 128)⟩,⟨⟨Z849,(R Z4154 u56 56),Z849,Z849⟩,Z1553,(R Z2429 u112 112),Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1054 u69 69),Z1800,Z2730⟩,⟨⟨Z480,Z4016,Z480,Z480⟩,Z1290,(R u71 Z2004 71),(R u57 Z2918 57)⟩,⟨⟨(R u70 Z677 70),Z4095,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1452,(R Z2297 u41 41),Z3335⟩,⟨Z894,Z1586,(R u57 Z2502 57),Z3569⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3806,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1099 70),(R Z1874 u5 5),Z2784⟩,⟨⟨Z526,Z4033,Z526,Z526⟩,Z1346,(R u121 (R u105 Z2107 105) 121),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z727 71),(R Z4112 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,Z2334,Z3386⟩,⟨Z929,(R u128 Z1633 128),(R (R Z2591 u113 113) u122 122),Z3613⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3866,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u6 Z1915 6),Z2817⟩,⟨⟨Z584,Z4056,Z584,Z584⟩,Z1386,(R Z2169 u122 122),Z3211⟩,⟨⟨(R Z790 u112 112),(R Z4130 u62 62),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1528,(R u48 Z2385 48),Z3439⟩,⟨Z972,Z1695,(R Z2645 u123 123),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,Z978,Z1707,Z2657⟩,⟨⟨(R u65 Z396 65),Z3882,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u6 Z1924 6),Z2824⟩,⟨⟨(R Z602 u5 5),(R Z4061 u62 62),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1402,Z2195,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z804 1),(R Z4136 u56 56),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,(R u48 Z2390 48),Z3454⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3735,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1027 u5 5),Z1752,(R Z2699 u100 100)⟩,⟨⟨Z450,(R Z3974 u60 60),Z450,Z450⟩,(R u57 Z1231 57),(R u7 Z1974 7),Z2854⟩,⟨⟨(R u6 Z648 6),Z4081,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1420,Z2238,(R u128 (R Z3315 u112 112) 128)⟩,⟨⟨Z863,(R Z4159 u60 60),Z863,Z863⟩,Z1572,(R u48 Z2450 48),Z3531⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3783,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1071 6),Z1806,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z495,Z4021,Z495,Z495⟩,Z1295,(R Z2034 u56 56),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z691 7),(R Z4100 u62 62),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R u105 Z2307 105),Z3352⟩,⟨Z902,Z1608,Z2562,Z3577⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3817,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1113 7),Z1884,Z2790⟩,⟨⟨Z551,Z4039,Z551,Z551⟩,(R (R Z1371 u89 89) u123 123),(R Z2138 u41 41),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z739,Z4118,Z739,Z739⟩,Z1511,Z2361,Z3415⟩,⟨Z939,(R u1 Z1653 1),Z2615,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,Z1725,Z2675⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3886,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1174,(R u70 Z1940 70),Z2836⟩,⟨⟨Z616,(R Z4065 u100 100),Z616,Z616⟩,Z1406,(R u105 Z2209 105),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4147,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1540,Z2398,Z3486⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3742,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,Z1763,Z2704⟩,⟨⟨Z463,(R Z4007 u56 56),Z463,Z463⟩,Z1237,(R u71 Z1991 71),(R u128 Z2890 128)⟩,⟨⟨Z656,(R Z4087 u60 60),Z656,Z656⟩,Z1426,Z2259,Z3320⟩,⟨⟨Z878,(R (R Z4163 u56 56) u62 62),Z878,Z878⟩,Z1578,(R (R u48 Z2460 48) u64 64),Z3550⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3789,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1079,Z1824,Z2760⟩,⟨⟨Z507,Z4026,Z507,Z507⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),(R u57 Z2955 57)⟩,⟨⟨(R u7 Z704 7),(R Z4104 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2315 105),Z3375⟩,⟨Z913,(R Z1612 u64 64),Z2566,Z3589⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3833,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),Z1895,Z2794⟩,⟨⟨Z568,(R Z4046 u62 62),Z568,Z568⟩,Z1375,(R Z2142 u41 41),(R u57 Z3122 57)⟩,⟨⟨(R u48 Z752 48),Z4122,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1516,Z2374,Z3424⟩,⟨Z949,(R u65 Z1670 65),Z2620,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,(R Z1742 u100 100),Z2682⟩,⟨⟨Z431,(R Z3933 u60 60),Z431,Z431⟩,Z1210,(R u70 Z1950 70),Z2843⟩,⟨⟨(R Z627 u69 69),Z4071,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1410,(R u48 Z2224 48),(R u128 Z3295 128)⟩,⟨⟨Z845,(R Z4151 u62 62),Z845,Z845⟩,Z1547,Z2421,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1048,Z1789,Z2722⟩,⟨⟨Z472,(R Z4011 u62 62),Z472,Z472⟩,Z1274,(R u71 Z2000 71),(R u57 Z2914 57)⟩,⟨⟨(R u70 Z670 70),Z4091,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1445,(R (R Z2274 u100 100) u112 112),Z3327⟩,⟨⟨Z886,(R Z4167 u62 62),Z886,Z886⟩,Z1583,(R u57 Z2496 57),Z3564⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3801,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),Z1864,Z2781⟩,⟨⟨Z519,(R Z4030 u62 62),Z519,Z519⟩,Z1322,(R u121 (R u105 Z2102 105) 121),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z721 71),(R (R Z4109 u56 56) u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1484,(R u48 Z2330 48),Z3382⟩,⟨Z924,(R u128 Z1623 128),Z2586,Z3596⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3841,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),Z1905,Z2803⟩,⟨⟨Z578,(R Z4051 u100 100),Z578,Z578⟩,Z1380,(R u105 Z2150 105),(R u128 Z3199 128)⟩,⟨⟨Z766,Z4127,Z766,Z766⟩,Z1523,(R Z2381 u112 112),Z3433⟩,⟨Z957,(R u105 (R u65 Z1681 65) 105),(R (R Z2641 u113 113) u123 123),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3721,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1013,Z1747,Z2691⟩,⟨⟨Z440,Z3938,Z440,Z440⟩,(R u57 Z1223 57),(R u7 Z1965 7),Z2847⟩,⟨⟨(R u6 Z635 6),Z4076,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,(R u48 Z2230 48),(R u128 Z3305 128)⟩,⟨⟨Z854,(R Z4155 u60 60),Z854,Z854⟩,Z1561,(R Z2431 u112 112),Z3515⟩⟩,⟨⟨⟨Z161,Z3776,Z161,Z161⟩,Z1057,Z1801,Z2736⟩,⟨⟨Z481,Z4017,Z481,Z481⟩,Z1291,Z2005,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z679 70),Z4096,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1454,(R Z2299 u41 41),Z3337⟩,⟨Z896,Z1587,(R u57 Z2503 57),Z3570⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3810,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1100 70),(R Z1875 u5 5),Z2785⟩,⟨⟨Z527,Z4034,Z527,Z527⟩,Z1347,(R u121 (R u105 Z2109 105) 121),(R u128 Z3095 128)⟩,⟨⟨(R u71 Z729 71),Z4113,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,Z2336,Z3388⟩,⟨Z931,Z1640,(R (R Z2592 u113 113) u122 122),Z3614⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3868,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1152 71),(R u6 Z1918 6),Z2818⟩,⟨⟨Z590,Z4057,Z590,Z590⟩,Z1387,Z2170,(R Z3232 u64 64)⟩,⟨⟨(R Z791 u112 112),Z4131,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1529,(R u48 Z2386 48),Z3443⟩,⟨Z973,Z1696,(R (R Z2646 u113 113) u123 123),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3694,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z987,Z1710,Z2663⟩,⟨⟨(R u65 Z399 65),Z3883,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u6 Z1925 6),(R Z2829 u56 56)⟩,⟨⟨(R Z606 u5 5),Z4062,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1403,(R u105 Z2198 105),Z3237⟩,⟨⟨(R u1 Z808 1),(R Z4137 u60 60),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1535,(R u48 Z2392 48),Z3458⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3737,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1034,Z1754,Z2700⟩,⟨⟨Z457,(R Z3975 u62 62),Z457,Z457⟩,(R u57 Z1232 57),(R u7 Z1977 7),Z2856⟩,⟨⟨(R u6 Z650 6),Z4084,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,(R u48 Z2241 48),Z3317⟩,⟨⟨Z873,(R Z4160 u62 62),Z873,Z873⟩,Z1573,(R (R u48 Z2456 48) u64 64),Z3534⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3784,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1073 6),Z1810,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z500,Z4022,Z500,Z500⟩,Z1306,(R (R Z2059 u100 100) u112 112),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),Z4101,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2309 105),Z3353⟩,⟨Z903,(R Z1609 u64 64),Z2563,Z3578⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3823,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1116 7),Z1886,Z2791⟩,⟨⟨Z552,Z4043,Z552,Z552⟩,(R (R Z1372 u89 89) u123 123),(R Z2139 u41 41),(R u57 Z3116 57)⟩,⟨⟨Z745,(R Z4119 u56 56),Z745,Z745⟩,Z1512,Z2363,Z3417⟩,⟨Z942,(R u1 Z1656 1),Z2616,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,Z1727,Z2677⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3913,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1186 u56 56),(R u70 Z1941 70),Z2838⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,Z1407,(R u105 Z2211 105),(R u128 Z3291 128)⟩,⟨⟨(R u65 Z824 65),Z4148,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1541,Z2399,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z1769,Z2706⟩,⟨⟨Z466,(R Z4008 u56 56),Z466,Z466⟩,Z1269,(R u71 Z1993 71),(R u128 Z2894 128)⟩,⟨⟨(R u70 Z664 70),(R Z4088 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1427,Z2265,Z3321⟩,⟨⟨Z880,(R Z4164 u56 56),Z880,Z880⟩,Z1579,(R (R u48 Z2461 48) u64 64),Z3557⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3791,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1825,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z510,Z4027,Z510,Z510⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),(R u57 Z2956 57)⟩,⟨⟨(R u7 Z706 7),(R Z4106 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R u105 Z2320 105),Z3376⟩,⟨Z916,(R Z1613 u64 64),Z2567,Z3591⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3835,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R Z1900 u69 69),Z2796⟩,⟨⟨Z574,Z4047,Z574,Z574⟩,Z1376,(R u105 Z2145 105),(R u57 Z3123 57)⟩,⟨⟨(R u48 Z755 48),Z4123,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1517,(R Z2376 u112 112),Z3425⟩,⟨Z950,(R u65 Z1673 65),Z2626,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1008,(R Z1743 u100 100),Z2684⟩,⟨⟨Z433,(R Z3934 u60 60),Z433,Z433⟩,Z1213,Z1952,Z2844⟩,⟨⟨(R Z628 u69 69),(R Z4073 u56 56),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1411,Z2225,(R u128 Z3297 128)⟩,⟨⟨Z846,Z4152,Z846,Z846⟩,Z1549,Z2422,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1051 u69 69),(R Z1794 u100 100),Z2725⟩,⟨⟨Z474,(R Z4012 u62 62),Z474,Z474⟩,Z1275,(R u71 Z2002 71),(R u57 Z2915 57)⟩,⟨⟨(R u70 Z673 70),Z4092,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1450,Z2276,Z3328⟩,⟨Z889,Z1584,(R u57 Z2497 57),Z3566⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3803,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),Z1866,Z2782⟩,⟨⟨Z522,Z4031,Z522,Z522⟩,Z1344,(R u121 (R u105 Z2104 105) 121),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z723 71),(R (R Z4110 u60 60) u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,(R u48 Z2331 48),Z3384⟩,⟨Z926,(R u128 Z1626 128),(R (R Z2588 u113 113) u122 122),Z3598⟩⟩,⟨⟨⟨Z368,Z3854,Z368,Z368⟩,(R u71 Z1146 71),(R u6 Z1909 6),Z2805⟩,⟨⟨Z579,Z4052,Z579,Z579⟩,Z1381,(R u105 Z2152 105),(R u128 Z3200 128)⟩,⟨⟨Z771,(R Z4128 u56 56),Z771,Z771⟩,Z1525,Z2382,Z3434⟩,⟨Z963,(R u105 (R u65 Z1684 65) 105),(R (R Z2642 u113 113) u123 123),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3722,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1019,Z1748,(R Z2694 u100 100)⟩,⟨⟨Z442,(R Z3971 u56 56),Z442,Z442⟩,(R u57 Z1225 57),(R u7 Z1967 7),Z2849⟩,⟨⟨(R u6 Z638 6),Z4077,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,Z2232,(R u128 Z3308 128)⟩,⟨⟨Z856,(R Z4156 u62 62),Z856,Z856⟩,Z1562,(R Z2432 u112 112),Z3517⟩⟩,⟨⟨⟨Z162,Z3778,Z162,Z162⟩,(R u6 Z1060 6),Z1803,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z484,Z4018,Z484,Z484⟩,Z1292,Z2011,(R u57 Z2920 57)⟩,⟨⟨Z682,Z4097,Z682,Z682⟩,Z1456,Z2300,Z3339⟩,⟨Z897,Z1589,(R u57 Z2505 57),Z3572⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3811,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),Z1880,Z2786⟩,⟨⟨Z528,Z4035,Z528,Z528⟩,Z1353,(R u105 Z2112 105),(R u128 Z3096 128)⟩,⟨⟨(R u71 Z730 71),Z4114,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u62 62),(R u48 Z2340 48),Z3390⟩,⟨Z933,(R u1 Z1644 1),(R Z2593 u122 122),Z3615⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3875,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R u6 Z1920 6),Z2820⟩,⟨⟨Z596,Z4058,Z596,Z596⟩,Z1389,(R Z2191 u41 41),(R Z3233 u64 64)⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,Z1530,(R u48 Z2387 48),Z3445⟩,⟨Z975,Z1698,Z2647,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
