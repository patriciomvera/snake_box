import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16644104312) (lf 155653) (lf 155653)) (lf 3959857203) (lf 12544182333624451366932) (lf 811091)) (node (node (lf 14161240211) (lf 125356808634426) (lf 14161240211) (lf 14161240211)) (lf 12953526455) (lf 9224371956933029609626) (lf 991329)) (node (node (lf 10537361557) (lf 138553901154406) (lf 10537361557) (lf 10537361557)) (lf 4228309039) (lf 15772442787) (lf 3506485)) (node (lf 12282355879) (lf 58829979607107) (lf 9224444023324234498250) (lf 3539315))) (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 119311441748167) (lf 16712130775)) (node (node (lf 7822122132367603810436) (lf 138551351017536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 139103053766869) (lf 3252619)) (node (lf 14966595743) (lf 106115691421857) (lf 1062977070778040484) (lf 3424579)) (node (lf 1044936280432230536) (lf 14027432133) (lf 132507057873101) (lf 57349))) (node (node (node (lf 9740205138888510980100) (lf 102266661453876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1499191) (lf 53332287332425) (lf 8389615723)) (node (node (lf 7895918115861830975622) (lf 131955623329876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 6376087631) (lf 3162383)) (node (lf 864779649611399312) (lf 15235342531) (lf 9076843046387410583718) (lf 3424599)) (node (lf 4094009387) (lf 16040730831) (lf 9298240007367613317292) (lf 14362001413))) (node (node (node (lf 1695879) (lf 116560447045686) (lf 1695879) (lf 1695879)) (lf 9076653868811560468630) (lf 136354006204568) (lf 8389501021)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021021) (lf 6913040483) (lf 3277083)) (node (lf 125905692565667) (lf 43435608825923) (lf 136905372803303) (lf 3359079)) (node (lf 11879702695) (lf 5839151171) (lf 131407411994799) (lf 1187975)))) (node (node (node (node (lf 548883) (lf 12886089792) (lf 548883) (lf 548883)) (lf 3959840803) (lf 121510330671253) (lf 2056439)) (node (node (lf 29139004497941) (lf 136351925076026) (lf 29139004497941) (lf 29139004497941)) (lf 16711622839) (lf 53332555817045) (lf 794689)) (node (node (lf 12684894365) (lf 136355548954736) (lf 12684894365) (lf 12684894365)) (lf 106115691405471) (lf 59930430971941) (lf 3424567)) (node (lf 8486322024707295297670) (lf 129207314784459) (lf 9224444022773874507946) (lf 3449251))) (node (node (node (lf 565253) (lf 10201137176) (lf 565253) (lf 565253)) (lf 11363464596172608782356) (lf 9076798002144061571222) (lf 16577650871)) (node (node (lf 47832447000599) (lf 15301640264) (lf 47832447000599) (lf 47832447000599)) (lf 34638576115755) (lf 139103053717709) (lf 3416479)) (node (lf 12819095703) (lf 869299194305118384) (lf 1892455) (lf 3490121)) (node (lf 58827831861283) (lf 15906480325) (lf 139104127639725) (lf 1187973))) (node (node (node (lf 630789) (lf 117659824472116) (lf 630789) (lf 630789)) (lf 30239992635415) (lf 48933972287513) (lf 1007707)) (node (node (lf 31338296188951) (lf 14362083414) (lf 31338296188951) (lf 31338296188951)) (lf 35738221977645) (lf 122610177982670) (lf 3211543)) (node (lf 87650737709102135901454371) (lf 55530236715075) (lf 62129454243941) (lf 3359067)) (node (lf 12685025453) (lf 14966972615) (lf 7584211047) (lf 786437))) (node (node (node (lf 927837191354318982) (lf 125356540198966) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279136309) (lf 52232909905947) (lf 139105000063196)) (node (node (lf 10404224882845128286226) (lf 15704342624) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472877) (lf 7181492323) (lf 3227941)) (node (lf 15369412773) (lf 56630687883331) (lf 16175145189) (lf 3506535)) (node (lf 16040452267) (lf 14698586323) (lf 1974385) (lf 12886007872)))) (node (node (node (node (lf 1597573) (lf 786449) (lf 1597573) (lf 1597573)) (lf 12148170915) (lf 990909030104334484) (lf 2056419)) (node (node (lf 117108257235091) (lf 117660629778496) (lf 117108257235091) (lf 117108257235091)) (lf 136902151184565) (lf 68725718605909) (lf 8389533761)) (node (lf 14832607389) (lf 105015911309471) (lf 13134568226422340206628) (lf 3359035)) (node (lf 12416589989) (lf 981897982156300482) (lf 59930565189709) (lf 3219847))) (node (node (node (lf 1613957) (lf 10201333784) (lf 1613957) (lf 1613957)) (lf 103915996995733) (lf 53332287348821) (lf 136904835801273)) (node (node (lf 84023517546408279781031942) (lf 16643981384) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 94905178124558541550665770) (lf 1135028616763703452) (lf 3547567)) (node (lf 1318945) (lf 869298094524989600) (lf 13208364209916567371846) (lf 3375445)) (node (lf 129205167038635) (lf 5436465223) (lf 139104396091597) (lf 12214255621))) (node (node (node (lf 1679533) (lf 126455917625396) (lf 1679533) (lf 1679533)) (lf 11437233557518980268054) (lf 66526963769369) (lf 8255135803)) (node (node (lf 84628054252196339615170568) (lf 131955757547606) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115557187765) (lf 1004422578034032798) (lf 3375385)) (node (lf 1351717) (lf 55531042086981) (lf 62129454243913) (lf 3342685)) (node (lf 15906349229) (lf 62128917192777) (lf 7449927759) (lf 15436128358))) (node (node (node (lf 1712273) (lf 136351656640566) (lf 1712273) (lf 1712273)) (lf 35737953542169) (lf 104576584825608357357895706) (lf 139104060407996)) (node (node (lf 120409073868947) (lf 126459138850916) (lf 120409073868947) (lf 120409073868947)) (lf 7084401006900703232156) (lf 15504023779) (lf 3260711)) (node (lf 56628540137507) (lf 963883583311200390) (lf 61030211084363) (lf 3457387)) (node (lf 12953460911) (lf 14430134467) (lf 1085498367919587504) (lf 786439)))) (node (node (node (node (lf 1335443) (lf 16643981329) (lf 1335443) (lf 1335443)) (lf 12282388627) (lf 12617996333166656897094) (lf 1859763)) (node (node (lf 117108525703317) (lf 126456722931776) (lf 117108525703317) (lf 117108525703317)) (lf 12953526425) (lf 53332555767837) (lf 3187075)) (node (lf 4228112407) (lf 860289795624386718) (lf 130307497681093) (lf 3277117)) (node (lf 828759099600830600) (lf 14027432139) (lf 68726792429645) (lf 3383707))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 846777897163571348) (lf 66526963769431) (lf 1121531562716496056)) (node (node (lf 118209782161559) (lf 14227865684) (lf 118209782161559) (lf 118209782161559)) (lf 9224227824150620029098) (lf 6510338139) (lf 3195149)) (node (lf 106113677910169) (lf 13624713411) (lf 131407143297191) (lf 3490133)) (node (lf 1053937981860438178) (lf 6375989319) (lf 9298240007368016167116) (lf 589829))) (node (node (node (lf 1302673) (lf 138550545711156) (lf 1302673) (lf 1302673)) (lf 9076653869361651925158) (lf 136903762043033) (lf 16846250203)) (node (node (lf 119307817394325) (lf 125358956118106) (lf 119307817394325) (lf 119307817394325)) (lf 103916399665325) (lf 6510321697) (lf 3522841)) (node (lf 10773132750418740527108) (lf 954875284410613892) (lf 66528037642313) (lf 3375461)) (node (lf 4228243499) (lf 6107603027) (lf 132507192090799) (lf 16107217008))) (node (node (node (lf 10134659219) (lf 116560715481146) (lf 10134659219) (lf 10134659219)) (lf 106115288719541) (lf 138003676373211) (lf 1024113)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 4362592311) (lf 15772475619) (lf 3375413)) (node (lf 10847144912192639614982) (lf 99135754527523827993837576) (lf 109412288176133265261609002) (lf 3391859)) (node (lf 132504104607917) (lf 1744981) (lf 1085497268139327664) (lf 15704580202))))) (node (node (node (node (node (lf 286725) (lf 16912449543) (lf 286725) (lf 286725)) (lf 3557187619) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288719513) (lf 9224362949183415074970) (lf 991297)) (node (node (lf 12684861595) (lf 131957099724906) (lf 12684861595) (lf 12684861595)) (lf 4228309023) (lf 8634112179769926238370) (lf 3522869)) (node (lf 15503581351) (lf 12175256455500821782594) (lf 9224444023324234498218) (lf 3252619))) (node (node (node (lf 73733) (lf 100065759117336) (lf 73733) (lf 73733)) (lf 31339638464533) (lf 122610110881991) (lf 16712130743)) (node (node (lf 1237015) (lf 14227767368) (lf 1237015) (lf 1237015)) (lf 34638710399003) (lf 121510733455517) (lf 3260675)) (node (lf 10671579287) (lf 106115691389089) (lf 1044961022799544484) (lf 3375433)) (node (lf 1044936280432214152) (lf 14832771277) (lf 132507057873069) (lf 1105925))) (node (node (node (lf 684626317392527492) (lf 105565196386356) (lf 684626317392527492) (lf 684626317392527492)) (lf 34638441930775) (lf 66526963769429) (lf 8389615707)) (node (node (lf 7896026202252887867526) (lf 136353669906516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35738222026805) (lf 6376087583) (lf 3211535)) (node (lf 2885984291) (lf 15235375299) (lf 9076870068535266164902) (lf 3473751)) (node (lf 11611234469) (lf 13893198023) (lf 1957999) (lf 14362386518))) (node (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 1515577) (lf 1794139) (lf 14020088513050138345532)) (node (node (lf 50031738724379) (lf 138553095848026) (lf 50031738724379) (lf 50031738724379)) (lf 106115557138605) (lf 7181475939) (lf 3178785)) (node (lf 125906229436579) (lf 56629748359235) (lf 16175145191) (lf 3408231)) (node (lf 12819243183) (lf 6107586627) (lf 1080995317913600174) (lf 10200743943)))) (node (node (node (node (lf 9518817198302440767492) (lf 589841) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959840787) (lf 990910679573217476) (lf 2023651)) (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (lf 136901614297241) (lf 53332555817037) (lf 8389599345)) (node (node (lf 14832378013) (lf 138554572243056) (lf 14832378013) (lf 14832378013)) (lf 106115691372719) (lf 57731139018789) (lf 3506487)) (node (lf 11879637157) (lf 129206509461699) (lf 1941613) (lf 3473785))) (node (node (node (lf 1122437) (lf 116558433779736) (lf 1122437) (lf 1122437)) (lf 11363446580124630417428) (lf 9076770979996205891734) (lf 2039929)) (node (node (lf 47832446984211) (lf 15435874376) (lf 47832446984211) (lf 47832446984211)) (lf 34638576050203) (lf 139103053717661) (lf 3449251)) (node (lf 14966579351) (lf 869299194305118368) (lf 57731273482279) (lf 3195211)) (node (lf 10994520702001000833058) (lf 15906611405) (lf 139104396091621) (lf 10200743941))) (node (node (node (lf 9887797121271134814212) (lf 119858847760436) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 34638307581975) (lf 66526426865689) (lf 1007675)) (node (node (lf 48930482233367) (lf 125358687682646) (lf 48930482233367) (lf 48930482233367)) (lf 68723839311925) (lf 122610177982622) (lf 3227927)) (node (lf 11208532131) (lf 55531042021443) (lf 66527500755045) (lf 3391835)) (node (lf 15906250925) (lf 16040714439) (lf 7449960551) (lf 1089632))) (node (node (node (lf 139273) (lf 126456051843126) (lf 139273) (lf 139273)) (lf 35737953558553) (lf 50033349713947) (lf 139105000063164)) (node (node (lf 10404368998033204142098) (lf 16107044960) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472861) (lf 6913024067) (lf 3162407)) (node (lf 125906229502117) (lf 56630687948871) (lf 16712016101) (lf 3359083)) (node (lf 12819226791) (lf 14295916739) (lf 7584211053) (lf 1105992)))) (node (node (node (node (lf 1204359) (lf 1187936) (lf 1204359) (lf 1204359)) (lf 12148170899) (lf 990910679573102740) (lf 2056403)) (node (node (lf 99516339626131) (lf 119859653066816) (lf 99516339626131) (lf 99516339626131)) (lf 12416622745) (lf 51133398294557) (lf 8121098337)) (node (lf 8117414157133615939732) (lf 864796144299327662) (lf 13134550210374361710628) (lf 3391803)) (node (lf 11879620745) (lf 1053955576194228418) (lf 59930565189677) (lf 3391869))) (node (node (node (lf 73735) (lf 125354526933016) (lf 73735) (lf 73735)) (lf 99517816152213) (lf 48934106603593) (lf 136905708339416)) (node (node (lf 100615582834835) (lf 16912449608) (lf 100615582834835) (lf 100615582834835)) (lf 94905178124558541550665754) (lf 1135028616360984732) (lf 3383707)) (node (lf 53330676293657) (lf 6644392003) (lf 13208364209916567371814) (lf 3391829)) (node (lf 129205167055019) (lf 5302214727) (lf 139104396091565) (lf 12482723845))) (node (node (node (lf 918828892453732484) (lf 128654940913716) (lf 918828892453732484) (lf 918828892453732484)) (lf 11437260579116744491030) (lf 66526426767385) (lf 16980599019)) (node (node (lf 84628054252200188107194376) (lf 136353804124246) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557187757) (lf 6510338141) (lf 3408153)) (node (lf 29140078338083) (lf 117111747289283) (lf 66527500755017) (lf 3318163)) (node (lf 8707709976289488486564) (lf 114912791199888) (lf 7449927727) (lf 15704342533))) (node (node (node (lf 1812111379) (lf 138550679928886) (lf 1812111379) (lf 1812111379)) (lf 66524816023605) (lf 104576584816600607743361050) (lf 909407)) (node (node (lf 837756402579759250) (lf 128658162139236) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 15772459235) (lf 3309863)) (node (lf 56628540203047) (lf 1035941177349128326) (lf 61030211084331) (lf 3285391)) (node (lf 132504104607919) (lf 14430134419) (lf 8892402629997261095088) (lf 1106016)))) (node (node (node (node (lf 1597587) (lf 16644186232) (lf 1597587) (lf 1597587)) (lf 12550824099) (lf 12617996333166656897046) (lf 1728691)) (node (node (lf 117110136316053) (lf 128655746220096) (lf 117110136316053) (lf 117110136316053)) (lf 16711688377) (lf 68725718556749) (lf 3195139)) (node (lf 6375858207) (lf 1581121) (lf 130307766132933) (lf 3350935)) (node (lf 1044936280432230564) (lf 13758980293) (lf 68726792429613) (lf 3408255))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 828761849185206420) (lf 53332287348761) (lf 136904768684216)) (node (node (lf 118209782145171) (lf 125358553464916) (lf 118209782145171) (lf 118209782145171)) (lf 9224227824150620029082) (lf 6510338135) (lf 3244301)) (node (lf 106113677893785) (lf 14161584323) (lf 9076870068535266394310) (lf 3539285)) (node (lf 1053944579064430763) (lf 14027448523) (lf 9298240007368016167084) (lf 1089608))) (node (node (node (lf 1433745) (lf 102266795671606) (lf 1433745) (lf 1433745)) (lf 9076653869361651925142) (lf 136903762026649) (lf 16846250171)) (node (node (lf 119307280490633) (lf 126458467762266) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665309) (lf 6510223393) (lf 3162395)) (node (lf 11611185315) (lf 1026932878448541828) (lf 132506789404901) (lf 3391845)) (node (lf 4228243495) (lf 5704933443) (lf 132507192058063) (lf 16643981317))) (node (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (lf 12416639157) (lf 9224371956933029675210) (lf 1024097)) (node (node (lf 6241361941) (lf 128658296356966) (lf 6241361941) (lf 6241361941)) (lf 4228341815) (lf 15504007363) (lf 3391797)) (node (lf 88859811120685952352403462) (lf 99135754527527676485861384) (lf 109412288176132714901618730) (lf 3424627)) (node (lf 16174817457) (lf 46734814781461) (lf 1007715) (lf 16107044871))))) (node (node (node (node (node (lf 548869) (lf 10200743953) (lf 548869) (lf 548869)) (lf 3959873587) (lf 12544200349672429617172) (lf 679987)) (node (node (lf 1220629) (lf 128655343566906) (lf 1220629) (lf 1220629)) (lf 136902151184567) (lf 9224371956382669815962) (lf 925793)) (node (node (lf 14832345243) (lf 136355146301546) (lf 14832345243) (lf 14832345243)) (lf 106115691405495) (lf 1876069) (lf 3359031)) (node (lf 15503646887) (lf 12175328513094859710530) (lf 9224444023324234301610) (lf 3375481))) (node (node (node (lf 172037) (lf 102264782405656) (lf 172037) (lf 172037)) (lf 93089501971846011145191444) (lf 122610110881943) (lf 16577781975)) (node (node (lf 30238247673875) (lf 14362001480) (lf 30238247673875) (lf 30238247673875)) (lf 33539064487963) (lf 139103053766861) (lf 3285391)) (node (lf 12819095707) (lf 106115557171377) (lf 1062975421309026468) (lf 3408201)) (node (lf 58827831877675) (lf 15906513101) (lf 139104127639781) (lf 139269))) (node (node (node (lf 237573) (lf 12080185396) (lf 237573) (lf 237573)) (lf 31339772698647) (lf 53332287332377) (lf 8389615675)) (node (node (lf 7896026205551489900678) (lf 138552693194836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33539064504349) (lf 122610245099727) (lf 3244303)) (node (lf 2886000675) (lf 8338874188302428700867) (lf 9076870067985174806694) (lf 3490135)) (node (lf 12684992683) (lf 14966972619) (lf 62129856929895) (lf 14630469637))) (node (node (node (lf 1695903) (lf 119858981978166) (lf 1695903) (lf 1695903)) (lf 35737953558581) (lf 52233044189267) (lf 139105067049149)) (node (node (lf 50031738740763) (lf 15301640288) (lf 50031738740763) (lf 50031738740763)) (lf 106115557138589) (lf 6778806339) (lf 3522851)) (node (lf 12148121765) (lf 56630151028807) (lf 16712016103) (lf 3424615)) (node (lf 16040468655) (lf 6107586579) (lf 1080995317645164718) (lf 10201653272)))) (node (node (node (node (lf 1204357) (lf 14228267092) (lf 1204357) (lf 1204357)) (lf 12282405043) (lf 990910679573217428) (lf 2023635)) (node (node (lf 46732801187861) (lf 12885491776) (lf 46732801187861) (lf 46732801187861)) (lf 12953526453) (lf 68725987057755) (lf 8389599329)) (node (node (lf 12684861589) (lf 138555109113976) (lf 12684861589) (lf 12684861589)) (lf 106115691372703) (lf 59930162274341) (lf 3522871)) (node (lf 15637733541) (lf 129207314800843) (lf 62129722712165) (lf 3506553))) (node (node (node (lf 1220741) (lf 117657945423896) (lf 1220741) (lf 1220741)) (lf 11363464594523139899412) (lf 9076798001593970114710) (lf 1693419987324829752)) (node (node (lf 47832447049751) (lf 15704342600) (lf 47832447049751) (lf 47832447049751)) (lf 67624193450011) (lf 1135028616763703500) (lf 3482023)) (node (lf 14966841503) (lf 869299194305052832) (lf 61029942616103) (lf 3244363)) (node (lf 10994736874783114616866) (lf 1695823) (lf 132507057823949) (lf 10201636888))) (node (node (node (lf 1417373) (lf 12080382004) (lf 1417373) (lf 1417373)) (lf 11437260579666835947558) (lf 66526963769417) (lf 8255266907)) (node (node (lf 48932092846103) (lf 126458199326806) (lf 48932092846103) (lf 48932092846103)) (lf 95509714830349899919622172) (lf 122610177917086) (lf 3277079)) (node (lf 11476967587) (lf 46734412161093) (lf 57731273498697) (lf 3440987)) (node (lf 12684992677) (lf 16040845519) (lf 7449960527) (lf 15301640197))) (node (node (node (lf 1319057) (lf 128655075131446) (lf 1319057) (lf 1319057)) (lf 66524816023607) (lf 104576584825608357357961290) (lf 139104999932092)) (node (node (lf 120409073885339) (lf 16643981408) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971885) (lf 6913024035) (lf 3211559)) (node (lf 8412526040113556504708) (lf 127008023044291) (lf 16712081641) (lf 3391851)) (node (lf 16040452263) (lf 14295916691) (lf 132507192107185) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 16107044881) (lf 1335431) (lf 1335431)) (lf 12550856883) (lf 1761367) (lf 2056371)) (node (node (lf 117110136283283) (lf 12885688384) (lf 117110136283283) (lf 117110136283283)) (lf 16711622837) (lf 53332555767885) (lf 7584096321)) (node (lf 1302559) (lf 864796144299327646) (lf 13134568224772871192612) (lf 3440955)) (node (lf 15637815461) (lf 6241755211) (lf 62129722662989) (lf 3416479))) (node (node (node (lf 188423) (lf 126454038577176) (lf 188423) (lf 188423)) (lf 103915996881045) (lf 48934106603545) (lf 136905708339384)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 94905178115550791936065562) (lf 1826911) (lf 3211529)) (node (lf 87046201075363972919820304) (lf 97322144410151951708749891) (lf 13208337187768711561254) (lf 3424597)) (node (lf 129205167022243) (lf 6375989323) (lf 139104127590605) (lf 12885426181))) (node (node (node (lf 647199) (lf 131953475846196) (lf 647199) (lf 647199)) (lf 105015642742935) (lf 136903762043093) (lf 16980599003)) (node (node (lf 88520954929301) (lf 138552827412566) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187741) (lf 6510338081) (lf 3473689)) (node (lf 55528894275619) (lf 125908377182403) (lf 62129454227529) (lf 3408225)) (node (lf 3288719403) (lf 1728595) (lf 132507192090855) (lf 15704563818))) (node (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (lf 66524279119897) (lf 104576584825607806998102042) (lf 1720442135247568958)) (node (node (lf 981871590655615122) (lf 131956697071716) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244535) (lf 15369789635) (lf 3162411)) (node (lf 10846928735012479320070) (lf 99135754527527676485877828) (lf 59930564976683) (lf 3482023)) (node (lf 12953460909) (lf 14698569923) (lf 1085498367919390896) (lf 15435874311)))) (node (node (node (node (lf 1597603) (lf 16912449553) (lf 1597603) (lf 1597603)) (lf 12550824083) (lf 12617969311018801217558) (lf 1126035161941164210)) (node (node (lf 117110136348821) (lf 131954281152576) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184537) (lf 105181121531399715726917660) (lf 3219847)) (node (lf 10805829787) (lf 4362592289) (lf 128108474179749) (lf 3408193)) (node (lf 1044931881714614408) (lf 14832738507) (lf 132507057873125) (lf 3441023))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 846776247694688404) (lf 66526426882121) (lf 2056315)) (node (node (lf 118209782210711) (lf 126458065109076) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150619963546) (lf 52232909938767) (lf 3260685)) (node (lf 725166411895472272) (lf 15235326147) (lf 9076870068535266394278) (lf 3359063)) (node (lf 1053944579064422562) (lf 14027448519) (lf 8855504637150434525356) (lf 14227767301))) (node (node (node (lf 1302663) (lf 105565330604086) (lf 1302663) (lf 1302663)) (lf 9076626847213796245654) (lf 119311374647448) (lf 16846119099)) (node (node (lf 6789122479188201341064) (lf 128657491050586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021045) (lf 106389051217826615441096736) (lf 3195163)) (node (lf 12148056227) (lf 1026937276964839556) (lf 136904835916005) (lf 3457381)) (node (lf 7449468967) (lf 5704933395) (lf 132507192058031) (lf 16644087928))) (node (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 101717107974297) (lf 8191345281055680184474) (lf 1024065)) (node (node (lf 6241624093) (lf 131956831289446) (lf 6241624093) (lf 6241624093)) (lf 4228341807) (lf 15504007331) (lf 3424565)) (node (lf 12282290339) (lf 58829979623499) (lf 138004750246123) (lf 3473779)) (node (lf 1466419) (lf 12544200349672429731908) (lf 1007699) (lf 16107233392))))) (node (node (node (node (node (lf 286739) (lf 12885426193) (lf 286739) (lf 286739)) (lf 3691405331) (lf 121510599237829) (lf 1666398938913718322)) (node (node (lf 46732801122323) (lf 131953878499386) (lf 46732801122323) (lf 46732801122323)) (lf 12416639129) (lf 1810525) (lf 925761)) (node (node (lf 10805813397) (lf 138554169589866) (lf 10805813397) (lf 10805813397)) (lf 106115691405487) (lf 59930162520101) (lf 3408183)) (node (lf 127005338427555) (lf 120410416455883) (lf 9224435015574619766954) (lf 3408249))) (node (node (node (lf 303109) (lf 105563317338136) (lf 303109) (lf 303109)) (lf 11363464596172608782372) (lf 9076798002144061571270) (lf 16577781943)) (node (node (lf 30238650343447) (lf 786504) (lf 30238650343447) (lf 30238650343447)) (lf 33539064422427) (lf 139103053766813) (lf 3326211)) (node (lf 14966579355) (lf 7121298999747529801888) (lf 1062977070777794724) (lf 3457353)) (node (lf 58827831894059) (lf 14832738501) (lf 139104127639757) (lf 1187845))) (node (node (node (lf 368645) (lf 116560312827956) (lf 368645) (lf 368645)) (lf 34638307680279) (lf 66526426865737) (lf 1007723)) (node (node (lf 1253401) (lf 119861129461846) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 122610245099679) (lf 3162391)) (node (lf 6644097059) (lf 1613893) (lf 1908841) (lf 3539287)) (node (lf 15906218155) (lf 16040714443) (lf 7584211051) (lf 14630821978))) (node (node (node (lf 1695919) (lf 12214599734) (lf 1695919) (lf 1695919)) (lf 31339772813337) (lf 51133398278171) (lf 139104127525053)) (node (node (lf 50031738707987) (lf 15435874400) (lf 50031738707987) (lf 50031738707987)) (lf 139101174472885) (lf 6778806307) (lf 3195173)) (node (lf 15369347237) (lf 56630687899719) (lf 136905372803301) (lf 3457383)) (node (lf 12819226795) (lf 14430150867) (lf 1076488969238724782) (lf 12885426183)))) (node (node (node (node (lf 1335429) (lf 14630469649) (lf 1335429) (lf 1335429)) (lf 12550840499) (lf 972894631594852500) (lf 2023603)) (node (node (lf 99516071190675) (lf 116561118134336) (lf 99516071190675) (lf 99516071190675)) (lf 106115288703129) (lf 53332555816989) (lf 8389533793)) (node (lf 14832345237) (lf 105015911309487) (lf 13134568226422340206660) (lf 3211577)) (node (lf 15637880999) (lf 129207314768067) (lf 68726792478821) (lf 3187075))) (node (node (node (lf 1351813) (lf 119856968712216) (lf 1351813) (lf 1351813)) (lf 11363464596172608667668) (lf 1777753) (lf 136905775325369)) (node (node (lf 84023517438318590189256710) (lf 16107044936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 32439015923739) (lf 995415378645057692) (lf 3514795)) (node (lf 8191210140627843104918) (lf 869299194036617376) (lf 57731273252903) (lf 3342667)) (node (lf 129204361732267) (lf 5436465227) (lf 132507057823917) (lf 12080021509))) (node (node (node (lf 1679517) (lf 125356405981236) (lf 1679517) (lf 1679517)) (lf 11437260579666835947542) (lf 53332287234073) (lf 8255266875)) (node (node (lf 84628054252200188107210772) (lf 128657222615126) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 95509714830349899516968988) (lf 122609909481630) (lf 3293463)) (node (lf 8338730055520019054755) (lf 55531042054213) (lf 66528037642343) (lf 3490139)) (node (lf 15906218149) (lf 1712209) (lf 7449960495) (lf 15435874309))) (node (node (node (lf 1450129) (lf 131953610063926) (lf 1450129) (lf 1450129)) (lf 66524279136281) (lf 104576584825608357357961242) (lf 1139548160517701820)) (node (node (lf 120409073901723) (lf 16912449632) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971869) (lf 7181459523) (lf 3227943)) (node (lf 1368103) (lf 127008023109831) (lf 1117024664621465828) (lf 3441003)) (node (lf 16040583343) (lf 14698602707) (lf 1085498367919587536) (lf 14630838362)))) (node (node (node (node (lf 1597575) (lf 16107315312) (lf 1597575) (lf 1597575)) (lf 12282388643) (lf 52232641470487) (lf 1859795)) (node (node (lf 99516339658901) (lf 125357211287616) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 68725987057749) (lf 3162371)) (node (lf 2080595991) (lf 864796144299262110) (lf 128108474425541) (lf 3178813)) (node (lf 15637880997) (lf 7315497035) (lf 62129722662957) (lf 3359103))) (node (node (node (lf 319495) (lf 128653061865496) (lf 319495) (lf 319495)) (lf 846777897163571364) (lf 53332287348809) (lf 136905708208312)) (node (node (lf 118208171548823) (lf 119860995244116) (lf 118208171548823) (lf 118208171548823)) (lf 94905178124557991190806554) (lf 53332690034775) (lf 3178765)) (node (lf 106113677910173) (lf 13356277955) (lf 135805726957799) (lf 3473749)) (node (lf 837765199746654370) (lf 7449731147) (lf 139104127590573) (lf 12885991488))) (node (node (node (lf 9961593105864873607174) (lf 136351522422836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7010591510958326464662) (lf 119311441764505) (lf 16980598971)) (node (node (lf 88520954912905) (lf 14630518874) (lf 88520954912905) (lf 88520954912905)) (lf 139101174472891) (lf 6510321745) (lf 3490073)) (node (lf 55528894341157) (lf 125908377247941) (lf 66527500738633) (lf 3514795)) (node (lf 3154468903) (lf 5839167571) (lf 132507192090831) (lf 16107044869))) (node (node (node (lf 5570224147) (lf 12482838586) (lf 5570224147) (lf 5570224147)) (lf 11511308769138242404376) (lf 122610379350219) (lf 1024121)) (node (node (lf 981886983952629915) (lf 136354743648356) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362592315) (lf 15369789603) (lf 3195179)) (node (lf 10847144907794593103878) (lf 99135164195684672269221896) (lf 109412288176133265261609034) (lf 3359091)) (node (lf 16174686381) (lf 14698569875) (lf 1085498367650955440) (lf 15436144742)))) (node (node (node (node (lf 873787397950718084) (lf 16912621692) (lf 873787397950718084) (lf 873787397950718084)) (lf 6863008549520194945170) (lf 12617996333166656798742) (lf 16712130791)) (node (node (lf 6641530511650192507012) (lf 136352327729216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711622809) (lf 121510733455565) (lf 3227907)) (node (lf 12819112095) (lf 96716463925156082222497824) (lf 1062977070778040516) (lf 3547567)) (node (lf 1044936279761125512) (lf 15906480331) (lf 139104396091627) (lf 3539327))) (node (node (node (lf 1630343) (lf 100067638165556) (lf 1630343) (lf 1630343)) (lf 846777897163456660) (lf 48934106505241) (lf 1024123)) (node (node (lf 6715326495144419672198) (lf 128657088397396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224218816401005428890) (lf 6376087639) (lf 3326221)) (node (lf 864779649745649808) (lf 13624729795) (lf 8781695141208057757862) (lf 3408215)) (node (lf 3020251173) (lf 14966989007) (lf 9298226494919463764140) (lf 14228168788))) (node (node (node (lf 1433735) (lf 12214403126) (lf 1433735) (lf 1433735)) (lf 9076653869361651826838) (lf 136354006220952) (lf 2072701)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (lf 139100906021037) (lf 1859683) (lf 3244315)) (node (lf 15369281699) (lf 1630279) (lf 15638257893) (lf 3506533)) (node (lf 7449600047) (lf 6107619411) (lf 131407411994831) (lf 16912449541))) (node (node (node (lf 12013756563) (lf 12483035194) (lf 12013756563) (lf 12013756563)) (lf 136901614297269) (lf 9224371956933029675162) (lf 991345)) (node (node (lf 10805813403) (lf 136354877866086) (lf 10805813403) (lf 10805813403)) (lf 4228341791) (lf 15772442819) (lf 3473717)) (node (lf 15503515811) (lf 58829979639883) (lf 131407546245291) (lf 3506547)) (node (lf 3691421747) (lf 12544200349672429731860) (lf 1007667) (lf 16643981319))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a943d786dd0de203a4075817502f2080432881db03ae26943ed896b0df21acc388897705620b0c3da455982e61f0406580c9049215644c387da935707ec3eb49a9853607ec0d049878c42151c4c345598ab218944d3c9a50f9d15660b789a50f9e1a0c3da83cf0f9a155c3dc43cf8a8e00a40138025004613c42a0835f0f7215643eb81fb07621ebc11586fb0d521c9433b83770fbe0f3c2d585f8934b154c3dc49a38d021f224d0c2e900a505ce3e0816f0196032408b80a3008a1e9400180010f4205cc3d880b10c521b1c36486cd0d321a7435286e30dba1bc407480eb02ea19440ed81d704961ebc100899d0fb625ac37c86b30e220ac416187b5026a267e4bb856d0d0a1f5a4cec027004a262631687870f2a1bec115424b841a09ec12e41738f82032c06481170492092c0b987db131215ac2b685650f721f343eb87cf09c2265c3e4499b880226663578738932f00a4013802307a226561bd87250d52264e3ad8512932300a401380230a261d643ad86b30d521ddc392860706f20f541af842a931f10044c6c75d0eea1cda4c5c7570e01262631089878e2e1ed44c2c29b0c69260e39289818f2a1cca4bec6210c691d9e14a86388e2f04cc3e442258c4218ca0b9c16f008a1e94013802500021e8411285fb0c5a24743c387cd0d521bec11587af0e2e1d9c2af87cf02e6015c361869d0dba25b238bc169018e1e9c3d180210f9204cc3da828d1301089606386830f8205bc01380250f6a089431287cf12fe1f3433f87d703f615a431687870d521bec11587af07630a340b4819a859f1e643cb422582de01143d280010f42089407486dd0d3a1b0c16787170f9e18b40b9878b0762015a167c7a50f421d9c4be805702e61f3a112c7b502de1e9c3d18027004a008411282cf0e2e1f3c31687870d521bec11587af051a25fc3e681691303010c0cf497f89c2247238bc02900461ee4316878b0d5a1c9c1bc835f0a82137c278891d0f990b3e02380450f4a009c01287a10ece25f43e7817300ae1b0434c86e30e2e04d431687850f0e1acc35487110df60ac4115868d059d25f601480230ac61ee43eb862d0f161ab4393837b054f0f443e442258f6a05bc02380450f4a000c3d081d7054e08943d7828d0ece015c36086c30d8a1a6434e86a10dc61bdc3778135035a05dc274891d0f9a05a44be897f0335247601480270a262474316497d8ad225f24bfc1fb12fb1a4c3eb43b18d5a1c9c1d8497b89c2144a4bcc63f0fbd25de311897292eb1e8c0108219042e007a0bdc7a500061e8402b817b0d8a1e0c3774973850a18d24b8c9650c6925be4b587ae92db03a432880ea92d708044b4c027004a08aa4b3c2850c6d2596148896384561eba394c3790d5e1ca24b0c5a50ca619aa20bc675082e181a4afc68102692576148863492b713a4303495987be12f41b5841892af10641af854109be181a1d8c3b10f7125561ec84008ecf1ee41d887270d5a1e2c3164225804e0094112862d0ece1bea1d8c02900460ec24a9c20d0c4609fc12e43b186f20ec41bd49518f321d824a7c60f0c1a1034207823902220e9c029494d869e144a4a5c4e10a2124c632683d90c0d0e761ce893092930f9c22a8428928f148c29083a90b5e014a4a2c5230a420ea41ac4941879625024a1c17f0aca15023b5c7990ed525060f78068927f0e3c0da801e927b138c2bd40ef81de191c474493b8b8a239a498c39f0cd124763ad87678f2a1e1a056c0ad0156086a280c8310116213227fc7750ecd086e0b881730363247400540ef8c7e23bc077821b036606d40d8863d10261fcc3e586490a02235c1c7838d071213fc00f806900a603c410e84a7057604b423f40ef843606d43f987cb01de13fc49849378d5a1d72499c0a9049d24ae49b873c81df086c0d981b10c7a204c3f987cb126618fc32488ef11ae03bc07880ed00d224ac49180530b0212941e6847a9267086c0da81b1126218f440987f30f96120c31f88ef1266129c02949398d521bec11449378d661cc2493c00b02ae249a499c4a5090613fe1fb83f5003d086e31e88130f9613fc10d86170c320afc499863f0c9223bc46b82e105be120c49ac4a500a524ce31e84ff0436186428082be925b0b84491421b89fe18f440987f30f9618fc32488ef11ae24b41c78501057e086c10e801e8a0318fc47782e10a0124b62c3892305c2129c15f861b090513fe40987cb125a040c31f850111de248c27f492d92661f2c3f989350436007c498863d10261f2c076892d124618fc47749358f961fcc495863d10260ae409289350b0616241cf8937003e24c4076838d00a601a40e781eb029d24de1c78930926b049440987f30f9607bc03483c709fe18fc32488ef11ae03b4491450190261f2c31f864911de235c16f838900a513fe31e87f30f96161c27f8501003e24ce07889318c92235a497c6c30d73012c34e86b88d2f1a5c005492d89fe0e3c2c3492b89fe140400f49298016249e02586970f1e1ada492c7990e09248e2d485a700a5248610782d10575244e30c860f1225247e1a788a6923b015c34d87910d85246e361805692331ddc3cc8784922f0fc41f9801e922b02e42154913830a1502488c095081d10f60ae823a84e709cc42e44398872232422688a4887310e421e88a6921f09b442e8273107d09b6134826d1085) (ReplayFast.packedGroup 6 0x11543e487bd0d0a10143eb84d709a615b41bd83770cea14b41af85c30a861f3a48bc6211227009c01289650c6d0ec61d887cc8fa710bc3754705819200a401380230ece1c14131826f0fb6188431a81350a8e15ac2b687cf0f721f343eb87c907a213844ca47938e4a1d6e3ca875a8e0b00a4012802301a61b4436986b30d521c14399824d0c0a10043de87930f47268c3ed479388aa1baa3b3c42f0dd61f6c378c4530f711bbe2d980528dd7188414d86368dc71d5c36b46db8c422522366c78f0db51b1e34387d68d871a243e446b18f221b721bcc6d30d521bec01380250c6e0a544b140c9819202a438b8378897b12f418281da897b25e431e81db082f085416b82ba875b0114000896c86f31ed43d887c90d02267c3ed431d8052008c31a8547060f1ee41bc83670d61063631182850c6a0b9c1068953031a08da15ec6830fb50ab610a825a836700a401281b2843b0de41b381850f9d06ce1eb840082e710043de40cb8c46083413f825a8193045c06f87a70f4601143d2802100021e843e080cb0c7a032417982ad0f6603a436e869d0d861b2405881730f6a18fc324864706021f7c3e287d300ae0b5c1f783ad05760af410e81b3127e01a4263848482e7180c064c0cb0c7a1f040b980c901be1e9c3d187c902661ed418e864b0c92191c3d987c50fa60c2418383ef00d213141c68484863b18f4325863f0f661f7c49082d70f5e0aec25e82150f6105ee32b8920826316dc02940cb82f60bcc3e080cb0192045c05180450052009c012802300021e8418e86210c061ed409887b101620a1420b86c904b61ebc34e81fd0c3608ac36e86fb0e0203ac35486af0e4a1ce429587bd08aa18e42158547123904c63da86210196045c09886b18f9e04d62b2898482630bcc02287a500020bec07486db0d321b8c09a87b50c4204c414d832f03f61f5c31a85470ad61ee43e684e1132d180e08b804500021e8417b82f901d202c436e87910d910c760bd8117008a1e9400087a10fb60c7430180b10d8e1a64371895e8c071f6c3da82f302620bec33f86770f661f5c3ef82d703f60cb22e9c1fb065d14be254866884971e543c9417b8f8205ec3ed81730196032408b80a3008a00043d0824b0f6202c436386c90d961a6434e86a10dc61b7436280e90a5e03aa2a7c6210512153a2e8c4550c6d156613f86368a5f1884144852f0f9e153e0c2856504ba25d41b689128a5f01143d28027004a1e8438b87b5026a12e429787af040208ac37c86b30f2e19d42e886b08a5f18843d387a30f4a00843d08953082e06040be830d122e01a41d680570ba619d43cb86b30e6214ac3de894908aa0f24215452b805200944aa44d987ce10aa125c4bd0f5e188412587cf0aca135614a8634897b009c01281ff0456093449286f884971f2409987b50536092c0fe860303fe08143d787b305a2261c11b897d02d215b43e687b9132e1f5a125c7c900520094126824b0e0a115435987bd0e621364202424b8c42009c012824d0e0a1acc37c822b0f5e1d9c4c3856b0f721f34270899082f705cc064811700021e840bd80b10d8e1a64371824a882f083413c825a849701143d2868312bd05ee09880450f4a00040bd81ff040a1ebc3d980e90db61a6437186830f6a04d414682d10d2626ac198417b8262093438286b30df21a0c3da8027004a08ac3d7828d0cee19fc3ef87d705ce05e60fd833082eb170c29e41738196032408b80a302de05cc05487b10ab205d40bd81790fb60a24311825d042a076e32587b282f31ec40bc8627134d05e62ff85fd0a8e1ec40b78045004e009400180010f42092c3d7822b0df21acc39e81db08320d7c29781790f9e1bb42a0869d09f21b743e9864f01d1076e26a87c882eb1ec40b78045000600043d081db02ea1bb434e86dd01d2105c179860f04ae0a0417b87b4882f0bcc12f8281063a1ed20bdc0a3022e03240658173015215642a387b102f61f6c14486230c6905ee05181170192032c0b980a90ab2151c3d8816f02f607f420b86270f9e153c2a587d70d9a1f3220bc1fd02de097414086830f6905ee05181170192032c0b980a90ab2151c3d8816f026205ec30786270f9e153c2a587d70f9a1a0c3da828103f6095c1d883050f5e1ecc37782c1066105ee2a387b102de045c05180450f4a009c012800300021e8412587af04561be435987110e7a1ddc3cb841702f21f3c37586ed0d321a7437186dd01d203ac1ef8957097a12dc0bd813503ae0b0c15844178a5614b420b45598f6210540b78131018e009c01285590fb60a24311895304ba097c3d781fd0c2a085417987b30de208bc37d86a90e4a25643e7864b0ddd256601480230aca244c48ec35f0e070de43dc46f18f4e008416082c705861f7c3da86370cd619b419883ab03ea014c255845c8ddf01143d28027004a000c00087a1045e1be435987110e7a0ac40eb81750dda1bbc34e86a10dba1b14075895900ad15663d8816f0ab2180c48e87cd03fa19fc3eb85690d9b1a0c3da828103f6095c1d883050f5e08043d946b18ba6015a2acc027004a15643e78627049626243d746a58d621c0a2acc7a7004226744bf87af0f9a083413d824b02d208ec3058237021a19fc3eb8569128d05ce0b780c9022e028c022800300021e843e081730a8e15643d880b10c521b24366824b0d3a)) (q (ReplayFast.packedGroup 6 0x1f0431080010f560a5c10ec4590c6d076e4a88758831b1f3c15687cc82f316cc176866a82e70d9c298400180021e8a024c28d02f1011614681fb064d000618f80a3008a02a43d88623000201243d7818d04c609c40b9418d8f6201243d785ff0c46009c012802304561bec35486d301a61f2409987b5050a076a024c62304fe18fc3ef8049043a076c3da4049804a008c3e480490d5a1b540698133031a1ed2024c727009105ce3da8029004e18d415181350a8e15ac39287cf0f9a1aa427089928003028c02280a90f620004131831f0c46087415340cb8c4618da023c7610f321c8a000c04501521ec40518001063e011c3da82850c460c7415240478e2e00a4012802301a61b4436986d50d661aa435687490e661c9c02487af008e032c16082c30fbe1ecc32b866d090e10143de84a10f921f141ef84b708dd032e1658046808b0c7c05187c1008a032c3e485ff0bfa18840148027004a008c0b984550f7a1ee420087330e721aa435786d30e02034c11581330f5e1ed414884bd0f62076e0ea81da82e717fc2fe8621004a008c0b980d302661ed448986ff0e021ab435783790e7214ac3de41738052009436986d50d521ab4399837902e501163e0831f01460114065c37b0f6a1ee43e482630c4200a401186350a8e04d42b6856b01961f3a1d6c7330d521c941d8437b8f721f2413186210052008c13587b10a9e18d43e785470ada15ac065c7d70f9a0f44156879306f501163e0831f0002028c1d684550f921ef43dc804505e6032c26d87b48197188429587330e721aa43578701097a1ec414281d5019625bc3d9452b8f4e00a4013802500421014243849709121f7c3e286550cda19a416082e705d60ba42c587af00a608bc2da84010dfe1f3430086ad0eba145226dc2f30052009c012802302660be406987b10da6032c35487af0df61ccc1158605080112f631083cf0c6a14b4148852a879f1c941e740458f9211543de87b90d121ed43108029004a008c02284bd09b6101439987390d521abc392870106f6151c31a852d050a0a443d8852b83fe1eba25ec027004a121c24b84890fbe1f1432a866d05820b9c16b87af0f6608bc10086fd05661aac38a40458052009401180d30da61aa43998405090e125c24487df0f8a195433682c105ce01121d6c7c10d861bac3da43798c4218cc2a383e708560d7c01480230e4e1c0a15ec33706e5032616e866e816316b4029400585ce19b2001c2cf0eb1000605180df0192000c00080a90f6212f43da8005057a037c25e87b5043a17fc01380250046034c36986d50d521ab437d8727045601243d74005800a00063d1831f022e000c1d686dd0d3a1b243d0800101621f0406483790c4217f42fd8029004e0094131826704d61ebc3da86d70c6a11542a3856b0f7a1ee43e684dd931e25321bcc6210bfa00a4012802301a61b4c354873308021ef422a85ff06f10ebe2178632863f1ee422787c88007000c3d142ad8052009c4bd42498b621bba10ec2630c4600a401182710f5e254c0c286350f9e151c3dc82ad06ce1ca43b440038146032400180a90f62001410e82630c460924153c7b5054e0c7635987610c6a04d42a3856d0ad61f3c3dc87d70f9a0d9c2e4830789c214c2156c54702de06142b587cf0f721f341b384e10a690a9e13182a58e46188c18e42a38a8e00a401183068493098c31186350ada1b1a123c1b30f790876011802501a61b54356872700921ebc02386d30d521bec31180270d861ed414281d50f660a9411541d5860a0ab20bdc1850a79012631180290046254c13f86350a8e08743dc4045808e1eba002c43f0f71000e4d18045022e00043d0817b048202c4364869d0dba03ac07487c10c520324051802900461f6c00182f30546032c3d78005008e098c31a81d50a8e15b422a87b90fae1f243de83d10a56260c1bd4047804e009401180d3045e0ddc369400582f61f6c00187c1085e075414286030f69000e3ed8045022e00043d0817b048202c4364869d0dba03ac07486cb0d421b1439587c1019200a40128003008e098c0ea84550f921ef424483d9080a1cc439986b30d521d243cb875500921e9400287a1097211b426e83af00ae0e142e7867483ab18a431b40cd83d601a2023c6290052009401180d30da61aa437d873312d61ebc2ac84550f921ef4244840480071f6c022811700021e840bd824101621b2434e86dd01d603a436586a10d8a1bdc3e08629019210bc0668967085e1f6c3e08629008e1e9400187a10f6a15643d7896b04020b0c37c86fb0d661aa438887970e3a0ac418f81d500ae06b4121c4c10b9a19d20bdc7c10192037c01280230f621b0c3da82490486091c15387db0de2034c36986a90df60bcc17d87b3004e009411586770f5e05ec3ef42a78f6a00a401280230c421c1406986d30daa1aa435686fb0e4e14b42a387b906f615b415387d68e0b1f4c3da46d7852218da1bbc7950df50926064802500461c1412282490ece034c36886d30daa1b5c35986a90d5a1abc3cb86fb0e661c9c3c683768a5b009c0128970879f00a40118547076315b41bd83d10fad0dde1bb87db079e18941d887ce89af154c31643b182de009c012867f0c5a08ac3eb85470a961ebc0fd83b0879f05bc3dc862d0aa6155c3e783cf0f990dde0b78029004a008c31087b9122e) (ReplayFast.packedGroup 6 0x1c4e3ca87128d7f1e6435f471f8f321d220a4c71f02911b6638f86d88e9f1d5c3a747458eae1d12303c7810c0d1c863bf86068dcb1dec30346bf8eee181a35ec77d0c0d0cd6390833482931b940a4404b8d7e012a35dc6bb00951a9e35e804a80171a9c00546a38d46002a34fc69f0015180e32b895a86f3138c3e641db89c2076a10dc54d0c0500de01b821a810301b41bc407f80fe020234ec2750d3924be32b866c8a9f15ac4c244178c4e24ba0c3c4fd030d04d630f813487a7195c20b40af806a02ba0acc02702b105de01b8176874b13f44a1404180460102038c07107490af601f82bc806300c42a74371807e0dc21b9c03f06e5027e03883d2805b00b404f40a1805a02820a0c06d0281010e01c8042827b01b409e4931807e250205fc03b017d030601d80c0818b00ec06240c38076030a1acc03106b104fe036813e831300f40c4435b80620d6a1aec03106b905b6017816c823b01b408e47c187361f02406c56b0c711efe40687bf126218244b381fb12aa23144ac895b85ae0de419849319262256614d89588ef31e543bc895a9263259c45c86811262230a4b7c29b126125b609d833092d70f341df85f6878317c41e085f892cf251446049658cae24fa3bac26712651dc63ba87708547189415149638c12261237ec7890df91db63ca876c92bf03fc19549599292230a360c3df11690de633583790cd916862d085a300a5015e360805683bf071c0dc41dd83be0774126448d891a22da4abc8c512ab19ec45c495382420cba128c1ff0152099c1288727083d253e27088ba92931a0445c469b8d36002a4a2c685117124fe16b866a926b0fbc30e411d823a03fc09e49318ada18d22ddc56b0c6916e634288c08b5f0f7c45b40b18b5e02c2281c5b900a216ea040c0810a0524be0c282589243081417d82b2923b013c02685bc862b0fa4250866d0bfe0c4e23d81d102060e74029425f862a018c189425784be183c12b417b8c4e05ea48cc4ab0952014a48bc04f00a20bc2489c4310e21206e4a280310a450e961d283d28c07138430148178ada13523efc7790c0d033601e80cc8e2f11041ec87168a4f159c29347d7840207fc42d47d387ce115420647cd869e24c428789370ef91e8600d801d0f411f1627084e311f51c9608184828da31b44392871c8d831e3c36047c186720e4a0edc53103b6143a3dec02d021a09223dcc6070e4a10623dac02d006210423d9c201044d1ec62a4850e8e6b1e2439a470d8e3e1c323d7c5c50a611e9e1a784048f4b0d9c3d1c4190a6213fc3a147a1843e18723cbc29b06611e4e1f384268f1b13c40b4855f0a451ce639c898b04511da6054826b0e3a0be4393824e8ecf0b04335476589c61442056c24f015a0932362c6c500ad1d862ad851e8ba318842e8475d841e0aea3aac5c509d214c23a0c0b906f5140e281861c8e7b022c11547338f3a1c263c487088e571e74394c7890ec91a76225808b0d3a18b2393c7450eae1c2a281c0190036140a392c73f0f2a1de2391c3d706ce0d3c20c892b07f90b2e16586fe8e3b02a420d47058e0a08a238bc34f07f91c461eb83fc8e0b0a9c37c47038c3e18d237fc3d707fd1bee2a586f18c0e246431646ef8d02206a375c67b10251b7617c824c85eb02a417a824e8dab0f6c1ee89288da7138c2c883510a1d1b4632782050c0d1b2e32a86688d8f1a2440946c38cae0ae234dc7910d3514d6497805686eb14d44094047808e0dd235bc1ff049d0e5e2bd8579072e0e0a044c08904511ace2e585328d5f1adc02546ad87ae1aae04583fe8d53155c1a7850e8d33263c28746978d321a5a350c36708311a763c6899907fd19be04582288c070d3c287898d07f917fe1f4847e8a5f17ec2e685b10a5d17ee336866b095609222e7c1850341173617589a08ab30e941d0851e830f17740c3853c87230a0412c436f873a0e42151c36f0545153e1d383588a5713642da85b70a5514d634288168a5b13642d985b10a570f3c02984db85d619b226cc6690cd60ba41e744bd8caa12e447043cf894e24d21d8c3c7077617da1d6c2e704710dee22b84d886f3042c1d586ee863f07ec194431d83da0682156c1f503450a960be825c8547176c29d424793021e1a122c1cd00a500a614b863680431f6c01082470a8e00a431186210c3e1ec43e087cf048a15ac15187cc805300043d582470052098c31b40298a8e00a4011842f08b611643de87b90f921f041d681b2848f098c00087ab054a188430f863b0f821f3c217845b048e1ef43dc87c90e620f5c1b384bb0d661cf420c42a584c618d2151c7b909c20d9c15681db0a6900863ed80210f5e00043d58027004a0a8c3e0829f054a188c30f87b10f9e07fc11586ff0e021ab4357875d0e72091c31d8547063d0a9600087ab05461f0414f8029004618d42a38637085e091c3dc83ad0f91091e217845b048d0a8e00087ab08b2188431b8001053e1eaa13fc7890e81008613f80010f560a5c36187b505460c742a382a50dae187c01087cf0f7a06cc39b86ad0eba0c7e156856b0f990a9600087ab052e0c7422d87bd0f721f24152852a863b18d431d861f08b61f3c3de87b90f920d9c1eb852b09760b2e4958418854f1e6439e42a58e661aa41e742a3885e0a5c31b80210f7a10cc3dc40218c1e1e9c010809b129e08e40e6823a84ff))) (q (q (ReplayFast.packedGroup 6 0x10741dc841a80230554101822a801f18b41238400801b1f2c3db800d0022003c3e58a0f142a00aa164c56d0c7508be1648157045d287e1b38a1d87be12dc20c4a1b87be12fc20d40cf8266033a50cc3df096e106a50bc2830172075250ac6850f95081e10383dd0e951aa61a786a90c021002320c6410ef1284e21a871c94230f6424883fe941f1a043b947d98cfe1dca0a9c2c902a6089a3d3c5650c711ce632684e90e411ab604584350e721ab2181c4490f4d00ae3ec829b0ada00aa053c303014e093a285c7210c0e1d2c4cc86a50f0e1004115850b0c591c661f4841081bf037c15d42cd859a1a9c38c4333814a0cca506c4e10f71282e3068636941319fc00f402f83020c2c12b402b805600bc5024a0782520372502c1fb0345280e22c8a01853e18da4ffc60f0c6d27f61b387548e0b0f5c21a808b0e0a1c723b4c4350ed127ee21883d70e3a24ac35547b78d121eda4fcc685003d27de27487a293eb177c3bf49f3878a120a3b2c1570ec927c604d82388b7f013c02685be93df0bb41778052848b19ac3348521022209124f6c70d0c0d27ae18a84a10cda19a416f82e10752014a4f4c3d909121aaa4f3c4350d592796127893992721c1a0efc75d057e079c0ef49e38c2a24fa4e5c9cb0a1d03be077887e93c3204c00a80130eed249e0aa892692f313e44bc49df89ce080c3a54037924a1afc127824d09d60294053803693bb048c05f477f8c2a18643bf49db802a005c01d49d98baa14f24ebc42b07920af24eac3cb0579274e1ab876093a30f64237496980f200b2371c1f90be9008e0128023004225a437187aa939f2664390466f84e219ba4e6c33706b5272e49b86bc826316d409847258ca61c924e4c6550a5508b610082c50459271e19c839b06b5271622b840c938721bc41c88df12b223424e0c3d7083126fe27086e4936726cc23d49bd8b3a147a3a0c6290e8126d624789b49377241427188f693730f2426649b785f624ca4dac0e308dd26ce093848281130804162808893630bfc17e891a8ff308143fc49af8732027a246c49709190ede05c862904b50cce1db8333036126b608b807501d526ae00a877281a3115c068495b8b9623fa068c6290172096c1bd8257042e086420583370079032e14280ca80030094011800101a11c06314895a8dc71c0437180d0845b023411649598c460fbc22c8958934f0f7404383fe934b13fc35e49a389c6214a4d0c8550b9221424cfc8530b8e21524cec6550cda19ac2db83ce930f12ec4c349978b9623a23efc6230fbd265647585c711d1144e28986ab13270f6c1ee869a9323262449184d8931f18a44ac44d98caa13624c6c8cf043a20da4c5c89b0b8e22724c4c655094e136a10ec29d0c420872277c3db09de1b924c3c3d70835260e10082c5011a08a23dac12106591e5600b801300790c4e32a866d0cd20c4c23f4725924619aa18ac655094219b433481d107d21ed418a87250b4a16d40298103021a120c20883c50f811c9632a84a10cda19a40e883e90f6a0c54392810d00a60e74241807b0f291c960e883e909421ed432a841107520d6c02983390e4925fe1a7884492f713ac27681b092f3175429d45138932125435c43fb845618041fd851292eb0f6c1ee86968d571114355497187ca1a7a48ac6291229089622a822492b70f9c22b8959817210a24a1c4ef07c61d2a4a0c457081515662ac809e8b0702e412d436f8ca616941b789190cd10dbe2db84f30ca619ac0e681c50a4a160c2c38355078e0dba49dc4f30ca61694334866b0a3e0e9c08884ae925324a445c8433114d24a621884371145200627487a48ffb0a7431d47f985f6093a3fbc3cb06e11fce38e886e8fdf0bfc17e85348fdb188c22d828b0c6d039e07389288fc3116c3f047eb8ca61f7425584a912461fa62e6866a8fcb08043a547e1853a18da3efc28b0c691f7632986690cda0bac49147d5873a0d141d483a70cd11f4639a874c8f9b192c324887c8f8f1f1c46b84bf11911f1e25c84bb118d12f625e88ec8b0b081412641af835e16123e1c40f066e10aa3ddc09d05ca08e220fc0a9083d1eb6090813c8eff16243bf81b68f5300fc01d842a8d6713a4359479985ee0bec42e4795824e03ca3c8c4e30a1d132e03184ce8993132c03284c888a31e44228844d08a620c2228c8a708a220a23c8c8ed1076113c458478f927623a23c4c40f021e102a30ec21307da18723c0c33906a61e023c1c03f007a15123c0c5810b821dfe2c081c70b111c8e21987228a5b1954296401f8fb2007a3bec7c30f051dee3db87808eef1f2c3bf47738fba1df23abc7d50ef51d4e3dd87768e371eb43b943d38fa21d5a1d2c7c70ea501ae18283d280d3187c1d240438f521c6a01cc02b007101060158042806701ac0198040802f005c0344015802a01a2009c01300d1007e3fe801e8f071fb400f47818fd2007a3bfc7f3003d1df6400801e8ef71fe400f47778fd6007a3b9c7e5003d1d5e3fb801e8ea71fbc00f471b8fc2007a02fc05f003d017602e801e807f00fc00f403d807a007a01cc039003d0186030801e807700ec00f404b8e36012a005c71b00151b3e3a986ce8d4f1dcc35346a38ee61a8a34fc7830d3d1ba63c186e88def1e4437b46e78f221b9a37ac78f0de91b963c486e4866b1e2419a474b8f2a1f7a3a4c7950e95) (ReplayFast.packedGroup 6 0x16602c892c8fbb01643ee42d980b20b62177c05905dd1ea602c87a89233016448c400d80b2003238dc0590e3504c602c81308d2b016434a466780b2199a122c05904890c4e02c83128c070164301431580b20c522fdc0590bf5136602c84d88b4301642d0436f80b20dba00ac0590029004e02c8012802f016400b452d80b214b2295c0590a5502c602c80b08a27016428944d180b213423dec0590f790f4e02c83d28493016412443d180b20f421e7c059079d08c602c8230845f0164117422b80b208aa099c0590265010602c804089470164498405380b2014a069c05901a5011e02c804686a30afc15c812506a1127e02c84a3093e014a51bc1cd02d928d602c80410331160e14385829467016438d866b039e08f24d5c059002e26aa518c6590b0128be1d483ab0821043602c8169021928b617c889c8d1f07440e7823e8b9b0164313825d0a82173429e468d820a1faa345c68f0d161a34475468f91da1a3c4844a2b80f202fa514c68511dd289e34388a0944b10dc3504a238c7e19244714a218c7e242a0dbc5870b0207a40db4a0f80b21294253871b0d29283602c82ef0cd11e9e30f87a685930a6c1644a098c3e159429e47eb82461faa4d7c26f107d1bd637a86ae87770eec4d749fd8cf621324dac34f136919ce17d86618e961e6c33a4531869e10cc1eb84e106ce1534330873f0ec61a8433985308cc31d6c4c0850f0cc20ff24eec34f13a70d9c4dac54d03b524e64208205107d1fae03e80f28ecb15342a488ae8d6b016400986b4891b123445c849111ad1d5605b842884b326943aa418183020962067c08b04e2033a056c3d708621ee4303836b06d21c340564705927224ca2e6c1291261150e0f6853f80b2173224dc1ff093512c62c98764895b150c29f4203895a013c2584027804e080a2e2c5c50fd5126e1338704867b0cf424d47c387d61f0a2d6c5ad13a503461f380d0933b19444da49438c9a250a49ac55113f91e562ee87949243192c490402f850200ba497c3c31411146628c899c8f9705343e5481f80fa27723bdc059002a004c00b877a9027061447f40cd80b203322e6c0150b99202616b892e8eeb195449a46ef8116099c11446eb81361b1e149823a82eb05bc0ba43758ace18ea0bec085047d01be0be825880b3204c02c86ee80db07fc3ba405b8196087405f405986ea016c02c86c710121bac40f806f00da0a6c197833105ae248c18c453389c214ca4c3c431130d282619f837293e7167c33449ef897610ec4998727083d1e061ef84bf0d41126e1aa87808233046420d434d89360d341fe49eb8502105a078c3f701e2197423f438f871e11ea3f5c55109d21faa0c7c261031e096a3d2c3d70f49276e078848293930cf41ad499d867a0e924c8c74b0e0e24ca2a1c60b0a8525c604d840c928f07ec2f8492d85d6034a491c6230ada0b6e144863485b3083c11b82d905b6014a48cc21109ee043611d82370a42148c08683a903a2014a400c1ef063201942f147eb887e1e923f4c3e708aa102a3eec3ab0222014a3ecc3e312e11ebe16f866a8f53195c336866905c20922378c3d9088e1bc2177c65301a60bbc33647958ac61e0e0c1853c8efb07ec2fc4773842613e430782110a5e083c3bf839f06720cfc29d878d0ac61702354c4470d5117fe1f489f30bfd1d5e0ff8a0c8ea707fc132824c8e4b0434016400d801a27aa38dc00d13dd1ad600689da826300340984695801a1c92333c00d0fd509160068244862700341894603801a2672068c00d01a117ee006899089b3003426c45cd801a1e522d0c00d0fb90dbe006836e80bf003402f405d801a017201dc00d007501860068060807b003401e403f801a00fa297c00d0f05020600680808a5b0034301452b801a2462058c00d0161144e00689c889a300342d043d3801a17ea124c00d04910f46006852e879f00342954231801a1732117c00d0a5908ae00683ce826700344a34053801a014a069c00d1245011e006892c8067022c0998011045e034c28986b50065010e11586150cda186c1158695008e0e9420883d100860f4c0868231003e00b422d87d887a7186c2d887bd06b610421e8c04704561a5430d840b074b0ea41ad4047801a08ac34a86150c1e186c30c803d007e018402185ab0b4a04c42da801f0eae0e4c333877314421df43a98047081a102c26880990a3611ec38d8541074a1ddc21d83d307be12dc2a885c51001011e006822b0c36199c3b9875314421df434a85a50eae16ac00f80430262183c30c803d007e10bc3bb83d10f5210441a3851b0a820f4c2a884e906ce011c3d747a98c2a043433644d1801a018434a85a50b6a0e4c021813104561854307861b00ba1ea4206810109061342333c6950b562822115c00d0d2a010c30a86670bf608aa34aca230eee12a4507801f00861fa434a877a94430034307861b14411fa600686150fd1288e30a8668944311543d44a15820603ca507c00d00861ddc30a852f0d121dea493c1bd03a51f2e0e181b686970d2c115432385ce0c8c08581070cda1ede30a8238883b195c18c43b9821604f21a5c28d06950d4608280f486970034021805d007a00ec02f81fb001a0b9c301832906620d2c04082490c2a041c11c434b8cd61854304825d0631091e14a82388457007c342877684070d441a589268057)) (q (ReplayFast.packedGroup 6 0x80435f43d38caa12841e989f30cd209243de81030bfe1c62137c26f0c59134600b89e0835f13442ec81ae8a3b2b5453643fb8eb60ddc1fd874a8a370a340b281988a2f0fa4205449f85e60bdc17d889f093e21c2265c87f0402213224fc23105020c7a037c21700dd11e620283fd011a1b520bec15102f911363148a1681df192c077444b889620ac22988a288872b1c2898682880f211c13488608063146c01842d385a6071c15c43f5842a29421c6c8b306ce2352147c28f14890d7600989aa86730e342eb8a30838b102c208809b08bd04862e587a281e711342218ad080b700c453186cb074e071425088a48063048436583a706ba15ac203803100361b2c56384a706720fd402d8655090a03cc03180650456007428e8517074e1a0c32a822f046217940fa8926880f15ac2b4865d15590486090856d13650c5e270817285ab07e416a81d2838b15741ae405b8d960e9c02d835d0ad6298a090cab11451016e53186cb074e101c20484a1114a048431084c7153228a4541801b00b61f0a090c6cb0942127c23b8479074e0c5c54c8a291526132c0fc89c9077e2a2426786e30242179c19681c50b0d2a4e1aa8a9e94c72a4c5318ab0950b19fc5424ad5845e1a0a549c68b14c71b2c1d389b30ad20d724d9ca930d9726cc3658a6295a709cc44588b3120223544778873118a0d9c25d8205149524d649a889a93672a7c19c83f500362b4c5368655090626cc50a8670889b228c22688b895a729b433882d70d071a0c44f868911d91a0e341868111292b4622388a6959f0f5c3504acd91ea2b2e34288e4877f0efc1e685f4945b28b44374ac19582218a2f2ca3115721792452c5611451132e03384ca806315ac01842739252229413988b495932604388437387920dca03ec07d00752b1e2b4868a958b19ec43f427b841a09ec11b4ac3919a1c7441a41ad856a0acc0ec81ac92bf040c4af4ac190be1a844354abf917a22d445c8a2511451ba63748158957b08144384abb851a08ea55cc58103d2161a55bc26904ea208a55ac165046d2ace43a82f910b5049e23d812709052abe46a89010d4222ca49cc7d71271049e09381008e571cac33a418f8c1218540c749db91160bec4394317862e15ac4ed48fb955e17242e388fa955f23f42e58902952b0a4411c4a838ace0d6a18bc31715062a545578a6c956313645524aaf84560b7c3014aad94da2aae1e78aa4955308dc11f821301410c5e4ed856b062d2a9655188eb0d0e2252551c685103f1a2444e431793b6207c0968a8308f22a8c53684cf00ce0f3c18b4aa393b62a7c40f812d150611e42628017151229b4551830b03c62a94553c9090d0a23b2552c6830cfe2272018ca83152600c2551c3cf04bd207e4ed8a83153e006c1fa8339154615ac40f84850caa1a2a551c56913b52a86087811104792a7e5418031153e12845144a9180ca2a4254fca83006212844ed856714d92a7617187c0806300c45414a77841a29da54dc2e30471276e54a8a8313b612845314a99952e2286477868911412a5e33e867b11292a5654189db152712845364a9180ce0c624edca83074e0d7240fc105024a03ca3d5c65d07ee276a1cdc42d084e116440f435987360ce41ac400180021eaa49ac891111a226449a889c951f172c33a4a838d962a0a546c7330ce9076e1b381da9517241c2e5890085270a4c11c4a898742027a139c441119109b6136887104ca227a136c26d04e52a1e10683ac950b1a044754a8394da298e2b68a28944f192c3238884820301ec08041e383c607bc2fa463f8c7e289c485463f8cf2298a240c63f0c96222a23ec47d0c261202080c10101e52a064268a7f8d0a215253ec4391162234c21b88ec94f719ec4724a7991820f5c4684a2994ca28a253bc2e314eb09e411b4a7390f60f5c43c4a718c7e191c4834a6f851e27c24adc95b120929b633b890d0d0223ba33bc6770cf623b2535c8d5097623ba534c8d1097623aa4fbc8d111fa240c53385cb13ed299e47e8367115d28a6514890a8f8b1f1447984e911e1299633c867b11d5298e33e889c92f7234c25d88ec8d2707d40e940038006143a21ac693086a20ac21d88b8886b10c421a88308d27232445a844510591a2e345890b121a1a4c477430187420d6201bc0370d7e0c044bd4a619202124446d438f8cb20fd41c747c182d20a3411f44d784ea135a12cc4e904b11c0e2b087028bff0fa42ff87c10905291602982e31489297e30c823a9037057c40d4a5d82ca08fa52dc4f10abe14f2073c0e301cd296633682eb026100b620787890059295e1b6803e8897112c223882894ab0db42a24a538502290a528c305057527ae0c282810ac617344f546b58bb6177435a46e98dd21aea527c20d04f6105a526c20d04f6290a24dc3ab00a5125e08780a0859b13f427d803a82af0ef41b840cf93f602a439e849b092e126424a80cf02ae0b32525c3d70f71292614d8329065607d40858052948f158c3be4a45812e08e2521c1850c4e0972239c49108e50b8e17282e300a503b623f847b01da0e240294a418c4211543c94a3f8c9e193443e4a3d85ce183c30482370cd600140e783ab0b7928ee33686690b621c6a3fbc53d0fee150251cc3710a890b5616a82d300a50b8617082df00a524c6336866905c204c229ac37d0a6924b6476848911c1) (q (ReplayFast.packedGroup 6 0x320d7c36f1275013602681ae8c0710cc567451b83ea146a2dac65313e516b62a5862c8b0718a42c1455d886e287a28bc4f7141d0f3e250851684db0884136439b84f22a1a064c65701910ce627885ac83a307443ee41998b5619a2060c59d067102c605880c1033217ec5524389886a29e4468883914d21fca189cac310d50c061cf85bc83db188422c8638833303040cc81ed12ee2a920f6c0c1016219540f68aab01620664189860d0c6618d432a86690cda07441f780c10b7a0c0448b829708b90c0614e845c83db02c40cc81ed045613640e581cf094a08c414d87e5128a066a0f6caa5018302c432a819903da0302130c65503db134c4f940c1816206640e687050181073632a86030b5616d433484f5045607340e48527060217e2060c0b103320e24311863504c61f7c11781790caa157424384a5094e08ac124866b058207242f883c10bce0e6c03181ef03da030413081fd0f6a12041e7868911221ab44134389816206641c484d30626183417a4389816206641c4870587de0c4c269c4a5094e08ac0fb8249096717e41e0809e871302c40bc8939045e06642598799071216d430584d2871310d411781790caa18ac2ae84a70456092433581c9039a17c41e085e703da066c13187b507120f5c366c8910d1223222aec3130c1a134e22e8632896721e443f887b14e621d4412885b09761da2240c84d0d12210a1d8c2290aba1be21c4c7c50712218442e883f104621b416186cc87131f141d88389090222442598826871321244108853071224ca240c7c500460b0c382848109a620d2382c2c3119e20b4366c55d0df219ba269c48113ca20c440287e3106e20cc327855d015a1cc437c84d313061ecc0138912876322d4423882b076222fa2dac6550b6a16ac12244b391360ec603683898c9e27b21c3c6cd01d502c6058829b1531058e39987f881630e240588a288203058c48c40b183320e1c54c83b105222574080860b088602c425983a70a3d0ec654c819912ee0ec2240c08b04ce1c121d8ca2907620e1c0cc848102be240448384e915a50ec651483870332057c5418ac5076219ec46443b183320e1c54c893912aa0f5c4fe829d0c6a182c306860903f60d6639b847b08fe0d641d8851f0ab202c42fb895f03de179a4fec67b13fa219c474883105f61904383806c836f0a7c31d415f8cb213cc2ce851f0a420d640b3815f036d161e55c87cb0b0d0bd614f863484d7081413582f494630994133882687331b54477438795320a6c1c4838711de239445c88e7119214c4453438787120e1c5314389833225f21c3c3870c4619ec47c84e109022b4a1c3c1990c6904060cc895d0522183430486210c7611fc23d845d02020b8c1c4839f07320e1c2f785f903ca179a080c51d01b20404092832a941b00740b64859958a222a3a8c4e1069e2aa239bc68d0e6e12ca346c3ab0d191cde088810b06611a361d185f88c6327f442c444385ca043c28e43f794d62aba0ccca31062a06621e7c8c90d5a20c21cdc07f00360fdc5068484833328c432a844303320f3c2b38aa483331cdc518865508861d44310856d07361a34318845900822a9411584a509b208c40fa81cf0fca06644a2c3311522047c06647518e6e1d4449c8a310886151c2b68aad01b624e4556894515952ab644388fd118223d432584e114cd2a7e47389598d12226239bc4430e6e17a45188a9f07de25641898aa50456129c2528289046207d43f28331061a04f254fc7370bd22b3439b80db0bd228c42a38945954a17a432f84630bf623ec4a2868513871f2440888a701f6232239bc751088615b446088f510aa23f427088870c960804457834f08860904518854708c623ac533841507de270c0458313090e0c0c39b89370a1e1a2454f4a67915e23ac22088d114d2299c5254aa9939e0ff254fc58b09b2227254dc87f15271a2443a49a5912e1a2447247b591721e8e344888e8ea328c422181790ea200a455240db8d0a239a014c29502f2195426c80050f461ed451e822b0052036c34741798caa05e41158a3a8b2f13a40b9c9a502e50e6e31083ef08fe11ec497839a83d707ac0c445958b9223d20edc3ab0b810316062808281f70f5c1a78433062e076c3b185970b2a03ea518ca3114512a0e33d88e694ef1d14390417d869e13740fe86bf0eb21cc44a6817d080113761a78239046e02140a884dc8d1b0fbc346842894c7239c528c67b1201291633d88e88e2319ec45340fb930203ec3884a318ada110a50bc01b017d03ee07d84008d1b109c497868c8b6b16d4252866881f703ec24e468d88f61a342424259840209624f2c0ab010e2792507c5b702c21492506c3c7072527864678933106d214642784e110a126ce146815d047d26ae1468a9a924f07d4193433989e60ce22aec64f0ab91c6645488f111762b3c46546a1910621ec43b8a730d4115be14c832e8a3b183c11c42938c1e025c1494443888614742b7412789420fa432a866d0cd20b7438d83a9073e049c38c48a5808e19b23f2c22b03ea0ca23e1c64b0fc91ed614682e7094a08ac0b281f50a3629dc11b8211031207ac19447a3851a0b9c250822b094e059455447518caa283c50646d58cf223aa24ec04b0ea21272365c107021208e22ffc671066204ec12445e585e619822ebc12d0f69079e0f382ba8abb) (ReplayFast.packedGroup 6 0x56a3c1c6470c9223723bdcab500a51b6e22a83e70c421b6a05fc45507ce1884112863707d215ac2b28295051200b405f86db93ae1b6a05fc45507ce02fc3bbc06502560af452040bf945602fc206801b09520d6a1b9c56d044900b61f38621081e00b403c801b0db60dcc2154775815210ec50c409188b60fb4048473d832218d20d8c36306ca06c239bc92d1185123624688e311de12244624727854a229c22488308e4b09a40ff85570de11bbe30f85650c691ade0ca83308697023c1a546ad87b20f5c463465985c6297402946398c2a184420b81850b9917ee1e0882c8be70b9c33542d9841e08e416c809d039e014a2f5ca85154d16762ce88c28b6b217444b8827040a06222d1c82501da21022b7c1390add0626448889b1266138c4f6414b829606220e1c1c303710f2e27e83ca8b3b22c41a788f68b1322e448f88e48aa7193c27187b889b31364455855711e1152647388b9114e180c464426d84da243c42b4523956e26bc41044eb91920c5c47243e189d60f8228cc6050565144e0fb81650345058627b81610a4113662a585531151134e0fb81a3039e17ca267c90511ee163c48640918122103a251c9c70a3216221f4c45b14010e3e00683ce824f0fa425081270cda0034392841086e317843c1435986e20e3a19fc359067e0e3a0e6c1cd109d04fe365813e88ef06142564431873a1eaa0c3c18700290b0e014813505850fde09a8028839b22ec1e181cc879705fc1a1403f871e0334251853c807b00f401f8540878f00a409a8aa4807713ec27e803a8787213c0ff8868871f15042a1853a86b30f1c1e1853a868714f41e58540861f0d9c3ab41f387ae284a0dac623036903b60ff86ee8163148c0e7851e80ff0a7c406402980520134310896f03e600a407680b1098e013431083ef061e28a426c8989043a1eb403f822b03a2072c3cb407f8caa19b4174830100fd0c3e3fc804c83e70134014862112de0d6402640f183e60c2c078403b807e00ec216421f92de28a20bcc2670e7903b60148621009a25bc514829b09b20b5c404821d045618e40fa80ec809b2a940bc8029058602c42628aa50c420b5454c804d043e15b4269421f8caa0fbc3368669122e092408184830726006c00e8343043e1dd2026c65900520b0c05884c7098a2a942da822b08ee0134184c5490ef50b564918aa483cf079c15f42c38d5a2a920f0c16d03c10a9615288a3088a20a2152c441089e20aa0f6c29f03d9098643f88b9112a20c442682c30cdd06d614485ba806711140194181842a0c3c0c0415b84ca1ada07dc0b9054903c61978329021204f2014c02911921c9c078822f0bd503c601487e481db0cc418483b88183273c35540298e4e03ec1178a6300521c9c07d822f0182255c13088e511d223bc2e5858f13ba229a014c72701f608bc53180fb0e4e08bc4ab80fb0e4e18ac01483f7045e07ec2b6829b099e1cdc31a80f1071e18343bb80ed036a056c2d182d487ef03ec0608727045e098633d843107ae23e453584e111660fdc1a7854d0e7e1e943ad81fb0ada170c130850e81f728a428980c108c6197c2ce88e711721f2440888e511d61e3c07d88a68b3b16e431580290a26030432e87c50d0a23f425d87dc8a271c9c1acc5fb1451033e0ff83d714261cfc3a383770db2033a060c727100a030439385670a2618ac014865d03f60a6c2a784cf0c1618341ac40c189e603042ce856703f620b62ac85f8900b1c9c3fcc51314510b2e1eb82ca8fe715ac14a810c82bf159c0af4727954a18ac01486ad8cba2a643d484a5094e0b84124866a8a931a2426840298052152435688ec83c3068c0cf81e10311057e27989bc8053057c2a48727005228a42b684cf016100a628985fb00511c9e4268a7f045e18c20bcc179153115260af854915491c76419886904d71c74393826a8a932a640bc848084c3162c2f8415f82be23b4356815f0d05073644b866f1065057e130815f11ce07342a48958839b298c0afc1cd0a92057a388c67b1115057e27084e9039a28a411787110ace057c522890680db1c9c03644cf853607ec4b584cf025a254a388ca7b11f1073655284e1153207344d245498a2617ec3e240718bee01c42f8426184c2239c54f8a51045e0dbe34288fc84c30dbc13087110a921f9646487e38d0a23422a4c7110a92221c342887e8a931f8c38884b508c60804514865f0a2617ec5138a670d0a152447247e38e22259a03fc48300fe2852388c22f10b208bc25a87e504e61ec410087e307ae080432287b906ce1c423f2c22f12ad1f8e3258a4b06ce22ca3d8c8c90bd719ec46a426184c22a922a4c549114e270c301834f0bd61cfc3ad87b08fbb23d43b288f5115e0d3c30187230fba1cfa3efc29f0b7509861308a9a8fbb1d6c28784870b1619a2130c36f096a08043da8a990d9a09cc130888d06ce192c525426184e60f5c100856d04c2289c3dc83670d12229a3b8c689106107362b381cc85eb15b417a43e187c20da43dc47698082068a382c7710d790dbe05888ed06de1ab63428a6d045e24222aac08d09320ffa1b7c0b10d05033e21880ce862f153418b427187b20dba019c2710065033e13380ce81f7155407d463983a21f9226bc3d70ed111ce0288a3283bf083c0ef42d580a20b52229c45309ad03b632d80ec86df190c239400d8caa))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc473409785760b4c082805281270b5c361407983fe05e2030c6cb0279017e1ad891100b9016625c88a6807f239425c88d8807b0a341738061007e00f42d380d30b5204ec0d08097051e08fc4d9820f04260174198832b03e206540c98a0700b100fe173828d03f60924024810b0bfd00f6146806100f20b9c01e820d030a2934527839b04f6035435b85cc807b0184173828d007e157c48e803d0c2a083c00283ab0cb2014c0fa83310652035c09c8a91019a146a01ec03d00be00fc2af828d00c201e417383ad046e021404781cf02ba01742de830107520eac00286130caa0d141af8a5704e61f1c542873711a60b2c46140798c3213ec27e834b075900fe030828d00f2073c0b485bd147a0eac01f8611000901e6173828d047e08dc04b8615000a0eac02981f50346035c198403f85ce0a340e78169007e16f41d5880880c30b9c01e828d0b16027410983ad046e024c03c81cf02d2034c124805314a628f41d5800510121844030803f814200fc19481f1031614f41a185e2807f047c548803e81430cc4195818b100214f204ec05f05ce0a3404e87b7000a0eac32c810b009217aa04ec2e7007a028424b810705de0274024855f12390276173828d05de001430886150f6e0434050891d0d960122030c65500be05a40a882e7051a151c0ca832905e6018404e867f11e9027622581130f0e1d6c28884e30cfe240a030c22110321f6c47b883b10e2241447088c3111222c422484e3040a050a02cc4f900260cfc4fa403d851a00f402183a9073e0eac04e805905ce08dc0ae805d09f60fac1a2840b14ae04dc03081c4826f0a3417389f10aca117a089c67f10de09bc41c4059807a010c1d483ab013a1e34146805902fe057427e814f01fe140c2bf8a090d1503fe2b181fb0335027604a83ed0821016602c803d051a01741f58137013608d4020805f0d16158c502405f8c3e15944ae4059807a0a3411c8237012a057402e80590ac61594345405d80ba017a02cc05900c3187c4ae4059807a0fac02183a9051a27c41cf84fb0756102c11c8095046e05741a28a570d160a34381845e80870a343dd82e30ef500f614686190c1e08441098059007a010c030809d06aa0ea42df8659013608cc0c1409d80c20164021861b051a1e3428181fb013a0eac208809b04661da204ec06100b2010c3c685030b7e0a3432c805301360104289406180b2010c30782130422186401e8615051a0f44030878d123a02742de8659039e026c07f409d8756027207fc0ff0b7901861468355075224742de8659039e026c0c1405f80c2017c009409d8c2a001202cc5650ac617aa021c04304660844307809d01a6026c04a84f9051a00f40c180590225060e1d4811380a603fe02082ac80b3183c27c83710c3601441cf8773068a14e4020819e808713e407f8113026e183c1b88043145e016209bc28d047226ac0e883a90821044e306861b07da0fac55d815d00790166146868f153a26ac2e085d50ee5010e07f828d0d1e13e432985a501a601642d3852b075a08fc28e89b305b2186c10980430f96104419b84a30a82177c0c58543026e044c092832681ff0a34347818301fe076c06980590b4e14ac1cd823f02260b640ca8327024a0c620edc1830abe158c146868f09f2076c2e084730752177c2be85370822004c30e861b07d62aec0ae805c8307157c2b1828d0d1e13e403385e103060e2c0ed85c10752104430683eb07ce28e21c5c68f09f201642d3852b075a147430d8545139a104207fc5630aca157c209828d0026177c239865301a6016419183ad01fe26cc3ae821300860e2c3bf44738abe158c146868f09f2076c2e0877307522aec208815d0c1a0fb41f5852e88270a3434781370272034c32c81db07520a4e209841107ce117a0d0c04f0e360a4a056c627030a158c056414b8ada116c4918041029606821dbc5dd0bb6004a056c4f913b1008e3e685af0f321f5c31584350f8e03dc36687b5076e1e94518802308e61f9c4038899112a1384056447389ae1dc21dbc7c70b5e158430f870304c616d4402889509ae219a1bcc87b040a218a0c3c6090c261d5205bc27d076d02d630882a30c12184c3c98429016a02dc0c38a5686bb209444b418991220f7c0c441438c2a18f41ec837909ba0d3c35e86e50b22164c1608aa9126e1c541588493129a050c37443518532174a090c4bf02410c2627985a50ca619a428f8245874e091207bc8cb112e1c7444040c580ca03dc06241c7869e20a203dc2dd0cae19b403d81c703bf1284161407b85ba195c335866d0756083c00c83090d2a014c0ef807b08e5071e16e86570cd619b41d5820f06a2071c0298309821e091a01cc6530be5005e3268778802b138437d401386ba134400a8013002e27e4184853f002e00540098039076b15b44d4435d86ba1a042684271881e0e9c3e9414b8296068a039c60f0c160a3408640098c860024039827113a20ed41c2482d8d12224a412c4e3113516d640287991526192c344885d112216d4102897906be27ba402c8310d12209a356c4e3139d0ae617982b90f3116be2d786ad11691e663cc8ab28ff322cc1a788f88fbb0d3c34c45af8d5a16ba3d6c67d11251eae43384b910c91dde3bb8a2a8f4b219c344885c8f1f213444a878f10cd1e5e516889d10aa056c437478f85f2) (ReplayFast.packedGroup 6 0x4294879912721b9430387210d7a1c54352870d133224dc3d28261021e093c12682b3056201d408b814503ae05dc37686f30d621b9c36789ad015e1e8c0bf89e9037e0562000c799127200a430387210db21a943868999000209843d187a5049e00d40c988451052202c019888c83271c844cc834f07fa272c244854d11b505fe28a87b312fd030e0628249021619b417587a912461e6412f859f144e18cc217863504c60bd451d89390212040c3de85b103220f4c1b981410f8e132430b83eb07da0174061812f03761f140c9817f033d06ee1e5835882ff1b94303872102b61e74386874502de27840bf80dd0625067e420887b1102220c43f887d10ee12dc187419390d6219c431885f06ce12ec3dc414188220e944e487a0821f216c2d188788217042c0628249021e16cc295822b0322167c0e8819f006e07ec49181410c66205c17a842f0045050649180370f32064c2d781910c1e187c12387c512721b940a041a19346213a0cfc62112de1884319842f102e18d406285b30a5608ac2cf848702861e0c2438037051224e401f410b818a16cc295822b0322167c243810b0c6a18cc217881705ea00dc144896f1272064c0118143007f064401f8113097223a445c858909c60f6455440238b5e008c0d04193947e221432888dc82bb1ed41ec811282170314124810f03a2183c123810b0bee170c06285b30a5608ac310859f0c46187c2d787c703221f1401b8a27127209cc37287210f3a1d1433a8ac105f61a82085c0c50b6614ac11586210b5e06442cf861f0f8a188c3078249021e042c0e885b1013e019c1238037144e24e454881bb0dca0cb415c81418f3a04fe31087c70c3e19d408885cb153d044644d868911d1037617d8a8e818b067c30f860f038e19a43358111038a01441ce868d09520e8c2f781e5039217cc03d82950c7610bc062813f0282019406c85e70b0e08ea062c6230be6188430f860f0c1a2a7c03d8669094a1f343e385f30f32170c33a879d095216bc0c880c506f226fc46540c584fe1cd414a807b0be619a425484a50b5e1f1c1ce866b0222121c20d841901460d7c3ea80c5010a1bfc3da40c583ca08ec2c3815d0326179c02e80dd018907260fd8111006e0bc20e2c6690cd604440e2419f8cd219ac088819e838f19a433581110c16067e0cf81c580a60724259419f8c6a0444028868d09520c9401b881705e106462b385ab033e071430586110c6a19a433581110392014c1d381910a4d07162d585670a3e07141228668838b067c2b385ab0a42182439e419f8b56159c0cf85fa83432084421884b1082212441f84bf04d5067e2d585670c2219a434684b281e3018c07840978756074404b418b838e20aa0c1c08f0d8d00e62cf803882af13c43b041298422084c02e40bb8aca07b2059c1850ac6105c52181290b9a1ad416684fd095a02ec05981570082134c0b6819e82ff007427e87f682f3083c15f415b840a27b42c241538cf6235a0a7c3f307e2017204cc099022210320a3c45b0ff904ee457871711e9027636f86e10d3e054c3534037813a0b0c101807b0cae121c01b813b124615b40a185af028e056c46b884d10ce23240ff814f053e1bbc45388e70a921c8c39f88e5002e0c24474415b828e0b0c24382030cae01ec04e80370276050c491815b090e0b0c101807b0d122244421885d13f6209a0adc1470586121c101865700f6027401b813b028616bc2b68923053e1bbc139868911222234421889310ba22643c081ff0e461cfc00b88970612226a0a3c09d0f69050e3da856d0c4218cc217863504c60294491815b0fe21f2440888d7112a1924426886710620f640ff82f902861cc416789250e3e1afc33a878f0dba029c236814703ba0cca0adc6891086224c42e882703fe0f644f486490e621cec35f86a501da0b04335859f0b560d720a7c84d119220c44f3892b142504ee04e8aa4806f0b0c01b88b9097222da09bc8df10de23f448181ff0e7102963108a0280f306742f6853c8077185c30c8083007500de16182030f8e04ec310809d00f6195c243811307b212e426184c10c921fc43e48811112a213409b87ab05f209940ff81430e621cec49286bf0d0e1a940ad875309be23ac0b782f50ada20c4020807901da02940a882c1006e067433588e70bda28220a1c3ff07fa022c2c487df106104ee310842f14021c9a09bc09d05a9044e449868911ad0276161820305360b5c4b283ab095e042c19881fb013a043646b80a18d0a237a04ec2c3040601ec3df813512ca0eac16b8a4905e60c1414d84af02160cc40fd809d0b160f6405088eb0c92213443385c903fe043433a879d0f361b9400b84e111d22584472410d87b20a6c24387c70c42087445387270b76086c47240a189721efc05082c3090e080c03d813512ca0eac16b8a4905e60c1414d84af02160cc40fd809d02261e741ec8649021a19d434284e1134221bc0ff80c082271cd44f48a7e81430b0c101896507560b5c14d84af02160cc40fd80a10d0a20e2050c7bf0586121c101813512ca0eac16b8a4905e60c1414d84af02160cc40fd809d043a09cc3e380a10f3a1f8c0698723021b192433a859512c223ea069c685115d02861ec807b04fe2b0405080d3108a180c42440d387b207fc32486e481431384274871912c226342ae88ac813b)) (q (ReplayFast.packedGroup 6 0x438840c58d0a221a05dc1550176277a004c3d90c8611bc236800901d201541c240bb8bfa180430283fa816f0a0431c40b18c9e096204dc4e90241026632380dc812b000424f4091842e03ea047c20d016d01fe10b807e80bb025402e4083811e017203fc21900b9006e00d80f48033006407a407391c623bc25b88d480bf003441c405b854a1c9c45c403194c222f200fc2e7007a19aa006c083001a007c217845911a200c4457802911be23ac25b88c111fa122439188f506ce28743a283d90ad6153c03981b5145221540d781368063207c475401f836e020c006802911be007c46083d9115e23f42a38a010c4223442198781097e27dc39f8981154a168447584870ad604ea00fc01f0c760a7431f401f8c7e020c00688c1121622bc47e821d11a214c4048400d954a116c14e8637053a116c31d862111a21824006805f068e22bc04188fd003e237c02d80310b1623d428181170b86274a00fc62111a2007c42a800d00be1fb443781ff010623f41ef807f09c202462b588f480ff151c45788fd0c422344304860b144205cc2e188fb0ad602ea006c29d00be1fb4437801f10aa07fc22d88af010623f410e8667001a18ec46880a1120623ec46f854707be165a03bc65700ed017e3f6886f003e215422d88af010623f402f840b0f1201fc47a80a5145223441b383cf11d629a446f843707be19243ab407f88b615ac03f860b0162126c28f405f853e116c505401f88b6026c02f8091081e186c1f580c5003d024602f829708b627fc04d829708b61bac4f880c502ca017419d83530132014a02fc45b0032006c10983ed0122060c4b88169074e017a05dc9c70175045e02d833d074902ee19e83a50b01011e32b80bb05be011c2958668817719b4255869480d323040348839022e022c22285470aca15ac47e8029115e23d427088df069e19244f483d9154a266434c803f0b16221c4b28a2880d3230408488df07b21224324862108b201fc47a822102761cc44cc80bb11fa138435f803f03fa07fc443886f0b0601a448a898f062226e208bc97d05362a8a089c99711cd04462b6829b059207ec0a5806700e1043e418826710cd042e014861f078e25bc07b8a98821303dc514410386620ca408f83b88187030c1fb40f7818600a403ac13500e9031614a843c81870c5432a809c814318f43c18a71144e02760ef82c3071e19b422d82e10862049a041c29f0ddd01de03b852b0b6e1eba034c069029e186c310828b01f501a607b80a10106239c14d80688107053c1f883e7018a0284475809d11721c9c4268831011603bc07b83d51452020c45c858911ca100427087310d321afc2c58965099502861f380c50b720fbc06280a1018a29fc07b84890c920f9c15283f1029e0f5414d8083018626640348a290d0a22bc47a88fd09c2086c01f858b12ca221a034c14f00d210843d340838ad6020a07bcaa5018b000454c862112dd030e15286ab07fa062c419409d8a8e15443b288a9010713dc40d407993d20f644e740778cae24c203ac0011549018e1bf8534809b2a9433389030d0a23a2000c56d000100fe1008720806b1f44236403381020cc2010c8db07b222f2000c191000218f430486550cae194c31a863304c610bc010845508b6258c49188170f4a1e6449c87c7007e00cc4138189112500ce366893902221a24418887f006600d201fc8cb01ee0f7c46c40338d9a0f7c08940218002182417a80010c12205c00086530cae19540c886090c6610bc31e8963124624e44d28021105620bc41b883103160f642718489155100860ae89a5090224e401088951136223c44986ad13d1008649c80210d7e00ca01dc937129900d64db80a90e0e1c2c3a5874509c6286c46c402380ca018c2f3402189c60442000c0c50b3e042c3d48001144e28ec4918939032216cc33687bd0042187c3e28621005216bc372879d04920bac3cc813e8043187c306840d082218bc22d8041074a00740f0400192460314085866d0f7a28ec3d485b1032200041ea814100020f540628249021619b417587a91246167c5138633085e28ec49c81030b620134010803f08ca044a010c07502161ea451d80c5049219b4175892305ea18d413187990002167c2d8810307aa01343d281910c6610bc0118a2712721ef416080f90c56050c03c824f049a028c010816f006a19d404185c3007614f201ac077006a1e9449c879d0f361bf43898261021e24843d18489092a045c1ed88931096203c04e407585ea0644319842f02161ea406282490cda0bac4918a3b0b3e16c4081800107aa013401180410c6a098c3cc87a5144e24e43de82c101f216cc31584b5084610940a1807500f2093c01a802100ee020c3ce879b0dfa1c4c130810f12421e8c244849511ba224c425880f022e13bc04ec09d01d5020e33a81110b961ed41ec88da80f324e4383837704c21e8c244882c80eb01a40b680750c3213ec041805c80eb01e429d816f0b862a34126404d809a120c23f83c5072613ec3d040338df21a241304001818a0924085866d05d61ea4491879904be167c5138633085e18d413182f5147624e40848103058203e42c581910186117420a87a50002137c3e282a30f2a004c01986f9124a093c12680a302de04bc2118540806706840e684e3113620dc33788be800324e430386a5039a) (ReplayFast.packedGroup 6 0x14004809700f600a431081230c3e22cc477890107be288c3e3843706ce1d5c47c829b06ea28a2004c005001202ac08782c91451043e22d867b106102ae03d8123015202ac004809707be07fc002862100521f1c30f8a290cf6043c20d873f0c820444474410f8cf610fc45340ab8c3e2a0a004c07b012e048c01480051446188430f8a8312520f7c0ff87c707c219ec4aa8549114e1cfc3a5864109da002204bc029012d01ee014807b012f235c002867b11c501ee03d800514520a441ef8029000a288c31087c70c46187c304860f012e19ec48088b3144a1d0c13f84ff0f3a02ac18b867511f20bcc4ed856705a21d7431d8a950656036408e40ab8c3e001404b867b1516187c00289010c420e34014860f0c1604443f98072812f001431080290f8e048c30f860f0c1623bc47388a7012e1d0c27f80ab022604443f9848d12aa1c8c47240dd836a067a055c61f11ce1884307860b0fe613aa04bc8a711ce04a42a48121106101ee31880058246000400281ff040a0314010c07b150100160008029000a028432488df012e199c0104097800200a4002864911be1f340108037101100863438892800b056400086210052188c01080050b5e025c036810f00da0f7c34288d6812f02ac333800101b900160008021000a01a433386210c46187c09887210e8a025c0068388826300a40008021000a01a4048861f012e000432f88fd09c205aa04bc5c901b502462b581ae8043048c17982fb012e0312002c62100521f1c091861f0cc219d43ce873504fe04c404881f31192231c01089e9000a2122098c61f02621f14333894f117904c631080290f8e187c55f80ab81561824254852b046216dc335410f8d0a2322055c60914b219a2048c3f90002017c3ce827f0c4200a43e3861f0d0a1522002c609052217cc00284430261008608788cc80170bcc0484009886626040d98749097e12440108a11069a02ac046800b03761cbc370800883171a1c0c541d1835a042a0b5c8f5000223e202bc057021502463958532805303dc0148a9880c705ac0488062836302440b581b0819f05ac06741cf82d612720e6c16b012211e2073c09102d6039a0e5c0910fb1009e048816b004d07260488992838f02444ba41c5812205ac4d841bf82d602443f7400b8122002a0ddc0910d4506de048869a836b024434f41ad81221a5a0d1c09102d6246a0cfc09102d61b1202bc16b0122015a0cdc16b0d4d012e0b5804a832305ac35d414b82d61ae2085c16b0d5d00a630f802901ee042c5144147912a12ec448410b8ada0b24085829b03f6051c0a580410639048e3118123030f21cc000886f0d0a219a088c11105920a6c0fd85d90295048e311812282d305643414133957a2222080c12d030d035e19c855b046212cc33881f90a5502460c8819f0ffd020e3148287012101160b4828d03f615a408081a30336020c3e0827b03d6010406b804481070a342b4816903f6068c08082e5026613d452f80830081067e34087f083231fc434287fb000219ec40141438322050c0c9c59f0ca619ac2ea859f09f2194c2c0839d0461064600088f70ad20c220a1c0010b3e194c458866b00020b5c44485e9045e062c328866711860f64329859f0be6215c100834f11fe1384476892d08822aa2055c9a70156050a0c5c8df00022382038c071077a17da039c273091a235403988c50ff204fa0c4c4b7087609420b6c89512de23aa0b5c16d103205ac40e8001102a1a14408409785ae18243078809012e19aa00dc3c90035060e2ab862c82ff05a40b9c20d05ce29d20b6c681102100664af801882a7022c0934021804219da087c4e1119500c614d880c8043008433e8377058e299433d889502da1ecc2b68923028e043a010ca9707ee00841258645058e197c24681530cc619ec4aa8a650fe21f241ec817f11ca13c4018402182a600844aa83d90cf61f0c26f8a6500630f6424888e504960b1c32286630b160ddc4c085670a3e14841a3815107fa1ecc21782630c7500861258645058e197c0b987cf117a1fd446d80310042198c0bfc58f0b32166c0b5871306ee191416382010f86277c272850701ce06b411686f482e7191410084e10e96054c1ec895482db0544164856d053607ec22d876882d719ec408416589ce082435f415d8cb62294334415982b22a92097c3e708aa1884520842b025604ba0acc0011531050614882e706520cc408f8323027904de2248136827f2704564873e826f022c3ee406982ba04fc03488d114ca242c07b8141097e0f7c02f815910de02a420d87470e1a23ec09b861f09aa04d43cb4069827e23ec30f8137132a0594034899f12ba2a8a0b2c1370449057647d861f026e0eba0acc8fb0c3e04dc16d41438e620a9c50d413f827e04d447d414191be171c46e413f8d0e262a036c05f11be23ac468885510de01b43ba413b8a5607440e58102826f159447d412986ce10fc20f405d8a560bb4255852b026205ac02e823d0c3204a41aa852480bb14ac0b584ab02621024292851700b904be5158a1706b6103a093c4e1069e266c01f41238cf6219a090c56d028d045e2b184768217044408540fb8be20f042f3407d8746027a00dc30b061a004a00cc01b0246006200dc07d0246006a07ac65307a103a62b1894680bb13d402e40dd852228f2062c87f018a))) (q (q (ReplayFast.packedGroup 6 0x118c101410d88f604320b6c4a7021905ae252810c82c7131c086415f898a04320aec3ef0219056632a810c8283197408640198c9a006205ac28d03b502ce1ef814080ff01fc059409b88ae02d2043c3df01350146028815e804b0094043414f89121c5a041c2870105051e2038074822f0edc08b40838172020c0a7814682a711f408641478c52061452182570c3201fc1b68a5503c210b209fc4850219045e2b181850c4e045c52d817b0682186405940018002256a09dc00103ad01ee000807a826b00041364133800225ea097c001052504a60008132824700044dd412180021672084c001099d03de00085ea81d7000453e40db8002204a069c00108a1032e00084bc818f000447640c580021f6a061c001113d02fe00089048163000443840a580022422050c0011219027600088b0812f000446940918002118203ac0011185017e0008856809b000441d4047800223fa018c00111ed00b60ce82990081005e1d28410801b000453640058c9211d2000c0750002239c0f9836e800300340f9805f000a056400087e10d0a20c2006c00d002e05640f983df01410036006801783e605640168001052217443f2400d818e005c062800d05f6061c0ee800502b200b4097895c801b02fc21f8529001a03ac0f98159000202fc514804d01860504086400d83e6000405f80470976289413f8a29009a1e74547400183e600040ac802d052202fc0238005001a0774061895d0dae0b9c10e85af0a8e10bc4b38565006205f427080da806300c4048400182b2025c000809181a62392000c02d000a0564048809d03162574061810d07b202fc2a382e700b60a44023817d09c202943428159000204d447e40a582b204d4473409192ce00040ae406d858201a2016c075005901a608186708063025c0ac402d82b200144b78109006219ec0c58001012200b44608685006100b601881f1002e0314034818705f600b401880010d0a01b2034c10d006212e40168159000a01a4000866712e6151c34288d107be0482034c1f1006100b60ac8455019602940188187021a12e422a802d0db6028c0f88017018a0bec0ac8047000a0004333863700d2098c0b186748063024405888b908aa05640cf80cb08aa0564002802d025210240188122816304340588091017e056400288b911ce232447487e107be0d9c418843f013603ae47380bf02b20c6c002855102d902c604881591172199c0ee4091821a02fc0ac8047002e03141fc809d07b2062c00080eb11d6213447384cb0aa203dc13988c906ce02c447480910b422394243875081ef02fc07588e7002e21340ac83f9021a0f6402380c5000a087402d8501024e153c47240eb821a056400280eb0a9e034a075c0bf088202740c5800107b2011c00b80c50d0a23f402f815310a9034e04e868502d502fe45381f10002034a050c10d018628a202ac05501d5011e00b864b018900de1b383df0f7100a607380218052122c23840198af204fc2bb40178032061c01081ff035601d405f804701420b0c2d7810d006e226c44c8a97002e062c3b18001126900de050803710120772050c0050142070c0c540a18142116c0d580bf00ea011c00080f7021a051c14d8809027625920a3c891028e226c44c889d104e22341ef85c4814300640c3802103fe06ac03a80bf008e028404e818b01ee04340d78891028e226c44c889509d2069414f81eb104d070e10f8a96804307cc010414d829a070a06cc0d900c100860108a2883570c6c0ac4189831206aa0f5c43b03d502fe0fa80bf031600140f6896f152d07b60fa80bf03da062a0fac09d031600dc404815883e700040ee41eb815207ba091c45507ce07ac091840e80eb027403a818a82bb25540c5404783ba011c01b815c808f011c0ee41f18cf6062a0f7c3df14ee106a0f6c67b073107ae22a8270803302740c5801902b10796062888883a30e041be81d083a707dc0e941b5836a0e0a086c8d7021a1a0447041e183de04b41e6801283bf07ec146832883bb02740c541db83f60ca40248947023e0eda0c3c09d030d015e0d3805683af230c1ec801683ab0a644b641c591f600044ad8681022506ee429808b106d06d60da872c832b21140458828813b19ec36a8195152d006632b809d05ae00620dbc1b7038a19d20d9c3d9026d06be14d81a5800a18da0c5c18b1451067e00283e8819b0f2412e812d01990656002896e831700144b788a083131bdc0d14087810e02340e841738cbe2a6433b8005063619e433d816c80e307ec2b180710a750066002828503aa0c1400c83f482531fa409487d2821b18ac086889302e606242b6869111bd0436002896f02190626002818912de1eb20c4c65f000a261431f41738316238a0afc2310d25035e2d580d682830d9c04d413f834e06940314131835206b2097c173032a0502094c7770db5048e4e6812e8243017c457844f13ed04461f389c4821f06a407340ab85ce00f400f86710c2a12a40214097800a153a03dc90510a609a4436400b84ba096c0b7800a80e72674031402988ea11c40e5848f032100261c3810a800b001454c80050c421ec40148005144618843e381230c3e01ec0ff80970012240447780ab00e620f41c68041031205bc1da8a2880e710bc477845b091a23141c68685027e292c039890b068e13a40af89068157) (ReplayFast.packedGroup 6 0x26099809d012e03ac01b400581ee0014004858b005e05a2016c1fb005a03fa017c1fb0062157c27885fa801305a42c58005006200fc0288009004302540064009817e011c274800100ea191c06383d90972122409d86610e7e03dc0068169008a07ec2b4800900be03ec0f280c105f601340588021005d0146028800c80a707640c44051800a00c403b805302d20014018858b00a2184407b867104620d5c2b4851e80a301440b4405382d20014018858b0a560ba40b080f680a30f4407b404b87ce2502014c16d005100fe0b48005006200fc05881ff00be012c028805d0019014601f80b100a204a2025c03f016204a4025805183fe017c2c580c90019012e01f81290096195c0bd8140809700fc05881ff00be162c0b98065014100fe00680050062162c4b281e5040205fc02f40058b161414084800503ca195c49f8168805305ac029402382f2079c0a640098cae191c06384b907b2122433086e505e605a43a689e305ae037c4e8400785ae03a452386710bb601f2002c5050212162c00280c709720022002c58b017e16442c9850502120294002802900ce001c02f802302d100d60b1815f0025001e00385c30b1602d2004c09502d1001e04680070c8e164c2c884e3018a00fc01a805100e60f741ed80090cea05543ce879b0dfa1c4c3b6822d056e012c0cd872f0dc201541cb40738c8e018e271866080a3138c06380c500a100d63238593018e03142c582fd05fe027c1ec84890106013403989e900c600d2039c48907b201cc3a6899c813f0bdc04a80c2807f0fe432384e3018e031404b827307ae154c372803f0cc21dbc4cc893d0aaa0ecc0df408d8b26138c06380c50b1615cc04682f70186014404ac1590cd619a40b58230811b06a42b980070c8e164c2c884e3001101ce04687350dfa100c286822c80130fe406380c50cc219d41eb81c70f3a025c08587350dfa1264116850d039a020c02d40078a52191c2c9859109c603142c580b105f601cc02f80070012069c2b986610cea0f741eb81c9038e1e743cd86c90dda042c37e87090e260b1449080ed01c205dc05782528013001c02f80b105f6191c27180c502d2002404a867480131e743cd84ef0e26081c0d682b1058a042a003c05f01620bec32384e3018a001c0d48155013e0f6400480b581d205a2004c5c3076e19d408a879d0f361bf4389822d00120ada04fc2fb0cc205a404ac5c301d101ce2c984e30c8e031c2c580950ae201cc372874d00ca0564244846c80e70f640394095818e0314028807382b20192033c58b017e16442c9850502120294002802909c6031c0628047000201440ac806700ca02c432384e301321e6c10387130f3a1ca437e82fb0cc21e7c2c98591018a017c03981c702160b1411689210562142407081a7060e06c404e407389c606a40aa81710291019e2828109018a02fc06384e30b2600142c58591014a00a4000805102b2191c032805f02d2019c039866080cf0c6c12080c5018e138c2c980510c8e16442c583db00ce00940e481c70e1e042c24c80730cea1e7439a86fd045a260c2868277088a1012033c1a90c8e01cc33a879b0e26019a039c159012a05ac334406782b21d9c15840658be605a2028c64707b2122437286610e9a0bf417f807308d900a615080bf0c8e138c06286050252080402f8029000205a417382790be619c40658159090e059c3cd867505e60c7a010c0a301720082014c1690402017c011c2e7016900864c38096800b1414052810902d2162c05f8005004201d4338852b03f212a42b184b2804301d41e8865703ca056406586090c2a184416082e700be00842e18070804308042c9859109c6031403282fb13d602c2002c5050212029403a816907a2195c0f281590196182430a80bf0c8e164c2c884e3018e03142c580470002039c01182c105ce017c10080510162019417982fd05fe008401f86e50e9e1dbc4ce80630af60aac00240218c8e164c2c884e3018a02742a680210ec614cc0b7839080431d243b6802108d6119c01440218e921c4c15a857503520082032c6470cea19843cd83e30e260acc08782b080a3191c04c82fb0f361984071871312860f9408581310561008e00080bf0ce214ac254805100ca008c04f86e280a319c429581f909560f4432b81e502b2032c30a864709c60144033814b03160a04034418b94de1c04141805f012e0ca410083df0bc9052e20e832d06520a6409e40518ce214ac2548051002504ae094867280a307e4259809f0bea078c18f81e9032e0142073c5050212029403a816907a205642c580e70ce214ac0fc83bf0bae05f2073c5050212029403a816907a2056400080470cae079406580bf0c8e031c062858b058202740a5817d0256008c0968947031e02c404c82fb0f3a1e6c07180e6829707ec1df40298af611b40d483e30051038e3a48713133a038c28c40e78eda1d2438986470b26138c0738605041608240e8857b055e0012073c5910b2606440a584e305620acc2ba81a70352039407381cb03460d241b0833482cf19343a48167070211b20b3c7490e96274410480e6814b02fc052858d006105862b481f702c217c40c5816703a5062e0f481bc830f025c05881e502460f7c0ad40cd8c12185430980b9122a03344c7418584020ec205ac563016905f623184cc82f7)) (q (ReplayFast.packedGroup 6 0x20c443380a7003100060b480f700260f4432b81fb000200fc22b8299003608c4198831f0272033403e400182d203dc00983d10cce003c0238001004a0a04065800500621f1430486150c7a0f9c0fd809d0a9a002c05e800300d20cc418f81030b6609240838255002e283451a40038c7a05a41758665027a25a4197812f05e60d1c0018674804b013402f865703ca080406580bf004202c401680990e66029a009c03b129205a407b8013007e00ec079800f006a00942268a27012a00be26c802e804b136407981c50cbe008431687870f1613fc01386810eb606341bb89810042239442688e711d203bc453858910ce0c1c25886d3017607fc1b18025039a01ec114403b801e00d40098005017e031c0238075006205a407b803f013a04842a687910ebe26640a78094806b03dc0078013007605a40a18035129100ee0b4803f012900d626c80f30c92009c226802f8d0223941ec884d11ce229c265887f09c2049c37886bd044600ea013c6490d02239442688e7114e219c27087248027024402d800f01ee0104009802f006a009c4a4403582ba05640b48629050201ac07880350852109c497810d027e05b43f5402780ce020c00784d9004218b43c3875b13021f140b480f7012a162c0138087010a191c103402f8f8a0314018805f013a01d40908005017e013402380010a9a1e4409b8647011626d43ac875f07ba0f6c1b289510ed6266435985790aee0c0c0a283950369004e020800f008a004c314806b005d01163e2803100be027403a8005009a011c2a681b2808305a407b859f012a003c07b81690286167c0fd8013050201a416b802f9292019c1ec864909b2016c047808d0d0221fc4538501024d004e4a484d900b600843168787130219241ec80130e960f0c03c884d029e2112009c851011e1384046400f82d203dc0fd86250ac6003c1e886110f2a0a8c03880130b860454017809b025a15ba017c56302d20f4405b865702b218f4037802d0033008449c8083012600bc033805d0d02034c3e4887f00aa20c417d862d0f0e1e143ad83770e261db43a582cf096202241218675003211a42c88057056d00be2718092805b00840ac86570c7a031402f8005017e048c058804d0196079417d86750f3a1e6c37e876d01120062007c02d129200b40b480f703f6158c020802100de003c01f8045000e03a41dd89390b860edc017856f05e6289c04183d90126138c3a586610f0e018c02c40938d0223a2007c0f302d207ec2b1804100de003c014c02902d1003e00780838d022392007c3d9001e019c03cc649004201741ec81ff0e4a0654285402d82d203dc0fd856300820084037803100be01d40908005017e048c05881ff0c8e01e401f8045000e03a41dd81e5076e0bec01683d9005d01e60b480f700de02fc32381fb0ac6010405881ff018e01d402680790053056404a85b3049200a426d400f8342138c4568557069e003a020c281010601042e7402d8ac61af40ad893702de14540a8802c80df064c0b4406b82d20a0416b830500d608540c0806f0126047449381b8811b239445d808d1065023e47388bd106a0236244869c810f23cc45681bb0d510216434883f1046217c04586a880f703f40e7407787b21b02039c7050af1008e51d82dd041e01cc1248aa1020a008a039c65705ba19aa028c54b0b96192425f808706d60da402885ad04c6002c0518a1b03de09fc104820b0f3a06da028c6490f0e1e143b6874b059e059433a82fd05fe0142032c08f04fa0332013c58b0492144428780f9004d018e223818280ab23942ab88a680a3082c154893d07020dfc06e404f82360462007c837037609d40074037816204ac0f2401b818e03dc1e886110c2a1a0401b801b13d6011a00dc3d102b21a0425480370506006c32b81e5009e092433882e700be080407a80bf0c7a13a4004403781ea1a0405f800507a2195c0f280c50952013c1248671058205640588037008e000404640378952013c124867105ce00841e8861301ea02fc32b81e500be0b040ac80d7024600dc0258411012e02141ef8184806f013c12483a1148d006e38080d100361d02017c13903f617e42598351074604b40928152804301940178021026900be039802f026a00dc03280f702e602840a1807b00a2193402a805f03fe018c004804680c701cc0178133026a00dc03280f702e602840a1807b00a2193404b83df00aa017c0ff80e9000e170c33981e480a302840a181fb024613a42b4804702ae01141e08a88805f01cc09a80f7005e050c006402f826a019407b8077005e001c006402f826a00dc03280f700ee03a4028805500e6079417d8135006e019407b8077018e158c03d864703f6017c0ff80e90bf212cc1a885c3076e0eec1d083a3025a04940258153028e00bc25c83d900c501de03b817301ee04d403980a103ca07ec032803704c6027c1988329027201f204fc073018e04d4050807b008e00040028055018a01941608095011b0bec2748647097202643cd87130eda038c49080e5003101f61908a91063219c403e81e280ef01cc07b813503f6098c0b9852d014101ce02a826900cf1a044264065826a00dc07b800d007f07ec01f403780aa148c01b805e80bb1a04433405590ce1a04058405182720eda022c1fb0efa00fe2d882490462075201bc2670099) (q (ReplayFast.packedGroup 5 0x15a43be81fb001500060018001000e000c00780830c9200241ef809309c61a04002886701ee004442681ff0042000c00084390e961e1c02a862c802305a40fd82e7051a01240ef83230a5a047c124807c8013000c00880f700de0022008c16901ee03d40378039000a000c0008439001e01dc00880270f7d0046324802112720054041400f805203da002c0f7001e000c0028008801f05a414081fb0ac602dc00b40058006000421c800f01ee00a404980050a8e004434080b31191001600780f7002605a4140800303f6000400b85290c2a1824002401782d2005c11885b10d1a19a200bc03302d1003e07b801302d2167c0078094802705a414082d7060a0c7a007c6490006000407b8439015a05a401c800f0d0200bc45c40118d02229a007c16901ee03d41e886110c2a27ac0ac8609050207ec296800300020014004c68111cd001621c8005000f1a0446440058f8a024c04183df0d021f24028887e800705a407b81430062048c0048011001e011c0588001012e01d41eb80f702d2050c05f80c5018e04cc13980030b8603a401f803d009a017c36880ce80070004099800f008e025c03a83d701ee05a40a180bf0c8e001401b86570046000c01f8006801f000404b807501ee003c0b44011801201d407b8169006207ec1408011008e036c2b180ff016e007c03f8117003a0c3451b8328802305a4000809701ee003e0a180bf000a172c007400981ee05a40a180bf0c8e048c000809707a21844304865702b207941ef84bf002202c409482fb0012011c2b180ab004200dc0ba8186801314a4004401182d203dc1e8865703ca1854308814302460a044f5801100be0804004401182d20f4430a81fb05ce29bc02185b100d1002607b81690286011c0008159017e191c004400f93ba0272001c0b100be00843238097009a02a40ff8075086a022c1eb874b0c0e2644039873f0d4a013c17d802b002208a40e08052800305a407b81fb000600042d585690efa002e2d583c1096615641d186110331000e0b481fb05ce0a340ef80490a5a0c8c08f8081049218543db806101b2019403e400181ee003c009800102d20f440fd803f08ae0a6400180cd02d20f4422b80030202056432b8609152205f403e879306620af4332804a800705a41e8860906520cbc1188665009604441d080d50bea27541bd4001800205a407b801307a2195c333800f000605a4140868109b205a40fd88e5109a239c47488a71062132c22982750f0e1e2c3ad837709fe1acc0b78a3502a2252c113858b00d9000e000816901ee004c1e881590cae18f4333800f0d02136401080d30c5a1e1449289390226) (ReplayFast.packedGroup 0 0x1a05a407b80010b56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h58 h59 h63 h64 h84 h100 h112 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3974,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1223 57),(R Z2141 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z412 65),Z4083,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u84 Z1406 84),Z2326,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u70 Z664 70),Z4156,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u63 Z1552 63),(R u121 Z2532 121),Z3569⟩,⟨(R u84 Z929 84),Z1869,Z2747,Z3841⟩⟩,⟨⟨⟨Z35,Z4016,Z35,Z35⟩,Z1269,Z2198,(R u121 Z3028 121)⟩,⟨⟨Z469,Z4100,Z469,Z469⟩,Z1428,Z2361,Z3322⟩,⟨(R u71 Z721 71),Z1616,(R Z2589 u122 122),Z3625⟩,⟨(R u84 Z1002 84),(R u70 Z1944 70),Z2782,Z3895⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4049,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1322,Z2234,(R u57 Z3110 57)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,Z1481,(R u63 Z2396 63),Z3382⟩,⟨(R Z791 u112 112),(R u65 Z1682 65),Z2644,Z3719⟩,⟨(R u6 Z1065 6),(R u71 Z1994 71),Z2805,Z3919⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4066,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1374,(R (R Z2275 u100 100) u112 112),(R u64 Z3172 64)⟩,⟨⟨Z583,Z4137,Z583,Z583⟩,Z1517,(R u57 Z2490 57),Z3446⟩,⟨Z878,Z1747,Z2678,Z3784⟩,⟨(R u71 Z1142 71),(R u57 Z2078 57),Z2845,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3990,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1234 57),Z2161,(R u121 Z2935 121)⟩,⟨⟨Z433,Z4087,Z433,Z433⟩,(R u84 Z1410 84),Z2330,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u70 Z673 70),Z4162,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1563,Z2554,Z3575⟩,⟨Z950,Z1886,Z2752,Z3861⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4020 u100 100),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1292 u58 58),Z2219,(R u121 Z3041 121)⟩,⟨⟨Z484,(R Z4106 u100 100),Z484,Z484⟩,Z1439,Z2372,Z3331⟩,⟨(R u71 Z729 71),(R Z1635 u128 128),Z2594,Z3658⟩,⟨Z1022,(R u70 Z1950 70),Z2788,Z3902⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4053,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1336,Z2238,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z533,(R Z4124 u112 112),Z533,Z533⟩,Z1492,(R (R Z2429 u112 112) u127 127),Z3424⟩,⟨Z814,Z1696,Z2648,Z3733⟩,⟨(R u70 Z1097 70),(R u71 Z2002 71),(R u63 Z2811 63),(R Z3923 u112 112)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4070,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1379,Z2289,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z601 u5 5),(R Z4142 u112 112),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1522,(R u57 Z2499 57),Z3491⟩,⟨(R u84 Z886 84),Z1760,(R u84 Z2686 84),Z3791⟩,⟨(R u71 Z1152 71),(R u121 Z2096 121),Z2859,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3999 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1251 121),(R Z2168 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z451,Z4092,Z451,Z451⟩,Z1414,Z2335,(R u64 Z3279 64)⟩,⟨(R u70 Z679 70),Z1572,(R Z2563 u58 58),Z3589⟩,⟨(R u84 Z988 84),(R Z1900 u69 69),Z2759,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4024 u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1301,Z2224,Z3098⟩,⟨⟨Z500,(R Z4110 u100 100),Z500,Z500⟩,Z1450,(R Z2378 u112 112),Z3339⟩,⟨Z739,(R Z1639 u128 128),(R Z2615 u59 59),Z3707⟩,⟨Z1039,(R u7 Z1965 7),Z2793,Z3909⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4057,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1346 u59 59),Z2242,(R u57 Z3124 57)⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,Z1508,(R Z2434 u127 127),Z3432⟩,⟨Z845,Z1710,Z2653,Z3749⟩,⟨(R u70 Z1103 70),Z2028,(R u63 Z2823 63),Z3928⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4074,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1387,Z2300,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z625,Z4147,Z625,Z625⟩,Z1528,(R u121 Z2516 121),Z3503⟩,⟨Z913,(R Z1794 u100 100),Z2703,Z3806⟩,⟨(R u84 Z1194 84),(R u121 Z2104 121),(R Z2907 u128 128),(R Z3963 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1258 121),(R Z2191 u59 59),(R u121 Z2943 121)⟩,⟨⟨Z460,Z4096,Z460,Z460⟩,(R u84 Z1418 84),Z2342,Z3318⟩,⟨(R u7 Z703 7),(R Z1586 u127 127),Z2573,Z3602⟩,⟨(R u84 Z998 84),(R u70 Z1935 70),Z2770,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4028,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1318 u122 122),Z2229,(R Z3102 u122 122)⟩,⟨⟨Z510,(R Z4115 u112 112),Z510,Z510⟩,Z1476,(R u63 Z2385 63),Z3373⟩,⟨Z771,(R u65 Z1673 65),Z2639,Z3713⟩,⟨(R Z1053 u69 69),(R u7 Z1976 7),Z2800,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4061,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1370,Z2259,(R u121 Z3148 121)⟩,⟨⟨Z566,Z4133,Z566,Z566⟩,Z1512,(R u64 Z2451 64),Z3439⟩,⟨(R Z866 u20 20),(R Z1741 u100 100),Z2664,Z3775⟩,⟨(R u7 Z1124 7),(R u57 Z2070 57),Z2836,Z3932⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4079,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1402,Z2305,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z633,Z4151,Z633,Z633⟩,(R u63 Z1541 63),(R u121 Z2525 121),Z3563⟩,⟨(R Z922 u20 20),Z1823,Z2722,Z3835⟩,⟨Z1204,Z2117,(R Z2911 u128 128),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3975,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 Z1225 57),(R Z2142 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z417,Z4084,Z417,Z417⟩,Z1407,Z2327,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u70 Z667 70),Z4158,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u63 Z1553 63),Z2537,Z3570⟩,⟨(R u84 Z931 84),(R Z1874 u5 5),Z2748,Z3854⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4017,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1283,Z2201,(R u121 Z3029 121)⟩,⟨⟨Z474,(R Z4102 u100 100),Z474,Z474⟩,Z1431,Z2362,Z3323⟩,⟨(R u71 Z723 71),Z1619,(R Z2591 u122 122),Z3652⟩,⟨(R u84 Z1003 84),(R u70 Z1946 70),Z2783,Z3896⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4050,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1328,Z2235,(R u57 Z3111 57)⟩,⟨⟨Z524,Z4120,Z524,Z524⟩,Z1482,(R u63 Z2398 63),Z3384⟩,⟨(R u1 Z798 1),(R u65 Z1685 65),Z2645,Z3721⟩,⟨(R u70 Z1089 70),(R u71 Z1997 71),Z2806,Z3920⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4067,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1375,Z2276,(R Z3183 u58 58)⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,Z1518,(R u57 Z2493 57),Z3469⟩,⟨Z880,Z1749,(R u84 Z2680 84),Z3786⟩,⟨(R u71 Z1144 71),(R u57 Z2081 57),(R Z2856 u127 127),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3991 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1235 57),(R Z2164 u122 122),(R u121 Z2936 121)⟩,⟨⟨Z437,Z4088,Z437,Z437⟩,Z1411,Z2331,(R u64 Z3275 64)⟩,⟨⟨(R u70 Z674 70),Z4163,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1565,Z2557,Z3578⟩,⟨(R u84 Z978 84),Z1890,Z2753,Z3862⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4021,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1293 u58 58),Z2220,Z3052⟩,⟨⟨Z490,(R Z4107 u100 100),Z490,Z490⟩,Z1442,Z2374,Z3333⟩,⟨(R u71 Z730 71),(R Z1636 u128 128),Z2598,Z3663⟩,⟨(R Z1025 u5 5),(R u70 Z1951 70),Z2790,Z3903⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4054,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1339,Z2239,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z534,Z4125,Z534,Z534⟩,Z1494,(R (R Z2431 u112 112) u127 127),Z3425⟩,⟨(R u65 Z821 65),Z1701,Z2649,Z3735⟩,⟨(R u70 Z1099 70),(R u71 Z2003 71),(R u63 Z2817 63),(R Z3924 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4071,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1381,Z2294,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z602 u5 5),(R Z4143 u112 112),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1523,(R u57 Z2502 57),Z3498⟩,⟨Z889,Z1763,(R u84 Z2688 84),Z3801⟩,⟨(R u71 Z1153 71),(R u121 Z2098 121),(R u64 Z2861 64),(R Z3956 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4000 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1252 121),(R Z2169 u122 122),(R u121 Z2940 121)⟩,⟨⟨Z453,Z4093,Z453,Z453⟩,(R u84 Z1415 84),Z2336,(R u64 Z3281 64)⟩,⟨Z682,(R Z1582 u127 127),(R Z2565 u58 58),Z3591⟩,⟨(R u84 Z989 84),(R Z1901 u69 69),Z2760,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4025,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1303,Z2225,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z503,(R Z4111 u100 100),Z503,Z503⟩,Z1451,(R Z2381 u112 112),Z3341⟩,⟨Z758,(R u1 Z1659 1),(R Z2616 u59 59),Z3708⟩,⟨Z1045,(R u7 Z1971 7),Z2794,Z3911⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4058,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1348 u59 59),Z2243,(R u121 Z3136 121)⟩,⟨⟨Z553,Z4129,Z553,Z553⟩,Z1509,(R u64 Z2438 64),Z3433⟩,⟨Z850,Z1724,Z2655,Z3756⟩,⟨Z1105,(R (R Z2059 u100 100) u112 112),(R u63 Z2824 63),Z3929⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4075,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1388,Z2301,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R Z627 u69 69),Z4148,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1534,(R u121 Z2519 121),Z3505⟩,⟨Z916,(R Z1795 u100 100),Z2704,Z3823⟩,⟨Z1198,(R u121 Z2106 121),Z2908,(R Z3964 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1260 121),(R Z2193 u59 59),(R u121 Z2944 121)⟩,⟨⟨Z463,Z4097,Z463,Z463⟩,(R u84 Z1419 84),Z2346,Z3319⟩,⟨(R u7 Z706 7),Z1587,Z2579,Z3613⟩,⟨(R u84 Z999 84),(R u70 Z1938 70),Z2771,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4029,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1319 u122 122),Z2230,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z516,Z4116,Z516,Z516⟩,Z1477,(R u63 Z2388 63),Z3375⟩,⟨Z777,(R u65 Z1675 65),Z2641,Z3715⟩,⟨(R Z1054 u69 69),(R u71 Z1988 71),Z2801,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4063,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1371,Z2265,(R u121 Z3149 121)⟩,⟨⟨Z568,Z4134,Z568,Z568⟩,Z1513,(R u64 Z2455 64),Z3441⟩,⟨(R u84 Z872 84),(R Z1742 u100 100),Z2674,Z3776⟩,⟨(R u7 Z1127 7),(R u57 Z2072 57),Z2838,Z3933⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4080,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u84 Z1403 84),Z2323,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u6 Z651 6),Z4153,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u63 Z1547 63),(R u121 Z2528 121),Z3564⟩,⟨Z924,Z1825,Z2726,Z3837⟩,⟨(R u84 Z1207 84),Z2126,(R u57 Z2923 57),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3979,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1229 57),(R Z2143 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z421,Z4085,Z421,Z421⟩,Z1408,Z2328,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u70 Z668 70),Z4159,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1561,Z2541,Z3572⟩,⟨(R u84 Z933 84),(R Z1875 u5 5),Z2750,Z3858⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4018,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1290,Z2203,(R u121 Z3039 121)⟩,⟨⟨Z477,(R Z4103 u100 100),Z477,Z477⟩,Z1434,Z2363,Z3324⟩,⟨(R u71 Z726 71),Z1624,(R Z2592 u122 122),Z3653⟩,⟨Z1013,(R u70 Z1947 70),Z2784,Z3899⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4051 u100 100),(R u6 Z258 6),(R u6 Z258 6)⟩,Z1330,Z2236,(R u57 Z3112 57)⟩,⟨⟨Z525,Z4121,Z525,Z525⟩,Z1487,Z2419,Z3385⟩,⟨(R u1 Z804 1),Z1687,Z2646,Z3722⟩,⟨(R u70 Z1091 70),(R u71 Z1999 71),Z2807,Z3921⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4068,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1376,Z2277,Z3194⟩,⟨⟨Z596,(R Z4140 u112 112),Z596,Z596⟩,Z1519,(R u57 Z2496 57),Z3486⟩,⟨(R u84 Z882 84),Z1752,(R u84 Z2682 84),Z3787⟩,⟨(R u71 Z1146 71),(R u57 Z2083 57),(R Z2857 u127 127),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1246 121),(R Z2166 u122 122),(R u121 Z2937 121)⟩,⟨⟨Z440,(R Z4090 u100 100),Z440,Z440⟩,(R u84 Z1412 84),Z2332,(R u64 Z3276 64)⟩,⟨⟨(R u70 Z676 70),Z4165,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1566,Z2560,Z3579⟩,⟨(R u84 Z981 84),Z1892,Z2754,Z3863⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4022,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1294 u58 58),Z2222,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z493,(R Z4108 u100 100),Z493,Z493⟩,Z1444,(R Z2376 u112 112),Z3335⟩,⟨(R u71 Z732 71),(R Z1637 u128 128),Z2601,Z3665⟩,⟨(R Z1027 u5 5),Z1958,Z2791,Z3904⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4055 u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1344 u59 59),Z2240,(R u57 Z3122 57)⟩,⟨⟨Z537,Z4126,Z537,Z537⟩,Z1505,(R (R Z2432 u112 112) u127 127),Z3427⟩,⟨(R u65 Z824 65),Z1704,Z2650,Z3737⟩,⟨(R u70 Z1100 70),(R u71 Z2004 71),(R u63 Z2820 63),Z3925⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4072,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1382,Z2297,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z616,(R Z4144 u112 112),Z616,Z616⟩,Z1525,(R u57 Z2503 57),Z3500⟩,⟨Z896,Z1786,(R u84 Z2691 84),Z3803⟩,⟨(R u71 Z1155 71),(R u121 Z2100 121),Z2889,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1255 121),Z2170,(R u121 Z2941 121)⟩,⟨⟨Z457,(R Z4094 u112 112),Z457,Z457⟩,(R u84 Z1416 84),Z2340,(R u64 Z3284 64)⟩,⟨Z686,(R Z1583 u127 127),(R Z2566 u58 58),Z3593⟩,⟨(R u84 Z990 84),(R u6 Z1914 6),Z2765,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4026,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1312,Z2227,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z504,Z4113,Z504,Z504⟩,Z1453,Z2382,Z3352⟩,⟨Z763,Z1661,(R Z2618 u59 59),Z3710⟩,⟨Z1048,(R u7 Z1973 7),Z2796,Z3913⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4059,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1365,Z2252,(R u121 Z3137 121)⟩,⟨⟨Z554,Z4130,Z554,Z554⟩,Z1510,(R u64 Z2445 64),Z3436⟩,⟨Z854,Z1727,Z2659,Z3759⟩,⟨(R u7 Z1113 7),Z2064,Z2833,Z3930⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4077,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1391,Z2302,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R Z628 u69 69),Z4149,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1535,(R u121 Z2522 121),Z3517⟩,⟨(R Z919 u20 20),Z1820,Z2710,Z3830⟩,⟨(R u84 Z1200 84),(R u121 Z2107 121),(R Z2909 u128 128),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4011,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1261 121),(R Z2194 u59 59),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z466,Z4098,Z466,Z466⟩,Z1420,Z2353,Z3320⟩,⟨(R u71 Z714 71),(R u64 Z1597 64),Z2583,Z3615⟩,⟨(R u84 Z1000 84),(R u70 Z1940 70),Z2780,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4030,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1320 u122 122),Z2231,Z3105⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,Z1478,Z2393,Z3376⟩,⟨(R Z787 u112 112),(R u65 Z1676 65),Z2642,Z3716⟩,⟨(R Z1056 u69 69),(R u71 Z1991 71),Z2802,Z3917⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4064,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1372,(R (R Z2271 u100 100) u112 112),(R u121 Z3150 121)⟩,⟨⟨Z574,Z4135,Z574,Z574⟩,Z1514,Z2457,Z3443⟩,⟨(R u84 Z873 84),(R Z1745 u100 100),Z2675,Z3780⟩,⟨(R u7 Z1129 7),(R u57 Z2074 57),Z2839,Z3934⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4081,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1404,Z2324,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u6 Z653 6),Z4154,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u63 Z1549 63),(R u121 Z2529 121),Z3566⟩,⟨(R u84 Z926 84),Z1860,Z2728,Z3839⟩,⟨Z1216,(R Z2138 u58 58),(R u57 Z2924 57),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3989,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1232 57),Z2154,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z431,Z4086,Z431,Z431⟩,(R u84 Z1409 84),Z2329,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u70 Z670 70),Z4160,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1562,Z2548,Z3574⟩,⟨Z937,Z1880,Z2751,Z3859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4019,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1291 u58 58),Z2217,(R u121 Z3040 121)⟩,⟨⟨Z480,(R (R Z4105 u100 100) u112 112),Z480,Z480⟩,Z1436,Z2365,Z3327⟩,⟨(R u71 Z727 71),Z1634,(R Z2593 u122 122),Z3656⟩,⟨Z1019,(R u70 Z1949 70),Z2787,Z3900⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4052,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1334,Z2237,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z527,Z4123,Z527,Z527⟩,Z1488,Z2421,Z3422⟩,⟨(R u1 Z808 1),Z1693,Z2647,Z3724⟩,⟨(R u70 Z1093 70),(R u71 Z2000 71),(R u63 Z2808 63),Z3922⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4069 u112 112),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1378,Z2283,Z3204⟩,⟨⟨Z599,(R Z4141 u112 112),Z599,Z599⟩,Z1520,(R u57 Z2497 57),Z3489⟩,⟨(R u84 Z884 84),Z1754,Z2684,Z3789⟩,⟨(R u71 Z1150 71),(R u121 Z2093 121),(R Z2858 u127 127),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1249 121),(R Z2167 u122 122),(R u121 Z2938 121)⟩,⟨⟨Z450,Z4091,Z450,Z450⟩,Z1413,Z2333,(R u64 Z3278 64)⟩,⟨(R u70 Z677 70),Z1571,(R Z2562 u58 58),Z3582⟩,⟨(R u84 Z986 84),Z1895,Z2758,Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4023,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1295 u58 58),Z2223,Z3088⟩,⟨⟨Z496,(R Z4109 u100 100),Z496,Z496⟩,Z1445,(R Z2377 u112 112),Z3337⟩,⟨Z735,(R Z1638 u128 128),Z2604,Z3670⟩,⟨Z1034,(R u7 Z1962 7),Z2792,Z3907⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4056,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1345 u59 59),Z2241,(R u57 Z3123 57)⟩,⟨⟨Z550,Z4127,Z550,Z550⟩,Z1507,(R (R Z2433 u112 112) u127 127),Z3428⟩,⟨Z840,Z1707,Z2652,Z3739⟩,⟨(R u70 Z1102 70),Z2011,(R u63 Z2821 63),Z3927⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4073,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1385,Z2299,(R Z3209 u122 122)⟩,⟨⟨Z622,(R Z4145 u112 112),Z622,Z622⟩,Z1526,(R u57 Z2505 57),Z3501⟩,⟨Z898,Z1789,(R Z2694 u100 100),Z3805⟩,⟨(R u71 Z1156 71),(R u121 Z2102 121),(R Z2906 u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1257 121),Z2183,(R u121 Z2942 121)⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,Z1417,Z2341,Z3317⟩,⟨(R u7 Z697 7),(R Z1584 u127 127),Z2570,Z3598⟩,⟨(R u84 Z992 84),(R u6 Z1915 6),Z2766,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4027,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1317 u122 122),Z2228,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z507,Z4114,Z507,Z507⟩,Z1454,Z2383,Z3372⟩,⟨Z768,(R u65 Z1670 65),Z2625,Z3712⟩,⟨(R Z1051 u69 69),(R u7 Z1974 7),Z2797,Z3914⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4060,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1369,Z2253,(R u121 Z3138 121)⟩,⟨⟨Z564,(R Z4132 u112 112),Z564,Z564⟩,Z1511,(R u64 Z2449 64),Z3437⟩,⟨Z863,Z1736,Z2661,Z3763⟩,⟨(R u7 Z1122 7),(R u57 Z2067 57),Z2835,Z3931⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z4078 u100 100),(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1400 u20 20),Z2304,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z630 u69 69),Z4150,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u63 Z1538 63),(R u121 Z2523 121),Z3519⟩,⟨(R Z921 u20 20),Z1821,Z2721,Z3833⟩,⟨(R u84 Z1202 84),(R u121 Z2109 121),(R Z2910 u128 128),Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1263,(R Z2195 u59 59),(R u121 Z3027 121)⟩,⟨⟨Z468,Z4099,Z468,Z468⟩,(R u84 Z1421 84),Z2360,Z3321⟩,⟨(R u71 Z720 71),Z1608,(R Z2588 u122 122),Z3620⟩,⟨(R u84 Z1001 84),(R u70 Z1941 70),Z2781,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1321 u122 122),Z2232,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z521,Z4118,Z521,Z521⟩,Z1479,(R u63 Z2394 63),Z3380⟩,⟨(R Z789 u112 112),(R u65 Z1679 65),Z2643,Z3718⟩,⟨(R u6 Z1063 6),(R u71 Z1993 71),Z2804,Z3918⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4065 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1373,(R (R Z2274 u100 100) u112 112),Z3158⟩,⟨⟨Z580,Z4136,Z580,Z580⟩,Z1516,Z2488,Z3445⟩,⟨(R u84 Z875 84),Z1746,(R u84 Z2677 84),Z3782⟩,⟨(R u7 Z1130 7),(R u57 Z2076 57),Z2844,Z3935⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z4082 u112 112),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1405,Z2325,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u70 Z661 70),Z4155,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u63 Z1550 63),(R u121 Z2531 121),Z3568⟩,⟨(R u84 Z928 84),Z1866,Z2730,Z3840⟩,⟨(R u57 Z1220 57),(R Z2140 u58 58),(R u57 Z2925 57),Z3973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
