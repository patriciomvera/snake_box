import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (lf 286739) (lf 4228309023) (lf 131407411765419) (lf 1187894)) (node (lf 270353) (lf 1663051) (lf 206716307046488) (lf 819254)) (node (lf 10805829787) (lf 1810629) (lf 3227943) (lf 139653681234026)) (node (lf 4228259887) (lf 122610245099679) (lf 3219847) (lf 4228259887))) (node (node (lf 172037) (lf 13624713411) (lf 132507057873101) (lf 1187960)) (node (lf 10268876947) (lf 7315497029) (lf 8389500989) (lf 12483264570)) (node (lf 1008894837821472912) (lf 53332287348809) (lf 3375425) (lf 1008894837821472912)) (node (lf 91882494582086001678942224) (lf 141302345490653) (lf 13422862408) (lf 91882494582086001678942224))) (node (node (lf 79791760605864921497911300) (lf 56630687883331) (lf 132507192090855) (lf 426024)) (node (lf 84628054252200188107210760) (lf 7449862223) (lf 3162371) (lf 131955757547606)) (node (lf 88859811084653856798556166) (lf 122610379350219) (lf 3277151) (lf 88859811084653856798556166)) (node (lf 8120639543) (lf 131407143297191) (lf 17046741118) (lf 8120639543))) (node (node (lf 918828892453732484) (lf 48933703852101) (lf 1974385) (lf 13422362676)) (node (lf 120409073868947) (lf 53331750395977) (lf 3293453) (lf 15033368672)) (node (lf 102816082649251) (lf 14832853197) (lf 3285391) (lf 102816082649251)) (node (lf 12550750362) (lf 66528037642341) (lf 15436144742) (lf 12550750362)))) (node (node (node (lf 1204357) (lf 140200551866527) (lf 129758144315562) (lf 14362001425)) (node (lf 1319057) (lf 129206375243971) (lf 1693419987324829752) (lf 983094)) (node (lf 12819095707) (lf 120960776175764) (lf 3178801) (lf 1015928)) (node (lf 11879702699) (lf 140202699579551) (lf 3383707) (lf 11879702699))) (node (node (lf 1220741) (lf 55530236715075) (lf 131957301805228) (lf 17046839422)) (node (lf 1237015) (lf 14832738507) (lf 141304358887647) (lf 123158724870216)) (node (lf 11409866915) (lf 66526426882073) (lf 3490115) (lf 11409866915)) (node (lf 1387141674337476644) (lf 9445746397716005126304) (lf 15033475168) (lf 1387141674337476644))) (node (node (lf 368657) (lf 127007083520195) (lf 140203907735783) (lf 14362001448)) (node (lf 972865490711134356) (lf 14966989007) (lf 3227907) (lf 123159932829786)) (node (lf 26940786663461) (lf 122060556427466) (lf 3514795) (lf 26940786663461)) (node (lf 3825639449) (lf 127558852591782) (lf 1105960) (lf 3825639449))) (node (node (lf 9961593105864873607174) (lf 119311039013063) (lf 13577312605488510992432) (lf 819252)) (node (lf 6241394717) (lf 123709085573321) (lf 3244303) (lf 15704342628)) (node (lf 837765199746654370) (lf 1826911) (lf 3441009) (lf 837765199746654370)) (node (lf 68723570860085) (lf 66528037642313) (lf 983047) (lf 68723570860085)))) (node (node (node (lf 1335431) (lf 4228358177) (lf 68726792478821) (lf 819217)) (node (lf 10403094675) (lf 129207314800843) (lf 1024059) (lf 117660227125306)) (node (lf 14966841503) (lf 1540279456911376406) (lf 3473717) (lf 14966841503)) (node (lf 16040452267) (lf 1843297) (lf 1089553) (lf 16040452267))) (node (node (lf 188423) (lf 13490495683) (lf 69826572574823) (lf 102264782405656)) (node (lf 118207768879251) (lf 15906480325) (lf 140754603065566) (lf 13422755912)) (node (lf 55528894308389) (lf 14564384969) (lf 3457353) (lf 55528894308389)) (node (lf 1396149973103861782) (lf 1603340847951945764) (lf 15436128358) (lf 1396149973103861782))) (node (node (lf 1286289) (lf 127008023044291) (lf 140203773485287) (lf 15435874344)) (node (lf 102815008792731) (lf 16040714443) (lf 3482023) (lf 131956025983066)) (node (lf 89464347826477860678582308) (lf 1810525) (lf 3457381) (lf 89464347826477860678582308)) (node (lf 3825541145) (lf 66527500755045) (lf 12483354682) (lf 3825541145))) (node (node (lf 1302663) (lf 128107668906181) (lf 141303419347177) (lf 983092)) (node (lf 14832345243) (lf 132506252353741) (lf 3178773) (lf 17046683748)) (node (lf 3288703013) (lf 123710025195735) (lf 3375481) (lf 3288703013)) (node (lf 8389107757) (lf 16108036326) (lf 17046683655) (lf 8389107757)))) (node (node (node (lf 1597603) (lf 1441184869865881632) (lf 68727060930605) (lf 15704662122)) (node (lf 29138736029715) (lf 5436448837) (lf 876635) (lf 126456320278586)) (node (lf 6509830173) (lf 118761685827734) (lf 3424567) (lf 6509830173)) (node (lf 8781505959783715651750) (lf 12986944728738600517712) (lf 425989) (lf 8781505959783715651750))) (node (node (lf 1237127) (lf 1630279) (lf 61030076833871) (lf 10201366552)) (node (lf 963853893275631750) (lf 5436465223) (lf 140203706269886) (lf 123159664394326)) (node (lf 1368103) (lf 15101272217) (lf 3359063) (lf 1368103)) (node (lf 31339772813337) (lf 1612349146718330950) (lf 1089656) (lf 31339772813337))) (node (node (lf 1679493) (lf 8486466154191170060422) (lf 140203773485231) (lf 1015848)) (node (lf 120409073885339) (lf 8781650092566125297862) (lf 3178765) (lf 15033204832)) (node (lf 129204361732267) (lf 12839366271999406604316) (lf 3424615) (lf 129204361732267)) (node (lf 1531963) (lf 62129454243913) (lf 15033491552) (lf 1531963))) (node (node (lf 1695903) (lf 8560226109437932765320) (lf 9445818464107210014896) (lf 13422362678)) (node (lf 4228128799) (lf 1810649) (lf 3490073) (lf 15436054630)) (node (lf 15906218155) (lf 140202833862871) (lf 3473785) (lf 15906218155)) (node (lf 1564735) (lf 7449976939) (lf 1187880) (lf 1564735))))) (node (node (node (node (lf 548883) (lf 8523341879) (lf 130857723322570) (lf 12482723857)) (node (lf 401425) (lf 12175328519692063703115) (lf 206716307046456) (lf 15435874358)) (node (lf 12819112095) (lf 14832672917) (lf 3408169) (lf 16107110512)) (node (lf 4228243495) (lf 140202699612367) (lf 3391869) (lf 4228243495))) (node (node (lf 303109) (lf 13624729795) (lf 132507057873069) (lf 1015825)) (node (lf 10537312403) (lf 7315628109) (lf 8389369917) (lf 139650460008506)) (node (lf 1008894837687255184) (lf 66526963769431) (lf 3440961) (lf 1008894837687255184)) (node (lf 132503030849709) (lf 9445746397716005191888) (lf 14362386518) (lf 132503030849709))) (node (node (lf 684626317392527492) (lf 56630687948871) (lf 140203907735787) (lf 442408)) (node (lf 88520954912905) (lf 100949364644900102929465414) (lf 3187075) (lf 14362280022)) (node (lf 127005338427555) (lf 122610379350171) (lf 3318163) (lf 127005338427555)) (node (lf 66524279136297) (lf 130857454854342) (lf 1105937) (lf 66524279136297))) (node (node (lf 253969) (lf 99135754527527676485877828) (lf 62129856946257) (lf 14362001460)) (node (lf 837756402579759250) (lf 62128917192781) (lf 3326221) (lf 15033401440)) (node (lf 129204361715875) (lf 14832853149) (lf 3309935) (lf 129204361715875)) (node (lf 104466155389082) (lf 62129454227497) (lf 15704342535) (lf 104466155389082)))) (node (node (node (lf 1335429) (lf 105015844126878) (lf 130857655943338) (lf 14362484822)) (node (lf 1450129) (lf 129207314784459) (lf 1040509) (lf 1015862)) (node (lf 14966579355) (lf 1761367) (lf 3375413) (lf 17046683768)) (node (lf 12819243183) (lf 8265145767599913156766) (lf 1105925) (lf 12819243183))) (node (node (lf 1613957) (lf 55530505183301) (lf 1957999) (lf 10200875032)) (node (lf 47832447000599) (lf 15906480331) (lf 141304358887615) (lf 13422592072)) (node (lf 55528357404707) (lf 66526963769417) (lf 3178821) (lf 55528357404707)) (node (lf 1387141674337476628) (lf 59930430971941) (lf 819205) (lf 1387141674337476628))) (node (node (lf 630801) (lf 118211393167559) (lf 132507192058063) (lf 14630469672)) (node (lf 972861642219094152) (lf 16040730831) (lf 3350935) (lf 14630551642)) (node (lf 31339370061863) (lf 122060556427418) (lf 3375461) (lf 31339370061863)) (node (lf 8120639541) (lf 130857387475110) (lf 1105972) (lf 8120639541))) (node (node (lf 1302673) (lf 114912455614601) (lf 13577312604388730732592) (lf 15435874356)) (node (lf 6241361941) (lf 132505178595529) (lf 3260687) (lf 16107044964)) (node (lf 1053937981860438178) (lf 53332690034775) (lf 3457393) (lf 1053937981860438178)) (node (lf 4094074925) (lf 66528037642281) (lf 1106040) (lf 4094074925)))) (node (node (node (lf 1597575) (lf 1441185969646010416) (lf 68727060930661) (lf 1187940)) (node (lf 10403111059) (lf 129207314768067) (lf 1040491) (lf 119859250413626)) (node (lf 8191210140627843104918) (lf 12617996333166656798742) (lf 3522869) (lf 8191210140627843104918)) (node (lf 12819226791) (lf 53332690051105) (lf 1187973) (lf 12819226791))) (node (node (lf 319495) (lf 13758931139) (lf 62129856897103) (lf 117657945423896)) (node (lf 118208171548823) (lf 15906611405) (lf 140754603065534) (lf 13422788680)) (node (lf 55528894341157) (lf 14564384921) (lf 3162443) (lf 55528894341157)) (node (lf 1396146674501730326) (lf 1603338648727093284) (lf 15704342533) (lf 1396146674501730326))) (node (node (lf 1679505) (lf 127008023109831) (lf 131407411994831) (lf 15704342568)) (node (lf 120407194837147) (lf 14966972615) (lf 3547567) (lf 14630715482)) (node (lf 89464347826477860678582280) (lf 68725987057755) (lf 3539301) (lf 89464347826477860678582280)) (node (lf 8120639529) (lf 57731273498697) (lf 13422878792) (lf 8120639529))) (node (node (lf 1433735) (lf 128106595131529) (lf 141303419347121) (lf 1015860)) (node (lf 990879889489084564) (lf 132506252353737) (lf 3195157) (lf 128658296356966)) (node (lf 4094009381) (lf 123710025195727) (lf 3408249) (lf 4094009381)) (node (lf 8389107741) (lf 15638249672) (lf 17046757502) (lf 8389107741)))) (node (node (node (lf 873787397950718084) (lf 4765294659) (lf 68726792429645) (lf 16107044881)) (node (lf 29139004497941) (lf 6241787981) (lf 876603) (lf 128655343566906)) (node (lf 6509830169) (lf 999917878962077846) (lf 3522871) (lf 6509830169)) (node (lf 7583703087) (lf 12986944728738600517664) (lf 1089588) (lf 7583703087))) (node (node (lf 1368199) (lf 47833655337027) (lf 110621361578709332567834670) (lf 128653061865496)) (node (lf 963857191877664902) (lf 6376005711) (lf 141304358904033) (lf 14362116182)) (node (lf 56628540153895) (lf 14564270233) (lf 3490135) (lf 56628540153895)) (node (lf 66524279136309) (lf 1612349146718330918) (lf 1015813) (lf 66524279136309))) (node (node (lf 1417373) (lf 8486466157489704943750) (lf 140203773452495) (lf 17046683688)) (node (lf 102815008776339) (lf 1712209) (lf 3195149) (lf 126458870415456)) (node (lf 102815948431523) (lf 15101305051) (lf 3457383) (lf 102815948431523)) (node (lf 105015911211163) (lf 66527500755017) (lf 819207) (lf 105015911211163))) (node (node (lf 1695919) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 14362001462)) (node (lf 6375612447) (lf 14832836757) (lf 3178789) (lf 131957099724906)) (node (lf 15906250925) (lf 140202833862863) (lf 3506553) (lf 15906250925)) (node (lf 4228341815) (lf 131407546245323) (lf 426001) (lf 4228341815))))) (node (node (node (node (lf 548899) (lf 96114251522628260181950494) (lf 130857723322538) (lf 12483436602)) (node (lf 663569) (lf 120410416455883) (lf 206716306915384) (lf 15704342582)) (node (lf 14966595743) (lf 1810581) (lf 3457321) (lf 16107143280)) (node (lf 7449468967) (lf 140202699612319) (lf 3416479) (lf 7449468967))) (node (node (lf 565253) (lf 111063963566275) (lf 131957302051020) (lf 1187964)) (node (lf 10537345173) (lf 14027432139) (lf 1711436585126035516) (lf 117661166649416)) (node (lf 2617548835) (lf 53332287348761) (lf 3522881) (lf 2617548835)) (node (lf 97318457409680) (lf 8302034753247350751392) (lf 14630469637) (lf 97318457409680))) (node (node (lf 900799099506311300) (lf 113812943986883) (lf 132507192090831) (lf 12482723880)) (node (lf 720660063086346376) (lf 14027448523) (lf 3195139) (lf 14362312790)) (node (lf 95668720124038) (lf 121510733373595) (lf 3440993) (lf 95668720124038)) (node (lf 66524279136281) (lf 130857454854310) (lf 10201653272) (lf 66524279136281))) (node (node (lf 385041) (lf 99135754527527676485877768) (lf 62129856716849) (lf 14630469684)) (node (lf 981871590655615122) (lf 62128917192777) (lf 3162383) (lf 139653010145376)) (node (lf 129205167055019) (lf 15101305037) (lf 3342703) (lf 129205167055019)) (node (lf 4094124085) (lf 66527500738633) (lf 15704580202) (lf 4094124085)))) (node (node (node (lf 1597573) (lf 139650795946142) (lf 1941613) (lf 14630920282)) (node (lf 1712273) (lf 120410416439491) (lf 1024107) (lf 17046683702)) (node (lf 12819095703) (lf 1540282755513507910) (lf 3391797) (lf 17046683772)) (node (lf 11745452199) (lf 9371954918370892693662) (lf 1089543) (lf 11745452199))) (node (node (lf 1105927) (lf 11953832472922519257092) (lf 62129856929895) (lf 10200973336)) (node (lf 47832446984211) (lf 14027432133) (lf 141304358756543) (lf 128656283091016)) (node (lf 55528894275619) (lf 66526963769369) (lf 3195205) (lf 55528894275619)) (node (lf 1387139475112755220) (lf 59930162274341) (lf 1089636) (lf 1387139475112755220))) (node (node (lf 368669) (lf 127007486189767) (lf 140203907735759) (lf 15033172008)) (node (lf 972865490711134344) (lf 13893198023) (lf 3416479) (lf 126458467762266)) (node (lf 57727649128487) (lf 120960977551514) (lf 3391845) (lf 57727649128487)) (node (lf 66524279119913) (lf 1908841) (lf 442375) (lf 66524279119913))) (node (node (lf 1433745) (lf 128107668906183) (lf 141303419363561) (lf 15704342580)) (node (lf 10805813403) (lf 132506252353743) (lf 3293455) (lf 983140)) (node (lf 1053944579064430763) (lf 53332690001999) (lf 3482023) (lf 1053944579064430763)) (node (lf 4094074909) (lf 132506789404873) (lf 1015815) (lf 4094074909)))) (node (node (node (lf 1335443) (lf 1441185969646010400) (lf 62129722662957) (lf 15435874321)) (node (lf 84672462880915) (lf 981897982156300482) (lf 1040475) (lf 123157785346106)) (node (lf 1318945) (lf 122060287959238) (lf 3359031) (lf 1318945)) (node (lf 16040452263) (lf 53332555800609) (lf 10201636888) (lf 16040452263))) (node (node (lf 581639) (lf 13758963909) (lf 62129856897071) (lf 119856968712216)) (node (lf 118208171532435) (lf 8707854109071898132676) (lf 140754602934462) (lf 139651399532616)) (node (lf 88253503491431971867082756) (lf 119311441666201) (lf 3440975) (lf 88253503491431971867082756)) (node (lf 3825655861) (lf 13134568226422339960868) (lf 15704563818) (lf 3825655861))) (node (node (lf 1286277) (lf 7896134315035445444742) (lf 131407411994799) (lf 16107044904)) (node (lf 102814874558611) (lf 16040714439) (lf 3227913) (lf 14630748250)) (node (lf 89464347826477860678565896) (lf 68725987057741) (lf 3359079) (lf 89464347826477860678565896)) (node (lf 8120639513) (lf 57731273498665) (lf 14362402902) (lf 8120639513))) (node (node (lf 1695879) (lf 8560262142083443769540) (lf 141303419314385) (lf 17046683700)) (node (lf 1302559) (lf 8265082710607389065360) (lf 3227925) (lf 131956831289446)) (node (lf 7315234853) (lf 140202833862875) (lf 3424633) (lf 7315234853)) (node (lf 68723570810925) (lf 16108036296) (lf 10201735192) (lf 68723570810925)))) (node (node (node (lf 1089541) (lf 1450199766641705027) (lf 68726792429613) (lf 16107315312)) (node (lf 10182728842672787832836) (lf 7315529805) (lf 745531) (lf 131953878499386)) (node (lf 725166411895472272) (lf 122060220711062) (lf 3277119) (lf 725166411895472272)) (node (lf 7583703085) (lf 12986944728738332016672) (lf 1089590) (lf 7583703085))) (node (node (lf 1630343) (lf 47834058006599) (lf 110621361578709332567638062) (lf 10201530392)) (node (lf 963857191810515078) (lf 7449747535) (lf 17249059040) (lf 126458199326806)) (node (lf 56628540137507) (lf 1008925627905540248) (lf 3195229) (lf 56628540137507)) (node (lf 3825655849) (lf 1612345848116068390) (lf 1089660) (lf 3825655849))) (node (node (lf 1679517) (lf 1646665) (lf 140203773452463) (lf 442420)) (node (lf 120407194820755) (lf 53331750412361) (lf 3244301) (lf 128657893703776)) (node (lf 129204227498147) (lf 123709890977997) (lf 3506535) (lf 129204227498147)) (node (lf 12752216234) (lf 66527500754985) (lf 1106020) (lf 12752216234))) (node (node (lf 927837191354318982) (lf 8560262142083443769480) (lf 9445818464107209818288) (lf 14630469686)) (node (lf 4228112407) (lf 1777861) (lf 3195173) (lf 15704457322)) (node (lf 129754184655018) (lf 140202833862815) (lf 3539321) (lf 129754184655018)) (node (lf 4228341791) (lf 131407546245291) (lf 1187892) (lf 4228341791))))) (node (node (node (node (lf 9518817198302440767492) (lf 140200551866543) (lf 1071986469458493610) (lf 13422362641)) (node (lf 1187977) (lf 129206509478091) (lf 1693419987324829752) (lf 16107044918)) (node (lf 10671579287) (lf 1613973) (lf 3522857) (lf 139654083887216)) (node (lf 7449600047) (lf 140202699579599) (lf 3441021) (lf 7449600047))) (node (node (lf 1122437) (lf 1613893) (lf 131957302050988) (lf 17046683665)) (node (lf 702645114753925252) (lf 13758980293) (lf 2089087) (lf 119860189937736)) (node (lf 11476983971) (lf 66526426882121) (lf 3547567) (lf 11476983971)) (node (lf 131953275027600) (lf 9445746397716005191840) (lf 14630821978) (lf 131953275027600))) (node (node (lf 237585) (lf 118210990497987) (lf 132507192090799) (lf 13422362664)) (node (lf 7969714099905612644488) (lf 14027448519) (lf 3219847) (lf 139652339056726)) (node (lf 126455515504774) (lf 122610245001371) (lf 3490145) (lf 126455515504774)) (node (lf 3825639465) (lf 1071984270166769830) (lf 327687) (lf 3825639465))) (node (node (lf 647185) (lf 128106595147973) (lf 13577312605488510992464) (lf 15033172020)) (node (lf 2214830101) (lf 101553901283135817486237712) (lf 3211535) (lf 15435874404)) (node (lf 129205167022243) (lf 1008927827197264028) (lf 3408241) (lf 129205167022243)) (node (lf 8389107771) (lf 66527500738601) (lf 16107233392) (lf 8389107771)))) (node (node (node (lf 1204359) (lf 4228358193) (lf 62129722712165) (lf 15033573472)) (node (lf 1543675923) (lf 129206509461699) (lf 1024091) (lf 109963645616186)) (node (lf 14966579351) (lf 1540282755513507862) (lf 3424565) (lf 14966579351)) (node (lf 12819226795) (lf 9371950412022486253726) (lf 1106053) (lf 12819226795))) (node (node (lf 73735) (lf 112713432342723) (lf 62129856929871) (lf 10200989720)) (node (lf 47832447049751) (lf 14832738501) (lf 140203773386943) (lf 131954818023496)) (node (lf 29140078370853) (lf 15101272279) (lf 3227973) (lf 29140078370853)) (node (lf 1396149973103861798) (lf 1603340847951945796) (lf 15435874309) (lf 1396149973103861798))) (node (node (lf 9887797121271134814212) (lf 127007486173379) (lf 140203907735727) (lf 819240)) (node (lf 972865490711117960) (lf 14966972619) (lf 3449251) (lf 128657491050586)) (node (lf 89462576903014139050622984) (lf 122060489179290) (lf 3424613) (lf 89462576903014139050622984)) (node (lf 66524279119897) (lf 62129454243941) (lf 1105974) (lf 66524279119897))) (node (node (lf 1695889) (lf 128107132035269) (lf 141303419363537) (lf 16107044916)) (node (lf 10537361557) (lf 132505178579145) (lf 3326223) (lf 1015908)) (node (lf 1053944579064422562) (lf 105785658223678075989245982) (lf 3252619) (lf 1053944579064422562)) (node (lf 8389107765) (lf 131957033582792) (lf 1106044) (lf 8389107765)))) (node (node (node (lf 1597587) (lf 1441185969377509408) (lf 68727060930637) (lf 15704342545)) (node (lf 1220629) (lf 1053955576194228418) (lf 1040443) (lf 12483067962)) (node (lf 6509830175) (lf 122060287959190) (lf 3408183) (lf 6509830175)) (node (lf 16040583343) (lf 53332555735073) (lf 1089576) (lf 16040583343))) (node (node (lf 1122439) (lf 918844288368394372) (lf 69826572574799) (lf 123155503644696)) (node (lf 711652314142883974) (lf 1695823) (lf 1153061708313116862) (lf 119861129461846)) (node (lf 88255274378863047984037892) (lf 15101272265) (lf 3342673) (lf 88255274378863047984037892)) (node (lf 31339772813353) (lf 1892455) (lf 16107217008) (lf 31339772813353))) (node (node (lf 1417349) (lf 8486430125394151096454) (lf 140203773485263) (lf 983080)) (node (lf 120407060603027) (lf 16040845519) (lf 3260681) (lf 139652607492186)) (node (lf 102816082665643) (lf 68725987057693) (lf 3408231) (lf 102816082665643)) (node (lf 66524279021593) (lf 66528037642343) (lf 14630838362) (lf 66524279021593))) (node (node (lf 1433759) (lf 7969930299079227113608) (lf 141303419314353) (lf 12482723894)) (node (lf 2214846487) (lf 8855446076609906966672) (lf 3277077) (lf 15436021862)) (node (lf 11879686315) (lf 123710025195679) (lf 3449251) (lf 11879686315)) (node (lf 68723570810909) (lf 1925227) (lf 327697) (lf 68723570810909)))) (node (node (node (lf 73733) (lf 13356277955) (lf 110016824881924623630434348) (lf 983057)) (node (lf 86321931657363) (lf 6241755205) (lf 8389501021) (lf 12483231802)) (node (lf 1008894837821505680) (lf 1777753) (lf 3350935) (lf 1008894837821505680)) (node (lf 7583703081) (lf 12986944727638820388896) (lf 12483338298) (lf 7583703081))) (node (node (lf 79790579942186610048679940) (lf 56630687899719) (lf 110621361574202983892762670) (lf 10201563160)) (node (lf 84628054252200188107210772) (lf 6375989319) (lf 17248944352) (lf 128657222615126)) (node (lf 56628540203047) (lf 1794139) (lf 3277149) (lf 56628540203047)) (node (lf 3825655833) (lf 128108608413863) (lf 17046683653) (lf 3825655833))) (node (node (lf 1679533) (lf 44535120453701) (lf 8855513644349823500462) (lf 12482723892)) (node (lf 120409073901723) (lf 62128917192783) (lf 3260685) (lf 131956428636256)) (node (lf 129205167038635) (lf 123709890977949) (lf 3342701) (lf 129205167038635)) (node (lf 12752216218) (lf 57731273269289) (lf 15435874311) (lf 12752216218))) (node (node (lf 139273) (lf 8560262142083443753096) (lf 9445818464106941382832) (lf 15033172022)) (node (lf 6375858207) (lf 1777813) (lf 3227941) (lf 15704490090)) (node (lf 3288719399) (lf 140202699612375) (lf 3187075) (lf 3288719399)) (node (lf 4228309039) (lf 130307900137643) (lf 442385) (lf 4228309039))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14d228fc5a70a5101f62c9807c89ff164428f4037804e00da016c58d0059011600e84fe8087009c0224041804e010a00fc07f003d00be03f8040803f00bc00f4041805e010203ec58f00f9004e009807c8023004403e400f801e01f200dc5e70035173e2ea801a8b97173c00d45c98bde006a2e2c5d90035170e2f5801a8b1717cc00d45818bca006a2b7c5d3003515862e5801a8a93171400d45438bc2006a29ec5dd003514ee2e4801a8a6b174400d45298bae006a28fc5c3003501ce039801a80e301c400d403d807a006a01dc03b003500de01b801a805b00b400d44ff8b16006a03ac075003500e601c801a809f147c02740698a8601a226fc56109bd13262b084c889af158426b40078ade001a27ec56f09fd13d62b784f489ab15bc26a44f38b0214f2276c58109f913ae2c084f2843b152410e44e38a9214ea161c53505850876294821c80d313b403444df89d601a2027c4e3009d137626e804e8993137c02740078992001a3a0c1c50f4d0c4e19383128e3b00c43a0443180661c72216c42d0ed10bde1e7843085eb0c8c3b642e783821212116c03d0e9d068604181a0813b008404e4135804604d209bc023026d05060198140807f0094116401f803e00fa12dc08505cd010600f804084b300f412d4255807a095212bc03d04b1069e01e8256808b00dc022408d811a0bd20d2c08d05ed029e01480a68117022c0d2411d8116069a044c089023904860448120808700dc02141238112048a3a4c03d0e9102de01c80b6817700e405d40b9807202e20a3c03b028d051601d8144817b00e405e411f8112047a11bc02b046d18a615386288f4f0ca405583a08f4b046c0e482148f470a4420147a18522114c20142d985220b623cfc1570331139608581de83ef10842118060830f13940344185830e06140d7409b813607dc0d544e1809e150c27044c5898a001a297c56f0a5d1e760c0817f035d14b62c0852c8f3704f41dd478d82ce07723abc37f0971109e3ab8480884b109402f84268a1301a42728508886310c41dd431387b608fc240878d06251e66242874303511e5e1b6839d05720c323cac3d109061d5c1de479183ce1a6a3c1c1bd0f0307ec0d7454580761512396c2070965144609885110f2115fe2f5807c89cb15fc27245118a2206a2314c221052d18762288619897e12c2305c7810c4115de0cf846a8a9f059c0f045278aee153a28dc5270a3515d622884b08adb0c842ba456b8ada15aa302c23f05ca098a207c40f0761160e0d88741035d13a627480688a8f08fc18844cd839e12121d0c1b10e5a12121bcc5490a8d014e00b80e10a49014631083790b0613342b980510c16014c1d083750c1e0c8c3c1848487431894247860c86f30d4431283790c3a0e843ca84a48743104c30943798c4a014c028806f00d60de41d084ad07160d0c248860486f318041a880530c4a023404586210c3211fc3148573099a160c1bc879583de17f230cc6250886123430c4629879a0e3e0e0848286f3023404584a5091a103430c844308f9014e028806f00d60e341ad838e80a30144312848b0c510146029805106f20dfc1b34793885a0ee2267c32b07d21e4c26784808f270b94195839883ab0cb40ea479182620ec2302c1df0c091e3e09d83ba8aeb0b941cc45198aee14622acc5770ab107560ea811b090a0e6c267c4cf0ae91e3629c85708f1702ac18747898e8a0ec2292c297069d134e26985248f0f0b94235478587a212023c1c1c10c011e061f385f88eff07ec0d8477d881e0f841d744c58b0213123bdc11909b7136c034417382e605c410c4727815606ca2c4c5890e4d1de608d839c8eef079410a44d9839607940d444c389b2013a260c4c309811dd611f830c8a6715fc299477382860f123b8c24d07851dbe1f683c48a2715e424144ef8a2613bc241476d839612123b5c745090114c62b685308a73162429c476987ae161e11f83b889df134c2be44cb80d2132c277450789a6141a287c5870a1d1d9e29085028b0b0e1c22d84b08a8b064c03e44cf899e1512286c5850a1915361b883168a4316142a644f98a9213e228ac5150b1214823b2c4cf0ae914162ba85770a45134626885048ec70a441a74761889212ca3afc5850b05142e395850a8ebb0e0418e475b86b60d2a3acc4d30a2514462a885108eaf15542b847558aea15dc2b4450186fe0c72160c56f0a01090e121830d05820ee23a1c7430a191d4e0f481a88ea306dc09d81ad077a142c2aac5890aa91d2616a87488e9f117416a807c8e9b059c205474b8882102a3a4c19700f91d1e10381de8e8b15343a1c5850ae51d0605780ad0e39156e2b6855a8e3b04f409f871d000d1cfe104838909711cf60ef811106951cee2bc83af0aa313442a84739815606c239bc13b035d1cd615984028e67123c37144e7832604a226dc4e7098f013c26384da898313040034731800e013c260857f09b11cbe0d7872d8ae21cae2c485148e530f841d847278aaa0ee2392c2910e470e0c1a4472187ae120238fc28d04491c7603484c50b02139a38dc4e700d1161e26785868e330884201471787ae120a38ac3e109051aa633583d70cdd1a9635486b906561a92354c323064e1aa2389c1c103961972388c7110dda1bdc1e787028e231c4437383d70dd51c461e883e10de91c3e35d83230db1) (q (ReplayFast.packedGroup 6 0x1640fc810500120034005805903f2167401585a3003a16a42c58323036a12142b885390e5606cc09d85b1061e0da425a84b9089212fa082c01d00120034005801f0a52001c2ca80550052009c05480c50137047c08081de80b3167401585a3003a16a4006800b0012162c19181b5090a15f426985710e56001c2ca80550052009c0d880a9018a015e08a811f0206040402c401f8b3a00ac2d1801d0b52001c2ca81b50b221634006800b001207ec0f28057063e0cec2c585a1090a08ac2b985790ae215f408c81170a1a14c439584d3035206ac0d781b10426023c0a4814d0f3a027427884f7030e135c00f87ca80af0024006800b0056168c00e85a90b160c8c0f2859d03f600ac2d180070b2a06d40148027090a08ac2b881150e5605cc063402b803a001c2ca802b0166015a03ec443097d01662ce800d001600240ea809a80af015401480270666031c082831680570034005800900560b042e0402b800e165400e805706fe0154015802900b20ccc1b3830880af007402a811f000e1654006800b0012164c02b833303de00742d480070b2a16740da8029004e00340058009018e02a42c581b10a2e146428d875f0a1a148c2be81a9042a0b9c2418395094a0eac2d640578b3a015c006800b001207e40fd852903ba01f425c42c18916164a0a0c2c102810c2e0cb820c8577059410381e2815f06d410080af036105360a6859684571214282821483ab06d40fd877680fb064403e845702d505ce2ce830b036a00340058009015202f408381b1021a07ec04dc1df0a5100760038595001a002c00483390b2600741ad848f0a3d007601580290611001e006800b0012162c0b985a903aa0d4415d85a3065216740b985a903aa0d44004800d001606d42c585930576168c05581ef099a15cc2bc85710a1a14c43958539013206a404d81b10fc606cc100812506a20aec2d185910b1a00ac014801d06120cdc2d685a102660f9411d84c5000e1c6c26e823d04550aee0158029065e0c220eac1730b52003400580090b1616740da85910b1a00ac014801d03aa147c1ad8593061207bc18f8337065e13342d085a30b5a15cc2b880ab0ebe14343958539094a1fb40d48099013606cc11d841b024a1cc214dc1ef0b250756006800b0012123c2c94173801a002c0048593001a002c004858b065a1674266857d09a615ec1bc85730a1a1d7c08d8391036a16442c6801d03de026c0d487a502e607e40fd81ff040214a40ee81df03aa0d541a984c701be1c6c14d81d683ab046c19685910b1a00740ea84a5073e0aec3e347bf86da1efa3dcc41309490a6e15b87b8845708ac14d82628f73059403e41fd83fa1ee219ac335062d1fde0cd818508d10b96172839e8feb059420247f387ce1e26098878909051e4e11f87928fe3104c00d47ef859e0d32082c105023d1fb620e81f109491fae06c834c8fd3087c12c47e782f207823f2c1ef0a2116d60f385b48c1f119c3aa84828a4f04c429383b08b1f183c008800f0b1d02de08380b68fc706c40c181b2847708ec1884099813206aa3f0c3e709051f7e008801300711ece0e687b28fbb11041e247438e8606aa3edc41308cd1f66133821f046d103e1f18131081d14de0aa81310c21013e02785368faf0884153823681f70e6407d839e8fab08ec18647d3823203ac1cd450f8a1e06aa171c08505c51f363e683488fa313d404e47cf83ca1e922b6c32105ca15b4074839c8f9b042c1a640a781de024405341d983b217143db47cb85ba08f413247c9814603ca3e3c29d09b517f60f3811b042903f62fe800f002600442a440c181fa03e406040ff81fe0db438d453f87aa0eca264c359099214fa3e2c0110a691f0e008858a85c30d5417047c1811e0c3a3dfc2dd07391ef605684c082ab01fc04181548f77057420247b983ca045c10a47b7892e1c323dac013001e00ea3d9c13107ce1ec627781a88f5f148409883b48f5b027427a84e88abf0b3c314441f883e013c2af45df8c2a177c26d47ab8e26120a170c2e1073104be09781a88f5313c404e4787833e1e1a3d3c08501020e72306c60d0026003c008851e8b6b067c2da45c383ca170a3b6c159080d1da61c38389002518ae32683230c910b8e17182df09b5075e246856e838b071432181d70c5d07160e281c30c551d4e34284110d011d3e0a183ca8d4707dc201469b87da0f0a31bc491091a1a6a319c2d3059e089218cc03d00720c62087c10f017517ce16982588bdf123c24686ce8bd7042c07145e788220eba2f2c46d08e2100a2e2c49109161a8a192c23504ed021e2e283248087021c02141d183a2190c0df862a83a307440de862e8bc31a042e4865c8b8b176435c83290c6d014602883610b89177624784910d251766191832d0c65175e2c783230b4d0d4e28f83530b1d17561e283cb04da0fd2192c6e10d860c9431e45d38cce198c19186708ba300f401d83ca8b9f100c2db84288b970fac24145c982621d4a2e2c34106c616dc03045c3838e16f609881a88b730a4c11245b7880605e420545b583f606f409d81af0a2a084a288c3d50a21006e2db801a8b4f168c2e7459f8b3a172a2c9c5bd0b91163e2d485c48b1716e42e145818b82162a2b7c5b50b0115862d0856e8a93166c2b045438b2a152229ec5b10a8514ee2d6853c8a6b165c29d45298b3e) (ReplayFast.packedGroup 6 0x12e21f5c64d07d61b7a2c8c3310b211efe14984028f6b094401e47b183de08523c9c19507911e0600780130b0113f627e84dc8b4f004c00780110b4d1df625f84b48eb31d6418e45f586ee17d23bdc3d10376121a3bbc47708e205f23b8c34b06920364145806082c7058c008476f88ba12ca3b4c15b03b9193e25984b503220b5c00741418282193c1ee86e682830f441f3865080d701ac0a0401180d60042007c06b001d004e03580128eb301ac3b4410580d60412116c06b04591d26035874880c301ac030472f87ba04ec39784828eab01ac0a4800f0026004401e83c68e83112426283c3049a13c2398c3d1075d1c5e035836306c201822a3c1cb0e2d072619385468133072404c46a980d6004c3e1457f80d60e0c1c2857e8cff19fc09d86da809f0e643e9804e8d4701ac00987c48c870d3c28083490aa703c42cd4507840e07740c884b889cb044427241b7836e04ec1ea81310766152c2a9872b0a0e1d640d78151041e06a2320c3210ee9125624a870d091e1b5a24ac48b092a1b52309c70509161c1a305c06b0022003c00985288b0707042c143df82760f7c1de4601859a088c14a416b80320a3c0b545f580d60a2c030835f01a60d2a2d0c45d0971166e08385a08b330be41a544a581b207820cfc19f0cea122c339441980f201ec10640b1814202c4064419f833e10641c18665091e19ca20cc19f022203f410386130cbd07c616f8466833f17d4337867303f219c42fd85990cba180430585730ae215f4290875f0e56134c0cf866b0d521294309865f0c32082410380fd03e219a42098059075e10642cd829f09ba13f40d78621827604f409a459b8b3612341ad87250cd9184e2488672894b19740e08670833f1974305857d09a615c43958601096219c42fa866f0ce607e425f81c10922197c104820701fa184c12e862104a6198c320819f0086085c08a87410c5a0ce406641f183e2067410944198afa134c2b9875f03e61064252462589861fdc0c34621878609741fa46138cc209341e58139035d182e33885f50cde070430546018c0219ca305c7150cd118060cb84910cbe082407e84570bf117d633985f5088617e6246866c8beb19cc2fa82090bf117d633986010bea03f2300c2070bf3124432f45f58ce601ac246866d091e1994148872506c605022f0c44d0961010603580408bbf02d406e809485a704441e283c305a613c214dc29301c20a6c03945d1828604a22e0c2a9052d16c634b81310c8916be2f086428b5b043410545a9869e0d2407880e28b471a7420986968b43024c071459d8cba18b432f81bf03f617f22cdc59b0b3a104c24786ca8b3b123c368400180d6003c000459b891e165e02a8664854b0b1415281a48b2b05940ee459184960c522c6c06b0022004c0078592832b06540a4c06b029102fe20980be837306e439c4059879e01621a9c3db06a515960e687f28a8b16bc2ef401d838e007207fc1c701fd0f661ec87928a8711441e54427859a109a05bc093016d144e0358011001e004c29e45098ee21416035800f0026004409244f781420252278c06b0a890526008814880d701ac30944d783de06d40d4406f822e1dea036c1cb03de1e62035c62500da01ac03780fd03de188430585f90262135a275c167080913a62a8851289af015c30044cb824e051221fc2e5087d1316224876e88db074c3f0442d897a11f2213c223034d1066074821482e3066c0b843ab88320674234439581c20d2a1c0c29306910d9e240874507650d4e193842708590c6607081e0862310441d8425b83d206aa027c04f04b5033e070834c819b033c06680a101790bce0e580fc85cf059c20442e58996159214dc4e703b908ae0cf85cb0eaa11a210dc38101ba0d2a108c2f3066e0e8a0fbc6010022003c009859e804b1a843c0868a8047009401183b483eb1c543a2877c83d71fbc1a541a18bea0044009800f0a85060e0da81ae82e71cdc35e4171833a136a00fc133003d053610d830c800300043ef414980021ed2039c00100e5050600086a280a300040284071800201c201cc001007101d60008074825f000418c403d800200f2092c0010ba1041600081f680c3000403040bf836e1f9204dc33b018d016620983b080af06ec3d8405583de129201dc001007600f41e683d10a7a11041e3402b815602fa014c4550fe9009e22884b2803f07d43cc401d83ca1442006c34905ae100a005c4b908da12d2003c183000d002609281a8800f05fc10940018b36167400085c104060162000c009001a002c00f85290b3a00ac2d1801d0b52001c2ca81b500aa00a4013858b064612142b8857d0e56134c000805703f2041404d80c6820b0024006800b003a16a42c5859d0056168c19181b5090a15c4395817280af167400e80070b2a06d402a8029004e06c40548057018d03fe0f5812e815b081c0ee404d83d606a40b882128003167401585a3003a16a4006800b0012162c19181b5090a15c439580af0a72001c2ca85910b1a0cec2d0805903fe04140268001015a06cc187831106da08fc0a084e8809b0c8c242857d09a615ec1bc85710a7215cc28685910b1a013407f871b047a0c32026c5910b1a13ac0a487bf0a1201320a4c119042202740d5404d89d600340058009009a027414d81aa809b01340f681ab043203ac17281a0820b))) (q (q (ReplayFast.packedGroup 6 0x32e20081dc8117022c1f980cf0196026c0ee81df02be03640fa41d9870a038415d880e819f032c0ec855f069a036404580cf013620a41f941f5846a01820ecc0cb019e026c0ec40cf8196201c2af80cf0ade124c06588070abe033c0398227079a0dfc1ba85d883b31da40a3c34906960a9c06c80608117032c04d808b0f4200a40ec814702ce00440f3c0df03c507661f681e6828f022c0ec80cb0136089c1e68147072a162c2a4801b0a6a14ec2c981cd0f5e172a0ecc7a10136076422882670eae09520a3c147068e077a0a3c0cf028d022e06581f507da207c3eb87cd079a033c04d85810e4608dc02f87e506e6112c03d82ad0115200e1b383af082220723e2c6fd0dd219b432986850262015a391c2270b16152429d85350262073427483b28b030fb43eb80cf044e0f34413872308920dfc40188230bb107d6065809b0f8a037c07081f50b021f1406c83f5105308d441441f5844e14a41bf8383100607d4008845d104907d61c181f48b0315bc249c4930b0107d62c5854900e614ec00d81f50add1f7e0ad812883eb1f7c0fa481d903a19623d7c4130f5e15ca415c16703c5022e04583f490531da4030482786ea002a3f2c01102861f9400847f386ea1fca3e5c4430f950d4e1a986888f6f1a243c1c13b0f05181637c86c50e0a1b8c30286b281d303a410c400d85220032341c163025119e600780d70efd0d4e33c86870d061a141a9867a8e071a4433d81fb02e505a620287b700b6035c03981688b6b1a7c32b86f70e0616d434444fd89fa04d2412c50510471d3c09247438e86120a408c40303221022317c18d0795073e0dd81cf0c5d1ede40d877f84e201822d1c6810cd206ec0d54497801e125a254c3a300e5125e2c68513002214ec00d83b588261cc2138c45902b210120ecc4970dbd032e13880cb07ea0fc4133809b044e0f341da81d9092f1e8401383850952150c202818d0a090ed613880cb07e2026c11383cd0dbe076624b87b703b215cc2d18697100a14841da42718602032c1fa826704e20fc404d83cd03d6089c29483751022176422e85c5897e12ca294c4b90a460d221b8c3710629148e16886288747058c20240cb819609ba139c0d301ba209c030426f83b2171435041d583aa1632085c34902160d320f3c7d707e6110420140cb8602032a0eac00f0d46182c35480fd037b14ec0f387b28197026c24d8823104a09c4133881104de0e8c1398443044e0f343f1840300160e141a3830701960334079810f0f9602543dd80ef8a521522065c1150242032c054877f0d3e195c344867103f606f40ea80ef0a451dfe38987ab0ae615c4290850d0e561dfc34b8645100a14fc34c477f8efe16ba413c7bb00e114a629a853b0a52079c3d9858a904b026c24d882307e51dd636286f90eea1aca411c3ed004e1f5c2f2410b821602423a9c6810ea60eba2a6c32f0a99208606e800e903f1f5c11b82af0691207609886728bb30e0c1c285d89037003c07143a386ea12ec1ad83a28fc71a8438486590d16070c0fd87e28b3b16743334819840e0e0c009481782be102240ac6c50ce61a2c409c1b90c7d0b661c1845705b120461bf83148417005c149820a86bf0d7c03046618cc219ba1ecc6ff0d661b1437c83d90e091f8e34586f90e121cbc32c476b89221a5a38cc18f031605f22ecc58d0afe139e0098011001e15bc29d85d708221dac1d742c18dc60c8c362420b84160d3a04dc3010135082e078810901c5026e04d87f9102208320a3c2c10b01026e3fc820b0136204440784e7028e089c257837f07060dd438c858b102614ea04dc7f90416139c0a38381072a0d2429d87d70136160403980750957122c2c6409b828e139c1058395070201cc03a87f90b1a09c4137877102be016c1e6838100e61fe403a803d00720c6c01b81f9044e101425584430746006c2c7811f08260c1c0cf809b075e1aa42ec87e284171fe4408820a9027004c00783cd0bae0d9c29a813101f9204633f84e68fc714843f14807872a201c1a4480f801e0b3c067480d8d3e124438444978f561a7c24b870a8f6f1edc35041738cf605cc32444e78936051c3e280e1100e03640ed87f9101a08340c580730466139a406c2070e46202e009880983ae1632403c629044201d2402c5b10cbd1a3634681bb0ce9200e133821f04a914660e581b50d1103be28c8765090606c43444091812203ba24dc6370d42126c37f48018d4219cc2e186588fff0ab423e47fd83de19a2273c17d00c1051e0a387f909ce00423fdc6b30dfe1be436283530e091fe608881090695139e0c784e68fcb05840944701840e082400841eb8e0207aa358c46d0c911a96236865a8cff065c0c7840483d707ac38640ef81de038a190c6a50d621b0c19086e0828f051c03d80790415198633586630cda0f6433044898cfe193220cc3b30bce19b4098865283d7122c24986fe828f1f9420c81eb00f600643918285046e0fb40a384888fe712ec1d1448983b604a2216c7130911022e045842c836f1bbc37c86590d1606dc33947ef828e04a2380c48b091a1c023f2c1eb01b2076c03d83f5046a1f94030470f8e1e1bb23f2c11d02f91f8e28b857309021a2431e81b90d851f7e0dd81f68f970184145806a8f8f041c04980bc8f0300443c047c583d618a41a647c386d60c8c18646df88a2) (ReplayFast.packedGroup 6 0x84027462587b6161a2fac0dd0be908ae0e9822a87a70f4c2c3458588a21c9c013858509620e24282818f081619fc15584f10c020f2a011c0230c49013e3d3804e892f004c24b4679806e1a8a2fac5f50cf108ae1f1822a82ff0f3c0bf429b87fe0a6a28bc0130a2d112e1c1844a8c870dfc321471987da1d02322c05b0c8907660ec839486e30cbc1b8420b84160e0237ac111103102c619980b082d701ec0b546eb886a001c1dd428388661c6a10ec4e3043a0c341b682828d3b1f3c28a81b88c2b069c28042a9801e004c2d4868700ba0aa4071834a8a17195434e86f50dd619bc28586148b87005c343834e8a17142c2e146db801e14ea351c03d00ea1b6a1fcc00f07f11a5e18b8315084e154e1a48553069d0d7e1af85ce8d0f0b4414b46158d0e1e0c32a45bd8d7e1ce431d42df8d2a19dc34885bd0c610a3603c8017051a038c1a742bf85be0afc1cc42a3853e0a8a2fac4570f450d761ae85f506910e8e1d1867900e5182605183f08b0312443054517801e00443f8853a86bf0a2c39a409181220c22173c209080201c2150c2a9069d028e05182a10a2e0b9c2bf835f07df0fbc384435f86be041406c82ba897b15fc22782070c12033c0ec42e78542002c05182a10a2e081c104847d05ce12f2225c2910896160439245b7852216da173c2a10146145c3848207041211f423882e707df123437e4285850a0fba173c2910e460b9a225c1050895181e21584b08a2f028c37686070a2e1a7c37b87b70cad181e34f850d0cae170c33845c9839a1722132c61504ca181a1fcc011002614ea051c0a3079a1a5c3d585790ab60fe424686ee87f3123437c86730d1619643c783f90ac91a5e37f866d0d1f07bc3e242298dc61a2c36285bd0c7d07262bc855b047e0ef42c384390ae214e42b9852107f207241d782290e39149640d80130a4916f608d802a8843200437740a38146041421080d90542108c20683cd06c614fc392834d070a0764149859f01fa00440e5853b0f121a8a2cfc2070f1a01ca210c0a307e710340eac1bd09221f8a0dec4210d2d05ce248868f0ae214e434c86950c821a420b4c00f0c1603f40de86a2814716f4150816902e6167c00683850f220dd41c1802507e607543c8800d00e61c6405187ca8e33110c38c84b28b3f110c0284173854205a422184b082d305a41f940ef801e004c0774169854216f425d8025088605a41c183850f22014400681d5042e01cc0b980610147035c051830901e60cec090417382b21dda0b4c2170b7a0a84221817307021c941a582730f2205a20b9c2a100161c5c15085bd08861eec3bb8159079a1eac2b8872b0e2612ec0fc820b01de112c007810d0fc6167c3f2876f064605ca2dec2a1079a1eac38987cd0ae61c5c3b8850d03b200341c287910a9214ec29a85bd0b250036149800c8fcb1244402806d0cbd1f36150844302be1012077c0ef0b251c9e1bf84b08d731c9c35945fd8d721b142fe869082ff156c2b58435077605fc23440fb886a118c07d871a8f7f072c33546db834a09da150c2a107e116de2db853e8d7b1b6c19186bc837706ec0d847af8c62124431f42a18542196c38686f10e161a940e985730a1a19d42dec1ef0b791e861a88308894b129406c876d831e077a2c7c0130b1d191608284470ed907960f281cb042518263c686450b16108c08282930e2e1faa132c08500fe182411f826485cf0b9c1a747918896004422383a28edf124434a472f852616da393c4910d1d1c8e149844b06be0b22150c2a109161c22322c78d0f7e162a173c2e701c2162a150c2a109161bba29fc7170ee1091e14982468843197c2b28644854310840f5846107ee122c2dd86230cb219cc40e82a08843122c37c421788420a2c177823506c20ad2040c0810106085a20fc00f0d450a862b281d308da15cc290850d035203fc29f81ed0542107a354c2b9077117660ef81dd01b2172a151c2a3075d172e0af8060806b00d401983bc873f04641cf4089820203b4044421186b60842188c131062116d62da87088b3f0c7413683168b0303c41a7455f8e2e0d2a25ec3830bc1124e359823f0d89091e12382248903037c0ef447d801e1aa21afc4470fe90d761ae835e88970a442228402880303840ef4377851a004a18dc6f90cb21c2418d868a86e7167c29e858b0a6a0c6e0e1872e8593004c06f834e854f113c25b423783de19c2119c043018908860ab81dc83eb00f401c831a804b0c0401240cf8686077a04dc37306ee004a045c1a302f90096012808b04420d22012c08b0442026c3e681f507060dd40098025097e1dbc11b402583ea0dd41c1808b04421f34009837f001a033c00b834d0bd603b4085821f0462113c1f983cb02721f1c406804306420bf41e684810ae21cac11380c703a20b2401287910f8907d60458221001a07aa067c08b054e022c11080cf0f9a0e0c009821f0136113c0fa83cb031a1d84110834d01b208cc1f7c77700c10b2624085730ae2148439588030d761a043938638819f022c06782a784620fd211bc23107dd033e04582210f9a0d34067847701b208cc030817d02ae004c1b984bc819f022c110834d0f9a036404d80cf04660182067c2370346033c0be4237802608dc0bb81dc846f0b2416b847c83eb08c41f940cf82ae06443ff8060801b1f3400688110025)) (q (ReplayFast.packedGroup 6 0x15e42b8857d0a1a156c39584d30dba0f6433080810eda07bc3d881b503ae04fc0d587a501ce045c04782b70f59094e04984b484a31b1435983d30ddd087e1e883db0d55086e1a984850af215c42ad872b030619820f4c385070606520f3c713090906563f2800f02db004440441618f0a02c63a2873081270fbc1ba837f00160c841b480930162123434240b186421c4c24285790ab6123437986bf0d5a0f7c32940938df216ec31186c50d661bfc377867307a21e1411f8313039615c42c487950a7210e43ea871d0d15024624886f8811b19ac0f486f8807300440b0870103b9002e00580930b0a024422584bb06fe1b7c0b6820b03f211440ca83630e2e0d84082808d080a1eec33f81770072141423d810d02060f3418b80b1063e074440681b9885a15f426987af037206f42ce8491094216c43cc41b98dc61a843e78672832b112c36f820b08a20d241a5833d0516042423883a30a090246049800b06fe1b7c0b6820b103e18741ad854d0eb60cbc086809082db11441bf85a10b6e1cfc28240938936024c005844906fe168439f850504a60c7418a8333016f02dc2cc41458dde19cc2b286588127002c1bf8145032a116c22e816d06c60d842928093021204342e185c10eba00643da40938016024c1bf877c82db065422e845b028a002c1bf834906960aa410d81070eba094401e83c10d0e017c0b68128832b002c1fa819504a60f0a0cac37f05ce044c3ab41458016024c1fa837f0b4206e40ca845b00a6051422d8285045a079a0cac37f0c31024e1bf854d0eb60dc4049810704a60944116803d0aa61c043ab4145897e1d02005c2fb00160d6c1ba875b0e4a0e0436f810904aa13c42a1400b85f6114400581950dbe12c4105861d089609542a183c309e2064c2388109080a157c0ae8144832b0bec228800b07060e140f18051032a087c22882a1052609542a184f1031a009c2388404854311542f2818f004d06561c183850e9e0bec22880510016065412a801705260a841a6805d0bd506561fa8194838b071424242e780f20b9a19ec3490eee0cf21dfc70507c21bba19ec34b0212044a17dc00b093505be00a816e843f1cb402180170f4e0f0c085834d043e0c2407187c7067a03b4062424f8a1a18dc210416982d216320dec491037908ce38286e3099e1aca005c00b08a2167c0f185b70dbe082428241e387060e1428241278c8e17e2005c2330892078c2d081270016082425884bb049e0d8c08f81f900860f3417c819f07de03343d585710e56191c34588130d890a1638f8012849f0d241a580d903b60a1428241e3824e08cc1c183850e9e078c38b8341049e1fa4067c207019d093e22486f50fca1d840ab81a308e2066401283bf0449078e1c283830e9e08cc22481e30a0a01cc07082ac83c708cc09384490dea1f943b0847708e211d41278347044618bc0f1424f804a08941a682b5077e03643cf806084670fd409341b98b42207c3eb824f0591049e17d85a1024e112425884b9097608243aa824f03721ddc1a441b98eaa0c840fc8363023e0f1c00a80bd078a0c140cf8139046614641f784850ae21cac0dc83e50c8e060c3454647891a1a3a1e3c07501c20d3c1668145078d049e17d81270b420d6c3ad834901be0ddc3bb87b6824f0bec30c845b00a6168425f8741024e202a17dc383070a1fac22482fb0eaa12b43c481dc88231bf437684110e11168e37787fd0b450f961f283e70c8d1fc60f787428fd70e0c1c2812706ea12fc17d845d0fca1fa600788088b5f16bc33b45538aa60a5c2e0805d0b351cb61c183850f6d046608c821485f71cb43aa42e7897204242e0834f04460f0a05dc01701c20b9c05d839505f6025205cc20901be02e2287c1ef0a1d05be0b7817c84fb1fa413e47e587060e140094431886206ca287c50f00a91a8e351859f01fa1f361c184570b6d1d8e0078013006d1a8e03c86a28a93167c173854901fa03843b146318d2219dc318865f0a2b02ac08d851483f702ac08d81fb0a291a7635086e30d1618fc339869d0d891f1624880550cbd14560d885150f611d8e1c187628f6f09540ca47a78eee088c0ca445588aa102a146c34f069203c414647a388921d523a7c0190022095422e874e824f0044380845d024d1e4e22e807304920f0a2d0c2070b41093e22d824f07851e260c6819107891a0633481b98d761a040dc86388f07057c21184048543049414985ce80a70384029839482470a44229874c80a70a840294113832a13c43a483c4817302e409181128e3f093c38f41e78f262092093c3c50286049c0f38754832b0f240ca83c28eef0b4416683c28ee30b3413a41d78026004400781d68edb12343794221844201822f1c05d00b610a226dc5b30bc6185c26d45ab8b56176c30884da807300f401c831c855b1db40f0424b862a0c5c3b8824b0eed09f613e827b055a069236ec6e3091a1b723bbc0b70b830d3c2e0834a836b06d40d84771862a0c5c11180b7069d1c8e2cf80110e021c8a1efc23f07bd0b96172843c8e830e1410484b4873f0e7c26347358b1a1c9e10487228db71b6c39183f90b3f167c07082ba8e47037c41586a28db7081c380820900261b6a351c077070a0b9c14982c88b3f11640b2859f0526102a2cac2070b291586252811e80430ae4010404f801e004c00885608043) (ReplayFast.packedGroup 6 0x16c2f581910699016e02e805b0b9e10a414984a88217010c1bf800b00b2030c0ca80c586760c240858293054a0432061c00b008611440f1811d00b20e141c1837f018605bc1a381770612025c4068087018a15cc2bd850d09f200ae389802b05be096c114417785fe07f40b9416f8216102c184818d0ba90476149815c8187013c0bb8293024a058c2e84059870a0e0c1bf83690086167c391857f0fca052400785a70b1e175c01e801b008a00b42a180430e461a8c021859f0b1a144c390857b06f215c429c85730a4207dc005825d0db6125c02c812d0372053401f852b0f7a0c3a015c6670c5a197401586628087002c021835b06ea0cdc3ad8349084a030c11a862900f201ec17483a501da018408e8529039e05bc07141cf884a076c0be40c38936002c021835b06ea0cdc1a483090eb6029c06180df0a0e075a061c2e9059a0e940618276837f0b3411185c08087010c24d40d3869604243be40c5885a12140e780c48177004c33c40ad80160cc419d80150175010e005804304360d8417c83010c3208840df80d3015a117a0dfc45b034a06fa110c2090901034e16a82cb01a5055e1a280df059200442eb40ad84361c5c0ab80ac8437010c1a4834b072a037c30c82d10436168410fc01302d9086e283845e837f168411680110ec609da015c11b037e00aa0fec10f0129075e0eb858c837b029c15641958216064615281bc80870e141c181950936010c0c884af03b907a624284830e1e0fac19186b083cb1f940b641c9864619320dec0bf044617ca0dcc29f05320e620d3c73b0e2905de085830902ba05ce0398825028609b41e2415d84920892021c043093504362f980d387e209d2062c66f07c219a205fc3f1016f010413c4043808607a2044c4a50441013e050833b0611010e10385c4806b00e4039400b8016203400580350b3e1f34393847c8017022401a80430016110c25d84b0801700d4021835b01120e043ad800b009e01dc1ae80dd00e205743f7404f80860d6c01a8725009e02dc22c81b4816f0224021835b06921d6c027803507020a2c3928099074606d204cc40d011b06f40a2404f8016010c01a808906b60e04392859f0132076439185490db607dc289801b017e107a021c04f02ee002c051803500860234221872505220d8c38b8643020a0b1c073408d806a022422187570416002c34b8333034e02dc2804043806a013c2218089008612e2036c38106920d2c14580d3020a09ca021c035009e110c0058177011a087c0368321011207e41058103021204342af871308461eec021837303720284062408d809e002c0bb808c80db072419080350112013c0bb800b03ca087c21685730af21d7c29881730e4a0a44146835104ae0b6416d86b90ed6124432f8691047e01b43e283ad04c505ce19080350112013c0f2821f085a07240bb8443001612e40cf858103f215f426985730ebe19fc389840d0ede05cc02a83930f6107960e4804f02ee002c248869883930c84027800b0df21acc1ed842d0ae614340bb86a10dde19cc40e84d882ef00d404480af88861e0c29f4099806a167c3e68734809f013c0448035001612fc0bb8457015e026425a820b021a069c3ae4099809e1ae4190800b009e05dc048809908560724248842d0af2156c2c386908393002c02787e2815f02bc027803502ee115c0dac60b09221632027c035015e002c0da809902ee10ac22b87270002004c30a804f064210b42bc855b0b0e169a0dac035001605dc22b87270a2505de0448618815f00d4044809388b21862044c0350126022425e880c811300d41c1837500160dfc190838506d2022405740e7880e05dc23d40af8642023410f842d02e610b42b885390ee902363358699011a1b9c3d986508127002c01a80930afe167c2da409386fe0dd4190800b006a0e0c1c284bf0126024435c83db085a15f4269857b06f215e42ad853106d202bc25981f9033e05cc1ed82650b7617b437186c50e0a08cc350860504a215b40e581e5053e07f42198170815f15e42ad842b08b21604128409181221a62049c375070a0e0c1bf83690113167c2c7804f0a26169c07e823f05ea15c429c830c806b024c005803506b60d242138371011102661eb83db0d5d02261f7849b012600d404c875b01be0d6c1a484bb01120bc4176829706ee081c153408989761d6c1ad87f307520ce40444099812600d41ad83490e26039c0058353036a1bcc2d986170d7e1ab437d866d064e0f6c2a381ef0ae615e42b887430a1a156c3958539012e02bc0e483390c7618940558099086608ec21841c986b61f5c18441b5891a039e049803500161be435986c50ff60f6c19384bb085a15e42ad86070b0d00d61f7803500161db410f8126806b002c01a86f90dc61acc339832b07b6072c24385790ab6002c37c86b307b6039c0c2c1f90635039e345800b0df21d5c215878f0cb100d601a849a8103038402985c3069e0b1423d8177063100d61908081001611842538713090a15e429880e7036a1db410f82650e2612142bc855b006a15c429c872b091a1afc3368685015e090c0c282e4836b1be42dd86230d8a1acc37f868b0dde087c0e440e78af2156c073876d091a1afc35683d30dd1039e37c86c50d66087c2c34081801612fc12981f9040e0824190871304360d4c24280330ae6)))) (q (q (ReplayFast.packedGroup 6 0x15c42bd80a70e86015c29c8379083610743e987c1025a130c29984c104820872015c3850706005c01a8443008200ac38b805106821cbc32281690afd00ae0208385070606d4015801700820dfc01a8081008607e434e819f0a32124431886948087110c259402b80820e141c181b5002e002c01a82170886014c015810500c205640be402b870a00d40408121002e002c020837f0112016c021808700f215cc2bd850d09f200ac04b80f3068e0fcc408408981ae1f22040c01700160cec18480a5020a09c43e5405388e606242024041870a0e0c1bf83690016005c02e8035097a167c39180bf0fca07dc2c787630bae00f40e0848504f209ec2bd82db06760de43bc81a0806b126c0058041046200d400b80810a46113c226834f00a6037c0b640818016010411a8227002e00d402e808906c61c5c18180c50102024c04c8087097207e410380a3015a0fba051c5090015020600b800b0146081c00085910f8e02f43f38080814710043ab80bc811300d40058041044e005c02e8349069618a43bb80df01b216443e38089010e028c0fc80ad0dc219c438486c30c7a1a2428c8514815b1c4c0e285730ae214843958681102a1db41e887530bce16f2051c1470ed2201a044c093012e06dc1f787130282120c2b985210a1a10642d14079890a1efc03c87850cd101e63c284cd0c71010624d8079006a002c00b805d011202c41b180990146010422680b9043d0106005801700ba00d405880a3011201e406280408147005c00580ad0145010638b805d043e0bac0208279049a091401e815b016e074433886ed0e12104411b86f70a22195a05bc141024e06140ee40b18016005c02e803500f20d2c06f83950692022410f82eb059a02da044c0350016005c02e833b0146022406f8209018a0d3c25a81bf08de09d2051c05301c2028c1a74089806a005c005805d00f20cec058836306a202ec06682eb0b2209d405e824d0126025c04482c10282049a066c01308fa00442e081f502ad031610484b881770cec08f821f05d609d411c824d0176164404b80bd019102ee0448713090a15cc28685a30282049c33986f9103a19643a8868a81630d241a5839501be0ddc0518011052e00f43b182ef0649028e17587708133002c198824a8127047c19d80c8811319c438484110a32143a03cc035002e113c03b800b0972081c38c807880730724358403587060e1401a800f0072126a02ec3ed01450076338869f003a1bb2021c6e10ce21a7c38486c30d1218f428c81fa807303843a34035870a0e0c1bf8017006a089c01c857f0b1a139c1fc83cd07a21e8c2894039806a002c118807309360e141c18038806b0e141c181e50016005c01a83410086022402e86710d3e1bb4208801d8dee007432b405d80860172044c0cf006b005c005805b006a01e6406805d849e05042b987aa80b713141f681430f2500d61f782ad0016005c1c1838500ba0c2403c803500160d1c103822504d2016a03cc44f02e61a6c111804280bb06f415683850706005c0058347008600d41f78347044a0dfc1a382ff070a1584103800b019a09ac02dc08902820ad420681270289010e0ae84c5028601ca00bc043002e0dd41ad834905161d6c392805b01ae076406e881b01760264406405b8086005c1ba875b00160d6c392838100b60cdc03c87270ff2040402e407981fa0fe423e858d0022145c2b2853480bb0e9436f84b905b61c4421587e3101a142c3b584130e26183a02dc07708b2016c02e4017802e010c03c80b10602024c3928821069502ee2fa82710abd02c603c800b002e08d4021837f07060e14007859f08b20c1c2e78347012a02a405d80a9018a089c406871101621af407187ab091215cc19185210d820ed436240b1844e02c404840bb81760094214817b02f2066409c80e3901a1c4c0f480d38ae615c4286872b036616bc3454025804a1e2420240bb89e2044c3ec83ca8163029c1b380b1103a04c4209866e81631964209865480f3002c00b8231044e010c05880e300f20c0417e809301a611f40008011062e175c05d40798f9a01e205dc7110a7a14ec2c585930176006a071c61d008502c60218017044e002c118805901620bf4388838507060dfc1f8827d006e00440b18459080a103440687ab0ae614840488731018b1dac37740bb8826029a028c3850706014400840b18e220e141c1837f0b3e1c8c36d857f0a26163400d84130bae029e058842c80b30e141c18451104a078c09282670ee5013e1dc86f8802f010c02c804f0c3a0d8400580a705f20c1405d80170c12186422b81a5001e09d42ef82588177010c02c804f0c3a0be40538361001602ec3048079034a09fc062824703ea0c5c00880b30081031602782f90086016430e8361014e02ec304800b00f2069413a825904161df205fc7cd0e4e003a03cc079052216a205dc04300161f3439187270175029e049804280bb01dc2cf80e2809f002c02c834b009e029c184833100860d2415283810e4a187412c80be809f002c1a58349054a010c14583810e4a0cec02783090cf20294391859b0c3a0c5c304825904e9016602e80590086030c028c45900a1030e1c283830369017602c8385070606d4005804306fe016406180c5070a0e0c22c810b00ba010c22c837f070a043c04a83470816063c25f864e80bb) (q (ReplayFast.packedGroup 6 0x13bc0d6408b81161252044c167025100be0f68118801f00bc007808880df003c017806e811b003c017808c813f00bc007843e813300bc27e4087801e00bc2c14023805e003c0114085805e1322041c00f05c501fe007802f0e3501e6017800f030d01a6007802f09bd019e007802f00d1019601784e080c700bc26e405b805e131a025c02f0985012620582cf0065011e0238086801f17a42e681c1001e17a42e3851b0afa11b42ed40478bba127436a4045891e0ee4366403b82ce057c03c80d105120182017c02f0bed006e00d8060805f187c03180650092019c023804b005e15141ee803b00b6120a01dc61f00b615e4268806300ca01240338047009600bc2a2861f07ba020c03f8153027617fa017c04900ce012c032804700c600bc26d85fb0c3e188c30881cd02620f9c022876702a900be311808300ce0194031804b008e0214024802f0c3616ac20983e308d6188c2fd802f0c360124025806300ca019c02385ab07c6104c2938568805f00bc04c803b0fb900be024804b00c601940338047013216ac22085fb0c46027c09c80a10a0600bc30181e10e96101408280d900210286098808300fe071c0a7409f8fba02662fd80490096018c0328067008e16ac30f83cd039a14dc26880958af21f8202dc1c30bfd00be30f850d0096011c03280670092018c2d585c90bed000e378870700b6026404f870d0e161a942b9875f0142000c02a86748007089c352857d09a615ec1bc84f90ae214e42b9852107c21ad438686e50c4e16fc2f8835106ae0d5433a868d03de025404084dd0fe2135427a852f012e00bc01f830900060cc404e86c702361e943cb8219018205c2050c0a10e15027e386870b063e1bc404f822701430f8434681a6813f0f8433a868d0e2a15cc3f8875f012e1e8402a40998e0e1c3420986f080b71bc438586e506561c1c1f4842d0af215ac12e870d0826016a04ac4130ac9005608480148127101420482d10529024604882ad06960d3416780008123037c39e408d886a0a0a045c4b30962081c020402b80621644015800080630e1c018406f87320e6c14e806e811310cc231839f01f5021e350826f00161772040c41502661ca203ec07903bd01ee22884028037035400d407981b6006a03bc09f003501d6070801a802b005407240738daa1b8c1b586c480e303b42a7406d8aee192a02ec705091e184c00586d080b71b9432d87870d69014e2f780530dfd01661c385e080a7126436a405188ae11640004043812a006a020c37b06fa000201ec445088e000201bc3cf08661aa42334033880a102c155829480630e24000402d87020e5400d401185561804008401b80e201d4039800080230fec1e1400f806200cc0d985cc80030fe425587810022003c0098051003600dc01e80410a2605242a1802d0086107c23e8001090e15cc290840f01f9014625587810082144c2248504808b0f9c188404188fa107c1ee80010086121c02085728087107c0e9847c808314340098011001e14ec23e841f07ba000407e81cd090e04c40d485790ae2134439581f70276060c1078150806f010423e40018022003c009831f025e03f40fb847d0b4e0ca40d080110026003c1798043063e00dc00084830afa134c02280c7022a16343d88203091e1e04005851e808b025c3f8859280870044009800f0086144c29d83d50a69010e00781490022004c01e83cd079101061f083f880771e2426540398716002c1c6403581f203dc0d8402d8026003c008856e805702cc19a4025897201f425a401d8ac610f200bc4ed0269002e0058017003a0dd425d8210803b00ec38b8017006a110c1b181050f761cbc012801d001600e40208071101a00ac19880b5062d00ae25c81f9020616b43898043010e1a740e2857d005a134c3d785fd015600aa021c33b01420322020c0350016005c02e801d004a00ec01c84430e2e0d8c08280410f7603ba020c2eb0522039a01dc0350e4a009400e8017088601b42c68581006a007401cc0af002d009600b8035004a0d8c38b810502b2022a016c5710e5606c4345802b892219da012c00b002e00741a580350702110c03b807b042e00ec25c80d703261a0c039401d806a005c012801d0e2e0d043224025805a030a00ec017005a002c015822706fe0da402e8035042e110c0128039003a0294259818b031e19fc0cf82d308fe102c206851905b60d1c0798115101a010438786bd0e620f442744041890a02442b9857b0a420de4398839d0db1007600b80350886002c10b805d004a00e4016802b04620e14090808900b201cc3c8840d011a007201cc10500c2068c23c4025802e002c0158231070a0e0c01a821708860c1c01d8025024202240798073068e058c2054025805a203400b80350016085c01d844300a600ac183802d04620e141c1837f06d2017401c879108f60e8c012807305b603cc27b811501521c4c0a087ab0ae215ec069872b06f212243818323073900e600b80350016085c01d844300a600ac18384ad005a0dfc206804101ae02541a680a907fe1c4c0cc813901a6079c241870f07ce00e2020c00b046201640ea403b820a1dfa016c00b005608c4113838507060dfc1b4801700ba00d422183f7067e12f42cf8723017e1b6c2a485d703ee1d542c7858d0b4e144c022802d09fe1dec01d81c103de) (ReplayFast.packedGroup 6 0xd24004848b06b6000a009c00b04de14fc005826f001e036406f83430526018400682b10c66004c0b2840b00360772007c00b04de07840af871701210026005826f01b20d14004806b06bd0026005826f001201d41a280df001e004c0cb881105661762007c00b04de002403a870901be00f41df870508561bbc1a280d908a60b5437c85b9044e0abc0308817081a0ebc2a585510a4215542bc85670776120c234814b0cb100261a2800b04de037c06c870d0e12059c3a68409085600f420682b30e0a01842ec86ef077e1f7c3a4813909e2048c16586f90c120bdc2ab855b0ab214842bc8569075e10b42338227063e098413a86b2800f014418540058daa199424a85ef0bba02bc36980050d9216940f78029090a15cc2b8850d0a7206ac004835706aa001c15b800f0cfa01340fc802506d2007403184f5003e1cfc35b87c10f16027200fc5950001003e0038009093e1b4c05780050d9200a424285790ad612542f7842b08a2110c36686d107ae07c2003c6d3015e00a4242857d09a607bc007800704321ec40c08079006a19f2003c5a5000a1b24004835506ae007403184f5001e07bc05786d3005212142b9850d035615f426985710e56045c08d8079013a001c04781b30cf9007605786d3005212142b9850d01fe192a007c0050d9200241aa8357015e1b4c01485a50096007c36540098da602bc00286c9005212142bd83790ae21cac2bc855b0ae61d7c0f78799092a12342f7848b0b4a01542068175001200ac01086a7005e0074306802706d219f401a800f0d9a1b7c03d81f9059a060c09c8542801f0f6c053806900ce15042b1836f0b0e10f420b800e804f00a400486d3000a1b2405784850ae61d7c02a802b00421a9c01781ef0f3205d428681ab0af60de42b8872b091a122c2d282e10fa601bc01380a70cf9007601480090da6001436480af090a15cc3af805500560084353802f03de14340d5857b06f215c429c8495091a1774245873f0d6e00741b482e10fa61904013401d892a177439f86b7041203d42b8872b0af2156c24685ef091602bc00286d30dbe12dc33e86cd097e029c1ed846100ce00742c3402f8da602bc00286c9090a15ec1bc84950bba0adc16e800107321cfc1b686b6801307bc05786d3000a1b240148799090a15cc3af805502ea15f4269857b06f215e42ad850d092a17bc248848b0b4a10ac228844300a21b3436880f508260f5c20b86eb008a0eec00482bf00f201a427d804b0a3a04dc017813b040900860f780af0da600143648029090a15cc28681ab0afa134c2b8872b092a1774015802103f208243d8802f04261e9433e860d022e1e7405082b700f21ea2010c005005612542f780210d6e00c401240218bde1b4c00286c9015e00a424285730ebe015412e81ef0f3205d428681ab0af60de42b88539092a00942598369097e0e641868461053a0082015c4950bde16542ee4029892a17bc2ee80050d921b4c195832d00ae1a9c31a85950055009e36980050d92072c19584850ae6143420687650d9e07bc05886930dae1694366845100f600a433e828109ae013401a817503f207fc032805b004a12cc03f856306d200c425f82dd0d6e118411e843b05850016002808b0da9001633e86d10daa001436540238b96024a00dc19702220b5c000401782ca057c01d8001050e05ac00d40058da607042d283e10826008c01380170e2a15442b5855b000a04f42b985710e620ec43cd83bd0ebe1cac09581af04020234296806d0f720a8c01b825f007d01b60f9820f00b60a64235403788261b4c1f080230ad601b2011c6d307c215e41c7867c802f1b4c1f08413071e15cc29080270af215ac3af85a5006e15dc235819d002e0a8c2cb401787c2104c1c785730a420ec42bc817f0ab615ac3af81c10102128c01a80a50046005a040c4130f7201540f98098806f1b4c1f08413071e15cc2908027076215e42b5855b006e1cc40bf85710e561d7c0e085a5053202043dc87ed00aa07cc04c805b0e6e080403f408188261b4c1f0838f0ae61484013873105320ec42bc817f0afa134c2ad856b0382128c01a80a509da13cc011809708ca0864051839706b1008e1f0838f0af215ac209855b006e15c439585730a42070404087f101d6008a013c6d307c20e3c2bc856b0ae61d7c29085a50382104c01383ab08d21f6c0cd83af053219940f787f100aa00d407580830109009e36983e1071e15e42b58413013e0af4235819d0b4a10dc36b842f0d9e1b342b9875f0a420704230866503de1fc402a80eb05460214026839103f212fc013409f8da60f841c781c1013e07bc332409f8ae21cac2bc856b0826123424587f7006a027a058c4910da9022e04585dc815f1b4c0e9864a815b1b2c00586f08157192c005865a814f04fc0ff81ae814b0edc046807f08ce0ae402240358afa134c2b8872b040200d410a408b892a17bc25d84430115028e0f980e8809b07042b9850d035615f426985710e5601340dd87a500c6023c3e840a1811e06c204bc3bb0756188202bc62b0ba6015c19182c10db2073404b8131039a07bc0d440978a1a15cc3f04095812a025c31585d300ae0c8c36c81cd0141025631585d3039a015c191831f06121b64113813107ce0ecc2a8809480af174c362867b0c921aec1f3813103de015a050c3e70262))) (q (q (ReplayFast.packedGroup 4 0x125400084510df21c24221805d07ae10ac027855d0ab6138c2bc87c3090e003c399831f06ca0e9a003c003092a000402380510412032a000c0090806000c24a80470002001c15d803100820b3c2728038800f000c0048007008e101400b84028003000c0238009080a001c201801703be000c0048403008e10140b2849504120004143828f00460014247868b0e12070416681f9000e005c37784b1001a1b1400785710e5606c439c80a90c7e01dc021400f800a123c38484950e2a121402e84bb0581003618a831d063e02a41d0400980060014247840d028a1c22003c003008e153c0018005091e011c345878d0e9a00640b38033009213ac1628003092a011c00a80f100e200142478709038207e420686ef0bc6001c004847100221be41e8838f0ae21cac0d781390111002615b8003000a123c38485bb092a01642ba8073012a1b1437c878502c215c43958539029a021a003c4bb0751000e005826f001e037c001807502ce001c20581dd09d60a6c1064007801609bc00780df000601d4003878c8007007400580090e160cfc137800f003e0a4c06c8343001a1034082805d0006026c0b2840b085608ac05540098916002c137800f00120064016801300be1cbc00d85d8803f1bbc24580ac803b002c137800f01be004c397803d0526) (ReplayFast.packedGroup 2 0x57c08380d102020184345800d090e002418f8316801b0704384400780061254023800100a20824003878d00f9001e0018047000e205c0018005091e1254000804700a2082422c870903be139408380d102021d64030868b0382000c002848f092a000422886f90012124c11782248013000c002848f0d8a)) (q (ReplayFast.packedGroup 1 0x1254000804700a2082400383fd03b9001e0038003092a011c00080510412001424784510df21c24221805d07ae10ac11c804f0ab615e40ee84e503be) (ReplayFast.packedGroup 0 0x100a6002c0f540018006001424786ef0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h61 h64 h82 h84 h89 h91 h94 h96 h106 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R (R (R (R (R Z1423 u84 84) u90 90) u91 91) u96 96) u124 124)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u32 Z1540 32),Z2742,(R Z3986 u91 91)⟩,⟨(R u7 (R u6 Z317 6) 7),Z1852,(R (R (R Z3073 u58 58) u59 59) u64 64),(R (R Z4070 u91 91) u114 114)⟩,⟨(R u71 Z714 71),(R u122 (R u106 Z2160 106) 122),Z3501,Z4161⟩,⟨(R u7 Z1118 7),Z2421,Z3868,(R u7 Z1118 7)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u65 Z1673 65),Z2782,(R Z4010 u124 124)⟩,⟨(R u106 Z451 106),(R u6 Z1924 6),(R u61 Z3167 61),(R Z4088 u126 126)⟩,⟨(R Z790 u96 96),Z2228,Z3614,(R Z790 u96 96)⟩,⟨Z1186,Z2464,Z3916,Z1186⟩⟩,⟨⟨Z164,Z1760,Z2833,(R (R Z4032 u84 84) u90 90)⟩,⟨Z552,(R u7 Z1978 7),Z3317,Z4128⟩,⟨Z921,Z2304,Z3754,Z921⟩,⟨(R u32 Z1382 32),Z2639,Z3938,(R u32 Z1382 32)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1810,Z2859,(R Z4051 u90 90)⟩,⟨Z625,Z2022,Z3378,(R Z4144 u124 124)⟩,⟨Z1041,(R u106 Z2360 106),Z3823,Z1041⟩,⟨(R (R (R Z1479 u89 89) u94 94) u125 125),Z2658,Z3968,(R (R (R Z1479 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1576,(R (R Z2751 u113 113) u125 125),Z3995⟩,⟨(R u71 (R u70 Z343 70) 71),Z1884,(R (R Z3078 u58 58) u64 64),(R (R Z4074 u91 91) u124 124)⟩,⟨(R u71 Z726 71),(R u106 (R Z2165 u105 105) 106),Z3545,(R (R Z4165 u124 124) u126 126)⟩,⟨(R u71 Z1139 71),Z2427,Z3881,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1696,(R (R Z2805 u114 114) u126 126),Z4014⟩,⟨Z474,(R u70 Z1940 70),Z3245,Z4105⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),Z2233,Z3629,(R (R (R Z840 u82 82) u89 89) u113 113)⟩,⟨(R (R Z1291 u25 25) u58 58),Z2485,Z3924,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u6 Z256 6),Z1775,Z2837,(R Z4038 u84 84)⟩,⟨(R Z576 u92 92),(R u71 Z1993 71),Z3321,Z4132⟩,⟨Z952,(R (R Z2323 u105 105) u125 125),Z3763,Z952⟩,⟨(R u32 Z1387 32),(R (R Z2644 u113 113) u123 123),(R Z3946 u84 84),(R u32 Z1387 32)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1830,(R Z2881 u64 64),(R (R Z4056 u90 90) u114 114)⟩,⟨(R u6 Z648 6),Z2042,Z3385,(R Z4148 u114 114)⟩,⟨(R Z1051 u69 69),Z2382,Z3828,(R Z1051 u69 69)⟩,⟨Z1488,Z2664,(R Z3973 u124 124),Z1488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1590 32),Z2758,(R Z4001 u114 114)⟩,⟨(R u65 Z399 65),Z1892,(R u61 (R u57 Z3112 57) 61),Z4080⟩,⟨(R u71 Z732 71),(R (R Z2194 u41 41) u59 59),Z3568,(R u71 Z732 71)⟩,⟨(R u71 Z1152 71),Z2435,Z3901,(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u106 Z1721 106),Z2811,Z4018⟩,⟨Z504,(R u70 Z1950 70),(R (R Z3258 u123 123) u125 125),(R Z4110 u124 124)⟩,⟨Z860,(R u106 Z2251 106),Z3656,Z860⟩,⟨(R (R Z1345 u25 25) u59 59),(R (R Z2563 u49 49) u58 58),Z3928,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z271 70),Z1786,Z2843,(R Z4042 u84 84)⟩,⟨Z609,(R u71 Z2000 71),Z3335,Z4136⟩,⟨Z973,Z2329,Z3780,Z973⟩,⟨(R u32 Z1392 32),Z2649,Z3952,(R u32 Z1392 32)⟩⟩,⟨⟨(R u71 Z308 71),Z1839,Z2896,(R (R Z4060 u90 90) u124 124)⟩,⟨(R u70 Z668 70),Z2051,Z3412,(R Z4152 u114 114)⟩,⟨(R u6 Z1069 6),Z2409,Z3858,(R u6 Z1069 6)⟩,⟨(R u32 Z1496 32),(R (R (R Z2695 u84 84) u114 114) u124 124),Z3977,(R u32 Z1496 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u32 Z1613 32) u64 64),Z2768,Z4006⟩,⟨Z424,(R u6 Z1918 6),(R u61 (R u57 Z3122 57) 61),Z4084⟩,⟨(R u32 Z755 32),(R (R Z2220 u105 105) u123 123),Z3575,(R u32 Z755 32)⟩,⟨Z1158,(R Z2456 u64 64),(R Z3907 u90 90),Z1158⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1746,Z2818,(R Z4025 u114 114)⟩,⟨(R Z524 u91 91),(R u7 Z1965 7),(R (R Z3263 u123 123) u125 125),Z4124⟩,⟨Z898,(R u106 Z2262 106),Z3716,Z898⟩,⟨Z1378,(R (R Z2615 u49 49) u59 59),(R Z3934 u124 124),Z1378⟩⟩,⟨⟨(R u70 Z276 70),Z1796,Z2847,(R (R Z4046 u84 84) u126 126)⟩,⟨Z616,Z2005,Z3372,(R Z4140 u114 114)⟩,⟨Z1034,(R Z2351 u42 42),Z3787,Z1034⟩,⟨Z1428,Z2653,Z3964,Z1428⟩⟩,⟨⟨(R u71 Z312 71),Z1848,Z2907,(R Z4065 u91 91)⟩,⟨(R u7 Z694 7),(R u122 (R u106 Z2155 106) 122),Z3437,(R Z4156 u126 126)⟩,⟨(R u70 Z1093 70),Z2414,Z3862,(R u70 Z1093 70)⟩,⟨Z1534,(R u61 Z2702 61),(R Z3982 u84 84),Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1541 32),(R (R Z2747 u113 113) u125 125),Z3987⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1876 u5 5),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z4071 u91 91)⟩,⟨(R u71 Z720 71),(R u106 Z2161 106),Z3509,(R Z4162 u124 124)⟩,⟨(R u7 Z1127 7),Z2422,Z3874,(R u7 Z1127 7)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u65 Z1679 65),Z2783,(R Z4011 u126 126)⟩,⟨(R u106 Z454 106),(R u6 Z1925 6),(R u61 Z3168 61),Z4089⟩,⟨(R Z791 u96 96),Z2229,Z3616,(R Z791 u96 96)⟩,⟨Z1193,Z2482,Z3920,Z1193⟩⟩,⟨⟨(R Z188 u84 84),Z1763,Z2834,(R (R Z4033 u84 84) u91 91)⟩,⟨Z564,Z1979,Z3318,(R Z4129 u124 124)⟩,⟨Z937,Z2306,Z3756,Z937⟩,⟨Z1384,(R (R Z2641 u113 113) u123 123),Z3941,Z1384⟩⟩,⟨⟨(R u7 Z285 7),Z1820,Z2862,(R Z4053 u90 90)⟩,⟨(R Z627 u69 69),Z2025,Z3380,(R Z4145 u126 126)⟩,⟨Z1043,(R u106 Z2362 106),Z3824,Z1043⟩,⟨(R (R Z1480 u89 89) u125 125),Z2660,Z3969,(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1581 u91 91) u96 96),(R (R Z2752 u113 113) u125 125),Z3996⟩,⟨(R u71 (R u70 Z344 70) 71),Z1886,(R u61 (R u57 Z3106 57) 61),(R (R Z4075 u91 91) u126 126)⟩,⟨(R u71 Z727 71),Z2170,Z3563,(R Z4166 u124 124)⟩,⟨(R u71 Z1144 71),Z2430,Z3896,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1705,Z2806,(R Z4015 u84 84)⟩,⟨Z484,(R u70 Z1941 70),Z3246,(R Z4106 u114 114)⟩,⟨Z852,Z2240,Z3632,Z852⟩,⟨(R (R Z1292 u25 25) u58 58),Z2554,(R Z3925 u114 114),(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u6 Z257 6),Z1777,Z2838,(R Z4039 u84 84)⟩,⟨(R Z577 u92 92),(R u71 Z1994 71),Z3328,(R Z4133 u114 114)⟩,⟨Z956,(R (R Z2325 u105 105) u125 125),Z3775,Z956⟩,⟨(R u32 Z1388 32),(R (R Z2646 u113 113) u123 123),(R Z3948 u90 90),(R u32 Z1388 32)⟩⟩,⟨⟨(R u71 Z301 71),Z1832,(R Z2885 u64 64),(R Z4057 u90 90)⟩,⟨(R u6 Z651 6),Z2043,Z3386,(R Z4149 u114 114)⟩,⟨(R Z1053 u69 69),Z2383,Z3829,(R Z1053 u69 69)⟩,⟨(R u32 Z1492 32),Z2665,(R Z3974 u124 124),(R u32 Z1492 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u32 Z1609 32) u64 64),Z2764,(R Z4002 u114 114)⟩,⟨(R u65 Z405 65),Z1895,(R u61 (R u57 Z3116 57) 61),Z4081⟩,⟨Z735,(R Z2195 u59 59),Z3570,Z735⟩,⟨(R u71 Z1153 71),Z2439,Z3902,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u106 Z1724 106),Z2812,Z4022⟩,⟨Z507,(R u70 Z1951 70),(R (R Z3259 u123 123) u125 125),(R Z4111 u126 126)⟩,⟨Z863,(R u106 Z2253 106),Z3661,Z863⟩,⟨(R (R Z1346 u25 25) u59 59),(R (R Z2565 u49 49) u58 58),Z3929,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z273 70),Z1789,Z2844,(R Z4043 u84 84)⟩,⟨Z610,(R u71 Z2002 71),Z3339,(R Z4137 u124 124)⟩,⟨Z976,Z2332,Z3783,Z976⟩,⟨(R u32 Z1393 32),Z2650,Z3956,(R u32 Z1393 32)⟩⟩,⟨⟨(R u71 Z309 71),Z1841,Z2900,(R (R Z4061 u90 90) u126 126)⟩,⟨(R Z682 u94 94),Z2054,Z3413,Z4153⟩,⟨(R u6 Z1074 6),Z2410,Z3859,(R u6 Z1074 6)⟩,⟨(R u32 Z1497 32),(R (R (R Z2697 u84 84) u114 114) u124 124),Z3978,(R u32 Z1497 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u1 Z1644 1),Z2770,Z4007⟩,⟨Z433,(R u6 Z1920 6),(R u61 (R u57 Z3123 57) 61),Z4085⟩,⟨(R u32 Z758 32),(R Z2221 u123 123),Z3579,(R u32 Z758 32)⟩,⟨(R u32 Z1172 32),(R Z2458 u64 64),(R Z3908 u90 90),(R u32 Z1172 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1748,Z2828,Z4027⟩,⟨(R Z525 u91 91),(R u7 Z1967 7),Z3298,(R Z4125 u114 114)⟩,⟨Z907,(R u106 Z2264 106),Z3722,Z907⟩,⟨Z1379,(R (R Z2616 u49 49) u59 59),(R Z3935 u126 126),Z1379⟩⟩,⟨⟨(R u70 Z277 70),Z1798,Z2849,(R Z4047 u84 84)⟩,⟨Z618,Z2011,Z3373,Z4141⟩,⟨Z1035,(R u106 Z2356 106),Z3789,Z1035⟩,⟨Z1468,Z2655,(R Z3965 u114 114),Z1468⟩⟩,⟨⟨(R u71 Z313 71),Z1849,Z2908,(R Z4067 u91 91)⟩,⟨(R u7 Z695 7),(R u106 Z2156 106),Z3488,Z4158⟩,⟨(R u70 Z1099 70),Z2416,Z3863,(R u70 Z1099 70)⟩,⟨(R u32 Z1535 32),Z2729,(R Z3983 u90 90),(R u32 Z1535 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1560,(R (R Z2748 u113 113) u125 125),Z3988⟩,⟨(R u7 (R u6 Z319 6) 7),Z1880,(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z4072 u91 91)⟩,⟨(R u71 Z721 71),(R u122 (R u106 Z2162 106) 122),Z3512,(R Z4163 u126 126)⟩,⟨(R u7 Z1129 7),Z2424,Z3875,(R u7 Z1129 7)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1687 u105 105) u113 113),(R (R Z2800 u114 114) u126 126),(R Z4012 u126 126)⟩,⟨(R u106 Z460 106),(R u70 Z1935 70),(R (R Z3184 u58 58) u64 64),Z4103⟩,⟨(R u1 Z795 1),Z2230,Z3619,(R u1 Z795 1)⟩,⟨(R (R Z1210 u84 84) u96 96),Z2483,Z3921,(R (R Z1210 u84 84) u96 96)⟩⟩,⟨⟨(R Z190 u84 84),Z1773,Z2835,(R Z4034 u84 84)⟩,⟨(R Z574 u92 92),(R u71 Z1988 71),Z3319,(R Z4130 u126 126)⟩,⟨(R (R Z945 u84 84) u91 91),Z2311,Z3760,(R (R Z945 u84 84) u91 91)⟩,⟨Z1385,(R (R Z2642 u113 113) u123 123),Z3944,Z1385⟩⟩,⟨⟨(R u7 Z286 7),Z1824,Z2869,(R Z4054 u90 90)⟩,⟨(R Z628 u69 69),Z2028,Z3382,Z4146⟩,⟨Z1045,(R u106 Z2366 106),Z3825,Z1045⟩,⟨(R u32 Z1482 32),Z2661,Z3970,(R u32 Z1482 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1585 u91 91) u96 96),Z2753,Z3998⟩,⟨(R u71 (R u70 Z345 70) 71),Z1889,(R u61 (R u57 Z3110 57) 61),(R Z4076 u91 91)⟩,⟨(R u71 Z729 71),(R (R Z2191 u41 41) u59 59),Z3564,(R Z4167 u126 126)⟩,⟨(R u71 Z1148 71),Z2433,Z3897,(R u71 Z1148 71)⟩⟩,⟨⟨Z88,(R Z1715 u42 42),Z2807,(R Z4016 u90 90)⟩,⟨Z490,(R u70 Z1944 70),Z3247,Z4108⟩,⟨Z854,Z2242,Z3633,Z854⟩,⟨(R (R Z1293 u25 25) u58 58),Z2560,(R Z3926 u114 114),(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u6 Z261 6),Z1778,Z2840,(R Z4040 u84 84)⟩,⟨(R Z578 u92 92),(R u71 Z1997 71),Z3331,Z4134⟩,⟨Z958,(R (R Z2327 u105 105) u125 125),Z3776,Z958⟩,⟨Z1390,Z2647,(R Z3949 u91 91),Z1390⟩⟩,⟨⟨(R u71 Z302 71),Z1833,Z2890,(R Z4058 u90 90)⟩,⟨(R u70 Z661 70),Z2045,Z3388,(R (R Z4150 u114 114) u124 124)⟩,⟨(R Z1054 u69 69),Z2387,Z3830,(R Z1054 u69 69)⟩,⟨(R u32 Z1493 32),Z2679,(R Z3975 u126 126),(R u32 Z1493 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u32 Z1610 32) u64 64),Z2766,Z4003⟩,⟨(R (R Z417 u89 89) u105 105),(R Z1900 u69 69),(R u61 (R u57 Z3117 57) 61),Z4082⟩,⟨Z739,(R (R Z2217 u105 105) u123 123),Z3572,Z739⟩,⟨(R u71 Z1155 71),Z2448,Z3904,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u106 Z1730 106),Z2813,Z4023⟩,⟨Z513,Z1952,(R (R Z3260 u123 123) u125 125),Z4112⟩,⟨Z866,Z2258,Z3683,Z866⟩,⟨(R u32 Z1376 32),(R Z2567 u58 58),Z3930,(R u32 Z1376 32)⟩⟩,⟨⟨(R u70 Z274 70),Z1794,Z2845,(R Z4044 u84 84)⟩,⟨Z612,(R u71 Z2003 71),Z3353,(R Z4138 u126 126)⟩,⟨Z977,Z2343,Z3784,Z977⟩,⟨(R u32 Z1394 32),Z2651,Z3960,(R u32 Z1394 32)⟩⟩,⟨⟨(R u71 Z310 71),Z1846,Z2902,(R Z4062 u90 90)⟩,⟨Z686,Z2059,Z3415,Z4154⟩,⟨(R u6 Z1076 6),Z2411,Z3860,(R u6 Z1076 6)⟩,⟨Z1499,(R (R (R Z2699 u84 84) u114 114) u124 124),Z3980,Z1499⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1661 u41 41) u49 49),Z2771,Z4008⟩,⟨(R Z443 u42 42),(R u6 Z1921 6),(R u61 (R u57 Z3124 57) 61),Z4086⟩,⟨(R Z786 u96 96),(R (R Z2222 u105 105) u123 123),Z3610,(R Z786 u96 96)⟩,⟨(R u32 Z1178 32),(R Z2460 u64 64),(R Z3910 u91 91),(R u32 Z1178 32)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1751,Z2830,(R Z4029 u124 124)⟩,⟨(R Z526 u91 91),(R u7 Z1968 7),(R (R (R Z3313 u96 96) u124 124) u126 126),Z4126⟩,⟨Z913,(R Z2274 u124 124),Z3743,Z913⟩,⟨(R u32 Z1380 32),(R (R Z2618 u49 49) u59 59),(R Z3936 u126 126),(R u32 Z1380 32)⟩⟩,⟨⟨(R u70 Z278 70),Z1799,Z2850,(R (R Z4048 u90 90) u91 91)⟩,⟨Z619,Z2016,Z3375,Z4142⟩,⟨Z1037,Z2357,Z3791,Z1037⟩,⟨(R (R (R Z1476 u89 89) u94 94) u125 125),Z2656,(R Z3966 u114 114),(R (R (R Z1476 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1850,Z2909,(R Z4068 u91 91)⟩,⟨(R u7 Z703 7),(R u122 (R u106 Z2157 106) 122),Z3489,(R Z4159 u124 124)⟩,⟨(R (R Z1105 u82 82) u94 94),Z2418,Z3864,(R (R Z1105 u82 82) u94 94)⟩,⟨(R u32 Z1537 32),Z2730,(R Z3984 u90 90),(R u32 Z1537 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1575,(R Z2750 u125 125),Z3991⟩,⟨(R u71 (R u70 Z342 70) 71),Z1881,(R (R Z3076 u58 58) u59 59),(R Z4073 u91 91)⟩,⟨(R u71 Z723 71),(R u122 (R u106 Z2163 106) 122),Z3515,Z4164⟩,⟨(R u7 Z1130 7),Z2425,Z3876,(R u7 Z1130 7)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1693,(R (R Z2801 u114 114) u126 126),Z4013⟩,⟨(R Z468 u90 90),(R u70 Z1938 70),Z3211,Z4104⟩,⟨(R u65 Z830 65),Z2231,Z3620,(R u65 Z830 65)⟩,⟨(R (R Z1214 u84 84) u96 96),Z2484,Z3922,(R (R Z1214 u84 84) u96 96)⟩⟩,⟨⟨(R u6 Z255 6),Z1774,Z2836,(R Z4036 u84 84)⟩,⟨Z575,(R u71 Z1991 71),Z3320,Z4131⟩,⟨(R (R Z949 u84 84) u91 91),Z2317,Z3762,(R (R Z949 u84 84) u91 91)⟩,⟨(R u32 Z1386 32),(R Z2643 u113 113),(R Z3945 u84 84),(R u32 Z1386 32)⟩⟩,⟨⟨(R u7 Z287 7),Z1828,(R Z2880 u64 64),(R Z4055 u90 90)⟩,⟨(R u6 Z644 6),Z2034,Z3384,(R Z4147 u114 114)⟩,⟨Z1048,(R Z2379 u126 126),Z3827,Z1048⟩,⟨(R u32 Z1485 32),Z2662,Z3972,(R u32 Z1485 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1589 32),Z2754,Z4000⟩,⟨(R u1 Z370 1),Z1890,(R u61 (R u57 Z3111 57) 61),Z4078⟩,⟨(R u71 Z730 71),(R (R Z2193 u41 41) u59 59),Z3566,(R u71 Z730 71)⟩,⟨(R u71 Z1150 71),Z2434,Z3898,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1720,Z2809,(R Z4017 u91 91)⟩,⟨Z493,(R u70 Z1949 70),Z3257,Z4109⟩,⟨Z856,(R u106 Z2250 106),Z3635,Z856⟩,⟨(R (R Z1344 u25 25) u59 59),(R (R Z2562 u49 49) u58 58),Z3927,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1784,Z2841,(R (R Z4041 u84 84) u114 114)⟩,⟨(R Z579 u92 92),(R u71 Z1999 71),Z3333,Z4135⟩,⟨Z972,(R (R Z2328 u105 105) u125 125),Z3778,Z972⟩,⟨Z1391,Z2648,(R Z3950 u91 91),Z1391⟩⟩,⟨⟨(R u71 Z303 71),Z1837,Z2893,(R Z4059 u90 90)⟩,⟨(R u70 Z664 70),Z2049,Z3390,(R (R Z4151 u114 114) u126 126)⟩,⟨(R Z1056 u69 69),Z2408,Z3854,(R Z1056 u69 69)⟩,⟨(R u32 Z1494 32),(R (R Z2694 u114 114) u124 124),(R Z3976 u126 126),(R u32 Z1494 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u32 Z1612 32) u64 64),Z2767,Z4005⟩,⟨Z421,(R Z1901 u69 69),(R u61 (R u57 Z3118 57) 61),(R Z4083 u114 114)⟩,⟨(R u32 Z749 32),(R (R Z2219 u105 105) u123 123),Z3574,(R u32 Z749 32)⟩,⟨(R u71 Z1156 71),Z2450,(R Z3906 u84 84),(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1742 u114 114),Z2814,Z4024⟩,⟨(R Z521 u91 91),Z1958,(R Z3261 u125 125),Z4123⟩,⟨Z868,(R u106 Z2260 106),Z3696,Z868⟩,⟨Z1377,Z2594,Z3932,Z1377⟩⟩,⟨⟨(R u70 Z275 70),Z1795,Z2846,(R (R Z4045 u84 84) u124 124)⟩,⟨Z613,(R u71 Z2004 71),Z3355,Z4139⟩,⟨Z1032,Z2345,Z3786,Z1032⟩,⟨Z1395,Z2652,Z3962,Z1395⟩⟩,⟨⟨(R u71 Z311 71),Z1847,Z2903,(R Z4063 u91 91)⟩,⟨(R u7 Z691 7),Z2061,Z3417,(R Z4155 u124 124)⟩,⟨(R u70 Z1086 70),Z2412,Z3861,(R u70 Z1086 70)⟩,⟨Z1500,Z2700,(R Z3981 u84 84),Z1500⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u65 Z1670 65),Z2777,(R Z4009 u124 124)⟩,⟨Z448,(R u6 Z1923 6),(R u61 Z3166 61),(R Z4087 u124 124)⟩,⟨(R Z789 u96 96),Z2223,Z3613,(R Z789 u96 96)⟩,⟨(R u32 Z1181 32),(R Z2461 u64 64),Z3912,(R u32 Z1181 32)⟩⟩,⟨⟨Z162,Z1754,Z2832,(R Z4030 u126 126)⟩,⟨Z550,(R u7 Z1976 7),(R (R (R Z3316 u96 96) u124 124) u126 126),Z4127⟩,⟨Z916,Z2276,Z3746,Z916⟩,⟨(R u32 Z1381 32),Z2630,Z3937,(R u32 Z1381 32)⟩⟩,⟨⟨(R u70 Z279 70),Z1800,Z2855,(R Z4049 u90 90)⟩,⟨Z622,Z2019,Z3376,Z4143⟩,⟨Z1039,Z2359,Z3817,Z1039⟩,⟨(R (R (R Z1477 u89 89) u94 94) u125 125),Z2657,Z3967,(R (R (R Z1477 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1851,Z2910,(R Z4069 u91 91)⟩,⟨(R u7 Z706 7),(R u122 (R u106 Z2159 106) 122),Z3491,(R Z4160 u126 126)⟩,⟨(R u7 Z1116 7),Z2420,Z3866,(R u7 Z1116 7)⟩,⟨(R u32 Z1539 32),Z2736,(R Z3985 u91 91),(R u32 Z1539 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
