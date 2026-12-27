import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2464787 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 15302008932) (lf 1204357) (lf 1204357)) (lf 31339772813337) (lf 119311307415701) (lf 8389566549)) (node (node (lf 117108257235091) (lf 139650191573046) (lf 117108257235091) (lf 117108257235091)) (lf 139101174472861) (lf 14832853205) (lf 1729451534465237056)) (node (node (lf 6241361941) (lf 138555109113976) (lf 6241361941) (lf 6241361941)) (lf 1459221259950293061) (lf 127558718357668) (lf 3490121)) (node (lf 6789194545579406164104) (lf 113263389532354) (lf 8389501029) (lf 3539325))) (node (node (node (lf 1188972293469110281) (lf 109961363914776) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 66524279021593) (lf 122609976533143) (lf 2039929)) (node (node (lf 47832447049751) (lf 125357211287616) (lf 47832447049751) (lf 47832447049751)) (lf 106115691405471) (lf 9298154428528259072156) (lf 3260685)) (node (lf 10805829787) (lf 1630279) (lf 66528037642343) (lf 3490135)) (node (lf 12819226791) (lf 8707854109071898132676) (lf 1135039063399170220) (lf 13422862408))) (node (node (node (lf 918828892453732484) (lf 117659019165736) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115288604825) (lf 16711885015) (lf 8389615725)) (node (node (lf 84628054252200188107210772) (lf 119860995244116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9371810785588483047582) (lf 17114587295) (lf 3211553)) (node (lf 106113677893785) (lf 8486466157489772093574) (lf 108807751488355205487820872) (lf 3457383)) (node (lf 132504104607913) (lf 8781650092566125297862) (lf 1144046262788341966) (lf 12886007872))) (node (node (node (lf 401425) (lf 126455917625396) (lf 401425) (lf 401425)) (lf 68723839311925) (lf 104576584825608357357961290) (lf 14093884496544365527102)) (node (node (lf 7969822190145161576584) (lf 131956025983066) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288670369) (lf 122060556402848) (lf 3408183)) (node (lf 819750800968704134) (lf 128107668906181) (lf 136904835899561) (lf 3473779)) (node (lf 103366442524820) (lf 1744981) (lf 132506789224625) (lf 12080783412)))) (node (node (node (node (lf 1597587) (lf 16107315312) (lf 1597587) (lf 1597587)) (lf 66524816023607) (lf 120960776315028) (lf 7852433461)) (node (node (lf 99516339658901) (lf 14362820694) (lf 99516339658901) (lf 99516339658901)) (lf 9298023808194401697964) (lf 121510733455565) (lf 3449251)) (node (lf 14832345243) (lf 117111747289283) (lf 1612349146718330950) (lf 3178833)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 62129722662989) (lf 3441023))) (node (node (node (lf 6198790635083801870468) (lf 125354526933016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101717107974297) (lf 66526426882133) (lf 16712016089)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 140200686117047) (lf 52232909938719) (lf 3211535)) (node (lf 10671579287) (lf 1468220762757857351) (lf 66527500754985) (lf 3342685)) (node (lf 1450033) (lf 6375989323) (lf 8523751535) (lf 15301910628))) (node (node (node (lf 1302673) (lf 131952670539816) (lf 1302673) (lf 1302673)) (lf 7084382990303170461848) (lf 14564368585) (lf 8389369917)) (node (node (lf 88520954929301) (lf 136353669906516) (lf 88520954929301) (lf 88520954929301)) (lf 35738356260897) (lf 14967087321) (lf 3457321)) (node (lf 7084274890716363292816) (lf 40136939708425) (lf 128108608659657) (lf 3309929)) (node (lf 8855301943827497287824) (lf 114912858317001) (lf 1144045712428351662) (lf 14630838362))) (node (node (node (lf 1450129) (lf 139650057355316) (lf 1450129) (lf 1450129)) (lf 106115557187757) (lf 122060556427466) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 869299194305052832) (lf 1876069) (lf 3522871)) (node (lf 1384489) (lf 8560226109437932765320) (lf 132506789159081) (lf 3375481)) (node (lf 1499191) (lf 51132995624981) (lf 1085498367919390896) (lf 1523857)))) (node (node (node (node (lf 1351813) (lf 16912621692) (lf 1351813) (lf 1351813)) (lf 35737953542185) (lf 1761367) (lf 2039991)) (node (node (lf 6641530511650192507012) (lf 16107651184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9298023808193998979228) (lf 139103053766813) (lf 3383707)) (node (lf 12684861589) (lf 125907840344261) (lf 15638257863) (lf 3424597)) (node (lf 15906250925) (lf 14832738507) (lf 132507057823917) (lf 1089553))) (node (node (node (lf 630801) (lf 138548666662936) (lf 630801) (lf 630801)) (lf 101717107875993) (lf 66526426882073) (lf 136904768684216)) (node (node (lf 118209782161559) (lf 119860189937736) (lf 118209782161559) (lf 118209782161559)) (lf 105015911309471) (lf 14967070935) (lf 3277079)) (node (lf 14966579351) (lf 118211393167559) (lf 62129454227497) (lf 3391845)) (node (lf 106114751783085) (lf 14966989007) (lf 7449927759) (lf 16912523388))) (node (node (node (lf 1433735) (lf 100067638165556) (lf 1433735) (lf 1433735)) (lf 105016045559963) (lf 119311307448473) (lf 16980476092)) (node (node (lf 101715094446217) (lf 125358687682646) (lf 101715094446217) (lf 101715094446217)) (lf 106115691421873) (lf 14967054497) (lf 3326257)) (node (lf 125906229502117) (lf 99135754527527676485877768) (lf 132506789404841) (lf 3457387)) (node (lf 1387172460931514421) (lf 14027432137) (lf 132507192107217) (lf 16644104312))) (node (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 103916399665309) (lf 122060489179290) (lf 8523849793)) (node (node (lf 120409073885339) (lf 139653278580836) (lf 120409073885339) (lf 120409073885339)) (lf 13624713411) (lf 1603345245998456900) (lf 3309885)) (node (lf 10920940896786848227336) (lf 1663051) (lf 8855486620552901755048) (lf 3506553)) (node (lf 170428060852246) (lf 102762974726248130400632900) (lf 958547) (lf 13422960712)))) (node (node (node (node (lf 1368199) (lf 98966247473176) (lf 1368199) (lf 1368199)) (lf 66524279119913) (lf 12617996333166656897046) (lf 1892567)) (node (node (lf 7822230220957885309060) (lf 109964048269376) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 69823216672799) (lf 16980353229) (lf 3293449)) (node (lf 1302559) (lf 8412634141899923931268) (lf 62129454243941) (lf 3359063)) (node (lf 1062952877965025444) (lf 15906513101) (lf 139104127590573) (lf 12080685108))) (node (node (node (lf 1679505) (lf 12483625000) (lf 1679505) (lf 1679505)) (lf 136902151184565) (lf 66526426767385) (lf 1040507)) (node (node (lf 7896026205551489900678) (lf 136352864600136) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 7084410014100092207262) (lf 14967038159) (lf 3490073)) (node (lf 10625612834976808796176) (lf 127007486173379) (lf 66528037642313) (lf 3539301)) (node (lf 132504104607919) (lf 16040714443) (lf 132507192058031) (lf 11275395112))) (node (node (node (lf 1695919) (lf 116560312827956) (lf 1695919) (lf 1695919)) (lf 12617998490) (lf 16711884953) (lf 2089087)) (node (node (lf 6789122479188201341064) (lf 138552827412566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115691323553) (lf 14832771233) (lf 3473717)) (node (lf 1026919682631049348) (lf 128106595147973) (lf 136905372803301) (lf 3482023)) (node (lf 103916265447573) (lf 8855378520966094717072) (lf 132507191877809) (lf 10201735192))) (node (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (lf 106115557138605) (lf 51133398294557) (lf 8389599345)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 46734412161093) (lf 128108474179749) (lf 3178821)) (node (lf 128104984289445) (lf 113813212455107) (lf 1630370142700273738) (lf 3391869)) (node (lf 855785096552431766) (lf 102762974726246480931749908) (lf 8121131109) (lf 14362484822))))) (node (node (node (node (node (lf 1597573) (lf 15435874321) (lf 1597573) (lf 1597573)) (lf 66524279136309) (lf 121510330671253) (lf 8389566517)) (node (node (lf 99516339626131) (lf 12886425664) (lf 99516339626131) (lf 99516339626131)) (lf 139100905971885) (lf 14832853197) (lf 3219847)) (node (node (lf 10805813403) (lf 139654620758136) (lf 10805813403) (lf 10805813403)) (lf 112713432342723) (lf 129757741613220) (lf 3539273)) (node (lf 8560118009301034123428) (lf 119860593524939) (lf 7315693645) (lf 3359103))) (node (node (node (lf 1188989885655154697) (lf 116558433779736) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 94300641436780481776779288) (lf 999917878962077846) (lf 8121032793)) (node (node (lf 1252030385236410391) (lf 126456722931776) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 140200686117051) (lf 1826911) (lf 3293453)) (node (lf 10805829783) (lf 47834058006599) (lf 62129454243913) (lf 3539287)) (node (lf 16040452263) (lf 1695823) (lf 1135037413527748780) (lf 14228168788))) (node (node (node (lf 253969) (lf 119858042454056) (lf 253969) (lf 253969)) (lf 136902151184553) (lf 14564384921) (lf 8389566573)) (node (node (lf 84628054252196339615170568) (lf 125358553464916) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9371806279240076607646) (lf 140202699612367) (lf 3375401)) (node (lf 10805813401) (lf 8486466157489704943750) (lf 108807751488355205487591464) (lf 3506535)) (node (lf 7084346957107568115856) (lf 1712209) (lf 1144046262788341934) (lf 13422878792))) (node (node (node (lf 663569) (lf 131953475846196) (lf 663569) (lf 663569)) (lf 68723570810909) (lf 104576584825608357357961242) (lf 17114718431)) (node (node (lf 7969822190145161560200) (lf 136354072559706) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7121298999747529801888) (lf 122060556337312) (lf 3424567)) (node (lf 1035923583082487942) (lf 128107668971721) (lf 128108474212521) (lf 3506547)) (node (lf 101167217803412) (lf 51133264076883) (lf 1085498367919587536) (lf 12214255633)))) (node (node (node (node (lf 106662426886276) (lf 16643981329) (lf 106662426886276) (lf 106662426886276)) (lf 31339772715033) (lf 118761551593620) (lf 2089209)) (node (node (lf 117108525703317) (lf 14631256154) (lf 117108525703317) (lf 117108525703317)) (lf 9298023808194401697948) (lf 139103053766869) (lf 3482023)) (node (lf 10805813397) (lf 125907840311491) (lf 196819964199015) (lf 3342673)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 68726792429645) (lf 3473791))) (node (node (node (lf 7379382255801213173892) (lf 126454038577176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106115288719529) (lf 48934106603545) (lf 16712016057)) (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (lf 140200686117039) (lf 69825364451359) (lf 3260687)) (node (lf 12819095707) (lf 113812943986883) (lf 57731273269289) (lf 3318163)) (node (lf 62126769446953) (lf 7449731143) (lf 69826572574823) (lf 15436128358))) (node (node (node (lf 1433745) (lf 136350717116456) (lf 1433745) (lf 1433745)) (lf 9150449853405433594024) (lf 16711885013) (lf 114852565098911132447113276)) (node (node (lf 101715094462613) (lf 138552693194836) (lf 101715094462613) (lf 101715094462613)) (lf 4362592317) (lf 14967087313) (lf 3522857)) (node (lf 99517413531813) (lf 57729259986953) (lf 128108608659625) (lf 3359083)) (node (lf 8855301943827363070096) (lf 14027448521) (lf 1974385) (lf 15301927012))) (node (node (node (lf 1712273) (lf 12483739702) (lf 1712273) (lf 1712273)) (lf 106115557187741) (lf 999920078253801626) (lf 140203706269886)) (node (node (lf 120407194837147) (lf 131956697071716) (lf 120407194837147) (lf 120407194837147)) (lf 869299194036617376) (lf 13134604257418583777348) (lf 3211577)) (node (lf 1333122668064800809) (lf 8560262138234951729288) (lf 136904835670185) (lf 3408249)) (node (lf 34638441930775) (lf 46734814781461) (lf 1085498367650955440) (lf 12885426193)))) (node (node (node (node (lf 1613957) (lf 17046683665) (lf 1613957) (lf 1613957)) (lf 35737953542169) (lf 48934106488855) (lf 2089191)) (node (node (lf 7822122132367603810436) (lf 16644522104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1564735) (lf 14832804045) (lf 3178761)) (node (lf 14832345237) (lf 125908377215173) (lf 131407143297191) (lf 3473749)) (node (lf 12684992677) (lf 15906480331) (lf 139104396091597) (lf 1187973))) (node (node (node (lf 147339658625040) (lf 139648178307096) (lf 147339658625040) (lf 147339658625040)) (lf 136901614297241) (lf 66526426865737) (lf 8523849851)) (node (node (lf 6715326495144419672198) (lf 125357748158536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200551866551) (lf 14967070927) (lf 3375385)) (node (lf 14966841503) (lf 127007486189767) (lf 66527500738633) (lf 3424613)) (node (lf 132503030849709) (lf 16040730831) (lf 8523735119) (lf 17046741118))) (node (node (node (lf 1695879) (lf 12483723316) (lf 1695879) (lf 1695879)) (lf 12752224443) (lf 136903762026649) (lf 16980345020)) (node (node (lf 119309428007061) (lf 126458199326806) (lf 119309428007061) (lf 119309428007061)) (lf 106115691421857) (lf 14966988961) (lf 3375413)) (node (lf 810742502202318980) (lf 99135754527527676485861384) (lf 136904835915977) (lf 3285391)) (node (lf 11363716799950966136852) (lf 132505178579145) (lf 132507192107185) (lf 16912539772))) (node (node (node (lf 84672462880915) (lf 117659958689846) (lf 84672462880915) (lf 84672462880915)) (lf 139100906021045) (lf 1810525) (lf 8523817073)) (node (node (lf 120407194820755) (lf 131956831289446) (lf 120407194820755) (lf 120407194820755)) (lf 13624729795) (lf 1603345246266892356) (lf 3277119)) (node (lf 10920940896786848227336) (lf 6107537483) (lf 9150634525732254580904) (lf 3539321)) (node (lf 1396149973103861782) (lf 102762089264516544363790356) (lf 1007699) (lf 14227767313)))) (node (node (node (node (lf 1630343) (lf 100065759117336) (lf 1630343) (lf 1630343)) (lf 66524279119897) (lf 12617969311018801217558) (lf 1892535)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 1432213955031851038) (lf 16980353181) (lf 3178765)) (node (lf 4228128799) (lf 8412670170696942895236) (lf 66527500755045) (lf 3408215)) (node (lf 11879702695) (lf 14832738501) (lf 1135039063399366860) (lf 12214902838))) (node (node (node (lf 1417373) (lf 105564391079976) (lf 1417373) (lf 1417373)) (lf 101716973658265) (lf 14564384981) (lf 8523833435)) (node (node (lf 7896026205551422750854) (lf 138551887888456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9371810785588751548590) (lf 17114587351) (lf 3522841)) (node (lf 106113677910169) (lf 7896134315035445444742) (lf 66528037642281) (lf 3359079)) (node (lf 106114751766697) (lf 14966972615) (lf 140203907735759) (lf 12080701492))) (node (node (node (lf 927837191354318982) (lf 117659824472116) (lf 927837191354318982) (lf 927837191354318982)) (lf 12752216218) (lf 136903761928345) (lf 8523735135)) (node (node (lf 7969714099905612644488) (lf 139652339056726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557171377) (lf 14564335777) (lf 3506485)) (node (lf 100617059377319) (lf 128107132035271) (lf 132506789388489) (lf 3359091)) (node (lf 101716973625493) (lf 5839167571) (lf 132507057856721) (lf 11274616849))) (node (node (node (lf 46732801155093) (lf 131953610063926) (lf 46732801155093) (lf 46732801155093)) (lf 106115557138589) (lf 68725718556749) (lf 8389599297)) (node (node (lf 981871590655615122) (lf 136355548954736) (lf 981871590655615122) (lf 981871590655615122)) (lf 55531042054213) (lf 130307497435301) (lf 3211591)) (node (lf 128105521160357) (lf 120410416455883) (lf 1941613) (lf 3416479)) (node (lf 1515577) (lf 102762974726248130400518164) (lf 8121131093) (lf 14630469649))))) (node (node (node (node (node (lf 1204359) (lf 15436226662) (lf 1204359) (lf 1204359)) (lf 35737953558569) (lf 120960776315076) (lf 7852564565)) (node (node (lf 117108525670547) (lf 13423296584) (lf 117108525670547) (lf 117108525670547)) (lf 139100905971869) (lf 16980353243) (lf 3350935)) (node (node (lf 10537361557) (lf 139654889193596) (lf 10537361557) (lf 10537361557)) (lf 117111478853827) (lf 1062977070777794724) (lf 3162443)) (node (lf 8560081976655523119240) (lf 5167996997) (lf 8389501005) (lf 3383707))) (node (node (node (lf 1188989886728896521) (lf 117657945423896) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 106115288719541) (lf 1777753) (lf 8120901689)) (node (node (lf 1252047977422454807) (lf 131954281152576) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 106115691372719) (lf 52232909938767) (lf 3326221)) (node (lf 12819112095) (lf 56630687899719) (lf 62129454243881) (lf 3359067)) (node (lf 16040583343) (lf 6376005711) (lf 1957999) (lf 14362386518))) (node (node (node (lf 647185) (lf 125355600674856) (lf 647185) (lf 647185)) (lf 136902151184537) (lf 119311441666201) (lf 8389501021)) (node (node (lf 84628054252200188107210760) (lf 126458065109076) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1581121) (lf 140202699612319) (lf 3408169)) (node (lf 12953329821) (lf 1646665) (lf 132506789404901) (lf 3539303)) (node (lf 8855234388183685070992) (lf 12396576851988690042896) (lf 1080995317645164718) (lf 14228185172))) (node (node (node (lf 1187977) (lf 136351522422836) (lf 1187977) (lf 1187977)) (lf 1423205656265465884) (lf 122610379350171) (lf 17114718399)) (node (node (lf 1269787) (lf 138553095848026) (lf 1269787) (lf 1269787)) (lf 869299194305118384) (lf 122060287901856) (lf 3473719)) (node (lf 1035927981128999046) (lf 8560262142083443769540) (lf 136905372803273) (lf 3539315)) (node (lf 103366241058964) (lf 48933972369477) (lf 1085498367919587504) (lf 12215001142)))) (node (node (node (node (lf 1122437) (lf 16644186232) (lf 1122437) (lf 1122437)) (lf 66524279136297) (lf 120960574849172) (lf 2040039)) (node (node (lf 117110136316053) (lf 15302344804) (lf 117110136316053) (lf 117110136316053)) (lf 9298023808194401632412) (lf 121510733455517) (lf 3514795)) (node (lf 12684894365) (lf 125908377182403) (lf 196819561537606) (lf 3375445)) (node (lf 11879686309) (lf 14027432139) (lf 139104396091621) (lf 3309953))) (node (node (node (lf 7379454313395251101828) (lf 131951596797976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106115288719513) (lf 66526426882121) (lf 16711884985)) (node (node (lf 100615985504407) (lf 116561655005256) (lf 100615985504407) (lf 100615985504407)) (lf 140200686117023) (lf 69825364418639) (lf 3326223)) (node (lf 14966579355) (lf 118210990497987) (lf 66528037642341) (lf 3514795)) (node (lf 1369129474381381648) (lf 14027448523) (lf 62129856897103) (lf 16107217008))) (node (node (node (lf 1695889) (lf 138549740404776) (lf 1695889) (lf 1695889)) (lf 9150418326558640242840) (lf 14564368537) (lf 139104127525053)) (node (node (lf 101715631349909) (lf 139652204838996) (lf 101715631349909) (lf 101715631349909)) (lf 35738356162593) (lf 14967087265) (lf 3178801)) (node (lf 125905692598437) (lf 99135754527527676485877828) (lf 136905372803303) (lf 3391851)) (node (lf 1482805) (lf 132505178595529) (lf 111225344864161882050265136) (lf 15436144742))) (node (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (lf 139101174472891) (lf 122060556427418) (lf 8523849849)) (node (node (lf 102814874558611) (lf 136354743648356) (lf 102814874558611) (lf 102814874558611)) (lf 869298094524989600) (lf 1603345246266916965) (lf 3178813)) (node (lf 1333122667527872520) (lf 8560262142083443769480) (lf 9150666052579048063176) (lf 3449251)) (node (lf 170428463513655) (lf 51133264076821) (lf 1085497268139327664) (lf 12886089792)))) (node (node (node (node (lf 1122439) (lf 17046839422) (lf 1122439) (lf 1122439)) (lf 66524816023605) (lf 47834326425623) (lf 2089175)) (node (node (lf 7822230218758660702340) (lf 16912957564) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35738356211743) (lf 16980353237) (lf 3211529)) (node (lf 14832607389) (lf 125908377247941) (lf 1071984270166769830) (lf 3490133)) (node (lf 15906218149) (lf 14027432133) (lf 139104396091565) (lf 10201636888))) (node (node (node (lf 1286289) (lf 98967321215016) (lf 1286289) (lf 1286289)) (lf 106115288703145) (lf 48933972287513) (lf 1024123)) (node (node (lf 7895918115861830975622) (lf 126457259802696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551866543) (lf 17114587355) (lf 3408153)) (node (lf 8191210140627843104918) (lf 127008023060679) (lf 66527500738601) (lf 3457381)) (node (lf 106114751783081) (lf 13893198023) (lf 140203907735783) (lf 1187975))) (node (node (node (lf 1433759) (lf 105565196386356) (lf 1433759) (lf 1433759)) (lf 104466222637210) (lf 16711885001) (lf 139104060407996)) (node (node (lf 101715631349897) (lf 131955757547606) (lf 101715631349897) (lf 101715631349897)) (lf 106115691389105) (lf 14832836817) (lf 3391797)) (node (lf 1026915284316102788) (lf 114912455614661) (lf 136904835915945) (lf 3408241)) (node (lf 1387172460663054356) (lf 16174948557) (lf 132507192074449) (lf 17046757502))) (node (node (node (lf 1220629) (lf 119858981978166) (lf 1220629) (lf 1220629)) (lf 139100906021037) (lf 51133398294605) (lf 8523817025)) (node (node (lf 120409073901723) (lf 136354877866086) (lf 120409073901723) (lf 120409073901723)) (lf 111063963566275) (lf 130307766132933) (lf 3350935)) (node (lf 97318121824421) (lf 6107553867) (lf 9150666052579047833768) (lf 3187075)) (node (lf 105015642742935) (lf 102762974726248130400632852) (lf 203417839370322) (lf 14228267092)))) (node (node (node (node (lf 1122313) (lf 12483493912) (lf 1122313) (lf 1122313)) (lf 66524816023593) (lf 12617996333166656798742) (lf 1761463)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 106115691405495) (lf 139103053717709) (lf 3195149)) (node (lf 4228112407) (lf 8412670172895966150788) (lf 57731273498697) (lf 3424599)) (node (lf 12819243183) (lf 15906480325) (lf 1135039063399366828) (lf 1523845))) (node (node (node (lf 1679517) (lf 109962437656616) (lf 1679517) (lf 1679517)) (lf 136901614280873) (lf 119311441764505) (lf 1007707)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 9371810785588751548574) (lf 14967038111) (lf 3162395)) (node (lf 10805829785) (lf 8486430125394151096454) (lf 62129453998121) (lf 3408231)) (node (lf 132503030833321) (lf 16040714439) (lf 140203907735727) (lf 12214919222))) (node (node (node (lf 139273) (lf 119858847760436) (lf 139273) (lf 139273)) (lf 1548349) (lf 9150562459341049888920) (lf 8523735103)) (node (node (lf 7969822190145161576596) (lf 125358956118106) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115557171361) (lf 122060556402896) (lf 3522869)) (node (lf 127005338443943) (lf 128106595147913) (lf 132506789388457) (lf 3391859)) (node (lf 103915996881045) (lf 6107603027) (lf 132507057856689) (lf 11275477032))) (node (node (node (lf 46732801187861) (lf 136351656640566) (lf 46732801187861) (lf 46732801187861)) (lf 139101174472885) (lf 68725718556701) (lf 8389533761)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 55531042086981) (lf 129757943210180) (lf 3375433)) (node (lf 101716705222793) (lf 120410282221763) (lf 7584194661) (lf 3441021)) (node (lf 35737953558581) (lf 121510599237829) (lf 8121131061) (lf 14630920282))))) (node (node (node (node (node (lf 1597575) (lf 16107044881) (lf 1597575) (lf 1597575)) (lf 35737953558553) (lf 990910679573102740) (lf 7852564533)) (node (node (lf 117110136283283) (lf 14228602964) (lf 117110136283283) (lf 117110136283283)) (lf 7084401006900703232156) (lf 14832853149) (lf 3416479)) (node (lf 12684861595) (lf 125907571876035) (lf 1892455) (lf 3342667)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 68727060930661) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 119856968712216) (lf 110512261243017) (lf 110512261243017)) (lf 101717107974313) (lf 48934106603593) (lf 13872496542763149099064)) (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 106115691372703) (lf 69825364451415) (lf 3162383)) (node (lf 14966595743) (lf 56630687948871) (lf 66527500755017) (lf 3440987)) (node (lf 1071961176731410598) (lf 7449747535) (lf 7584211047) (lf 14630821978))) (node (node (node (lf 148439304486928) (lf 126455112319016) (lf 148439304486928) (lf 148439304486928)) (lf 136901614182553) (lf 136903762043033) (lf 8389500989)) (node (node (lf 84628054252200188107194376) (lf 131955623329876) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738356260913) (lf 9371950412022486253726) (lf 3424553)) (node (lf 12953329817) (lf 44535120453701) (lf 136904835916005) (lf 3178857)) (node (lf 8855301943827497320592) (lf 12396716465226540220432) (lf 1144046262788145326) (lf 14362402902))) (node (node (node (lf 1319057) (lf 138550545711156) (lf 1319057) (lf 1319057)) (lf 106115557187765) (lf 121510733373595) (lf 17114587327)) (node (node (lf 155033153011739) (lf 139652607492186) (lf 155033153011739) (lf 155033153011739)) (lf 869299194305118368) (lf 120960776274080) (lf 3506487)) (node (lf 1035927981531652230) (lf 7969930299079227113608) (lf 136905372803241) (lf 3252619)) (node (lf 846777897163456660) (lf 48933972369429) (lf 8892402629997261095088) (lf 1523729)))) (node (node (node (node (lf 1220741) (lf 16912449553) (lf 1220741) (lf 1220741)) (lf 66524279136281) (lf 990910679573102740) (lf 2040023)) (node (node (lf 117110136348821) (lf 15436562534) (lf 117110136348821) (lf 117110136348821)) (lf 9298010295745849426076) (lf 139103053766861) (lf 3547567)) (node (lf 14832378013) (lf 117111747322053) (lf 196819964190790) (lf 3391829)) (node (lf 12685025453) (lf 13758980293) (lf 132507057823949) (lf 1106053))) (node (node (node (lf 237585) (lf 136349643374616) (lf 237585) (lf 237585)) (lf 136902151184567) (lf 48934106505241) (lf 136904835801273)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 105015911309487) (lf 69825364418591) (lf 3211543)) (node (lf 12819095703) (lf 127007083520195) (lf 62129454227529) (lf 3375461)) (node (lf 1369155863667154960) (lf 14027448519) (lf 8523735143) (lf 16644087928))) (node (node (node (lf 1302663) (lf 139649252048936) (lf 1302663) (lf 1302663)) (lf 9150449853405433495704) (lf 136903762026697) (lf 16980476124)) (node (node (lf 119307817394325) (lf 119861129461846) (lf 119307817394325) (lf 119307817394325)) (lf 106115691421881) (lf 14967054545) (lf 3211569)) (node (lf 125906229469349) (lf 99135754527523827993837576) (lf 132506789404873) (lf 3441003)) (node (lf 1387141674337476628) (lf 16174948559) (lf 132507192107241) (lf 16107233392))) (node (node (node (lf 10403094675) (lf 109963377180726) (lf 10403094675) (lf 10403094675)) (lf 103916399665325) (lf 120960977551514) (lf 8523849841)) (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 13356277955) (lf 1603340847951945796) (lf 3277117)) (node (lf 1333122668064743432) (lf 8560262142083443753096) (lf 9150666052579048063144) (lf 3473785)) (node (lf 1396149973103861782) (lf 48933972254741) (lf 1007733) (lf 13422362641)))) (node (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 31339638497305) (lf 12617996333166656897094) (lf 2089143)) (node (node (lf 7822230220957683957892) (lf 17047175294) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 69823350956087) (lf 14832803997) (lf 3227913)) (node (lf 8117414157133615939732) (lf 7822338331541218279556) (lf 1908841) (lf 3539285)) (node (lf 15906349229) (lf 14832771277) (lf 139104127590605) (lf 11275378728))) (node (node (node (lf 1417361) (lf 100066832859176) (lf 1417361) (lf 1417361)) (lf 106115288703129) (lf 66526426865689) (lf 8389615707)) (node (node (lf 7896026202252887867526) (lf 131954818023496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 140200551866527) (lf 14967070879) (lf 3473689)) (node (lf 1318945) (lf 118211393151171) (lf 57731139051561) (lf 3506533)) (node (lf 132503030849705) (lf 14966972619) (lf 132507192058063) (lf 10201653272))) (node (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (lf 104466222637210) (lf 14564270233) (lf 139104060407996)) (node (node (lf 119309428072601) (lf 136353804124246) (lf 119309428072601) (lf 119309428072601)) (lf 106115691389089) (lf 14832836769) (lf 3424565)) (node (lf 1026919682362613892) (lf 119310502125765) (lf 128108608430249) (lf 3457393)) (node (lf 1387172460931489812) (lf 16174948553) (lf 132507192074417) (lf 10200743953))) (node (node (node (lf 29139004497941) (lf 125356540198966) (lf 29139004497941) (lf 29139004497941)) (lf 139100906021021) (lf 68725718605909) (lf 8523751489)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 1613893) (lf 130307766132901) (lf 3547567)) (node (lf 101716705222821) (lf 1486237360290627659) (lf 7449976907) (lf 3375485)) (node (lf 12819292311) (lf 102762974708232082422267924) (lf 8389599349) (lf 14362001425)))) (node (node (node (node (lf 40134926082057) (lf 105563317338136) (lf 40134926082057) (lf 40134926082057)) (lf 66524816023577) (lf 12617996332616565440534) (lf 1144050660230742198)) (node (node (lf 47832447000599) (lf 119859653066816) (lf 47832447000599) (lf 47832447000599)) (lf 106115691405487) (lf 139103053717661) (lf 3244301)) (node (lf 6375596055) (lf 8412670172896167501956) (lf 57731273498665) (lf 3473751)) (node (lf 16040468655) (lf 15906611405) (lf 1080994217999302828) (lf 12885991488))) (node (node (node (lf 1679533) (lf 116559507521576) (lf 1679533) (lf 1679533)) (lf 136901614280857) (lf 14564384969) (lf 2072701)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (lf 9371810785588751483038) (lf 17114587343) (lf 3277083)) (node (lf 12953329823) (lf 8486466154191170060422) (lf 66527500509225) (lf 3424615)) (node (lf 132504104607917) (lf 16040845519) (lf 140203773452463) (lf 1523847))) (node (node (node (lf 270353) (lf 125356405981236) (lf 270353) (lf 270353)) (lf 35738221977629) (lf 1794139) (lf 8523604031)) (node (node (lf 7969822186296669536392) (lf 126458467762266) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557105825) (lf 999920078052524192) (lf 3359031)) (node (lf 127005875314855) (lf 128107132035269) (lf 136904835899593) (lf 3424627)) (node (lf 103366442524836) (lf 6107619411) (lf 132507057660081) (lf 12080021521))) (node (node (node (lf 99516071190675) (lf 138550679928886) (lf 99516071190675) (lf 99516071190675)) (lf 139101174472877) (lf 12839492372788972978204) (lf 8121098305)) (node (node (lf 4093878293) (lf 139654083887216) (lf 4093878293) (lf 4093878293)) (lf 1459212463857270853) (lf 129757943210148) (lf 3457353)) (node (lf 128104984289417) (lf 120410416439491) (lf 8389533805) (lf 3473789)) (node (lf 31339772813353) (lf 121510599237781) (lf 8389566565) (lf 15301640209))))))
set_option maxRecDepth 524288 in
private def p2464787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189a553c4850ca52a9628b8368953311042258a990ff124962fc892487ff0ffc049806f04b21fa2551c38108e12a4e546857b0b0219444084a8d952616044088a8d15262a8c40685f904ba01d421287e10436073c36a86870ed6189c545c57d1012145c5454a93954620342fc825d017a01d421280350f262a4c3f080990436073c36c868b0e6a13b429984490fe12a4e2fc825d03ba076455284ed0e621ccc34386890ed61df45538a93102211cc554c6350c952a9e2fc827d0fda087c3134aa580d2019428b853503161f72551caa308821fe2551c06b00d22a8c2bd857d101218a42f64aa380ea112c54cca990c0a1fd2550ca8d0fc12a7e2e485ea953b0c9454dc5af0a112a66212845508961fc43fa83db05f626542794a978a6a1f7254ac22505d92a4e274806b00d2019c01c80371022168c33d866d0cf21fb440a880909c60bac33485e895230314547c6df0f0a1aca546c2730fd12a2e03580690af617b2544c5f90afa14b4275434988360d24061469d8d3a011a543c09f03e124863c28920950b01a40338215040629543f649b980f626e2541c741013e1a2c37281f09503249c3134a7f8b5e142a53ec675102925b6035806912d929ee13687e8925b24b4313469b8d3600ca53cc4a309c529de251866094eb01ec0ea4a7385460ba2538c3db00f60fd2537c55704421f72536c53314d70bec2754a698526094a533c99509d5299620b83f706420bdc1b44a638ed62986343873109d9297e192841694bb16042764a5b8ed229663488a578eb617d252aca4d0fc92946528877094a7145c0348801145214b44044a51932e0fd2527c66d1029293615482ea949701a4033867b0fda192c336825d102a29261748a4785461fa2522c07b03a5290e17d84eb1483264c1f847058eea1c12145c2f1071e0c72144c28b00760a224d4ca3f1332164c4d44a3f8ca6194424f89d293ab0f544ea415f8456057c0c449998502266251ec399072a13f251bca37147712642cb864e946f26bc51b4a39828a126c2704a378c9e194424d8998946b0e7c020849b0b4528ce1cd8316946311044684a2f87360c72516c06700d61fe422084e4945716d44024a29806e00e403585a30bd9288e50f85970b32288a513c5010f51289650f85950b26288e498804114430a043294a1f8c9e194413f8930943b287445a8537108d287628e851f107924c6248893094370ee41d685ea943309040a380e0942f115c2724a1584fa0782509c4b909b92846046844d01b9271e087839f138d283e0e082e4941b17b4505c19f0bc528260ca80408dff1d6437f4a0793161daa502c193008125ee4bd85089407262c1f94a018e5e16ac4ffc6910f06198239dc6910e7614324fec76d0e39253e4a7816e93f724cc20b49f98f0a1c624fbc1ab02e527d64af872e8de71aac3a986f293e70f0c27149f1829e157427f49eb850a0a0c4f549ef864a14224f6c235137d267e11a899e93d7164c02046ad84ce077a342c0470d0a1ab24f4c73b0f0a1bf24f3c71713cb1b740e749e38d8605ba4f0c2ef0679277e07b825a93bb163c020477384fa194a365c77302de1a3e34786ca8d8f1db436349db932a256a4ecc31309f9275e2c985ec93ab163c2f649d38b26271a4bdc97b0e852746192850c939f272436249cd8342016a376c6ed04c9272e3bd86d493931dec39849c78b2a01024e2c9290d851ae639686b8938716bc28749c189261af6187840487f71dd435e43f387e617c41fd49bf83820baa4dec9430a1926ee1e785e893730f6c1fb49b78db205bc364c68b0d9126d62fa86d30f0a1d6a4d9c309080926c63298651093a127c4d7c599008126b634787169357070417449a9893a193a3bcc77b0ef1269e49486d2934b0a8c48f49a38e62142c4d0c6870e79267e0e082ec933b120423646dd8d1e1b724cdc243038206224ccc27f0081265e3468714932b0fdc4c9c7350eb21c4a4c8c1d5131f1c544c6c72d0db5262e3bd870e931324ec36c49878f0a1e0a4c2c5091307257c3b449819296189a4bfc6ff0eb21dba4bec76f0c4d25ee1a789798d1a1c024bbc66112eb1c744b9c76d0f1125c62fd8626894b0f7c2528327082d25be112896892db16d42f5496b887e12ec272494992921b524b4c27d05d9259e13e865092cb17f4313496383fe075428689618da6257e3c2873a92bb0e6c020495b8c0a0bec27849598c7a0f742fa494d87222532180c38506ee0c0438287750df1255e28084ff073a164402049558a0213fc1ce831692a30ef44a849538b0215e23a5c7850e9525460d2805a929f1cec3c286c2929b0e4c327494b8e6225263bd876a928f07b428589458dca250e3ac8740928301d41fa493f80ea075249ec0f708d924ee34587349273027c0f749378be617bc17d842707e124d620c83f512671c64348870c9263123c02046a984ee09d4020469d8d521a0e01986830d3924be2d3850a925b1dac34386d5123924ae0f6876912531e1436f49278ed21a4439d850a924b14b427649238d220c94490c73b0a11247e1338254923b17f40e8491b8d52011a48cc75b0f0a1da248bc08708152456430852110c5244e10a886c922321b4487c21d106d24364628521118d242e484886d042a2142484c20304122152483c90711da23d428c88fa920f241c474852111d5241e28d852d11e5) (q (ReplayFast.packedGroup 6 0x1d742fa4b0195fe02e402680490902131a57fc4bb102a2bdc408866d13592bf62d2857b0bd11e063c08afb8dba074257cc08d01c52bde24a80b895eb01a40338a4c95e7169c2844af1809a012c2e24aef84ba15ec3284a6586422992575c07515d52bb604381e495d70bdc205468b8c0e13b219ac7410d161b940f640b9817212ec19a4ae980d601a42f54ae58af613aa571c3f115ab257c386433581720cd44d6c60f101926862fa850b13421d72371c7890eda1b8a3c1c7890e7f1db439f475b8c0a07444c4895a866b205405c84b10ffa18ec3fa83dd0bf6296c23987f5135a205405c84b10ffa0f7431d8ad50fc2128c26486750fda1e0c3f2820315c61f642fd8a9708661fc4572867310120cd42ad88010bea1d6c34886d30e5e2b9e0ea83ef09e10cd6035806900ca0134025836d0bd60cd42e44ae580d6019428b836d066a10844028a190a521f7254bc06b00d2019c31385170ce620242f6864d0b1a0bb44008241152d2b8e2fd843700f62b861fa8ad394b21c323c1c5fb08e601ac034806715a62b843ec843700f629441fa85170e1a1a443c18673101217b42f5864d0b4a0ba4149866095c3019c0328adf816208b40704a518bf610dc03d8a510c4d2b4e033806503f6086c5694ad5817212c43fe87f5135a20542fd806900ce2b543f28ad70cea19cc3f6880904fa267c32882ed0fba163411b88010fb214d421b8add8c4e2b6e3b48ad98d221d6c4ac4ad780d2019c0fd820912d21fb256ac96f0cea1fb2569c7d9016203824b7c06900ce25ba4d6c0b9007200d425884a08173013402480b9102a131c2648485135a2044336880c95a307ec5424acf90021a344024acd83e22b2e3908ac98e5a1b9a398c06900ce1cc255cc71b0ef61d72346c3db064a0bec20b893307e102e63fa87f907b6128c239806700ca132405c89ad0d1a20343f685fb08522ae453e87690ed61a4434387190e1e2ab403a80db0fb22b1e55b8ac58c2e1f9253ec6750cf6205453e88109573019c03281fb043e03843ec4a7d80d601a431385170cfe202449ac5eb0bda16d42c688050a362002346c7f50ff226b440684290bf602e4251847300d2019c01c803514fa1f6455a8ac5096a2954250862715721f8403d8935155a027c38a87e50d1a0aa436d82e904ba074a55cc51700d601a4033827d05da0ba411a86690fba17ac55c4ac5809a012440a84c7090a2af63368810956b10a42fd83db00d2019c3b4876b0d221a1c38c870f156e2ab43f2807b0fc20894175829d0fd12956034806703f6083c52a4a7d885217ec1ed806b00ce019407080db046e09040fd80750fc21f74556870d0e1e1a4434387190ed6105c4b283210a2e14fc55a49ad8fea019405c8067135a03843ec87f908560f6c251847300d2019c026804b0092184430587e5102a131c55b84850e32204434886010e1a2ab403d8abd0fc219c43f682eb04ce0b0a4d6c0b90ff21fd4251847300d6019c032804d0f6a00d43c981fb14fa1f843048ac50fb2036c119824500ea025c3f287ed00122b1c306860b068620541b682970fe207b421386e9135a2ab2563c7f50c121fe40358065009a1ed401c8793158e0c740ea86db0d1a1c5455684270fe2154c1a18366958f0f6c2af85470fe22014213832513f727ec5564ac594fa1f8430483db08562b0e03d8aad0e1a1a4438c8a9894fb07ec1ed8611047e08e43f287d90fda027c21584190e421a34373860b102a0a5c0f94a6f86420d9a05cc09b0fea1fe41ed84a308e601ac034806700ca29bc3f08609017220342148419126a1c6403a807b0d221f64386876901c60fc40fd82f712ca145c1b787f10a7e14e429387dd1012201412085eb0fda16d453e40b98fea11cc2518a6f00921ed4561861101712b0e0338065006a1e4c56180a90466025c0714ac381361fd43fc83db00d6019c03280490f6a00e43c987e50176002403680e303f607c4373868d0e42106420f842706421fc41b6855f063a0d9a537c06700ca01243da8ac314de203430880b9047e038a537c09b0ff20f6c035806700ca01243da85fb0852106438c86910e1a1da41f882f714de02e407181fb04762b1a537c2f70ff210a42fd8ac5001202a43ec8ac914de1fc417d880103c6053c3ee8abf84422afa537c06b00ca01343da836f06ce145c1a18a6f0c4d2b26035806503f6089c563c6270fba145c29f836f0fe12b16033806500921ed405a80bb0452038a561c09b0ff201243da807500da02ec308880d085224d61ed85fb12692b064fc8768957f14fc3134abd80ea01ec0f087e0957718245384ab98a76202255bc09f08312ad61b687f095671c3404f8ab18d221c6420c47358e6a074a557c44712b52a6620c809f0c221f92549c25d03a12a3625a84e295170f6c1f84a658b4a142239ac9f90da51a261ed806b00ca1e0c3c486910d121c3438e8a648e2713b4223ca590e5d0ffe212807507fe1f6422687f50c0a2a34223845b0ff21fc41ed82fb07ee1c4c345873509e62a2c4ad4a8d87fe1f6422687f50c0a01d4212880d0886115c3fc87f107b614cc17d89da8e63291c17543ff80ea10945468a9307fe1cc454c880c955b0f6c1fa4a5393de2012398c8110bfe13a403480670cf6294c3f684ed05da1cc40fd8aab8d0e1dac31343ff817a2a3401a879307fe194a48cc5f51232) (ReplayFast.packedGroup 6 0x180c59e4b7f8f461fd41218b7d1196182c5bf4b81813e08040f88acb08392dfe33788cc96fb09b4328865305ca0b9c0c8839f021e01025bdc8cb16ef09b45bb865096f319b44654b7784da274c5bac14505d11a462fe8615117e10c404f869096e716bc46646918d22189a5b8c25d16df01d40e94b6d8cf2232c1368b6b9662194a5b4c4550c612d9e136865096cb116c3184b63828e0baa5b0c06f020a025a5afc02701b12d76543882296b7208c04f820116ad2d6637081f096af0744379c9a703e11a7e34f80328b5b027c411429b8b5a011e02386f305352d562c384ec8d231a443b44b53860e13f25a8c3d70bd92d0e11586110c2e23245a188cc96830f5c0a28b40969f04fc07a8134969b009c50c4b4b8cde232a5a4c12904b52d1e1ef88c0968b0f5c2f54b438ce619b446388cb038209b41724b418b3a17b259fc5f90bfa2cf646188591677053c35649dd862213f22cec59113b9166e2cd803f0b392ce601e803b0b3d2cde2458653057b11b42348197020e253402042bb857a015415d4b35813e10bc20d4b33893e12740204b318932126c0204b2f807a00fc1434b2d83c6077c088809292ab2554595c0130a0125663028958866b0cd428449cd80322732594c1b70b7a17aa593c5590a092c9630486071185256617d895909d624ec3b04b1b96361a2a591c7d100b52c86305861511ad2c7e083846e8f9b1f343d5800a963b273c0b74b1b9312074258cc325162f14745874b1585e20e02587c50913ea13aa55cc00f0222274a4f5c5f51572105a4bdc7a913d6217a358c01f064a25ea355c00f00261032051c04701461aac3a986b0961b16ac28547758e121a9e3ba86a7008d2c2e1f8899309e12c0628c84ea95e3148c574c32515e52b2612e864a8e231db438847338eda1cca55ecab70fc91c065648700945b2af440680b914592b5e28f84f0957b1fe430a881515562af2567c29d04a51ba637b86e8958b26143134ac384da094a3dac7930f6a002a55ac58714d52aae24285c69533250c38f4a978c7a24624b9c9730ebd171e2e380b9150b01ac03384e492df007c0b7475d8642105a3abc7590ead1a262c6806b00d215642f645c78ffa02e401a803908e6109434487f9145a10ec21f8443101a1fd425087f10fb22c041ee8b1112de20043ae86150b8d295e00f817294a7053c2a58500931b0fd438ac715131a074a2e3c3dd009601342e38b1100d601a42c685ed0ca2145c5288aa08ebb20343f88a530c2a1d72529c5170a722ba4404475d8fb20f744068b011622189c3b5877b0eba205431d8b010be925be212853305f60fc4387caab0e1d25a62128a988d131a244068039006a112c25084590fb21fd421287fd12de18243f089690fda294c305881494a70f7c2538a5292df1a244068039006a112c25084590fb21fd43fe83df084a11cc4b78815094e2b0c3f089690fda294e30887e51497027c1038ab7052e291e525872092df1a24305880c92d301a4033823912d11c76494870c8d131ff405c8035007211cc5808689094e20544b7871d09411d062ad85ec8e3b1fd438e866b0c2620143a08935926a1484404474194ae01ac03485e90af6163440084ed15b21cba38ec7f507be10940338065148e115c3f8896d14a607ec54287e115ae1f9457a87ed0cfe20242da871d100a1cf43a083250ef61d64387871f155a2c2c20d4a538fe225b4313876f0eb21d0438e861315e1291e3fa83df084a1f645888a470fda2b6c53e4a498ef61d744ac4a47949220245868b1100d2019c5234a49962201a40338935148f29443f0827d149125be3fe8689094e20545808425017201ac0348449092a1fc44088b0f0cf219ec40487ed12de28ae28b8a2a92df189c3b787590e82291c335871d8b4a16d45294719864a106a344c7fd07be2b1440a863b159e2c0421284730ce619d433688090fda204424a87f50e32115c3ec86890a2e2ad4313468980d601a403385ed15d219342d282e9052619843c486890eda01ec38e87e1156e25bc3f247198fea1884208842508e61fc422e8a970ed61da43bd87850e1e1c641f8841705ee0bec1928801100a1634589c54509f92b3e562881516021094035806900ce11cc0fd8abd092a1fd458887d908ae1fc4339867510121fb4176864d04fa17b43f082190fba15742a88ace9623087c107821b0fda1f944b787e0961701d404d80d8958b01ac034803500722b145858517162220442508679089220243f88a2b8bd6149c5154b11926a2024586c52116192b160fd8a850fc22c3c56b8ac4961f00d401c8811094219ec22687ed14aa1f62585cb010ffa0f7c21280350072189c3b487850e32105c58584a108921fc41928b0d8c262012585c4251602189c3b5877b0eba12544ac87f494af202433f8a56960317dc2fd8811092a1fd257fc32515ef105c38f8aa38eb21d04284493580d601a428b893494af291c3f6496d8a2e149c29c880512da2022525c72d0dce07ba398c00901ee2a8a36ac57d09d91a1e34386d503a11b7e1ef8ab68d231a4436f81f081732bdc4088b0115fe1fe405c84731616203433d86790fda202424087fd0c6e1cc452586910c6e0f7c2fb8a56949707ec2fb806b00d21da43bb8a4b0af617b428b8627085a16043f8855b10012c2e3058b0096131434583cb030e792c1638d8b038d0e))) (q (ReplayFast.packedGroup 6 0x10625e8c3db0e492f3e03e81d2979b049c1744019800e001400c4353803e0d4a5e5c54509fd2f1e1408999129a0e742378bc708192cde04f8830857b194c15e864e963f122c329864f032e1aac59b8b1f0b2e0104083811108de10345e4c3b716292c7e24586530c9e065c3558b37163e0444020894d08de2f1e0378b8e963f065c24586ab08121034227839d063201041788b1e978b064c0a943eb87d613c235bc6ff0d6d2f0e4c481d4978314dc4ad4bbf816203725dec8030d392eee29f88b295d727244e584f115d607525dcc07508152ede21e8404976b140427e819502a52ece2c685e29413140427e87c50b2e28225d8c2450c611ff63fe8007000a1bd25d7c94d05ea0e741cd864e975b0bf41f84bab9756087410a8834975720ec10c885497532ea4106821910a12ea641a8203106d2e9e31d888a974b0ec41dd836c9747023c13d81e09743027c20e4b9f973e20dc110881a973f083c1068816973b160443b4a578442295a5cdc8f10a6a213a5ccc59d00820c542814b9787760d0a5cacb8d172716044784b918b4e15e25c7c12d01f12e3627588f087ff0ffc4004b2b89d61d4a58dc57f0b0223aa55ac0111655290e28688f88fab004400781e28fa718cc44b40b5826202d23e8c13101751f3e298853b11d91f2e0aa81e6805b019401647c98f5e203402047c7904e027c43a47c58816044c20247c3807a03e220ac41503e11f0604387bf83c607840c981548f7b147c58d47bb8c0a290a3dcc60115691a36213868c80171eb400547b78f4a1ef23d8c7a30f751e9e3cf87b88f1f1e6c3db47858f621e123b6c7af0ed91d9e3d987668ecb1e843b247638f321d8a3afc7950ebd1d4e3d487528e5b1e5c396472b8f3a1caa37ac7a70de9016e3c9805a802b003400a402d801a00b2014c00d005100ae006802a80470174011402180ba0082012c05d0049016e3c7805a800f001c02d4005800a016a005c7cf00151ef63e3800a8f771f1400547b98f82002a3dbc7bd00151e163e9800a8edb1f4400547678faa002a3b2c7c300151d8e3dd800a8ebf1edc00547538f96002a396c7b900151cae3df800a8deb1f24005405180a2002a027c04f0015006e00d800a803300640054015802a002a029c0530015005e00b800a80671bd401946d18dea1b4234cc72b0d311a863a986a08d2f1d9c34b47258eda1d7a37bc7850e491aee37b86ba8e431cb439045f58eca17d23b0c7630be91d7e3af85f48d4b1d842fa40338d4a00ca350c6a1006525a61ed8968853716ac14d475b8a6e1d6a58dc60716352c2e3028b0a9487147452149c780ce271a5c4c2b304b52ad62918ab494a3086c528468d8c0a1a3203bc60300ed25ee2c6897a94db18145364a2980d228a25bfc51f0d1506be03081ae8273017c09c41ad80c206b21e2c06307890f1e03183c692a718d44a94b6184721ab259dc2351675278600d89e09467004c5194a2f802628ba1a1c01b06850cee00d833a867f006c19f434180360d0219ec01b06790c6e009831a805b005401643d980d60f62048c00f0121025600780948127003c0494097801e025a0e2c0690389070e03481c2839301a40e441cb80d2072a0a4c067029100a600a802880570054015495180362542059c017016502d600b80b4816f005c05b41618032058205dc01701750c5e00983168133003c04c41c780d2071a0b2c01902c9059e00c816682c700640b1431d80260c7218cc01306310c7e009831e82b300440ac4155802205520abc01102ad054e00881529683003c5b04b15871e2c52145c01305151a463fa87a30d220a7414f82a3119a2d045bf88cb04da194c328849b13a52dfe0e087c50fea1e8c33688c9048618342b38b890c612d0634882a3119a0a4c3fa87a3118e19cc33788c91196090c306860f04da2d9c5a0865316fe2cc446288bf10b212142cc85ab11822c941ef84a712e717d44b986609717009c0704b8988b21154015816703112e1e13689c705d92dfe319863b119623045bdc26d154d2db60a384e696d3138c26e814708b92d061368b3b0ca2194c3568b39073e052c0204b0d877e0ec42f54a3d8bca0ecc2f6490d804e0db23acc51916191a465a081c10376231c34887590c1a23223acc7f50f462db2348cb4103821a44462890d0eb2232451e88ac96831fd43d18b410c26183446688c90ce619b45bd88c696831a4428b87f50f4623143ac88ad16d228f4464890d07ae2d042f682e904d6167251ec6910a2e28f25b4c8c50eb222b434885171186146c4648a3d84862da23acc6910a2e1fd43d185230a4e147446388c91186070412182e504d609a4020859d147a17b23a8c7590ea12df601380e28daf1db436b477b894e23023a6c77b0e992dde08182e696d70c442824b3d825a0952348c7f50f462cf446486910ce619b446388cb03822dda5a1c3df117d2cfe1ea84e2938f19444e386528d232d0c4388b3d1192233459f81fb048208d4411869110b12cfe59e88c9119a185445f8b4310e21fd43d18b3f16d6232c33c88c703820b94175825d04ce051c42c88230406027c5ab4b6b84da0b940dd8b6a80ef01dc13181d28d4700cc39586a296b70f7c20b4b3d968621c43fa87a30486183c45f8b7d11962cf45bf88c703820b94175825d04ce21640a38b5a970b136c2f64b838bca0e642f54b3d8bfe) (q (ReplayFast.packedGroup 6 0x1c741ef88e7163e1aa45f1471d902a1ecc20d871b13962c0c31e88e717c62dc46034701813e20543d983db085601ec63a83f704ba1c343288653112e24a44d7810903de1bce14982548dab183c46d861107da007417b860d03f6090c38088bd0daa1a4c55a88f08dab181c3048c1111e10fb600e82f70c22220430688f90c1e236c315862d03f6241430186f311e20fb42bd84ff0daa20cc04f871d0e0222f418981f1119a1b841ed842b00f6262c1fb471d9066180c17b8881039a07ec40a87b311560924130814d18ea074446686d306260c5418689f9117a01043b38325166a02141ef8409091a239a36ac6f311e218ac1f6857b09fe24143018611110207340fd8245115609840e886d3125207b4149889704b6094c0c986d487db183447c83ed11fe1c7439e8c79048e213c2928c5e98f31c7437086111102183c46d81fb150e20ca608c31311991c7637988f1120a180c00e82f70c1e236c31681fb131631e4419871d11561c0445e8313119a0f6c2158c108e3b180c130871d18ea233263cc9cb120a180c0fd8245115624de13081d087db2414301801d05ee1844440860d11f2183c46d862d03f60fb445e83250e0222ac49b8247109e14ac286873d0e86262c38e89790e4223341ed842718ef2a2c1a6841708e62dbe1e184a309b924de13086031066027c63a88cd16b21c7613086030ef2272c49b8b6e8e03183c46d860d11f20c9400e82f70c2222040fd8245048620cc427809f085e14ac00f81f10e020d3a1f6c6f311e22414301801d05ee1844440860f11b607ec18988cd07b60fb445582451066027c215807b03e21c741fb43ed8c1e236c00e86f311e20c4c4668307120a180c17b86111102183447c862b0c5a07ec1308c7700fa07441ed88130da61b6c36b892913f2265c3be81f101420fb41f8847308f61a0c48d83d7064e1374251841687db0fb45544c7783f6236c63a883307b6074c36d899707f211cc1eb84e709ba03545cb836c98eb0f6c215807b0e2a0fda379c9050c06007417b86111102183430788db03f61a4c12182470de620ca637c3d706d92d5e177834294130f5c273493788e6192c31b848111cd1bce46d809f120a22ac130860303f62d5a349c8f91102204c427851f15ae1cbc39c895f12521a3c52181f102de0c9419380a1013e1a4a00ec1cd0c1a23e431581fb003a24143798603048e091442788ab04c2074436c86c912862ed447887bd0a3e15ec2c3816b0a1623fc0d485a50bc91b560838290803b225c40a87b3003a194432782751661007649b884f0c1a23e40fd88150f6615ec00e825d04ee1ef44d788f0803b24dc316862b1412183447c860f11b607ec40a87b30ca6007463a88cd11e228fc36a88fe926f183447c86111102183c46d862b0c5a07ec121824718de22aa00ec4730af60f6c47c88150f66213c63a88f10a3e2dfc39787370e72257c52c89970d1e290c49b816f0642007263ac9af18e7042412c4c6f94120734419809f18de225c63b86b50dc207bc1498c73119a10ac63a80c10592074a63bc83318de07344c589cb03a60974329847318ee23342158a7098ef102c5fb8258941320543d986070c1223c450488cc8de718b44198c6f0c1e236c3088881013e07ec48286f30c0607ec0ea4c7588560f6c36986db13f21ae420d80c306420c9400ec01d06d622f2639c40b18e32fdc12d4c6f80ea01ec20588cc934714645bf87bd0e5e09844af89290a1607c40f6811d05351b562d3851913461b52636c14f09fd31ae30384470da931a624a864f0ca6065c63480410732137427382dd024f049c0a44c698222308217fc38505fd319e30282fb07ba319622384ea98c708dc3564c61825202ca62fc92f11f113de27b84f907413176003801698b7051c0714c5987be296262bc00f0026103a509c3cf1425315621c842f11ad314e0ea898915ad314618a8b12989f15ec2764c4d894e2342625ca5918931b4c0ea4c4787aa139a622c1bf05d1310e1ee8462988306fc2f44c1f8962307a4a4c94903a530fe2968844987b01ec0614c3b818a30e635d8722986f0b9c0cd8c35831e07125dfc147045a2efa619c14709c129161098a4498630f6c41f4c2f832e0a1a1acc35905de0c62616c481081130ae29886d49853126c3294c2789c2139c1d883d8956b1154542855f156a28dc24d8a20945b019c0358a2d09c526be2cb89ae98470be41a64a8598462a12612c00f00261e8c24a840e9847019c03580b909cd308624a840895bf051c2218ade983f121415e4c1d892a194a349c6a70d26008a60dc4850962138260cc3c309cd305e2be84ea982b11d41f84c13843208444534c1180f60fda607c2f1071e0c62606c6970d3d302e1ee83f0981301d42064c07891610223aec3db0eb9301627f85030abe0c5a601c9f90df93006306861110f12ffe1ef8b0297fb0f6c20b4bf997f211a25fdc01f069d2fe6096846e97ef041403780908fc31f8400280070ec5046e08e811b01892fd60df82ea97e706fc2f64bf18b5e23d25f7c3130a092fb605880de97d70c4c2024be9861a10125b7cb6f08112f9e5838758978f122c3278653178e0af25f2c25d0ca52f8e32986510b3224c25f0c2f70a012f7e011816e97bb0f6c46d4bdb8e5e13b25ecc93b09d905ce02e806102e52f5e2d588a297ab0bec1f94bd387b6) (ReplayFast.packedGroup 6 0x984301879b0c1e1e940fe8013001e32ec2398cab0e2b01ec215871514e132ee023879f04c2180c3cd860f0f4a027c0fe8013001e103c3d1807b08561cd40e984a30db61ae4658c0c1026e13825eac00300021eae12e82610ca61e12132c43517a9011e3cd80030002004402387b30f3a09943d78b610ec61eac3c2826d196232e45538cbb0c121bd43af863b07ba338603d8c4a95670f74304842b14e2129c55947ab8002000c13287af0f561ec4009800f0896102a3d5c2650f5e011c3d987ab19c21ea2547c0c3151e07c2670c0130022140400180010ab2322a3d5c001000600443ce82650f5e2d843b18603008e1ecc3cd87ab0e721b74670872d03fe075403d8cbb0f29338600180010486338464547ab8002000c008879d04ca1ebc5b087630c06011c3d987ab0f2a091467187a105f62f043cb8ce10016161c29784ea9977116465d4ce3848a000c000845b1916337e2b286308f571e6c000800300221e7413287af16c21d8c02387b319be1eac671872d17821d942a98013001a19bc3d684551921338e0018001048615546498c8a99bf19bc3d68cdf0f2e090c670c5671925337e03d82010c06147c0ea8cd78db21b4c4a189291937142c32e81ec84cb011c3d98001000609943cc8cbf19351bc62d185e884cb1e743cd80470f66000c0008cd704ca326a2d9c5b30d4d108600980110a2e1402132c00300021cb413287a904da000c00086510b1a0e2e339800a84cb000c000866d0f0a09b4101800100061e1429a85fd0ce61eb41c589650ed627244e58a6103aa099448e438b983a1e8c21b8795028e1082132c0ff058a1e4413286f10d460e2c2784cd7808e1ecc3368cd699b70f6c58143eb87d62c0a66bc79b04061e7402387b3000600043c2826d19ae1d7c60e8aa719b533762fe8c4a99b71e8c03d85fd0006000437a863b07ba312a377c2650d421bba66bc24119ad336614f816699af1e74136800f001a00040a38c5b05ce036422182a101751086009800f001a000c0008425085210cc06d87b70eca0f5c210836699ab000400187b1089a3092669cb0319a31b840f64cbb848a316a65cc00300021ec42258c24934f269c0e94c5b801e003462d4cb1801e00340fd820104061e543d78ca588b2316a540c1e3059e0792023c0010006011c3c2879b1502182c3b685f71976184c30a8cc70f9a1e943e88cc90c4e1da44fc84a30006000425a86f507be2adc52f879519621d92023c79b008e32ec65c40478002000c30580470ed931f65238ab6808f00040018cbf0ec617f43cd8a8109461964009800f18fa184c30a8cc70f9a1e9466486270ed232944fc82c50f22106420b80a1064e011a63ec001000632fc3b185fd0c2a331c3d28cc91256189a540ca8118fa19aa540ca810f32003c00881e504ce1e72540c00300022a04667c6150f6d333628b8013002214b45134cc7800600043098cc70f99332e26284689503000c000860b0eda169430987cd198e33243cd85fd04062a02664c013001e000c0008425085232aa663c0130022145c28d8a2698d714c46354c7f80aa31fa662c51b0a15330e612878499830a8c5614cbf801e004465ec27d03c932ee0fd82030faa1e6265cc60b0f5d32de1338252996b169c4d04cb38006000423984850dea0f741fa4cb1801e00340a3845701b52ab62fd8aac87130e1c1c48a8a995f05740da81a6995b056c15281f89957102c3d84ca98c6e2c0a653c92903d932961ef83db0dea1ec4245840c994719ec3c24ca1852e07b264fc63d17fd32765318626993314d464c44218842139264dc66d0f09326610c85fd09da1cbc39c893b14b21b743b781d507ce259264bc94314fd325653a875e992700340088c8c99230f5c1b74c8f8cea1db2646c1c10315016e2de85bb00b52fb6007800d17d9322e337800a8eb709843ad4c399872030a644c3c3094611cc09b84e28e6b18241ed842b00f61cd455b4c878856292a642c2fb1615320e37481f097030c945c04c81864a0cd263fc0570b8931f6151879c98f7300c52f43b7876e11ba63cc43b081131de11f8c5f811a0782608c03d0076168a603c41b18072a6428649e9864a14ac00f850d12bb27a41a842cd813e0c94295801f166a1c7c39186c90d761ba40b880c5059a07ca36ac56506dd1aa6192842f003e2cd460183508d270a0c142804087db19443278283050a257200ec60d11f2184430788db0c5618b40fd88150f66007417b83ed0d5220cc123884f0daa23341ed86090d2623c460388bd062228144d7858d11fe149462f873d160618f44738be304ee225a502c6510c9e13fc08a8a04980f233417b83250a56143421383db0e7a1d0c4c589790e4231da36ac8f9109e0bdc40a87b30e02239c1ef86d50d2623c418988bd0c7a2e361928b098a562c224d8c73d0a191b5640a87b30c0e26c447846a987da007430688f90c22220430788db0c5a07ec40a87b30daa22ac35486070c1223c446689b1912e1c744d846a9813e0bdc3548b8d119a0f6c215807b18ea0fdc164c70d0e2e24a435d81ef059203025c6c8f105ee20543d9870111ce0f7c44b871d0ca228fc2bd88ff0a322e3431e84468e3b09d413b871c96e31ba42fa471d966601041ce864e8e032c7c24586530c9e09d413b839d00811aa604f82f7102a1ecc38088cd06260c5445e8325085e)))) (q (q (ReplayFast.packedGroup 6 0x31ea007cbed0002000c00783490f61003e3d08bed0f3e104402d87970f520084001800107c218141ed82fb0f221db429986170c361ecc3e686750f4e32fc3b18937001e1d7c22e821b14a2189c2398b6e926f00040018bed0f221db401086170f6619d43d38cbf0ec61e7c1ed805b0f2e1ea4116822b0ebe26543964011940e0fda007c00100062fb465f87630f221db43cc87ad0f2e1ea4299805b001e00340a380d900221cb410c893712962592008c021001a00440e0818103ea0baa49bc7970f52000c0008791126e1db262bc3db132b01ec4ca4bed8002000c3c28021125a1ecc3368c5697ab115466f492d8c2e00823cfc003000231d43db47958ace18c202dc02100060004212805b0f2a1e443b68bd50f6e2fb4116879f0cf619d43c287b3125a33525eac00300021e443b6805b0f2a10a43d88cd50f0a19ec5ea87a6991f19f4005405b8042016c3d1843718ad016e010805b18af18443d7405b8002000c62b8785086219b402d87b697ab008400180010c221db42188795045a2f5262bc425092a315a644c76b139229b25e0c5d109c5265630382fb132a2f02615c607185531f63cb8013001a31f25fdc51f064a0bec5fd4c7d86ce0dac1eb856e98eb18740104c5b8ad2324a612c9c909e12f562268c5a94f30f7c53c4bcf93e61daa53cc4a70831289e1e785e293e727244ad46c78d8e05ba4c8c5af15ed1f561928c068f370ee41c04797800600043c8876d0f361e14010866d0f2d1e6e00180010f221db400980110f321eb42c685028f33008433987978c2e1eca3c8c61100411b960638351026e27ca164c22d028e0b8a023c92f00150086001800105921db4023879f00421e64395879119450b26001800100421e64007801103ca0b243d98797008e19c43cf42c98006000416486e508821eda372c0030002184c3e680210f32003c00881e3047e1d7c11e872d059210943ea80470f3e1e6c22584550f461e841ed82cc86a7007c37086e50dce262c37f86b90e422a2c1a980c519122f4a3d2c13714f11e5e3cb87848f23003c008842184e60792164c00300021084164876d0f36011c3cf872b052e1ecc3ea80210f32004c00780110c2a331c3d281e50f22102c66482730f46189c3c2897b87b624ae3b5879d8c6a2c0a164c79b008e1e7c14b82c88843011c3cf8003000210843d7879d0f0a19c4164479d80421e64007801103ca1e5e139879c8f2710ac55b442180421e6400780110faa0794023879f0f26004c00180010cea19ec33f87b30f0a1eb43c88c25125a24ac313851708421e5c63e87a912f61412495c7d512561e6a496c003000210a466747d580421e640fd87d4884314d421087a88f570f7423b83f48f23000c00085f70bf6330a343c2b504a5016e30a87b28043011c3cf805b0f66000400180210f6e183c6474323834a0b0202dc0010006333c010c02100b60b2630587b280b7000c00089910f460f6c3cd80470f3e07f414b805b0f0a07b4319860916e1016e023879f0f360a5c001800113221e8c1ed860903fa016c37a863b19a5016e023879f0f360a5c4c887a30c1207f40f6848517aa1a1c370402193221e8c3cd82c90f2a011c3cf81fd000600043b6842900b6115c51389650ed224a4010824b83fa0a5405081ee8043011c3cf879b03fa26443d1800300021db421482c90f2a016c22b8a2712ca1dac4e5876913f21dbc37f87a107b607343c8800f001a24b434a891b0646105c20d83a501360d4401081690496036426b87ab123924b6023879f0f3607f44c887a3000600043b6842905921e5402d8457144e25943b589cb04be24b43d0425f8c12097c5e7492d885225943b5898b0c121e440018001125a097413087850d060be454584730ca5289e3d080130022145c2998a26925b10a4304892c926f14cc4ad44ad895a0c8c20b471583fa24da02dc1cd008e0b243ca84110e2a092c4c887a3000600043b6842907b61e6c3cf81fd0cfe19d43d687b318ea1e84648813d00b632ac1498cc712562592655c003000219ac3098cc709461f344b28ac114bd3246007800d0002004406d80bb0fa20154097861309ca19ac0b385d50bb2061263ec0030002333429987ad18ea1d925b7c76913f21dbc37f832514be2dbc1a64c75802600342b48c9093230b243ca800300020f842268cd50f0a315c24086f50c6e0f7c023879f04c2180c3cd894983fa26d40e84715801e003400080df01c61aae09180ba8593000400180470f3e1e6c0fe82c90eda1aac23985fd0f3e004c0078003000219d433d87b30f0a2f9430a8cc7081a1e943d1842900f625244b246ab80060004164876d0bfa1e6c023879f03fa1aac3d1807b086e1c5437a83dd13220fd238ac0010006011c3cf879b03fa0b243b686ab0f4619ec3c285fd0cea1ecc553825d0e2a333a538c09f07be31f2355c00300020b243b680470f3e328c1a4c4950d550b263cd80470f3e07f400180010c1e1e9404f8a711972182403d842b05921cd438a81d30692128c23986db0eca1ae422a8cb08593183c3d28a71197210ac03d86090f36027c023879f03fa2f541648cb286930f6c215807b0c120d22538c79b0c1e1e9404f80470f3e07f400180010f0a180c1308a71084a112c22a87a30f4201ec1ed834998ea074c36986db13f21ae41a44a71808e1e7c00080030f0a) (q (ReplayFast.packedGroup 6 0x192c3be877713fa1bdc55b8c430fd21f940728b888dfb2a1401a881100d601a4025804d0c16205433788090dfa17ac30685c88dfb145c0e787d9085611542ac85670a9a1fc440087dd100a2fec192873b0df90196103860100f609844d380648d130274257841887ff0bdc27e41cf8ff226b401a8811145a293a0afc09303c9019614b8938806b2aac035806700ca2a142718425094633ac2bd8689101a00d440a815f03f62c443ec844308ae11343fc87f10fea0f6c33988090b1a20041ff82fb0a660364277809b15621cba0afc689101a33ac2bd8a85084a073c400815f0bf21fe421d843f0fea1fc42998c890c4d073e344880d006a2054675858d0ce620220afcaab0ca62a84344880d100217e4555865319d615ec5428425039e057c3fa84490fe214cc64e41cf8bf210943b48a7d14f5057e1ed8689101a17e403580671556138c2518a85084a01a403289f9039e189c53e85170a3614cc29a87ed100a1fc43ee845702be2af43ec41cf8d1220345558a850ca60974675857b0ed62724536876b13961fc422b87d900f6073a01acaab0ca6184c6758a2d0092012c0268aab01721ff41ef8689101a01ac03384e309462a14402893512d220042c688090b4e33343f8844908ae1fd401a8aa092d31a244068805126a28b4024804b009a2aac05c87fd07be01ac03384e309462a1421285f912d2113422487d90fe22c4452f8cbb9582189a4b4c805145a0124025804d155602e43fe83df0d122034675857b00d6019c27184a3150a10943fa896908ae1fc452f8cb914d925a64028689101a17e449a8ceb0af62a1421287d916223272344c60b150a112c3fa84410ff20f6c22c87d908aa1fc4675806b00ce2aac27184a30d12200417d86050af613cc39789f912d11a2640a87f10ff21a2440485a9197618344024ceb9556193a674c1e300da1ed2673c0f704b1339656987aa99c714a42854cd581a60262667c04b0092013423b84b50ff933362168afe99930f6c57f4a6b8c0a14bc5354cc781ee11ba661c167030929ce034806714e532fe0ff87bc9977148c5cc4cb993921c6a53dca7b0fd928b63fc84bb145932ce58186e1127132c62fe81d4995718e45814ca381c6038403680ba992b17e42784c93811a1022648c36d16ae0dba63ec22503c131d60e085e498d309cc1294c5d8afa15e262dca7f112d307e004809297c7078c0ef811117c52fb60ef8be584de09c40204be3832e01025e3c23d047e00a255dc42b15752e662178afe94d715f45354b97873e04540204b879666126c49687ad16df09d43284b338ca6193c13b87ac96630f742198b2d96061dac4b24af587ae112426e4ad18fca0014003878e954b07042f64a8d890231e251fca37115219d44824a378cda19ec4554a35810e023c07d43b7876e11b23afc7d9000e00143af4a258c0e27aa511c1110121287e2d38af687db0d84519400180020fb2380c0010e011c76000871c8d2700043494a07800231724d7c001135d28160008c1e93a7000450249c7800231a215ec001057926a60008be29347000450f4019800200624ccc001178d25b60008b9880a30004028404f8002013a00bc001002d014e00080528037000400d49578002271a49bc001170d24c60008b328b3b00042ce492d80022cc23e4c00114451ed60008b2c8f67000451f47af800228d23d6c00113a51ea600089a88f4b000451b47a3800226623d0c00114491e7e0008930882f00044ab40418002010205cc06b00ce2a3201ac3e1007200dc01a87c9082e0134024804b0ffa0f7c05c84a315a210942fe841100d6019422e87d900f61e7c55b87e50f420da417b83f713161dac3138a7d0a761fb43ee822b15e91e8603d8ad10bfa145c313876b13962f940e9479f80d6019438d872113161dc41fb862705ee2a9220bc04d0092012c3fe83df0172128c56884250bfa0c8420b871b0e42272c3b8862712da1fc422484570fea1f64329807b04ba075a3ccc1ff1345193608380f887171254327405b8002193413e805100b60e2c11a81c5032219421c5c05b04fa1dcc00087b503be0634598405b84fa194c000827d00b60bb43da87990c9a19444d7839f0b3e06540f38147092a024a02dc27d071608e402d876c8f330e2c13e879905da08e43b6877300b7194402d876705461caa3ccc27d021e194a1c5c27d05ca0ba411c876d00021934028805307161d9c3b984cd0cd6184c2e2464d84fa19343cbc5950ca1193613e864d0ca51e4608582e88c9b00043da8b308183042407d405b80021ed402d89d30715016e326810904b21caa010c1e103ca08f40aa40138292138a007c4190f4a0302006c2a9045607e2001c09f0181000600080030042003c49687b30f221db43cc86750f5a1e9c006822b18b50036000800317da24b43d987910eda19d43d38cbf0ec6003c3cc87ad07ae1e5c3d4800d0f9a146c2fc879f0822016c39682190c4e1dbc3b4894313f2004c63e8321172e142426e865b092a121420b87a307ba1bd2009c00100062fb449687b30f221db433a87a7197e1d8c3cb87a9001a1f3428d805b0bf20864313876b1396003c2248457192a1e8a006c7a10f3e24b43d9800f17da004c006800300021e6433a87ad0f4e0f5c2a78cbf06de1d8c22484570f461d7c1ed821b00f618e466e47a18c1a1eba1a4c3250a3a) (ReplayFast.packedGroup 6 0x9d40204d3b8ca6193c13b89ae9a730dcc34e4d378da6247269ac4a7173134ce1028ca09a6317fc301885e9a5f34bc422852911d134be28d8535108d2e5e4778535109900d601a8b96978f00d45e34bed806a2fb25c3c035170d2cce01a8b32800300d40004701806a1c0238ec0350e391a4e01a8692935f00d44d74a05806a28124e9c03513a5271e01a89c6857b00d415e49a9806a26a258fc035163d268e01a89a2933300d44cc496d806a25b2002c0350009001e01a8006926f00d449b4931806a24c22cec0350b3924b601a892c8f9300d43e44ab9806a2ae23d9c0350f651ebe01a87ae8f5b00d43d647a9806a1ea23d2c0350f491e8e01a87a28f4300d43d0479f806a1e7a20bc035082d00a601a8028805700d40154951806a2542020c0350081030612c825302560302696c54f0b6e0ccc28a448d8a3613aa244c035091a12240204d2b887a102a694c10d18bd1c6621687189a4f064c0ac4d25806a1a4c3288d23832a0792690c035000e1db2591c035098613145914be3806a053c6368501073a2f8a68fc95f19fd347627084e5072e0f624a2c94503dd2f9601a8be48f97022411b87ca9a3700d4020879f06fa11a268cc035000e1cb268bc6790cf6229259ec06d01651bb60998b3c858f07fc28f860709e21cbc39c895f12521a3c36e850b0a1a07b40f8816b03a207541d5811d058e03fc35386ec9a2b00d424984970081344e244846e9a233444482863711cd3446319863b11c9343e47e863311fd343601a8005000e1caa685c20903d9342651f89009a0f220c33a88929a0b00d42c689dd13a53406121860d10c2183c42d8d0110ae340e2b5863097d700d41898beb09fa14043e2839f032a0102680c60b10d21e5443183250b56148c28480350486182c434879510c61cf44e486310ac2217c337886714d6216424a84050c9e194c1ce87a299ff14ac286479584861e5254cc325085e2bc420eca9908392aae0948aaa99fb19b44334cfb81e2096252ac56914a933e6107885099ef051c2724cf587ba2c0a679c5690bd933c615682ab0fc133be0df82ec99db04cc2714ceb806a17942f181bf07aa24b43d18656999f15ec1e185e280d701ac01a817d00513336053804e81e703cc0274cb58cde218a58bc2fb162d32b6338885499130eec3fa4c61864a16bc5874c518b5e019a5fdc2f706792e2604f8c0696630bec21383db14be2cc438d4b5585f6109c1ed83250a3a2cc438d873d14be196c2844b319392262c275864507e12c4601a856507ae115466f84dd048a090c01486d506da0bbc5174af385f62c62575c2d709c92b261ed84270f752b1e2b2845506c92af6448888d1072223c3f3879910d52ac60fe8211106d2ab62388469021203e2555c07101f12a8628e8519116d281e01a8005140d2a1643185a710c129f6055809701c529ee1c8838094eb2c1c579400f87b6027c03d842b040224e437086e713161ae439083f508e6003a4d3c9a7127129ce01a8007000a1e1252ec36b06da0e5418e4a57804e062a52ac0270311293e0d18019806a0062516c0e504b51e662c387989457149465a42cd885e0b32514c2011271170e01a8105008117062e080590b8527f63038aea93d3182459842cd840a0b324e6c52719990c063028300938b10bc4f4473584021cd24dbc60914e926b62c78c5092d314fc52b493588522ab23d5c6010f55205630381d4902308ac65643b58876308200ec60b003901261da8048901b01c4630480985ee0d92402c36b075e0dba400c035000a001c3e647f9806a001400387a68feb00d44e647f18d761c5a3f6c26d0ca51fa60b381888fcb14a453f47158c061c523eec1fd03a11f66304801f136e29d23bcc07b0402074a3bbc08d0dfb08ec0f14415882a2ada378c1ff03e1171e139865489df082c4b743eb8a3217fc5aa43a987d6075219ec58109dd0c064e484ea85e71b4c0e841cf83e227140b740b980120242035c6d516ae0db2034c5ff14b9019e102851f0a1601363a286e91941012e0ac818a80930bcc19e403787be129c52f4035839e00dc3fa8035102201ac033804b0092013454284250896113421d8449101a1f643fc87f10bee19b433d8679102a1fb44048a5500d2189c3b489f90172138c3fe84a307be2b1a0e7c0370fea12042e3406980d601a45154037806a20440e78037102a19b45428459101900e60b181f8806f073c01a8811150a116440680370cf2202201bc03500d601a401b803906020ea440285b50a8a1bc21d4c301039e2a1422b87f1145a00d440883250a2e0f6c4d886010f390c0651681cf150a116440684570fe20f6c01a88110c0201ac03485eb0b4a16d440283250a4e14243ce873c839f1f6401a88110dfa203433688150cf61fb452a86791012073c1f08a850822117421586010602145c2ad862710021dac2c08a6086031f6401a88110dfa203433688150cf61fb452a867910120f8454281cf082211741a283db08561804035806900ce2d142f685a50af628a431a84e90eee138c23985c708be185c3f2809f0ef22d644c5874d07e215e41d483008ef318d455b871b0fd21de45648a728eef00d440886fd101a19e4404866d102a01a41f08a85039e104422e867b0fda2d1431a806b0bda15ec1ed87d908561804033804b0092013425184b5199e19a43fe82e904ba))) (q (ReplayFast.packedGroup 6 0x21344e288309bcb379433887891c8539762d786609cb712d42344e59855e0acc2598e499af629cc33887f89bfb2c541788052857f193c3e18e151bfa0afc6bf8e478896391a698cd311c91393e33988909c77393c23542bf8f8638546fe82bf1c760b0a72bc8ed120222e446b88f518c316046304e558cda2252729c87f10ce236447b88310b5e28a437186609ca3220410188689c9f37d420442bf857e37f470a82a50c2238d43e18af5181e11a2726c8f1120a236c45e8b9311f2392e1928b0e9c9323bc3038866857f37f415f8dce9c7b021c02842bf8f8638546fe82bf1c7738ec0ce81a51c7a391e2048e459bea0eda721c6611c8316bc4514e3d899e17a270ac0571c2938ee02c8b1508d1375e3368dd69c2716bc47b4dfd896a37f2703c8b310ee23a44688a99105137f63e183b7025637d4234838f05e20c646fdc36108111f0e32787c296570f6c57b47c39bfa1f0c1458dfb165638ec71e8e131c820b0471c8dc905ee145c18e831b007e154c2b5815516c2381c16384b30cde00140054e418c2238ea71fc78519161d9a71ec7c31bfa38ec1458dfb0aca0c6c71e80069c772cac1458dfb1c6a384a719ca730cda3482709c28b08d138463c28e330ecd2cae6e4828b1bf60bdc28b82a31bb21fe4003800514e60c6c3a9858116561cbc4af867b1a4215942a9800b125e20026fec7c30516069414f82b5033a11bc23482510cae37f2489c91310fa07f445349139212244a6fece0f05ee145c7088dfd1a12154c7094dfd8aca153c2b48dfc9c23372428b85e9096234243068e111c3f23fc70e88db11f222f4397895f15e11f0e70f828b1bf638ec3e18e3d896611a271dc28b08dd1f0e00380050f860c7271cc4b3000d38de1928c229c6b12cc00380051af629cc719c66d0ed938c616984e69c3f193c70f4e2f8c0a17ec4764e2b8c72225a70fce1f1c5538b61ed8c6a9beb01bc6fa4e2b851611a425a8e299bf22252713c6351129389647888cd117a23e459888da9c470d8426e4dcb9c22225a60bc8ef182e23f26bfcdcb1afe240c710c66f11f5387e0d2819d1c1e17a270ecb951209386e18d831f00121f0a707c35f072a0c7a146c03d007e0a326e7cdcf1c1e24126e7cdcf11fe19f445547bd91e221a4440884f11f222ac5c981ff04c21ef270cc8bb11ee236447e8831153221fa5c0c8f3116e21ec4168b8111a935fe3368d7e9533027c54c4e179c2e17dc30188649c2f24042fe88669c2b04cc0958b1508d5383658d8e0d11dd384e6e48e071c23373c707c8fd0cee22a26e7c66f1b9d38362be88fc9c1723cc704c6771145381e48288f911fe2e54397895f125d3816438889b1186231c462883f1c0716a40334dff8c6a37fa700c5f70c0223223e9c7d31bff18e44824db59b6a23326fec5e90add37266e488ef0c0a232a6fdc133025611aa6fcc8971bef19bc4484df5820a03e26f9c8db11f2274445e4df190c2216c57888569bdf037c070810b012d37b646383db11a937ae6a88de9844a077a6f3c88907b6221a6f2c7330e7e0cf454e4de3917a213c48288f111b623e4192833d1a3e1cba6f0cd3109e12a7646888e9153a22ca6efc5f70bf223ba6eec23718bd342651b8d089bb716bc4744dd9898611a26ebc33d11d9375658d88ff11e623ac46a8dd10b5e17fc58742c791de203c47b884d10fe0b1c43347999026213c47888f910d21e644404dd391aa23fc47989911ba323cc19288b69b9f23fc33888a49b9b077c0f2823b0125372e47e89050ce624026e4c5ff0c02230a6e3c8671a2e21926e2c395062d370e078811104b137065f28cfa969304bc5a4412983420b02038c12900e202ea6dfc57d18c936f647b847711bd36ee19283db069a25e43b04db9807a00fc1474db78ab627626dac4290962236a6d9c14f046a079a614c74d0e791e9661487a49b63086c29386269b5f12f425c8d7a9b5b0e541cd84e69b5706d46d4c2a505d5369e0e08551031135de3278d770ca51e5e141879694cf18145334da58bf2189a20ac71b0dc210521dbc3b7162a11ba6d1c48b1352193c4d781070222358e1db8d6308dd368633f867911561f244824d778ee61a4c45585931aed28de51b88a70ce2240a6a9c0411aa2354a6cfc39b1aa1285e1eb8a169b3b15745f14d9b804e115c0714d998892363a6cbc67910fd36560a581e69b2712ec3354d91811a34aa6c7c54917d53636058822d03f1362e33f88629adb35b44514be197c20fda6c4c437086620826c3c9cb136d36161ec84e69b071e8c32b4d81970e225a6bfc67911fd35f60ce85e89af7001400387669af322ac6bbc67f11fd35d62f585e30322070a6b9c5b50cd535c608681489adf001c00287b69adb19ec47b4d6b873e01026b4c1130125071e0c48187031a071a6b3c67911ed359602083150809358e58a840c9ac306340e243af875e0cea6afc44d1abb34542044d5b83c607843df84f71aa1356619884229aaf09040a380dc9aab146c101862698470f6c4f549718a7e25c21c4c389184527362d789cc9aa702240f04d5184f609e40204d4f9a9a207c104881a9a9b087c107886c824f139c09384dc9a9718f44454d458f663514328864f093a1a4a6a4c27d03be19443b98195073e167a6a3c6530c9e35162c986929a8700a41b34d4184b204ac07d4d3f84d609a40204d3d84ee) (q (ReplayFast.packedGroup 6 0xbc40e482bf07360c7c70785650aa6182c74d85c116de373c14f80071d5b12cc1e04ea58e7a39e274fc8f9117a23fc44088db109e0c942d38e769c43072415f839b1c4213e42408c049c430afc6e6c39b09020c720e4c00f057e38840e48dc78f3e0fb613a89a883930fb4710830d060e13e40078c1705de0bc415f839b05ee3a7c2438041039235fa159c19d03310726243800908e6145c15a82b305463ab4003847104a206640e4817f0cca18546e683c10176371c04b84d509b2036c4898e751196240446c8d8901313a7e71084f9001e0fb460b82ef05e20afc1cd848700823a7c2388251033217847524e21857e003c750800f1c4235fc1518e7a9d5f23f433f88a89d5b0ad426180069d4721dc101885e9c430afc2408e21001e0afc750cb6f0f3d388615f839b063e153c00783ed05e20bbc7078ea106c2388475184709d5727d453f4ea7973e3aa433688cb1d4e2362754c8cd11b63a9e73e80989d4b06646be85d70782001a751cd09053a33dc74b861e9c43003c1f682f105de383c7508133096638840034ea1856a0adc00384c30b760f0274cc1bf03310fb615f848107d93a5e4068422982f04cc60b4e8391b2219c43f8a2910610fb615f8a2f1466156c1f68e82940304bc50344c9849a0bb21f6c2bf145e28cc2ad856306be13e415d800f0a2e18541cd847305ee12d424282b305460fb473a88cb11b224042148ba901310fb615182b317ca2fb40f2824f019a1392167cbe504b10aee1fe83ec8513087404c400f940213e415f839b0526003c25181331d2e0c1c74c8e2b1d4215642a38561005a12c42598487099a12142648007008206740cc82bb05120a9416788971122328c3378e52857718446a882ba9d433a6474b800f057e12146bf81331d3f12cc2658d7d000d3a7633a867311493a6e24380409d3312d40074e97857e120400782bf140213e41cd8a33180a156c25a8e829bf7232c1ed88d8801f0afc007800905e237ea74ac1e503be08a40494e938cda236c434884f119a086404c4e918cda225a747c2d309c93a366f58d089c73015c71c4e8b844e078a744c8891d0f027c40e4df19be2218a742c8bb11b223dc57888fc801f0afc2408a0109f20afc1cd851714660fb4602835f0ab6003c741c4851afd39fe2fe85fb10b139f621b84291049003e242800e813317ec3878a8a801f0e6c6028487001e39f460b8df508e22c5402c82b909ca051c16b82d303be026273ec2a91cf739fc73acd171ce9003e30a84731cf6003a736c8890852221a007c29309ca39b416b814705a6079c7398e7d1d02232c46c887f10ce003c4184e818cf2231c4168ded14a2218a73fc8a9120219fc47e4e7d9192235c43e8865001e20ba73dc2a91cdb39b44808e7591f619f44534e6d9a2e2252500c2bf09022802723cd5103c135f60d28d7c9c7301641614e159bbe23b42ff8900982f015c0958b1508e1280615f848514012c2e46488ed11ae0f6c5854a01857e0e6c18f8a2f1c1e0a2c17b8e151c8e04cc71c84a31c4e372414985171c4215942a988971bee23f460b8a0111ed396609284e49c8f0afc517828b001237ee6fd84709c4306940ce85e91afd38560048dfb096a11c26fdc109025603e2647cbe503c91e663cc88fe964711a42368c0f1bea37ea3e1c5fd0bf2217a333c9031c42240215fc64f057e13e43e18e471c2a2c8c18683b71bfa03dc3338e350ab238fa591c2bf09f21f0c7238e15164615642af8e5f198e323c71f8007096637f2647ccc7054637643fc8007191e29ca591c2bf09f21f0c7238e15164638d46fec93d1bfa11a2591c2a31645391e02c819d162a331c237805104a203c41858dca9647385415a8e4709862c8c3fc867b14e5391e15a8e15127a37f46ec87f914e619ec69047c38c9e38543e18e471cd92bb66a88aec9c4731040204a81864a26146d846b1917223d442588d7105e16bc35847c39cb21f0c70a82bf09f2388c1618059162a39b42ac85470ac2183c2378df5150239d273cca7f11ed39de0ff83349ceb39cc7138e709ce739cc465860910cd39ce301860110b139c66f3888f107228ac4484e6f912639ae3368e6a9cdb39647344e6b9196236447b88bb139b0f6c4e649c5917223d442588d7138a20ba734c8971ccf39544494c5b98b6223a711ce590f86385415286111c6a388a732c5451afd398e21684291159398672188cc9cbf0e3c17883169cb31f0c15f84f91cb20c4c18a83b70c261994305866708d22c541d68dfd01de010462085750376066416984e29cb3199c711c469162a0e3c17883ad1c460c5a719cd5103c91f0e32787c29b97066402047c38f860afc71985591b95390e45e842711b5287e45e88ff11b623e419283db143d38ce3e18d089bcb17ec2fb88ca8f8712d43e14de39bce220c444886b110a223c41c82cd103931de45f8871115a23144118a99118d27fe44e889911462bc445247c38c2e11b4234812b162a195602c82b8857f0a4c17b85171c2a0afc1db80f704a219546fe846909461f0c14f82a31bfe31dc2598d7b000e29cc3a9860d067a200439785af13fd31de2598e331af51f0e3e182bf076e03dc6fe84690946094432a80f11c2a0a4c17b8e591cb60b04191819d00a20c141848041033212c4684860d1b9e37fc28b85670bd2055c1e18c771bc6379446c88bb11ee) (ReplayFast.packedGroup 6 0xc6e18d8c63089630b4043808f0c163bec079862b0b8e3c0418c803f072a38fc2b3815516c2049a780c5651c7d18ae27c83150c562fb272dc2671bb9344e2c088a098c70c6c0798e5b06c210047808c0f198e344c5fc85c718c53c0627c8315191d396e18d80f30b8e003c2bac4090aea021c7808c0f1a262fe4631ce5b18c53c0618782be8aeb0c5415f431b81e6003c18d838f87360afa18dc57506c20c6c27c80f3001e0e3c6638f010c5e11643da4f01801e03cc1c78cc70aea0d8418d8317007a13e40af85c71cb6342277bc943153515d6079800f071e15d418d8ef70aca331c2e3860b1c7d3bde079800f0b8e15d47078cb71c423422628c8d31082227462888729de703d425b846a8aeb03cc27c85750ab22d842e38eaf8c16373a71ec8710c0221fa6eac9050c0223322bac0f3001e0e3c2e385750a920c5c1ca861301e6331c26e8ef318c7014471a457581e6003c1c785c70aea13e42ad8317007a318c663815f1a11318e2ad8e3c82bf099c631815e8aeb03cc2e3800f1baa15d459d8d0901e6003c6ea8e3d862e0e54710c4b509b9375618882be871f0e3c15fcbe504a503ce14682bf01e52af675e8408857718ac77b819303c103ce0798abd0576153471442bb81e63c042258c2d051a373415d8565181e3af215dc0f31e02112c616828d1b9a2af417b85170576303c18c83951c423abc25984b7191638f46988e1f112a19bc6ea42bb81e60a342b58f030c220aea781cf01061e03cc2258c2d001e023c0208f0304723544172818d03bd3c0e55e8dce9e030a3455e80f30636159471442bb857622526adc56b04723af46ad428d851a368c14680f30abe28cc3274ee18a16234a50fca1f11990a3614684811dc13bde31581e29dc30a34079844b1cde1022757c4b11c4139c63378e18970322dc46a8863105a10bc5c04e6f9d7a0edc58a80571be90a3607984f9180a389c2af8e5f146615842a3855909f20a347378e709d0319bc6f64e6f8abe397c27c82391d7a078a146ce270ac2151c2ac828d1cde39c6739860f1ce139be75e81e4957b182c07942bb957a214a0e4c1e503be08fc04940f381e6121407981c9057635fc240855b14652bb6576876c9a2f0f6c20983f0951b225c3388882857703cc15d81c909f2145c2408a330c2a0d7c2b1855b11260e6c243804109023b6c25a847305ee139430b8a8d19ee3b8c5cf86270ed6262c5628d5103be0b840cc4ac59d023b52546cd171d5d03ce3278ee10392145c0798ef70ab615142ae8ac51cde2a344498e551dff240c47c884f117a220446d8ef5041a3a36216832517e939be0e48ef70ab639bc72f8c19896211a25facedf0c4d2b1630e8ee103923bdc0078e6f062a15142ae855b09f20bdc28b8e8d1a122b1445c89031832109462a8409105e022c116814717ea25b260cc8f511ae22e41928a9b0e8625e4358834d089a051c60c4ac59c2e225c33688f711b2213445d88670b5e10b410c832515893bf62f082ea9d733ae462a8431115d3bee2268c929cdf072477b855b062e0e547708545112e34245b484a31cdd39162d7888e951b391454640f380ae2c540794ef98ede37ce4a18df29def3b846bf40f3896e03ca5eecbdd11993bce25b8ef308d503ce079846a9deb240c2fb89049de704842714ef18116357a777c1b103312f5e5eb88a49ddb063c1474eeb9abe093a774c21d10713b9e4698ab710553b9651588169dc739f446b88c9085620ba73ece7d117e10c44114ee1801e12d4261846896ef041c5bb4edf8ede250c67f4edd90de297c43c479182221e4276dce011bca2402261cb151d96130c3354ed98bf2230a0e4c2bf03913b5e101821b1035322e0028a73191635ea76ac8d91196219c4dc883086a712d46bf41c983920d4c6bf4ed38296077a036c06d002d3b46337887a9d9f19bc4524ec987b631921a9cdcd1d9212d41a94ecd86a60edc3e084089d970ee458a4ec9945e0a2c72d4ec791e217e44814ec591da181c4324ec391060a5c4354ec1827e282275fc06715a13af623487c108dd3aee02780f898b71cf462d47c1825a37d20e4c1c9057f28a432741c9857e0bdc28b81c90a9e225c3e08eb591da240447a89239d560cf23e0ce55112d072615f87c1096212cc25b82f70a2e0c641ca8eb50aa2072468481c10bd2169444a866d1bae22e447a88d712461cba3c1c7830cc13ae6412842d1041072670a8e4d1af616940e44eb5896e15cc6848e35182f16e460b47c19a26373475846ab81c61f0435580de9c3b385448188811c3a20cc49d820f12f93ac61b0835f09b938ee0b281a69c4311ac26f81211c75344e6078319073611a2514c48b145d0afe15f836106be28a2665c5bd182f06e42f44b23800a03e2514c4b51b9a13721a9c4691646015c58a42bf8c26303c18c831b0ae600f41ca839b1a26376466580f9000a16f40e4c1b70bd1003e17b851705260afc1cd800f0392388417882ef182e3ac427c8307061a15642a385610c22182c2e0802d1d363ad400382c116ce09a45b08e7309660f041e184d509b2066416a860f19463a7c354866f119622ec426887f11b2219c41881ff084e28a404f83528d5323cc45b884911aa21ec6f686a910593ade2d485af11e53a7e74f88689d6b0a7c15982751b9d3ac615f84811d613ace11c81e09d63003c7108c1705de))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc05a800f08e2042407c805700aa069c14485c50cd50a26065828d05e203cc0d3861508e2002405a810901f204843268edb060e11cc00782f70a2e157433586170b4a17542eb84e5084a0a2417581fb1126189c3b789431dc2026446289ef11590a2644982c90cf6232c426828911b10b2644d889d10da37f404c41a79afe032c14682f101e6002405a864d05de13e4007851708e2042407c812100aa015c1cd80411db60bdc2e481a71a1206fc175819903f6354444b88930c3e08b477186270ed6262c3368ed4834f0e6c08480411556108c26a8c411a11032e0d3860b0196371c05a40cb819602d41cd800f1e0a39ea0d3c0cb09f2193407980b507360bdc0d385610abe301472f800905de1844238810901ea0fb424282c88d532f7474242c98212002404b85c1005a145c6ff860f00e239cc6e78ecd000e0f041e184d509b2036c35482c90cde318c5ee8e0687db2f940e442c991962b541f188d8834f02d424280cb1afd059626c82e88197193407980b50736003c2ac855d0ab6032c18b861704b638b40b2810901ea001c02085bd0366069a065c64d01e602d41cd855b1cbe0c5c00482ef08e2042402080cb07da0b22065c4f917ca323c74a8bed0126034c06584230c3d0b2632680b50736156c72f80f308e20424020855d08e6003c17b85171a1206fc69f8e6705ca187416481fb1dc60994358866d1ce3232c04c88d89ccf06fc69f82e905ca051c1264e2f879e3ab2716c5bb0cd5386e1928ede9ab7006c00b842282f706fc69f819881e702d41cd80f30c9a05ec592c5470aa60c7a0bdc0f30c1602d41cd80f30c9a2af40078b25063e0c742b5817a964b03cc05a839b0c9a2af400784f90ac230140bdc485090e34046e780410b8205ea55ec5590aca0c7a20ec9ef064a1072514cb2510b2181442f417b8362184471d40f3816a12141a984b1096a02d41cd84870082133426580f31a021934239800f05ee145c0d985e90b7205ec68482eb03f6187c1168e6704c905ee05a839b01e634042658487008206cc2f485b9096e05ea326c48101690c6e7178ed911910996754890281e702d407982651b8e28a2132c39b09020c7418b855b06a502d618d82f10c9e11a4326860b016a099418d864d001e2af25c7c0930f7d2af655e8d0105e212c45c78e0f1c3615ac6e78d5b1c59386e02a8e1a9c5b389c44b8e2d11212e3e680805905e20024183830b07b2373c5c7846e9c9b08e40ef4b8f971e32fc081862f09cd2af62258abc9a0312cc25b800697f33bbc0ab857106063b3205ac31b05e211bc0788bf904ca128c3268009001e145c30584b30962001c6e78e4d196e3c342b58555048606d450f82eb05ca13440a3825d1a0202d44088e711e293c366e78e4d1dde372417b85171e262f747864f17828e20ca789cdcf196e39347894f15918e235443d873510593c4e6e78dff1dde372470682f70a2e3c4c716c66f1196213446c88ef1c5a219a789cded18ca23aa787c7330e7e13ac54e4f0d920a2e5449d8dff0d493bbe27c830b1d9b34fc77780409c9b0c247824e3783720ba265fcb77171d0996327831b05e212dc32685650ab2099465f8e1b9c3611ba65fc55908963b3255ec2f11579099618d82f1096e12cc00384b1001e1934305854d0ace15942ac84a305ee145c23780f11e1e134c65f8dc904ca389671b8e25120938de6e48c611176232c47b8f0d11b1318633888a1113622744518b31113109966e484d31bfe128c0dc81470bd216941328e4c87c7109c215882084cb372471b8f1109e21cbc39b8a59132e31841ed83e307ce22bc13288249e2322cc4618435105138de6e48e3709e21cbc4af8a5918c20f6c53f88d29c6f22cc46188d11c6e23a265fc2f7061218440208f05036605242f48efb0b4a055c69882c71c9a0664338825d114221b4451883b10aa160465f4f0f896e12cc00385591e1e383c31484e69e1f15342b3844b0c22139c0b285e10baa069a326c31b0c9a0bc42344f07838208ac17147638b022232326c31b05e200243b18f0708de2fe432686569cd739ac47a88b91192235c786c5af16553c1e1a9876306360bc4004800f08de2fe45c7864d096a040c7838d089e1701d47194f0991920f6c46b4b5d96ba21c2783c4b305d206e400347638c9e1d8a74ecd79120638d647d8677114d35e674e8d7896570c942138b2a939b19d444c889b113a2734451476386360bc423780f117f2003c1a984b51a1238d40dc817b182e0e542698d3f05d105ee7838e15096a12c471a83531a1206e425182f70a2e05ec70785e90b4a3c241818e4d1cd61d8a784cd09001e3c1669f825282f73c1c25a8e3506a634240dc800f060a0c242b980411a7e3c140bd82e49e0f12d427c830b00823c166848e351a7e3bba781c87d052e229a630c8cb117e22b463088c49caf0f6c52f4911922237f6104820d10752f261d883bf0bd11d8e70a8e56863703cc6fe8f030c1603cc781864f1792331c18d82f70ec5287e7308a1e8ec7145c3b187850ece19bc301800b0ab215942a684b10ea61d943e68c610f6d3c0e0798dfd1792331c5fc8051096a193c71a4f0183fe007c04f81ce9d0b23e442788bd11b6220445582cd10652b567398e8515aa3b52703c8ff1456213a631c8f30cde23e21c7c92b0c4d0c6e079800f071e0c6a315ce0711d5) (q (ReplayFast.packedGroup 6 0x12141ac4cd99c6a0ea64e489cb07510d6672a866d06b21214079857308e60c6c68488f711de22ec46584830d9a07041458d3f05f63c0c01588311406219c78d8a6f053a3362501cdb100f6280c3b54a6f846a052c0c04359890a15a4079866d0636145c4268d0911de232c537842508ae20c4110835913063692537c3d711ee15a4426851719ee00a44188221086e36943b5876f1392250c0078a6f15353c7e2408c19181e120421d84049e3b018c02e87f7064a0d4278cc1bd1e313c6e0e082351aa20b9278cc23504f20b9278ac09303cd3c4e1378ed29db309bc76c4f0d8d9a138c081846c9e07090477fc14705d93bd609f899e9ddf23dc45d88cb05f6123276fc10d09c537066e080409db3052c0cc4ed58d26194a75ac29f054226124a5c94b001d34660028d1895cb120c1d0464d88921932007c51705ee2b9400745758892120420283050ae93aa617e858b09d53a9e2428d469d3738b43b54e939c5a38d2742c147142d39de13686569ce3048408181489cd30f5c21f84dc9ccf10342288bf69ccb120457a4e358e7a29fa716c9c900d136266c48823087222b26d0c3d500812b564428433110d03ce0798e2d1206368456a88fe9c5b03cc3e48ad51af238d2708c4b708d937ce1b8857895ab163456a4dd98152005a385c859040621c2342ccf710650d3e342870b069d0f1e09c80c6851710e421684331062236446584b109020a2a1c3c21904422062079c0f31cd10d3e1a78351070e0f1a6e3c4811df5348641c820d10d5320627a800e81e703cc6bf4c0584d2094a079c0f30b1e16740788d091a7e09625fcc6cd08d92f167818902863f0c7c6ec4b2587b60b32585c5bb0bd103ce0798ad5890a193a026c04d14fd03ce0798d7e958b11b423480f106fa010255eca7f11e52aae366836389c60d8c27049f5846e354a4c2c0051a411dd600380051ade10b43b246cd89063a6a233c44319ed03ce2ad855d016a145c07984a308ce240c68484b3096212dc6bd8eff055e06e43668bdd09021014206844d09a20ba41338c708d9b23e445e88db085a297c6f9871e88cf03cc2518dff0ab602d428b84670d9a1dd447a88b911ae16bc4f789430f1619846848e6b0526120425984b704ce247c20280f709a238dc690477589463424735866d090212cc25b8267080a29cc26886e5853e38da366c46701e6128c6ff855b0aba02d428b8e171cd61b3447a884b1172240443288d70b5e27bc39e89cb0e9a1204202840d089a01d45fb882f08de085c0e983710c8e15e2366c517094639ac05a86cd0cda23dc42688bb10ce23642d78219064a26144b246cd884a193624084048993109c57f4467896203ca1d3c151191d057e07b815f12790d8635386cd035d03ce079855b0aba172c05a85170902267449e8469080a1034212844d087601d45fb836108ce204c47c884f117a236c77a8833064a088400f86270ede1dc437f89430d720d441a7850901860e9c1c3809d0eea0f1a233c0750ab6157428b866d11ee213445d88d9106216bc1928221003e27bc3a186b912f21b921b0c50302a2170c1be876c863f0dfc02941a786fe001a0afc47107220b3a079c55b0aba145c079893d1a120c7c5b483d508da03c4020815f034d0c7e68480f3127a156c2ae80b50a2e3064145846d01e203d4024861d0a0602cc2118425063e0544020837d1c210c7e76d831f1752189c3b7894306b2233442788bd10d21f6441943598cda39e20afc15102bd0c7e464884b1172219443e882f03fe1f62145c44318650a265e2825282f7064c14840f38ab6157428b8483090e010468480f3034e05440bd41a79a123c14149829d1dfe39ac32d81a719fa21920d3c1a70cda2ea447b88bb10fe320446c41a791ea212c45c88d710fa0c9473b40f38aba02d42418d3f090e010430e850302a2069c7338259053e03dc23380f31ab509961e78aea834f120c2438041037e34fc14484d708860a7426440f385ea0cdc07940cb953623d205ac00f019602d41cd84811649032e0078613019503ce00380f508e1032e05a84850c9a032c05a839b001e0c7c2a78d7e81973994007c0b5090a069c305800f0c9a02d41cd80cb063e0c7400483611c1e0a2c0798471090e0992007c64d016a0e6c065831f034e15ac55e831d1c1e0a2c1ac80f3001e11c424380f50b820f040038dcf196e2fe20d3c64d019602d41cd831d00120c7c1b08e0f051603cc238848704ca003c05a839b0c9a032c18e80f3034e18542438041051611c46e4831f06c2383c23982f70a2e03d44fa856f1c1a39ec69f869119ee06ec1728ee303f608d455588ed1202235c31a8ec895571c3c56249f59c5a001c178c5bd0cd5069e05a839b0c9a032c18e80f3090e0a2c2388009063e0d8470781a704cb03e409084e4834f35fc0d380b50736193406580f3090e010418f83611c1e11cc00782f70a2e15a46848d3f19ee06fc77182e503f6099417882251d4e3ad2358ca7f13ea375a178cb0b1d2639c2146c8a704c221920d3c0b507361934065828b01e60c7c1b08e0f06b218742118471101a33dc68440cb816a12140d3860b016a0e6c079864d01960a341788307034e2af4004800f08e2042407c804100ae04846e78d1d0c5e0b9c0c782ea859318a468e41a7816a12140d34289890e135c6228040834f032c14682f10012) (ReplayFast.packedGroup 6 0x193a2bac94b112d07ae06588970aea032c0f584b3096e35ec0db8569117a240c25888db085a03cc76385171a120a7c77c862703f60bac172814704ce20cc10d88688aeb032c44b8d090196213c0798573120a07ac4788ec7120623e428b84b1096612dc46d8d7b053e2e4c4a28449090215d45048869028e08645bf8833127610c44be4945909e23c447c85171b6a2514434821913022dfa4a2c4b3096e35ec3cfc29f196d1a1632b82ed02821eb20f5c6850f4207aa342c0cb0d0a225a3b3c45119251a16065890503d603cc4788ec7120623e428b876717261a142368e6508d215cc45e8f1f181e070446d842d0f3e21a44c98d3f128a0f541c981470bd220cc2d28a8093271e7c43488bd11b610b447c8f031066298c6d8479f81ea099c11a82e5081a3c4c14f85c306f635ea342c0cb120a03cc0f58b9311e223e476389030a2e23343428869132615a40e088bd086629b449d876f0c4e36c40fd8e5110660a745b146858196233448280f303d61d9c5c988f11206145c13386850ad2070411a8f03117a1e7c1724685819623340f580f311e23b1c48185170ae6213c1b183d7028e1a14419822119391d9e065890503d603cc4788ec7120623e423984830d9a120469f81bf119a2e4c3b38869132615a478188bd1066362417d8a02932723c4763890311f2145c2b9884f07ae2dfc10c868513011d9e065890501e607ac24186cd1726120446681bf1a7e23c448185170ece15a478c8f03117a1e7e14e8d8905f638723b3c1eb01e6032c4788ec7120615cc42783d70d0a1d9c0fd82211e2e0bb23b3c51719391a1621284370d0907ae065889703d63424065827504ee1e7c68d893d0ecd07ae5538d08819707ac06588931297121459948118bb63b7c3d6473b82662f32358c9f31c690b5e31c81ff19b1032e07981eb11da23d428b8d0912020b5c35884b111ae1cec45c8325019638b439e473b91ea15a442585811126145c133873a8d630b5c0f589011a1203cc47685171022224c47a85af11da160445c863304d234fc35886cd07aa23245b482fb1832375c1b88bce928b09a469f86cd167d204648088f50ad2399442588c90b02204444943c186f60f041d0481184ba09a41338aab10ca051c5bf882f0e7201ec10b89e485af342407981eb11ea145c16b894b094612c425984b711ae26140dc89450ae622e4781882f18aa16bc20e809b013e204443e49458962235c240856907ae11242738147112623d4417884b0a2e25124a5c2d703d6240431980f311da23d428b8e650b0216bc358c8b9090223d42348f1f06e2235c2bc8c2913dd0b5e0f589010c6634240798e1511da23d428b85810b5e0b5c25184b1096612dc73589850ad20f5c0dc8893119212c446b83db0966128c47a85171d6a0ba40a38ee315ee0c844e682f718c90b5e0f588f501e623b448088c90a2e0b5c45c82fb0d610b5e07981eb11da342416b88928783173c1e042d78ad2212c1eb88f50a2e0b5c1b184dd028e10fc417894511ad0b5e2b4884b1202160447a85170d9a06fc16b88d71296051c4178945928a094a4a8c99316fd2516149829d10fa082c4a2494b85da0ba450b81fb05260a74417887d128b29fc04f894485af1b34243856910960f5c47a8517087e139467b813f05ae1cee43283599d562dfa16bc56900520d64602819519ce0b5c78a4359816a31041b3895104a507ae1ac81eb0517122c3d9864f0f5a2ae40838d6283d70d6433680f30a2e385468488f711de1cec2b988bb0516252c25184b1096612dc46c8a73064a37fc70989ef083a24844a1809b0ed21e2c40886270cc207ac43f494b92963424336835901e63854477873b11760a2c28b8e13112a22ec24088f71a7e099c78f83d510ce236427189ef028e250c418876f1b61252e684866d06b203cc70a88ef0e7622ec1458573038223dc28b8f031062252c25184b1096612dc46c8a73064a2e8477782e4974307ec115862710fe1da44fc8ba0929719b468480f306b23854477873b0ae6384c44a8dff03823c0c41888bb051623dc24085171e3e11a446c837113de1cf44a1874d0ede15e43138db10af607ec43382e51e263b646e0473b91ee120428b85691cca0f5c224884d0962139c46c81471062088421886270ed61da44e4873b001e0c844e6435992961e841ac49cd89a2051c6a1435986b212c44a58ea7094603cc18d86750a2e226c44e842907b6273431c8569175624624a5c359094603cc18d866d0a2e342447b88ef119612c425984b711b229cc21483db037237fc7098e6b15ee15a41eb8321109a3c344a5889507b610a4133886704322cb2786c66d1ddf0a7c44a494b8a2e0ba417284d1028e07ec014862712960d9a5e7c5790e961cba1accbcf0f422f3c1ac8eef0c9e176c78687ac9ddf165432b82751a0d2f3e3368bcf11293b661ea80b5074217a46be837b0b912f3e3368359127a2f3c56287849be703c42364bcf9a1219b4790856911760a2c0e0835901e623bc47b831b0a2e09a47818dff1c262f3c2bd85db1dde2da43978c190e9637ca5e7c1c11062232c76c8867179e36c2790c66d01e623bc4658d0906b20c6c28b8573109a0f5c1b184dd028e109421f883111b208846d2876b07b637fc5814359890a0d643368d09096612dc24186cd099a06fc53988951cab34fc14f82e886b3))) (q (ReplayFast.packedGroup 6 0x378e1ed85231e592d6644481011622379c429886b103a1e74100809f16b1269e03d8201134d03e607c88949b9b116451940f98eb603e43058dcf0c1604046e686110cfa00ac6f1814f047a062c0c381b702cd19f622c823f0c6103e644180f90cfa224207cc75b0c2203e27a7c52b1e5903e6080860b1b9a03e44444a33848e18c207ccf53168201c47a784590c62091c01680db028604f42ce80f909fa002472f8a3308d13d4e23684710d9a397c2c884fc9ea33d2410388189e9f220c443889710a621ac032881c9e9b19c44194dcd88aa0f5c31884e509ba01ac0a186cd199f105c2ce818d0bd91d6e3ad8894960f109c1ed8b0698af11543188dcd00d51d6e3ad860b1bf12c4622c8bb08eb7333c443875b162208e412182450c1e22344448de710a620e440e888507c626524dcc8d307c6234c43088471056315c45a475b8c1e18446e48ccf110e07ec080888d1bce220c43589b908b208fc1238dcd10a620e43ad88849373220c444888f020220744dc888508aa182c03549b988560bec19282cd166a20e438d823d131626e44294dcd87ae285c26e80d50daa0db41778dcc80d70f5c27284dd021e052402b805500d62a7a667c1010c621104447888d1bce18c422a88850882222422c881d084a333c7a5c61110d5333e28e832517112e160e0818b1a4e05641768195170906860e0818902ce068c0d085eb09b60baa583cb07199d3d260fe8201103d36ee0c98040999f0f6c352893b05f614744f78dbb09d61694667409380de04140494f1d8a3e3c727a3c2fb1e713d161cf83970bd93d0e29588449e83193c3298b2f1e7f065c2cf4f3d90c2216442f885b1592215a792cf2511e520462be885e820304044088485154e193c4d78107820e11b279bc9a902421a4a408c1011e6e1214553864f1022065c79d8b2f0b3d3cee55384850f4625342344f3995a60fc2642c8bd17ba321279bc1011b571214553864f0d260e4c6d54f359d4e3cce11c8d489e6306540ef4f2f83fe085c40d4301860220f479688409a3b11640a382451a3a015c6514f2d960e27ba795c59b01693ca60f5866f0aea22dc6e88b169e4f0bec6324f2591aa231c4758ac9116d387e70f88f09e47203c47e88ef1176236478f80329e4306840b34f1f91fa16ac4824d9f9b3e20c278ec07b12c53c662408f17889610124becd5112fa0b9a4aec95d0a113c5626e83ad071a0f62786c06d0f7d392e17d88bc9ac706340c781e48203040444a403387b60bec21389ef1c961cf42c48032820304046b18df89c3f372446688bd05f6387a55ec00515793c0604f8c828d57023411f84530d553bf64fe873c9df302342298c9305761222523cb35013e082c5234eef907e21c442c8f01104530c62b28567005a09140a3845901c21394651812f1df9276e0a3845901c2328c09782e68bb70bec0f0807513b50c0661888408203040418084810896137420285db01690c06180888e8067262c0198a8a860304042ac8d630aca145c30783009bc319c445043019dde0c021fbc2fb1bc102ce00480b2860322bc46c88bf11a23b7c180403380660fda777ce271b92225c722888513de1cf466d88869dbf16bc46d4ebd8b5e22f26efcddb11e1358e305810086033b842c082fb06021cf260dc18d03260ba2502c429118d1c3e3668b228b2f10a43878934857b122c15e41218b2e123c3274101950228140908a05001e3af430b81010ae632041b185d51ac5281600788930c2e040430a85171db6389c44488871bce348421489188203040475e855d0ad2003c2408469181e281415c83630b7a1754591436386c619aa502c4811aee306c2ea85bb164504064498ebd0aba377c2b4800f0c2a389c44a8de7088e2812019c10100653b661ea8d509d7b224c75ac8910cf2225263fcc7f0989359e6b388f29d1707fc4324e6b813e082c0f84e6785560ab44c24bd197a2235a723c1510a0538760a78e8a8cab015c32a4d1b820e0102203ce6708090d8e2408d1a824312044ce8eb106c604842034df5846a391a6ebc1bb05c5101e240899d089237d42034dab873e11a26cfc8cb11b22aec4334d778b7a0aac3354b2388da138c081c12102062c8a6b1c481133a103427181211be9350e1bd804087230e442384d1b88da10340958df499b316943354c1b898a15ba60cc8cb085223625e7c8031e3a1fba5e6c3db0f392af6003875293a322ec4e888d89503121415e4a6d8c2e0ae602b80590b760ae43354a05911a2214443858114d9264e0a284e28e530904175456f88da37d420644c5855a131433540f3800e00143d840cb8156005a007c51701e6032c2b7856d0e522af44818ec711e235e424289931aee20cc50288690436236c21889650ed627244e5800f0c9a2a044664abd8e5203cc065856d0ade2af447d8677114e2dec4494abd8a2e19cc6bc8993090a20b43b98863157a26663f68998957b086c463843712ca1dbc4a18abc9743122c329864f04e61a4c1ce83931d7a10323acc73d0eb12aae12e8656950301ec40a4a0390a6086c40e49e58d22221a4c9c241004e12140a3845714320d8c60d84b3096e328c6d58a0693030dec1be83428e53032c6bf447f9b221d9c6cf8ddc806700cc394847e92fb042c08681e09297120c1e884dc8aeb2d2c46341eb91aa19bc46c40cb819615d40f549459572) (q (ReplayFast.packedGroup 6 0x2a8645b8677113104860908dce943f23e445e88ff0a46287a090c1210ca50c0622f8ea1060237247c28e0d15423c8c68e84730cde3c9268ec45f1d420c046e48f851e462a846ff8fd3127a11b423480f51e2a024c740861108be37247c28f230486347413381e09a3b00ac5508f851bfe347428b8f271a7e3d7c71f4f27807e3eca78ac14708b21382740c53d1a3b07ac1ed8e0d1b9234744748f27116934760f58eb71c1a372479488b31eaa23aa180cfd31d42184478a84830d9a3f5c0168d1d1d023f5c3088f0505260c027ebc2430ac206ec0a68b110056062a78ac46d08d203c472f8f9f0c523c527cfc50109fa0e4c0204e9f848a051c22c80dc9d0308e47cf43018a7a378c74f8e81060138fe0d38e3e985330a42bc43019bfe39cc6f183011da3381c47c43019da20c0446988c5108e218445a882b07c63cbc03d809f151f007c54743019d6e14f41808a2b11aa3cb445b4de39ce637fc47b890511fa384c6f14fd58cde20b27e9cea11b9d3f460a883ec9c3f23e446d88bd15e623c26f1c8d91196378c45d45018a02065427e4aa191f2387c55088f09f9f03d47084f2391ee23bc5508f229f9b3e244404f239e4623da166c8d911ee22ec418884d059a21fa779c0f50562096a750c485154e3a843f682771a7a0e644a684e309ba3bcc22c8148996b21a465a886699ab147c16b407381ee01cc12c811119a93f2e427888111e2290c0ff83a90e793f263ff869c9f8f0e7c2d04fc594ae349c1294fc387d623c27e0c86710fe3d844184fbf836e3ef60ad81889f6b23dc7da88ee9f7733ec0e44ebd8bda178c0cf81c280cf22cc45a8ebd107a019c4374fb98a5629fa7dbc8cb11de22ec17d82c69f6b14744ad4fb382b2340a358c8ef117614743584fb18b02217a7d7c59d09f937de1f381d28eb7158411e8df6838f00640e3453d8eb623cc423853d116929ee2388a7b08d93eb60fe81ee9f5714940264fa9809a2122148c1970521176e28e85da9f4f1c6c4e58f609d27147c7494fa592be24ba4fdc3db13f527762c789dc9f4700f401d85a09f4300ec0a884169f3f2f947cec1e11f37024c12c4f99864a33fa7cbc5af0a5633227cac3d306d13e4e2b08f91847a2f8a5f6cbe517da07840a8808900812d962af8b649943140c05a84fe842320fc1088ca110e126a64d48121824234f2750cea10c9d25f622a855f0c610b0e07c84b70966184411c84b50ab218c426884cf058606e417581a50bd50b0e2e482c312f93e3e176819d05cd3e26768887e9f0b15d44664ea788b2328a718c853110603e425a88971c623a9c7c84e319c62225a7b8c5651e6b11541eb8631178e32426fbc14f1a07062c0c3819b02cd25f62ac82390bc6163c4be859c997f1f2479a4b598e7a33fa519c2431a05268e22a855f1ef505de22a85650c620f5c2f684ff031a05dc0a947a18f42223a3e9c56714651e867b884b5096612dc2518889110e225c5ac87d3090a1f244d187a1154e2234722857b032e1e8c5798107073a0e6465f88848fa7221c30488890fa63e3c44a81cd1f0a37da5acc897110e07344418f8b090a193c3298197050e04347c988851cae1c7c4a18b59112216ac7c44b598af6221c5ac888d1c8a2bca7c9c8971f0e3e4633b88909f1f22147c6c325084e308a7c5c8831c6319c444a4cbf896611542738e3105ba18c42b589cd08de0d0c0048cbe849318c430882489f13148c4f74f8788aa28227c2cf7d0aca3e027c1c8db0cde23527c0c45507ae1e547bfc02919213df65888147048a11647bc8567005a328c07180e10152281c04b81b9054a1e425c2c243170a1e527bdc01d0c6128362b283d714193dce0db8f729ef3091422d8cde9eef2aec4194f75800a001c3b24b598ab22d627b9c5670bc93dc607c88929edf06ec0a68a568ef318243bc4f6d88ae04f42704f6b86220102486c45707ae24327b4c3d708ae38824ebc3d313ad3d9e03e83f4806718140194e538c72394a16bc60905ad3d9629389ee9663147459845978bf6165a6aac5f91aa934162ad8d048f9709ec3e54db18a3a27ba497c525125d28ee2fe8db08f2f1e5c4968d468f4b1e9451d87a29ec715ac22d8a329ec308044db40338a5e00ca777c51d1ddd0ea630383a8960f18145834389884e0e22598c5ff16611f6610b87d8938f112c4e349a78c12269a4e6c4d31399101e2458406986330c4588436180c20d82026c21100993d7e14f8252813310a404c4f5d800e322a7adc3db190d2c5e3028b169a4b00fc6924b558c022d523e5c03b0f9529163048a4495e718145794ea98bfe3aa215fc03f057d39be2018e6e932b10d44ca4971886625c26d8c4391b61395e2138e5694df06ec5374f598b2a31026d2c51b1b492efe2218bbe891b17e42464ac787ae2b1a7a8c21919613cee1628f509dcf12d45404eb989161012489c1cd122538163108eb89b5f12ec6d74377870a0dda3e9c6590fa500d60cb803494af090452b4dab9dce21e2083c3930b3d03e607c84851b562a9c32781971e76041c1434bf99c0a23325acc1210b1a274a2d6c5ad117d03e630780f88eb71d6c295852310911d6e45b8525107903e63ad810101f22d6411c8b110c6211545fc8d51090611a472f839309f92fe60ef81e102a2024c5fc4809864220227abc39b09f92d663088e7301f22d6444a4f558b56) (ReplayFast.packedGroup 6 0xc0663088f9119a236c45e8b3111e1070e1298be507aa19f43548dc90b96070c2f585e3094606cc60886cd024e10941808b8f80ce318450e8a0b9e8623a20bdcc1102f51ede3388898859f2e0436681b30f6e17a20e1c5eb03661b345c0412982422e1c1678129164a18440e185d5099e0b045058b80838704842578013164a18445c382cf0252070c1ea83cf1c922f9407a825883872e3c16089df03862e042f48483090e1b341f6c19507d92e3e02b87d1024a138c2728483090e11643178731171d3a062c08de09c3f387c3f04b819702116426e4e1f9a321fe4400804d15a12fe619f8e2e964b004c2578121170e18447db87bd170e2fe47db47cd87b63cb2033c06711310b3e25984b71c9104a60098121025218443e682c100ae03d42e48d7507aa0b3a3e6c121025219f43088013095e2e1c4ef81c30f9a133c59283cf1702282e15f86cc8f9b2e0c2f28be50b4630440ca81c88253004c2578121141609243e686a902520b0402b80f508da135439ac5c91ae904a60e181290b4a133c39a83cf147a1edc5c047cd82422e1c2578013141632e47798df3079e35d42d28bf90f9a233265cc8d9119623bc45d8867109a32e44184e0b91b2232c47b88ef15e622ea6f9c75f1a322af46b78f7501e61f8465cc3db1329282e009802d024212bc22c861114160b0402b80f5027a04bc23680db0906121c398809697f319c4451889d11322284583cb551135282e50581c397f2070a505c1290b4a133c50587351af5282e1e78a3d09ba1ede01a82528e6b34643fc8abd1d7e2002267c0570b9104a66ba83cf04b603d4032cd190ff22af44008d7b15a21f8428f804c802704845c385671b9a00ac00984b3096e39240db8065047a18c40c484cf034617aa032c121170e18442b38dcd0026128c25984b71c9206dc01584af00ca0a4c19181291ee62e0c0c28195008203c412c825d0e6a1edc54c8a0b197218cc33888a311322c1c4504a9f832a0562009c1210ace37340158611002601540db8a9f047a06240c581290296277c661c051175f1b345624a9f8242004c0db80550ace37340158611095e2e1c54f832302523dcc5c18185032a168a54fc1210026159c6e6802b00cb2e1c03247cd9726387a3dbc89b0f6b19c44654765913a0a4633888d880cb06dc2b380651ee6096c078817b8522094a032c05500b2293c12d8253030a03c40bd40138242159c6e68611170e12bc6e48065047a18c42128a9f0582277c3da814b0d9a2b143a987b70f621d943e6801307b6176a54fc05701ea11b436684d5037a2a7a032c1210ace37340158611170e2ebc03283cf17021b340de8a3d032a330a5d7c12100ae172407a8567170e3f3c24386cd037a1794148825895332a6443f401d803a21a250fc6711145282e46c88cb10ce269c41847d181ea096a257c1210ab2184425784b3096e1f4450f8b25175e282c191819d13aa17942c88dc09417096c078859d057e01041ea8a0b13a92ebe25b85590492133c5d78323176b06742f54a1f8fa212bc25b84b30946184409085590cfa287c5d78323033a17ac2f284cb0b3a03c42378e5f17692ebe5c3825b01e2105c0bd8252943f35bc7ba80f3084e0e923e8c4af096e12cc30881210ab22e1c6e6802b0eb601940db89d50fa203c450f825d04b1287e0908611095e15646e6802b0eb6128c6e68735170e287a39ac8cd11b6220443487351065287e50f8baf1bc719c444d4baf95322ebc65cc67111392ebe5d7881f0e6a21525d7cf5b1e992a66338886c943f22a443f82971ca512be30881210ab212bc50f8059079e0b045d78a991702121c366859d147a2fe60c78252975f0f3c2ac8dcd1702121c366859d037a28f25c0c4e31ce211b250fc121095e18445c38a1f15322e045928baf0906121c36687311fa12ebe49e80131f760544562805080272f9413883d500252c963fc8d6f1eea03cc4008ad10ebe2c9468c4b81953215645c3806504923d4c078859d082e13f40bd8e5f04a611a426a8d7c953300b42ac8b8708b219f47a980f100e22d042ce841701b613f40bd8e5f04a611a419182c1033a13642f54a1f8ab23734015875b00ca06dc4ea87d1090e37ca3e8c1b70ab216740208f73029a293c0c240658ff229cc6b780f31af62b443af80650fc112be2ac80f51ea50e960798d7b1ade3dd44008f971a310c0646c88cb11ee203c45d8e13109a20c41ed83250a56007c54d895d15ee1d0c1d284af12f20d3a090c62102421e847188853197e38a2090c301096612dc09087d1099a120c24286cd1eba06c60d88e548fa30c0425984b702421844251845f0fda1f447ae8dc91f0a3f3414f8f23197218cc0f583db143e3f545828792943f2c44122814708b2328c2b8817f05d51f4609087ed060212dc30884a313b62a643cf89db143e1f446f14a99896e12cc2518d01000a35bc7ba880115a21d7c54c800a93b72c44122814708b2328c2b0802c8fa319bc5c0462b848a051c7534341848a276a090c121090a373a090cdcf0602128c50f8611024212cc1a086530c9e09dc1398d3d0af60e4c66387d1012e18ac22c8baf1c1614f45fc8eb71542347421383db1ba633247044e0b848e005406f462b9d6e31dc3158aa11a3a2bcc7054cb991f2236c5ee8e43117a23fc4788a5f19721ee271fc677118d347646a86771139)))) (q (q (ReplayFast.packedGroup 6 0x94c1338090958b18d42d3857f18522bc2505c76b0ede1d344a18a0b12a623a44598f6511a10bc64ce80f5090211a454783d5079e0e040d382b505e12a3e4ce84811c42138c2268e70950706f40a5818a941723dc46c88bb144627ba069c28b08da19ac2dd81030ade103420280eb17ee034c5054a238a36149c4594a1d837a062c0ca85e694170b9c77682ea93bf1c7432949db8a7222ca4e6c52f11d926e647e852d11dd13d627a80b4935319e4539498191da160448049518a6614d441e494b9dfa33fa3e6c005000e002a3d0c8891d0e21aa3ccc08108151cc63808eb88d63122c5d086530e02288c20646a98bba20c2048c791012118be6408f2a8bbb0c9467f820b150502de05b889a8b9f058469645c1929a331a289c8ff11e214bc45e44cf919a23fc4788a6b117912be306830088cb035401443f785f622bc55d882087832c4422a836d146600a21c8c8cd1eee236a19fc0f7067e24f21a0c5130bcd0cfe1c887308603182c03242d789da0cfa161c89b0ce223320e5c325144905ee69f82e682ef19c472040f98ace3732035c027048e37ba032c60f0027188400980650f4203e47188853096632fc7b88e2880cb004c22a806502ee337c7bc856507ae3e042598aeb00d505de032801308aa28cc0bb8b6104ce08e43cf8d6105da07840a38f9a82ef01945bd801308aa1844519817705420a7c0e58f5d09660f2c26e84e508e6051c706817b1969072e14f82a108aa1f244be81cb0966340464541cb853e0a8457583cb1eb905de032801308aa28cc56181770b36072c25984b71eba0b0c16780b51ebe34fc24183a109ce26044e642cf88aa28cc5888f7e85870f442698d3f036233ec02041cb80ca01ac009417d9faa20c20bdcf851ce605ec3cc8fd50c663e0c215807b07b62b820bdc8f711de21344a88d9e82ef019400984551466157c588802900d612cc64883d11e0901ae22a894b1e090196009845500ca15941eb86310c2205ec0bb8f350cfa12cc035417b858612dc72c41778026115403285650c622e1c1eb817718ae12cc64881cb0aca05f40bd85ec82ef05dc2c8859d0d9a03c47c3810d04a90b0e1918bb50581072e12480d51f0e119412d406580ca373c24282730ca504a611e863080cb01946e784850ca6193c69e8251072611ba032c0130252373c0328611002612143298f6304ea17040e58e3a834321b433b887a80cb004c032812882430f2c19581a71d59019630881210026373c7508f63096612dc03241299b9e1154242865304ee34f41e88126824326a46e740b7913a21b440f807387b61e4a009c6210242004c3d080f91c62214c25182c31112223c4438897110a2234213851d1c8a3322009c121002601cc133823903c202dc14e8f9b16220d042b3802c816f099c48f82e7028e024a039c01302422e1c739807305420a7414f80b7012a00b47db82cf07820fb418040b78ab2276c0158129034212cc0e483b9016e28f42c8859d0d9a05145e041a1834203ca0e4c3cf096617ac0df82d90d9a138a0d0c75f1ade3dd43f08ad11a32027c215807b04022a3a039c121170e39cc009807300b201547be81a1012a32e430883c1039216946ff83ed05ae12ba1f6ca1d141622ca0e4c121002601cc0d0809500b201547be8b870c220f0465c8e730392145c180cdff095e0fb416bc2d7060226e475583f6860323441ed8300895f23e446d88bd10d20c947e543ed9bb616bc4dc430191a23cb447441c983722e0c78241a1837215644ea8f0480e704840098073039202540168611059e133c6f983cf077206842e780b515ca3c120d0c12100e6004c0e480950c2200b416781a1099e37cc1dc80b7147a0c04129433f91a222cc4748f9910890b5e16b8856860300d423441c98ab2172425983b9016e275451e8d3f03872dd42ce40b7837e1b34234407382422e1c739801300e6025401681c90a2e18446ff82cf0342277c05b8b4f1be60f3c180857b0bba070c69f82e50c5e014c26e81a708e638bc79e832107820cfc7e543c1917e23144568eef11850cfe16b833f11a223a46ef87cc867f26e42d78b1685af22d443788b305ae20f20e1c03f0906070a180c3cf188202d43668ac509c60cfc0a283c100810b3e61884b70c5507260398095170e2c4430881a113be02dc5a78df3079e17ac2f181bf0d9a168c0e1cac506f62fe20d0c4b3096e37ca04ac567170a373401540738c221564588802b025201cc0d085e5012a06fc0a941a187aa34fc2c8859d0bbe1b340a280f10f22045a04ac55909fd01ce2f585e3037e163c2ce86cd1a7e0514078811709ce0b9c7088095167a01ca094c24303421e52009c121170e12bc6e4801302522c9430881c3034a067c1298be507aa120c5c084a31662372433e85ed0d5215ec5c783ec838704842578013164a18440948b871b92070c0ce82cf0a2e07241ea8be50602339c6f080671bc6256c397895f18c219c432d88a313de2272180c8cb11ee1ac448241c982422e1c0948b25095e004c30881c3033a0b3c28b8dc91afa15ec60883ed0392128c1804ce791f223345ee8e43117a23c4354823f0bb507266e08ce704b207240ca86cd09ba138c22c8e709b832f941288035072611aa1f6c9051c26382a167cb830bca2f946e08ce700760fb20e1cdc904a62f941ea82cf0946070c598c5171c49) (q (ReplayFast.packedGroup 6 0x34a407146558bba236a262c3dd11cd12d6328864f09321a4a1c4c23d00390cfe2b58f90863f30743278111135d0ae604884a31afe0ae4481887d11f618e42d48677114e12c425984b70f9212140e488d7130a23b43b9831b11920f6c4328b0318d61c6c3c3884b0f2619840da882f0526051c39442b9812235fc2518d790f9212c424281c90ee60c6c15c88ff10f623ac6f688d5118e218c31c84290406337452c8b0300ea01ec3b4871b105a189c20c81470a6a14cc04d8849116e09045af42b9812235fc6bc87c903920c6c24287730ce623c46da8e5110d215f4296825194c62592103c3210a1d0726242899882bf2274214889a8243233472588f082032e0446440918c16024206bc207105d034e0c8819705d1033e2a58c6c812312d406780d30c26057c47d85bb0c2e19ac048810103921952048c4b501a6033c0af88fb0b7619ac149809111922c841ed8ee712023b6c30b887d0546229c06b884b040a03ce3ce8cd081af033c0af88fb01a616ec1e7812101ae23b47738981120218d404888c916420f6c76d81bd0bd6145c2b480f282bf185406788930b96033c77389011cea024446488d707b6184c2bf86351db623d4151874e81e72e0463240d3819e0cfc4c287d11125033e06984b501e6184c080815f019e16ec0e4866a819f034c067863f1d69057e06984b501e6033c30b82b91ce903ce30a80d30122033c700833f096a2ab430b8613020203cc45f8d6f11a621cc44e82ad18fe04fc26285a502be094442085290a16250c3b7862712e239f474288ae84a335bc09f82ad012222fc25a81c113da101c174885b104a09743bc89cb0ed628ec1c488ae82bf21cc5d0820d13da2102079c0d3096a184c19f8aad0c2e033c31f8e2701223804079825111060ab409f84c5063e1a740af886b085225ec313852910720f6c09f82ad0382101c17482eb04ba08d452c86d30d990e261eb83888d9b20743bc88528d3b034c1c0c613111d0c7e0698ae882bf07ec17585d9037e1c3a079c4b5000e0e02078c5271131034e30a8091019e380419f84b5155a034c53d80f1067e033c0488e01155a034c30986350c7e39d46b680f31139048625a8a8081e7024444d842907b62b4c2dd83cf096a185c0798121127a242c3668da501ae2282090c4b502be03ce2dd83cf0122226c3e884b50f4e0c7c5d7812108e6035c44c83f105f62282078c33f019e02447008aad01a618d425a876b01e216ec33582a31136336c44e40f1819e024470086790d39034e33c86130fa202444008d6f01e6034c00380050ff20f6c214800b0546096c0788cb70fc2080c3ce876b0c4e355428b85290a4e2af468c8f750b3a07045a84aad8cf6033a34ecded0f39033e30a8ee7019e22521c4cb23006a17b2128cc7f1cf5033e773833f01223b6c30988f71832236425a87d114e62ab41e785bb0c2e19ac43f8293054622a410480cf0d9a035c4778b8b1b49035e2c88ca1031a17a2067c61710fe12d42dd866b054622a410483cf07461f444078091119611b471084e301e209440a480cf1ed2035c0f088bb10ce149c19289650ed61dbc3b4898b13961bfc494825f07121a72556c33f0fa229cc25a8e7b14f70a8c53d866a95031b342348b8508d91f4615b87d094f70ee423484831e090cfe25a833f14f623ec2de8b7b0cd529ee77389010c6a024476d88c90c2a235c1ed861311ea172c2bf8e7b0556224c3a7c4b504a634fc241846906e21c943a78b90867f12d419f8a7b0cf62a046bb8882950329ec33c833f112129ee19f84b51502225219fc4b500b20ad43358ee70b7a0cfc1298e7b04d2330a203c13b0e510e060028a7b155a00142038380976b1c8420d4ba190e6080c42d4b8f90f6080c4314b8b8ed224a46854b8581e2350a4edc14f0476077a4e2c20910d51a76125869c8f9f1f3c47d89c511d51f3e3e78c3f109527364e688fb11d614cc45b49cd93b6273445c4b8191720bec4764b7b856a224a4edc52d13b52d3e20b8b3d829a0102487c209121d2cc617282eb1a7e35440cb810d051d2c96447852711092c5e51188b5162b14cc4744ae98122221a570cae1116a14e447941a7917e231c4568ae91189024604881a7096a3992575c1bf0bc92b1617480cd05c92a3e11880271f7d282e0138c90938b14d4424499d91de2b5c426464d806a348a2b7c913121621921a9ced719f220620d3c0910c16069c1a98481089211a426e83cb162a19320d3cda3034d130e1208b8a880f00f41be8eba834f122c5d0864f0ca6069c79f4363865e0bd2178c8630a5a217a15ec02906d1069e1878393080e11ba081cdb11111034e30b8ad08123185425a82bd0c26182c240846906e2040c0698091117223d448088d7158a23ea069c48108d226746bb81a70202034a0d3c48115ca11a44ce82a30986103465b8bf6812312d408182bd0c26024475a4103896a12042348371133a0af4309860b1cf62a3c17883c307aa0f3c0808381162a0d8c2d285bd0ba2176408181a709c203ac212844d008200ac30b840d09fa059c5fb8e150ade27140a581848adf353c6b68a231416189a069caeb0b763b2c0818b230ade0f542ec80eb055a0104174827901a52bae240846906c619ac0e48b1495cb11346194ae18a42149c45b4091890211a44ce82a301ee19ac26183b90b8a1014206819f089a) (ReplayFast.packedGroup 6 0x6ac1af84250c16183c7ae8731092a30844e384c7019a13820e3c5cb06be06ac2128007000a1c3c3a98ae7038e15ac3fc8d190c1635ec7ae805b0e62183c3f087fd1ade18ec1ef8c6a838f001c002835f03561c3c3a9860d1002172c16281c71a3218443058a5d15a12b9e1af84250c61071e0038005002a15ac0e34a5d9c0635ea0d5c35f084a001c002801b002a281c3d88cc31ade109c2158f750ebe31bc00581ab01c2051c3fc860b0cee35ea0d5c005000e005400d842506be1ec46618d6f084e3dd4637800b08561d7c03581fb048a08fc12387f90fc2346430481ab14ba157c3a9816b0d8a27244e58ae6998f0fbc0ea4a5d86be001c00287b1198635bc215875f047e1f8412287f9002a006c21284271eea31bc0058a5d0cee268a637c56518dd330e307835e8eeb022c0a180da8edb307424a81970c9d0d7e002800706be002c4c284250ce619e433f8d7b0f0a1fe430a8d6f085210c43d8875f183a12540a387a30e5b36b4202435f930a1094003800506be1ec42148cc686bf2614212835f0c32330a1afc72d130a10940038005003600541af8cd10eda1dd2668c3d706cd0d7e2128007000a0d7c3af8431198f1db46b7435f9002331c1af4cc993922b5a663c425000e001400a8a07092a100c53980db028e19ec3fc435f85ee1094003800519261f842fe8cc70eea156c1af85690ea6346410c8ad70e721b7427381470ff234340e8826116661e12663c425000e00143b6472d930a1cb400380050eea10943b6cd5b197e36ba396c425000e001400d8cd080d7109400380050036005428b876d100201ac4c285270a42331a035c76d1002145c2128007000a006c00a8a071992002c28c85230a4a2af47ba872d06d61844189875b0f6201ac3af842b19b7183c6b74cc999923dd42128007000a006c28b8cd1802a31ba664c76d1002001c002852b0e5a183c6b7842f01f21d7a3b6c007000a3324306876c99930014003801b084a145c30c8d6f002a1dd4661842906d6002c3d8852d06262af2663c7cd18de3dd2661c007000a006c00a877507ae153c1b64cbf800a001c339866d19731f34650c785170e1caa645c8670cf2218a640c115094131fe1ca839b09c530c6441867f0cf622443cb88948593183c3088b11028e30c43158057059131b66488057174a052626e84e5021e0522630c60f0c1a11542af83d71e6a25f402c8239178e35d462bc3bd06d930fe1ba85b10af130ce22a8a32985b14d4614ce9b0c4d2fe611a8f1297bb0e743d144f589ea3c625d7c13101c12e862ac8bb0973b112c6164b93894e2ff25c5cbdd01222a02191c25904a604ac1914b858526094c5c04aad82c21452540ca81155a22fa5c0cec3112d2dee5ce887e96bf3a240f94b4d972624125a3c8dd0b0223923e3c7c7119d2cde45d82fb11dd299e17d853714cd2b4e43a8297113d2a065568b4694df2394338889e94af19c459b47f1915211dc44d47e9903a221444488391bce291a3ccc7f1018d162625983cb09b90eb624a89de871b3b4c02043838c0e074a1aec4530f310d6e2c4869a86af183447c4341895e239a19dc1f111010c5e0a88040817f1cbc39c89290d1e1b740f8816f017e0752181c35d00590ace25c8d5884eb080c29989e883eb194432782751259061e3028aae82f30d5c18b833b080231e20acc189030e06ec0ac40c9865e0c1c1b440ab804e090453d81c11b4e295c00c813b0156064c17640ab804e029c0e082411b4e295c055813b0082101c176812f02220362055c03d007e0f4c0ac83110b3a0d041b440a982f20bb2053c457002d01b612080270fd1005e5a68241004e115c05381f50ac615ac00780a908fe02ac1ad806d04fa005c19681df0296010418180c906cd01b603681f50152158c05585690b36005c22b835b015202c423f80a703ea15ac0078563004e0cb4064836706063544020814b14de0acc0b3435b848202240a08b7c8193383c17a838d075a0e0a036c0a90156115c013806d002e0cb41b383d108ae09040648b7d028225ea064c24101120324540406d815202ac120806d019205044bd8303002d07de537804080db115c1208b7d01122a04181806c815309040fa835b01522b4c4cc8089019207dc2b585690c2e35fa0fbc27d1d2a05e40fb82e296a30cac1b3499988ae09044cc4b238cf2231a569c457011a102c6fa839b0ecd0d6e22b8241004e0d6c0a38ca2801f0244007435b83ea115c1208027027604c45be808915a60d6c67b4ae984fa0b9a569c12f150201b418183d106cd2ab61ee83db119d07d622b824103ea04ec5be80a7015a009c0978d0303ba0b9a0fac457048207d44ccc14716f907d605384570482009c03f8089019201b40fa836b06560cb450380bb036a3ef20fac06d0606354402081bb03e9029e22b8241004e155c53d80a7140e0ccc4cc807f0c36186405d40a78aae09040138457014e04bc09d804f16fa0cbc044836d06d60e54540cd511bae010253dc15d036a06221e4c33307920da20faca3f03120b8c0fa8166947f016402a81b503121fd417149998482009c5be836d06d605041ca897b9aa23654020493d81560cb400b490b83d6236a3e8c00901751f2615582ea8f4f193c1cc84e68f270ecc1df84e48e9f28fc3cb8d788e53023c01d844b1ab91c3e2af844f17d51a76047823f08a6))) (q (ReplayFast.packedGroup 6 0x1c09f8ced05cd294e33988e080a30e341ce839f00a2014e043840c80a301441c6839d14a60e4c11a804f06c62b0404681dd0056166c2a88c8c80a30e341ce8a53046a0784043804f00a62b42027c04f00a12b4611a8c5f071a0e74529839306c60bd4015833914f6001c77a859a871b08d45d18d510719014e2a8859a80a3014c0288006958308d40f08df5006a2af61ce840c953f34fc15082e8940f051c22b84c2938f18147a349bf919211dc47149a98b7216dc003445d89c613841eb845c9323129c47249858f460b9a365c6cb0c4d24ae4128841115e22fc4ca88d08dbf10c436f491d914614a441d400d88ae009c00647fd813e24e45658a788ecf02342268c20891312243b347f9846e2ba23f0c241137d1f361ef8f2c89930f7425384c884ef07d44d7849b04ee194a3d8c4a713211e1611c8630857719f477d808d057634523afc6591ef51d4e1cd89d28ddf22dc4168f631091176e0458c2e89170e7420243a580b20b021a7c6050bb507260ca815481831014204839d0b8501ae1398653018201ac07fc48b095d030613986510ca60e7c0238021008209640378d24804300ec089802080d709cc060406584e608fc62f81e1095e022403f805b84e63504634404784e619443298c73135d001e0e48d7b000e1d7a00dc53500d10066658891d01fe1bba00ac01f069d001e0328985000a1fe400c86751af50016003800500ca261400d8d190a52005403580470f0a016c3f082190c4e1dbc4a1801914fe35ea023c065130a00643368d7a8033006c68c8065130a14a40358007000a02443fe80470ea617e400c86270ed61ec41ef86151add006600d8d1900ca261450380070032001410e83a50ff11ec6003800500ca261402387530bf202443fe87b1195229ca3d8c9cb1392001c00280470ea601944c2801b1a321ec43f0821916fe2bbc48e47b1800e001402d87cc8f1f1dbc4a18ce2808f006c68c8065130a14a40358a07000e006400289a90ff200541d286270f621dbc4a1878f0f0a1ea4023478f80d602443fe8065130a006c68c852913521fe400a80050032001c50383a50c4e18546b783df12550e960fd820d074a1e3a3d8c007000a1ec44e38a7301221ff41ee89a90ff2006c68c8065130a14a400a806b071d271e4d487a50ff126a60328985000e001433d867f19711f363fc8065130a001c002867b0cfe1e143cb87cc90031dac395c63d1605006e003800500361e143958065130a002c3fc867f170e1f3200dc00b0ff2019433d89848017002c6b781c90035004651d807b0021006e30a8d7a802b01944c28007000a17dc2fe878500b61f82006c3d70ad20db2005c065130a01ac0038005140e00640e48d7b012200343fe8ad107be0054005801b0fc217f410189c7165a01944c285210ebf184c400401b800a001c0058065130a016c4d44015839235ec04887fd07be281c00c800d15a201944c2806b000e001400a81c1003615a42a8855d1eea20043a98325153e1f8411a8181157a1d7c1078b351582369255ec235028e3c0c0ee80d8953f006c2a88801000e00142ae875300ca26142fc85691eea0c9428b81c1039235ec04887fd07be281c00c800d15a201ac10189650ed61da458189f90c6e2cd439587850ebe09b4781401b838207246bd80910ffa0f7c5038019001a2b440328985000e001400d80150312061411a82410fc21d7c04f8a9f1eea297440085b50a292a7e1eb83690bda13ec54f4a5d8e322b0451d46f5838215a45a241c980ca32fc4c2406580d6001c00280650016183c6b7860d1002182c6bd86770cde16ac3fc878514ba30cc7ba852313de1d0c39080370dea07241804a5d800e001468c8a5d0c221e3a52ec005000e0194005860d100214943058d7b0cde1e1433b87f900b61f843078d6f002a07a453f81ff0c561d14780875e938f024431e87fc93371c8420c40c18182194a1d2c2a903f10196003800500ca32820fecb051669071e2c6864e835718241ff8f3880cb01943fc8671035501963058019000e001400a83351a32184456881c70fc218340fe85651eea336c40085171af601ac0038005064a14343a18721006e1bd40328ef90bba1d7a0fec1fd074a3dd24a5c037192e1c7a1d2c019000e001400a8335038e1f843078d6f047218c430688011af63464035852b14fe1d0c39080370dea112c03243358ace266a0e3cd7b00d6071c25787fd03fa183c6b784a70c1a0e920fec007000a006c00a80cc838f18445688d1903fe001c002801b002a183430787a9100235bc5398603038e3dd42b28f79089e0dac387875f05ee1d4c28f80bf15ad071e3088ad103fe14ac19285dd0ebe091422986311296156455e40cd88aa31ba035c35f0c220d7c066806b0357182c6bd40cd838e1d7c002800706be183c00a862a80d70d7c06681c70ebe08fc123806b0c1a387a066c1c70ebe03343e6835f035601ac2128007000a0054503860d01be023407c8e1e838f03343e68005000e10941af860f1ade006c00a842f18de3dd2066c0cd038e3dd41af81ab00d610940038005002a281c308860d0c16183c56888011af635bc19285ab085e1d7c06f862b011a1fe43f0829703fa0cd2066c1c71eea172c1af81ab084a001c00280150c22182c3078d6f085e1d7c3158dcf092a308420280cd1b5a36120e3c5cb038e) (q (ReplayFast.packedGroup 6 0x236c1ef88e6932b2e1c62d89459a962c0a316cb871119107e30781030aca251455c8885128a2ae444489451572040c2a6888f0206159c2b2802d051618b44a284531572107c19286cd99fe20e220fc6cd0e861c84192841f013612543ba87ad0c9d25165c3828b15020004081854d0aca221c4448885111e109c1928d4b13d50a2e081854d05160c02316c1030ace15342b28105132a18b43d9c7b3092a25146104995820615942a68567020a112c316ca81170e221444689950c5a207444785dd10712656428883710e2206c4ca886e9667210c41388750bba237a55ccce30f6524ae44486cd87be222a316c92b10b50b5e02b80550b91040e31681030f5a33bc329810d15722ccc2bd810505ae112c20442d78c1a182c715860f0002004c5408b030d4a1cf449d8f8707da0b5a316cdcd020633bc599860b1c56351c30881050b2a194c55c862d000218343078013150217d436e825d0d9918b63068409089e18b4229802b1f651b3643586cd110d33be0818595020a1eba66fc2ad05d1313644788850f76221a26ac00112e5131626288cc831f08f40f041038c9e126430786110c1a182c3278651022a041402086930f4634f40c78b810bda17942d28495090a13541eb8001150218c400e8ba70e4a1e2433084210ea62c0c39e810311091d4e46984a711bd108662688dc820b16342ac84fd0ea6193a02dc27308420964037810500b527762ad89dc99430e7c0ca859d0b452f1e37e8bc7109e19b43398ca0978f2f1c30b8b9e978f1bf45e3883b0cf619fc650c84d0f2e21225e3c6fd03f6051c5e3884f0cda19cc4268849145217ec2c68396978f1bf40fd8bc6980706444964bc7978e0a8c41c4bc7828e0b9c13388388f9306e43e44b7381ca095a59cc58110892c9e1cf8035194128a6514892c8dfb2eac5d486fd053a20e2514c27f19dd1f2e32b82d117911bf60fd8ba9175620d410d88170c2e213c0a3866d109a0b9c13688388c0306e46d445fb828e08dc13e899f05da1f2c0df87ad125a0e5a18dc14708ae139a108c4950cad011e03f86fc8003000410885fb1db61824432804706350e5e13e8656850b0a1459c4001800208443028a29072e3722000c2110c120004739827710a500063008b670002172c75746018c0225f611c897c8c031834108860116ce183c46c8b27117623dc3088e3d0cfa20c401585dd0eb62132593c2110c022d9c2a388f70a2e22ec30788d9084e0c9460182110c020c044728b930c1637523d8c3250f61000610886010bf6182400088fb10c623f403588908003000410886051b9228a42fd88ed072f01ac4464001842218042fd8001120239cc3068559072e183c4be83d708aa19f411c8bc718d90e5e1088601117639cc2fd89010c1a23dc2ac86111c7a19f4418802b0eb621342ee860f11b10006000839693a706340a94397842218242fd88650ab21634327865113a61e8c13f839b072e2c9c552815293a716343288b870b1a156459789d2800316345b98559000213f25b9c2110bf6011e023889296cf2d2c1418285135e24b432746e38dc6226a5a5c6510ca6166449640838106013a371c67f118d0d561aa8dc484230844310831b1cfe379402388868bdf2e1c44342c3897e3462108c8c90c1a23241618211118e182c4668b4b0bde0844463860b119a2d2c11c86e312fa3522371cd291a190b0e4648211118e34a441f88c511361b8c49787450dd20b0c6a146e38c2223222f7cd2514510b0e41f8d3310e108466ac82111ce6232c6e485590c62182c11c82c2842335643088d29042217bc11c8cdf1a1917be3088211145216345b388868423226c30788bf1ab234a418088c1118a21c46a08a2910b215647bd860b04220a5c37185ef119a2dcc25386609ab3110418088c1084a22fc694883f118a1154456852b0be20c943d88d438c162332694cd291b9228a46a0c06b110d34a67c98e731a4b09dc4434d238ac237320e2c2e705da06740e24d198982001a686c02d115a20fc18088c1118a17c4305860f0c22233445f8871064a129c2ee8cff10461d0c3a2823f0e421ba401b841f084a026c07081471a66226a685c3bb0262001a5dacbb50ec134062258f7a99f709dc44b4cf9889210fc5c543a580ae0e92676c133000d339e04581150811338e69e849d1665336e229823f011a037a661c56b197f32e443484551ef532e60358896858322dc33788ba82570964129812b058132c60738c42835716340d54ca98e561c6a59ccb390ca10ad615b82b5000d28c63dd8a30994309546028109008102162258c2f08122fa4042804e992f203412c4b419682096a002c2ad05560012169c2d31ae13236416843111a9245e18c8917009d31be70288d7105e10bc45c4c2f9a2a3592043c087009d2bbe27f84fd02a20c540204ae9811e125c2044ae7905a10dc4634ad18c323b8a560c437110d29ee49684e6942b362441788c9086a22e2342c13119451446150825286c70a84003433986720d8c13e823503821eb44cf810f0d090e4e02081bb1e050d8e11a8363029e35221b1c27d046a077a19cc27d046a0ce450a81df0106053c3d68d48867309f411a83391b661dcc1cf897b021e267c59c433980a235a43b940539066083c4404051846a0e341ce839307320e7c029805104fa317c027836305ea00ac19c851114f6) (ReplayFast.packedGroup 6 0x8543098887110a02444458cdb111e149c4f4400b83820f5c2b486f50bda16342ca87ad0f5e264c0a283bf0e760ba40d2800a9a1f3d844294d0793aa16343d18bcb0cae053449643b58f2e185c43588530122222c3d487a5110e22341da881d1a96341c56a84291d0a12ec4444d07828e0f7410185db19ba09d441c8075110a09046cd43b58f52221c30b886b0f2e214c1018d0687030244445881d058a30c4429861710d6343c4438c1d0eda0a1c08883b518422224744844907be221452e83809a1f0b146188853103a087c40e8d0780f6024444583dd1a963372681c67f1121336e6a580911c5517ce2f983a88b5b220c2d68c9b858a3e2c6838677192701ac4484c85889a10245f480808f331e641fa4c2d9cc232124a4c60712911c4e3038712817f082c05f40678cb2019a380c4110e01004621b8010863f17dc61640f7892a2bd2076c495063d004e0488012809f03b402740818102013a03fc07f009d025e07b804e8013002404b40fb801203ea631c84308ee20fa62fc7f1113d309e04584970626103a5d7c8e111ca19bc4734b659f82232a4cdc01710591b9e54088e510fe232c741883111b21b9c04f842b094e266a57cc81d1112214c435888b122f11dc559475f828a309a166c2cd11511c066d58edd0832297c04f8820810b125c04246ef894e21cc14b889c8d5708e46e7469d9b7a23120acc2ed02b20b9a077c0ef009d020e04181e08c5f051c22b84de856710fc159462b873e0b9c172810f032201022edc5350bf2246219cc27d067219421aec773073e19420bac4610e4a1c9a0acc19d1ac1011e1ef8a5a802f1164631860b11fe011c463860d060223841ee80170c6207ec1228d191149005e30680470602238430588ff118e0f7400b88b70a2e183c46a8427094e374a023c04710c605640ba845306ba1d7c2298dcf092a0eb42048c1d0bb6193a1aec35d1add122619283df0e562d6222dc4e109ce12fc1ec435d82b222940ba804710c6184443d860d0cb2373c24a83ad06ba15847a0435d8a2e3ea4479415988a60914318835d02ea18340ac862f11c1056630788d5008e218c1ae88fd0c06182c47f860d002e0f7c28b88b711e6183c46a81591d6e3cb21aec60b11fe09140ba804710c6114c00b88b70c1a23cc30787010c6223542e08eb711c2145c1ef8f2d0c0e1e94475417588a605d447e8309892a1012164c93f081505d6305801702ea00b4308845311fe19c445281cb848a183c0a3862b175e0b220bac04710c6114c00b88b70c1a23cc20287c502ea23ac28e86070c1e182c46a88ff092a056478c88e11d6e1f320bac5610a0235ac27e415991fa18dc687809111c1011e229808d0816005c30880bb008e08fc229877718be052c027830919ce0102023c45300120d740238c93029e0e6c48b40bb811a08fc016869d0176183c355831518be36ec0f140bb99b608fc2298af902460d746c880ba809b0f7c0e5401798c6013400b88e10c1a0c04122870f11d6122443188f308b607a437789fd109215ac01381591a063c8444881751f8927f60ff851f13f91bbe026801711c21834180848910c6024438788eb11fe0d1447980bd0dc21cf437781ff0a3e326a244c2450912023413c81e095f71c4c2fa864715f5005e30688f3009a09145b288eb002e181c22d86310a2e184443d80bd068a1bbc0ff860b0c1e23fc46a863b07be2c0c370873d1935005e026824508b6218c00b814711222ac613386ad0f3e3584176426184c20f7c4a4404d8c160132032c08d0f7d01364528d69009a183c46a404d91fa2294306841100ca218c0268ded060223847b18611156221ec6b78d1980023462026c6110e1e23ac45283450c1a23cc05e887b0dde147c0268d6f8c1623fa6b4c67111fd019603288909acb0a8c1734d5d931e2aea6acce2d18f5091e6ac8567095e112c31884af048e08f46adcb9d1e3212045fb83b69ab312bc358859b1ab101be037804e9ab302446e7844b1e32090c05a863096df26a428a454d8a9a206c428821310d91ac635884ae8a2723fc000851311e204846df4b1f8cee225a358c0ff163d17065b780911c5637fc07fc0ff095e1cc432984531a7a1704358492b8c6a24aa5b7c60b1a91166669d89310b322dba6a4c6390c7a239a69cca2b106931ee39e850a98c7184443d4c0d945620ea55ccc6311ed292e76788a882fb05f44194995904e20846338828925718f447247b19dca20aa2f7c001118e20fc51588c48a9b3cec7a48854804b3034012441f86ea34e2035c61100d50a2e21787b0820b0c9463d406b8a9a183c55c806b1111040e42184a7109d01ae2a68ab90516222c2a681030ace04142b2802d00d6183c355841f1572129c2d6c60b112d153649585ee839f10bc525406b839e35140e7806b1256221a0e7c92b020615942b385170a9a2ae4456883f10e2208c42c8217003e073c30785ac8a9b0a2c081854d132a183c20f87531a87182c47c499590d6040c2b38839020615944ca88849a83177442d49958c1e20742ee8888925724ac14581030a9a145c1f080010c162652699cddf0a15135e26b8a289a5312643d14d2592ae0bb201cc007015a0a9c01c4d198c760a5c669492b851624ac3078a809a1b23741ee88c29257183c55c828b125533be307888896670f7c59988b099c721cc1ef887498b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ec4c04ad594462c52551c5e5147a172231ac60d0c6a2c6c31f8aa3151a2ec4000816306022d1c686847715aa3ec403d8a590e1a1eac1fc84251e220bdc3ca83d700521b5256acbb10602343431f816300022a8c54688e9163618d430782390c4a2f54032832515aa10ac04f8bb4976318fc5518b1b08961e540148b390c222dec54688e90af6183c31285dd00ca15941eb80cd059e0ef42f14b1f8a2e2a946974799803e1e62551c62108b22c6c3e9863f13022a8c57cc60b16992a8e474863f13022a8c1808d0d000218d458d8ddb1bc23de41f689a095472c6c31f86110c162d346188de0944f06fc68a49419352289c4a04a73855a35ca508c4b9097a25064d48007037217921e9c9a90bcd003e0078b3907a626041068b7b0c2e1efe3368b4c8eb7115c50446258b0223421e9cb1f154638347bc802d03f318440cdc4590395058e2c088c280cb1604459400f909a003c43381ff04322be2007c84d163e2a8c706800f16f608344c08f79017618341f680011196183c5d8400f9c1a07ec5518b1f0af601940078163015a29cc0a3860082c70a9c30d81f9033601540b1419b854e07e45278a7303361efc56285e907a63542153c2a5054e001a007c61700ca2a8c58f861113022e5c312861d1c1a3134007462580ca185c5518b1f0c2226045cb809b01622fea007c8d91c1a0f345a68611130238542bd875b0bc623dc0078b4707be07ec53f873d0c4a262c0a3831b08ae284423980dd1282232a5fdc8d91c1a2d343088bfb189b0efc7424bfb9c1a0f344c0857b0eb6178c00788f7168e29fc3a187210c4a29e25f3c4d31995019630d8064960b2c1453c4065805a2a8c58f8adf03f62a8c3088981172e38544268bb100ca232a5d8c8f711de2cdc4e88cc90e792c7e5d8884d163e22a25d8cb390b02228458fc21d040a2be64c08ad58c222dea551caa316f62be45468ad516712be65518b7b109a20c456ac2210c222602551caa3109a082c4184aa39672082c546c581105127de6a882e705ca05143f4c1bf00811f86161866a8eb7153c1e685e28d9b18343058ab88d6704fc66f45ad99ee332c16145258cf6220a1dac1470fc10a6e03d83dd19b908be1178630823718342d6829b076a046c2af85250602221c22a8ab50c16183c3c28611112a2be444b429b876a046c2af8b1111062c7c08d889105363de42d6429b903a1494180888b110e01ac44a8477076a046c2af84550c1e182c31888890c22225c4358ab310a608f4630411b8b5a221429288870602222c1ee83b5111e046c448806b0ab2184444a886b08ee183c58888891d1220740158427064a106c38d871f1316250c55d88530eb61b3208dc3b50c22046c58884590ac22fea08dc86b111e22143078889064a0b1429288870602222c1ee83b5103a00ac59a811b0e361d6c4e58d0e8237221440e8839003e22241928887084e148c3f3820b1a3e2cd43f486b30e3e046c14d8aa293b3157c4ec45258c222a344488ad510722f9c441886b040a2ec44478525076a1c3c44280bb103a007c4fb8fa50d852f9e5d8888f15aa20e454688910a4a0ed45f3870f103a2214225860b0f0a183c44b84f5111216ac4458b331a692ec64478ad5107221ac546889110a6182c44b8fab11062f9c40e83b50e1e2ec44424be795aa0ed4229870f17f52ec62ee8cee951b182c0358895076a15644478ad5107221ac546860f11122ec440e85dd0e1e22125d8c45317612b5656a82430b592c7e3058b1e95ab0ed42b085c5889618c21dac60b0b8a22344478897076a01ac30788890c2221ac7c5844b0f2a20e4618881d17ce214c3c28565110a10bc56a4c3188961e547bc8bfb805a072a5f3c1ff08963a245eec1f1174f27f43704ad5911e223428f85c50c1e22241da806b112a225c442832519fe1cf43a189c90e4200dc4458bfb1e310ed644b8df9112a17141da8945892a112c3fcc4050ca62f7432745c59e96223c180888b0c16225c5d387f9103a225c4438001111a326c44185c5112237e428c88950afa3ccc4298cd512b220e461988848b8b0f7444685c510a629643698f608b8b183c11c888917aa171444247f98602182c44b88870002223c1da888b07ba223444b8ba70ff22214489c51d155d1fe644b888d1ef22f9c44845c5894e14743468b2b08ee16ac6498894876b326c44140f781ee182c44941ab828e08b417540f781ee1e9444681ab0c26223c30a88890122222c1ef83b511221464155857d0c2e21ac4898cdb028e1fe43898852835703dc30b82c310d6184c0d5860b1126171430a88888b8b223c1da88910b4e1e94446857d0122222c1ef85c5103a251422b844d110a2bcc4434945828e1e944468cf709c20f2c239849515aa3132489c81d0b8b10c444583df111a17e44478519041e189c4a2876a876b01ac1da88928357184c44782c3000a182c3358893076a171207bc8830c16224c61886151112340c048888b07be224c4418cdb0f2e185c1eb885310d6244c07b82c30b7a06ac44683811072176c4a4842904ba307444343818ad22ca20d5c55b176503de3cb88530bfa0f5c048888b07be336c07b8613110e223c214872b0ed60e043138da508ae145c44684dd08e606aa618c60b1126220c68c8c1d0eda30c41438111184211341c04c318c1630c44494d198c16224c618888310a6) (q (ReplayFast.packedGroup 6 0x183c64840d18aca0f5c28c80d1007e0e7475e40d18a3203441ab84550aca18c41eb85311f0e137406a813d02862e94066800705de28342ce831c8a63034422a856506ae0f5c035860b0c1a183c18084a1028614c22a3c03f073e3af228ccac707ae11542b2863106ae1b5406a84e507760344305860d0c1e0c0426380550e6903461ab84550aca18c41eb85190816034436a45198aca183c306835708aa18c41eb860b0a32033406880d5173a14c6272853100b2015426345319aea1e4c2e4451996ae01641de8d7486af0f5c2b28455068300a4306860f18d90cfe2af8b111b9d05fe47f817f0efa1ccc19f886906820d5c45e8cc3109e30ac28c434182fe1df439f88ff0c1e236c2aa833f10d205fc3be873306810d5e30788db02fe1df439f88ff15e20d5a1a0c8bd068214664d188f0868323fc615884f1866373a19fc17f0efa1cfc39988ff0c1a183c47c88db15e224bc45e884f19860cfc7e1890482ff23fc66f834111e205fc482860d11f214646ac417f868205fc4668cb90a2712544a28f1713be3d0227ac4951e2e307425a839d0d250d0667d817f119a112c2e08905068221a43018f7b0c1a13d42b088f91c0e183c62d434182fe2334394844b185e373c13c81511c9905fe1f0817f1a1a2414262834119f60f842e0851307c200042e085530ad63b421a0ccbf0c1e2a6c46d88f111fe15f466f88bd0c1a2bcc47c417f87c2000447f85c10c7e15fc58d83410c96097425784c502fe14c42a385610ae623e2298c3e1098a183c298870d12be1b3422a89a30f0a21a2366c60f11b623fc45e855595e21b32298cb111066236c21583e100020e441fa886900ea3aca0bfc3e1163612bc262834111fe15fc00085c111e205fc58888330a6222f40908a6b086a2902298cc3308aa213c3c2853119dd05fe58d834104ba0f8425788e7098a05fc2b588ff0aaa23e400085738b82381a0bfc8ff0aaa23e4478857f07c200042b888bd0242090c31a87b90f7615cc39b8435132e20cc1fc81471e0601d40bf80e28aab23c41f080010aaa154c45e802d024229ac39b899719e50d061f083409a1b0244358890497fb2ff438d898b1515113e2278d8e945b28b42314cf9853a2b0a61dcc3b14f1337e3068cde99e70fc41fc843500ea20cc1228ca499df1c4c4344cdf99be3adc6b74cdf9d6e169c6a1434188ee0d0264dcf1f11ed3176045840e98af099c08d4b7b8c7216a462e4b4d8a522a5a5a3c27d167305640ef4b1f885e00da58ec25902351b2e11084390d952c6e31f8eae9633021c2044931864a2262141c931050624c40a881e51262054424f89af0806140a58ac9af0cad2be633d886695ab23bc33788ea953709dc08d43958082345426e839508092a364308d3910c528c624a8f4083eb07d408d4a01834a28024b4c3df19651f4e07c80168f7f214442b88191a8220d23dec06b1061069e46288ad0a46069a320cf2f1032082c4284635801e11dc5644573884a15cc518445388a6003c43b85ff0c6a183422588790f2a00a441b851f0c1622042d7864110de0f5c06686d506420bdc58746419036112c3ca88370c1a21e428f80290bfe190430788728c83183443c85af085e190458c874305ee1c8478c803710e9190e58e80688c8316bc54d89ef0642033443744538c22114c7bc863590da182c338888088a718443068c3110da114c3e9860b017619c43de441998ae172204ec3df0952027420c4625877a1722007c00f1a2618fc2b98b14824f00f41ea839b024d15ce31f8af9001e3a02269c08101bd011e2fb804680cb070403241639a2a2bd2032c3d719e5003e3df8b1b0c7e190431a89810cda2d340488b4716f63ec4269800f1a5e15cc0df81b9058618940328643151a19144f481628c8b345457246438c4a019431f8635130215cc0d487bf09a634bc0078b390c8610e4313876f0d9225a2312c63f0c6a26043368b4d163615cc0dc82c3037e1efc2698d2f16f63ec40488b470c8a0f5c7428a8d0c4a137468a81630ec70f74528462599f2112456a45738c7e18d44c087bf09a634bc5bd8fb10cda2d343228b1b0af6332431282c3000e04fc3b184e50bda15cc67c8a1708922a3456aca5102c51d8e31f8635130215ec58d87bf0cda2d3426986251992001c15687e118c21d8a312cccb0b7a0f5c2b985e489a718fc31a89810cda2d3458d857b038218946658d7707aa134c72a87628c4b15ec58d863f0c6a26043368b4d038233240488b470c82190c3df8007027e0ab420382eb151a07ec58f83d700ca10e456a86270ed62c0c1ef86150c492c7e5bd8fb10c7e2c6c0e08635130215ec3368b4d1992001c09f82ad05d607ec1618091168e190432187bf163e13942f684250ad2189c032876b13d22c0c0b183df087618925bdc63f0c6a26043368b4d163615ec5bd8b390382326c15582ad19af001c664c3cf1615326e0e089ed1e3604fc1ea8ccb1616001a5bdc63f0c6a26043368b4d1936185c5bd4c9b8c7e18d44c0866d169a190432185810f7e23a40b48d2f0c7e003c0488b470c2a18941ef8b0319271b8439e876b03e21434209862683a3147c66b81d0936b26d43bc47bf8c7e1efc306898098c304fc2ec83d5153d29ce2608a728f7f18fc30987be989b10b41ef89188d97007c3654bfb88ee27ea31ac5810c692ec651784dc962b) (ReplayFast.packedGroup 6 0x17e63f18043008a00bc018801d177a177421387d718621fca031c6cd0fd605a430884650fde00b403184250c1e072c3fb842f0fad018e36687eb08ca1fbc0218045005e00c400e8bbd00ba018c305860f10261aac3fb44658aca11922d4c7eb15a6201a0b9cbe1101d055e5ab89ce803b0114018802f00860184031801d1f921834405853502ae201c2be89250e722724347875502e6173410685a90fc6078e30b881282af00740f1816902ae29cc407803100860114017801d1f92183440585350bf20b743f5827d152205cc36286c913921dbc2768b1b0af6195c2fd849515a12a4616e87eb044217ec3eb4a738062010c022802f003a3f24306880b0a6a018402e8a7300d1007658a801d041a2a4200ecb57100e00743f7853f02e61b243b789710fe626b455a8b57100e19d433687eb101e2f0624a858d1b05113e2c785e2803b0074306880b0c262f04409401d82d230b4405844f0c160072616c80716af19e433f8b57101d2f063368d05101d0876336881283c71834405821d03c61f7c306880b1782201c5f0cb870fcd2f0610c853b1782273e0228043006200bc7e48173139e30aa5e0c67f16af1e943f546cd8ce21b320f1c1e3162b18344054ae38fd62b4e33b86cc850709f472641e383c60876569880e83c72b8c03a81e300ba017c10e82dd0fd609f40ef82370fae031c35a86b913161dc458d87ff1e6e1fec14180010fe6189c1ee851717c10a0e047828316292c6e2fc85350c4d08760fd821d03be09f43f54ae385ba1fac5698cbd101d2b4e3368ab58c26204a356c7eb05bb19ec16e880e83c71ab40f1456b886610e42b546ad8d5a18643fb41e383c6203c0f2827d0fd60b7633f8797100d078e21286210cf219ec40387eb03c60794719823704f20b746238d1515a12ac604f80c49523186c3f14a738e721a3c0b64a6b90262706336880e92ff19fc3f5827d0d7b19e440746ad886210a42b5c7f3011a1f5a1a8c05d00c60d444bf89648757142c28683ab0651131611b8efe895f08d43564389837601020bfc449138103560208d150d7902ee05d845502fd02ee53980d5120a29ac05d85610712233445e856b1b9a184421284411066220446d860d1f2623e41808869064a239c03d8b3512661eaa1c4c4af098905fe1c4817e94e702ec539856702fd29ce478860d11f229ac3078e611716236c30888810176373445e851d064a2e244194a6b94d605fa042c4fd09fe0c540a68085008129ae2258389871202ea2b5c56b0c61290e2ce85911de129060328035141b112450449df889a110c78446ab8a561aaa4d1c0d901ba115c016497d828e3bfc4aec3cf147a17ac5868035178124be0e682190dfa080c43683b51dad1ee60e081aa8f3f1f24161477b9aee16ec5e0813f000d1cc62de82c30b76001c27f87310a051cd6471867b113d1cce53989408e6304fc63f80910bae175435984e309ca0ff464047298aba31d21c4c567071218c2377c1cd0c8220dc10088168dab19bc366c60b10251aae19285af12b91a4e10c820304361f6c3f187d70cfb070415481aa8cab06e40a38eff05d600d46be4589807e00ec2504573952207c22b5c3890175157e21b88328aab14a442745539102083442745318ed6272449245198326044402040b78682373a010c89d004202da210c421105221dc03988d08a03242c253866f11c90d06117811a803b0d044be801c88cb11543c2401d895e00721b5c99b118e238443d891711a900762e0801d000202ec5d786110c1e18345408ab908ca19bc7c1899b118e0dac43d4465909a28ac47e436b922e218a1a0c01d1b9d0cfe3778ad285630f44188836e83eb1dec45f401d8abe2ad400e40bb909e07d445e836b0c1a23e41588611017620cc30782ae856307d445e884f067e23fc1b5860d11f214ac0358905005a21a430788db064a0d04419861111020ac452188ab0e7a272c38a436b8c1a0dac466833f11fe01ac48281f511f20c04473847708ca21a4307850111e215647bd4501917a213c2958c2d11991196307833f11fe1844466806b120a0c044738477098a07d445e884f11f214ac00088db1cc20abc19288330cfa15640908ae314850dae0fa88bd109e110422c88330683183447c8611055d0cfe2e5817e8563112c0e542af8caa2202119c13f153d07d60fa856502fd08be22a82390f3e099c5588eb304b214440a38093146a001c240858883eb183447c8455003a1e14588822f10d220cc0148881109e0354482860302fe159468080cd134623341908f1d11e10356035817e803b00740fa4021894e227a00ec0d100421154318867d0c16183400e82af0466183c00b82b10b82144c0008a8101a90ac63988300855f182c0688a9b067d035633b8c0d1145008606a83d108aa18c4068860b0042092476a86aa8393094c15882af000d008601a802901aa0f2c22a80d10c1a0924307834106d60d0c010850116963f1a010c035004207240f28c1f092a166a1a0c341006a0c1c18280210392307c0f243418c1a0d0427a8b67145d0d061e8859b0e1e0c047d184a081ab11541a080d103ea182c06a8233867e166a06ac4550c62035426e84e708ca146206ac60b08aa18c4307823303ea00d4242811b0256016402a831d098e035427241f583ea03447574519974a0c721abc4c70dda046a18ec4550c1a))) (q (ReplayFast.packedGroup 6 0x1d9c2028ce70e3a0a1a2fcc1c10aa2341a2d4c9dd0ae73e844fa456b897a3db21a8c23506a215740a7827b082d11ee0a3844d1d0a0f5c50682c30b5a3454220c2ab01a50dae73188af086622fa095c05500ae0724095405d91c201ac47140458cde0daa021c99111b100c6439881b10e221d403d842b094e2fea017c5ff08f62eb2012c025003b017440585fb0086011401780310ae62ef402e880b0882203c035880715a61fac2b58813003a1f6c61987ef0a4616ac35887fb099225143f9444180ba202c00e87db0d9a1fac36a88070f2a10940e085670486010c022802f006215cc5de860b1b9a30cc2e2844110261f5c3f7802b00021fcc18087f703161fec5aa832508ee129c3ff89fb029e01ec3ef457380ba2c522b5c05d0c16202a286c3cf161a1372209c493188d0d762b483d716520b0c37a8065038216ec003813f0d6600d4271405f8382017a1a8c14f03bd017602e87e685bb009c1208147140e328c098812f0c8a06ec203400b80ca002c0abc5930f45017602e81570fd60a8c16e881280bf090452a405d80ba017c40386790cfe203c56187ea80bf017c16e8813003a1f6c33d87eb0dea019410ec663164e1dea02fcb87101d01763f7805f02ae1fac561880f0fde00743ed8045008600c401786790cda201c4098613076a18545de87d70fee149c02e86b7179d055e33d867f0439017e02f84390fae143400e87db076a055a02fc01d0fb6204c30a87f7086210a421687d70fe61fbc0bf8351101e19e402f880686a334f460e42dd8cda19cc10ec80f170e201a030c4771515017e33d83b50fd5017603087e3043a017402f8ab083c711346af808b185d018603087eb0cea078a030c35d05ba01843ef821d00ba017c2b987d706a2104c4b287710d72031c03a807b0fe60c4c224840a8827010c022802f006200743ed82dd06a2186c5de8563045617e4209880703822754032856b16610d461ae861d0fee01841a887de8ae70d7430e87f705ba01843ef801d0fb615cc1a8c7ef0b520874293832506a115ce0a3822b08ae158c503802716fa3dbc05682b1008204440898a3f000e0f2c5d2862e88270b7400e87db0bf2149c40387ef0b1a019216ec2dd06bb15ac2b9801d0fb61ee434942dd8062010c022802f1f92087416e8da50b510b7630b88130ad61dc435c89c100c21f7c10e8157003a1f6c02e805f0f721f5c063807b0f521fca030c2dd0c3a00743ed82270d56018420987fe80c31f5c1ae801d0fb6089c10e805d008a010c018805f005e186c5de8da50ee21ae4063807503c225fc40380610d591aae3eb861b0d551af629986268d571fbc1ae821d003a1f6c02e8045008600c402f802f177a149c5e787030dfe1aec3b780c71b4a01d470e87fe86bb0d74349c7d7086218743fb450d8cea1faa1aec01d0fb618743fb842906be1fca10ec1fb003a1f6c28687e30406083c10487df0fae1fac0a3835d03820ed42628d5104fa203c10e839387aa1f2415682c3000e138c1cf8b0a86bb00743ed88070cf22d5c407827d06ba0a141c9450d8a1a1f5c10d821f0fbe1fac2b98061803a1f6c30b806114d50e5e2ae89d480c30704030827d02962a5449681450f5a0e5a2fcc5210b53186c401456b853a1f9a286c1fb05ba1f7c10a87eb028e00743ed856b100e07041da8eff0d260a9c40983cf0cda203c3d1859314521f2c27142dd85ba1fac0a3850d0ae7201c2b5c67303c5143616e87eb003a1f6c4cf861704fa29aa209c56317c50d7e04687770296357a0b9c3d10635018e5148a08803b0074031880b02e62f844e04173803a018c40581578ce6201a030c27d1bd100760ab880702e6204c0218045005e00c400e8bbd00c6202c29485f700c21f7c10c84130c4e15cc1af87d6882701843ef80631016204c0218045005e00c400e8bbd0a521dbc36486ab0c2e1f8a1afc063101601843ef82190cf61fac4098043008a00bc018801d177a14a41af822d0fc61aac361895f125207c430a87f7082614321afc42500c6202c33d87eb028e055c403881302d21f241618e8519ee1fbc01683cf085a03841af80af0fed0186031880b0cf61fac2fb8813008601140178031003a2ef4294806100ba185c3f1820d02e21b243b786270ae61f5c11b856a8ae7202c21886150fed15ae031880b02d2204c0ab88070cf61fac30b87e3041a17dc0218045005e00c400e8bbd0a52018402e81710d921dbc3138425028e1f241618e850fde00b42b580e282af018c40586bd00c6202c0ab867f0fd5055e409815701221dcc13e892d0ca2065402d87e682af010c022802f006200745de8063101614a43ef821902ad018e031880f00d6201c57185a90ae6204a2d4c063101e33043f34573803a15cc18087fb0c76010c022802f00622ef43f983dd0002018c407806b1456201a2b9c063101e2514031880f00d616a2031c0630daa201a031c6cd0fd6010c022802f006200745de80630fbe17e42b987ef0a561d543078bce8eab010c022802f006200745de86cd0fd6018c3ef85f90ae61fbc29587030d1e1aac30887e28d57018402e81ff02e115ce02e805f1ef2183c30887d71e5e1fdc3f1809f0ae517e63ef8043008a00bc018801d177a109430887e303fe17e47bc860f0fae1fdc215809f0fe607c438786e113fa3f222fcc6110fde17e42fdc60f0fed) (q (ReplayFast.packedGroup 6 0x320c2fa422f87be1844377860b002601ac6888c4a83e717d401886dd0dd2074c0f7825d0526095408d41db8086112c00980310c1e184430688dd11be227c42e8c310f2a1bbc3e38bdd108502d60358291052e01ac05a81d98ce234c4472886707be2dc47d640b580d6027c338883101f20b1a021c60b008602d46e741b39a2a03b62458040816b02d427a8512816b112c05a80ed184102d675780438c1618344a280430486091405a8ab90c1a183c30580bb00261c3c060853d006206cc0e5c8d90d5222ea05ac0430486251411c860b196a112c0fd80310c1e242c122817d013e02d2093c3df0e2502d6018860b0176183455c80c1016a07c2021c60b00262514688844b0176183c30686310a2e337c021890b01fe2ebc55c812707be030451982c1173205f41af8d311e59010e22586310a2e182c0098945006202ec30786110c1a1c3c2b0802d0396010c0d9c0bb175e2ae40bb80c08087010c70c417781763e0c33784a707be266c45b8dd1085e291c32e8af6824f05a428b89450c1602ec306857115aa182c4a28013175e1834307890b07be02ec07f8031157234440bb81b3193616ac2ff899b0416049a0d9c7830a1505de01889450c1a182c55c8169089602ec32e850b02361cf411789fd1969049e307860b1216004c6888cb3006103fe48584a70a022382060c8490cde213205ac6e113fa2b52009c60f0c1a1ddc0094067813e082c0f940138d621704307860d002600c430580bb0c2203fc0608dcf0eca2e7478c844b048e01d473782f7076e034407a8c0f07da11a425184b3000e019c6e381270b8606cc05a8be5170a15ec0bb86610f121cfc7878e790bfe2a720bbc1771c2502d605a863103b607640cc406787da34c416380670ce2228c20fc3250d99007600e841e86b700741ad4019803a006200ac01d0029028e00e80a28067007401945b3803a16ca319c01d1235162600e86a689ab00743504453803a1a8a1e1c01d0d3d0f0600e8682869b007434d40c18c1e1834009834d080a10241db80c1016a18c411c824517ed0306307860d00260d3420284091cde0edc07f86b10c22166c060819516c230c45fb434d8c1e1834225801281ff183c3068013173a3c6422580ff076d06862028305010d03fe5f4806e8063046c308803110fe300430580bb00d621ec2d5860f10e6068456180ff04da0a4c43a8ce3183a18ec25384d4806318441e0887b0062182c05d86330c1e21cc60087df10a2180c1a687e70e1e290c437881b1ab60c94217887519c6129c4f5434d8c220f0443d8031069a2764229434d8fc618441e0887b0062183c4398c010c1602ec43783250fce13f427f808505ee20dc29585af13de1d0c4bc811b0b12178c2f283c3031a0d340f1842f1035162627f844b0c16183c30682d70646345461784091b86042c2c443238c1618443068193031a0c8c129829f15451f9e30883c110f6114c01847e38c220f0443d80310ab2114a3efc611078221ec018844b15d2114c3edc55908cb167457743c18c22182c05d863f0b963e22180c0f91ef20342018c6110c1e182c05d860d060200c443780010c7e19bc54c83c110f6119442840318c22183c439860b017618341808875094e21c423b80010c7e300419284270d1a1f2c5fe887700ea0bdc3378a99006221ec42885590faf3acc27e858f1aa100c630888710c1a0c0431f860f10e6300430580bb008a2a641e0886f064a2d54018887708b22e821e0c63f153201147bc856507ae00c419083c08f970c9421389fa8f7314ac4f745898f26131c27045478ab21ee4307860b0a8e1e4c26385888a8f13640878547199e01022c4c55900d613942e884ff0f9616240a947cb8c1634540c9832302351ee630582d68eef120400947678f6e22ea3adc8a10ce223ba3aaca1f11ed1b3642a8963107515ae4a88bbb1089137e03488ef11962cdc27842bd88ae0af223fc42d064a37f45fa41058eca0fb4540847f0ce223dc45d80431196109c082447f914622844548b0711310cbe2b4836481bb0f742ed4063846e03740e28147088a029c03184b109be354459c406381ba188403141c5828e11143668a0880c7018c0a3844508fe029c11b856b0b121b346bf81c512d60f446a840dd80c6037209dc091046e099c4d282a3065e2ddc09d80fb00fe078235bc2670546094a06ec0dd046e051c3aa8eb5065f099c6b242b9940a235206ec0630c4235fc11b82b900c61d9c1e8875b06360e7c22b81471b5a139435b85e306ca1e4c68584c701ba0b5c197807e8d6f08dc031876707a20c6c249814708ae139423986b7014e145c2ad877700ea037409887d11e191dde3bb85970f3f232c33688cc8eef236c33688d88ecf115c6a88ddd0572051c3b38a090b1227d23b3c6211afd0ae622b81470c420ae426f8e851aa22a9c6bf42b9846e188425984b7000e0ae43adc457028e0f5c32a8a0880c7115c03144df87a2120c26f46b78d6e083422b806310fe08dc3ad4755828e1d523adc1470cda19e4440887b0eab1e7c742471d85da06440e247038266131a2b5c147046e13842b5831b09720f440038d511f1d1b5625d84e08d9b0f5c67b86550d9312e425e800680c7051c053823700c62d1a35bc0a7178d1ab60a3875a8d570f5c37a89a9027e2904349c73b09c9198e1398c1c8bf711343b68495183a) (ReplayFast.packedGroup 6 0x2b2c380410b8c1e00c40098a81020a182c05d883b1082210c085881682a7183c018804300262a04019860b0176054c44e867711aa183c035860b0eca02ea0a9c0b5103e19dc4cd86710f79041641f8823117e22b405ac52b048d0216019860f0026010c54080310c1602ec04280b5020a054c41181f5039e22b20a9c60b0176183c009804315020f8c0a988271052208431d84a7064a1a3451286710cee11cc40c88311a8e266a0a9c3e3008600c404f860f00262a0430580bb02162374458851d0fa9042e2538f5a820b2a0444f881f1132226c45084a708560d2205ac0330c1e004c0218a810002182c05d8611016a0084654889e816b3e4c0198043002600c430580bb0c1e184414b80b5017f19c437340b59f260214019860f0026010c018860b01761844306806b04ee2d2c12e80b503ea31da05ac0bb052e214c4d3867713350216019860f0026010c30580bb117e209444e88af086a02144688a9b05210216467863b117e2a0468e806b11b211dc4e340338c1e182c05d808501f2347404280f9002e182c05d8043006619dc44d4033810a03e430580bb1542021407c80170c1602ec05a85ab0026183c308852300660cfc5954033884e0c9407c80170c1602ec2d580131a46373c31f80330c76129c4bb8b92806700cc46e40b5810a03e400b860b01761834704408588b2010c009860b0176183c3068085047e02d403586310ab20412042c0430026182c05d860f0c1a021405ac0170a7a38242d580010cee227444f88990c761f32042c60f0026010c30580bb0c1a01ac082802d008615640428955082e046c0a184590086004c305860f0c2202d406d8113168213841d28702816b183c3088b490fa1021605a89d3010902d62c88152810b15642f281530646046a021c0130c2218342258043016a156405f816f010a03e452181e309fa13fc186818d010217942a38408810b05bc05f8043016a156422580130c16183c12480850b3a125c20481110216139c27083cf06ad05be3078031016a1c3c0d98611008630c4225879500d605bc0e5c1cb109905be306860f0c1602ec0188013016a1c3c05f81b30c22010c618844b0f2a01ac688816f0e461d140f9860303a222bc59985f483a307447dc884083e7216c42e8819163e215a0b7c44b00861e543088c31036602fc05a870f0c1e1efc374868f0086184461880b50ab217140fd870f0062183c301816f115e076e543882082df112c02187950062182c3088c31036602d42ac85c503f61c3c009806b1a22183c30681d1104a210400f852b02dd0746599832516120c940fe88168367010c05a85590b8a07ec387860b002601ac22580310176183c308860d11ee234c46f88b5143e30c43ca882b108e027c217801f14f230ec391813702361ba42098d3f14d224e205fc0b50086112c57487da816b010c035860b0176183405f88f7143e183402180b503a202fc4238031057620ac105860f11a6027c00988df0896182c05d87850366159475988b500ea10bc00f8c3914f102fe02180b503a20aec009844b006202fc3c282390a2e15940ed81b31d6607cc410820b047a05ac0d482e505da049451a8b1c847b183c45780310d8624a408d8a6900cd07ce02180b503a202fc01881db08961e142b28517057601ac30781f311a22364412801f0416190a0d9c44b15d2010c009860b0c1e354413c8413072a06cc09f82df1792131a0f9c0310c16004c68886110c1a2ccc1928247106220a42ff8b0883b7010c05a844b03a202fc3c285650a2e0aec30580130176183c308860d1082210c40b883d16660a2a0e8c567047a171205fc04300d6182c05d81d10086034405a82bb0062183c05f88d103e620a205fc0310c1a010c0688611016a0aec305801300d602ec30781db166602fc3db82cc83b71834308860b0176183c62840bf96660c941668cff0e861c8459a8671103d02d6305804300d6112c05d860f0c22183405a80f918620c043ad87650ece1d5405f8cad10cd02fe19280310c1602ec05f81d1907619c442640bf93fa2d6205ac0b51a2a010c0358d310c16004c688844b006202ec307860d017e23dc46988df105619c41ef809f11461e540df802903b222d42178b04817f02d468a804300d634c430580131a22112c01886110c1a02fc0e882c50f2a06fc0ed802907be07641f6822f10ae2064123c325085e2e22117c6ef045e20845c68816845f027c12341f38bba22ca0ecc56507ae03345a283bd063907462258043017e18442a680b508e6010c0358d310c16004c6888031017607440ed881f094e0f7c659872505262e043938a2c83a301ac52b829703b102fe0358d310c1602ec30788d110b620943b280310402183c03588d90c1602ec3ca88410a3e02fc0e8864716fd02d6021806b1a62182c0098d11089600c405d860f0c22183420282f7016a07cc46988d1113a216c6188795104a210428f80bf15ad07ce30686110c1e182c05d80310026010c0358d110896101417b840900ea02d469881f301f230c418088a307da107c44c41f38c1a1844307860b017600c4009804300d63444225840505ee102403a80b503b60f7c6988bf7045e21542a6881f013e07ca117c44b08121834308860f0c1602ec0188013008601ac688840505ee01d405a81db07be34c43ca822f103220d404f820b048f)))) (q (q (ReplayFast.packedGroup 6 0x2fe0458116816f10ec46c40958b1e1412042c82908622342035cd3311d101762c18018808b0aa433540438b0a0d32019cba910963a2c43e4031937a1dba010c0e709aa1afa00bc1a10811004e00980310c1602ec307860d008600045408017004201ac2e08cdf006630cc1a086a50bde01144a1899b0f622c4428b805d12e6142c3a9405d8042005c1498ac3023501162fa8a8d0dba3d82019c60d002e00843d285c100d6183c00980431502000430580bb0c2200cc239892d04fe19442bd819503223c941418f3d0ec21a944cb87211286069c02e8421008a0fdc03d83f880bb09140a38f030e3901164ca84210a5e2082019c01700421fb408d40218c1e004c0218a810062182c05d8021010a01140b4803300ba00b405f81cb016e0304295809508ee042c46740c1915e22c448b8820816f216c42b80b510310256308860f0c1600c40098085008a01740b4802d017e010c68880331502000404a822f10490256018860f00262a0430580bb012a1f644574095956602d4458405d810a011430580131a22005c30780431502000402e80bd1ef228ac4cd405d806600c402281690042005c009860b0176183c308860d0052190402e80ff121605f404f8acd00e5017622a856507ae2f5406681d9059e0eec17084e4806701140b480210c16004c68880170c1e010c5408001006202ec30888bf10b200cc0ff805d16e22d7202ecf790ae9011600b8043008a017441f4045810a008400b860f0026010c54080310c1602ec30880b7119e2394421885d186622c419280450ac22c444138fa716690116619885d012a011205bc021002e010c00980310c1602ec3078611016e30cc41a8841109a318c55988171ef2011205bc0850042182c30780bb016e216c42b84a7064a395c38f8943138502de01080170062182c30780b711b2210412180c10ac218c45888425104a01ec3d5898f1ec1030604a890a816f00c430580bb016e22ec41e84771566208407c82c0816f182c05d84a7010a004c688804300023e32042c0210c16004c00b8043006202ec307860d11a6237c462869d10c22acc4158085108e03e455c408591be02ec46288d30d3a2acc4158245010a109c45a8bd5157102160ff88df01762314469869d156620ac00080850e1a1c5c4fc86dd14f2026c49f8e9e810b05a458882450d3a23dc46288df150200043d583f100ea0bdc6528303005a2b1c55c4021802e183c00980431502182c308860d0042021405b802d017e040c06883e30e021c6c4c580c111be23dc3d580750236099c75940c18c16010c00b8021016e00b405f808501a20f8c30780131502040c30686110e021c8c374803101ca03042958e6b104103063058043002e008430680b707da145c01680bf010a03441f1860f00262a0408186110e021c6c4c580c10002210c4268c630f560fc403a82f70fad03963058043002e008405b802d017e021406883e30c1e004c54081030c1a1844380871f128629fc05d40d18206182c00b8021016e00b405f808500263444307860d119e234c457882511b2210476f852b08ee005c307801300862a04018860b01760344393878908c619840728293123e046a081c60b0086005c01080b7005a02fc009860f150200c405d860d0ea6040c45788410a560412081c4a7020622c4085c0b5104d0416307860b017600b405f8031115e2094420820b003e197c65389e281a3007c10586c68183183c30580bb03d61834307860b0176004c05b8043002e008401680bf018214f4540803115722ebc0bb88bb016a20c205fc1f9002d02de042860b0086005c010860f00262a0400080bb0c2218347c980b711a61d4c45a88f70d3a23a421382fb15161c344fc87010cde1f4a05bcf93010a182c0218017004208e4009860f150202ec30680b70f2a242c16080ff084e02fc72b40b79f2602143058043002e008411c80130c1e2a0405d86110c1a10943148459005602dc48582c101fe1c0405fc71b1392262c7da8c571f26004c0c7834f00ea1eac46e40b783820cd479081671e36068c5c140858c16010c00b802100660176348811a8067183402188c5002e183c0098a8100621844016819b0209008611c8c3317aa02da00bc0430c1602ec00b889b0f6a182c05d8043002e226c0358e3e802f004c30580bb0c42005c44f80210cee0172010c60b0176004c5374017802e00cc02180130062182c05d860f0c2218ec0428297113a008462f80bf10aa2acc40f83011495008614b8a81000201ac4528c0d16063d8c38d8020810b182c05d863b0c1e004c0218a8100021834042889d094e042c03580d08217182c05d860f010a2274253863b0066004c0218a81000200c43068c5f017e2154559881f060203465eb8972817f00cc30580bb01a2292a042c60b0066021405f8dcf01a311542b2812901a102fe04280330086004c30580bb0c1e18447578301017d021630580bb0c1e004c0218a81006201ac04288d51336129c64340858c1619dc05d40178066010c30688c51146021441583010c1602ec30688c5010a20ac33b8016810b183c009860d0c1602ec3a988d31eb600c2019c60f0026010c018860b01761834019808511a61d4c46288a31eb620aa042c0330c1e004c0218a810062182c05d86110c1a0214082810b02a622bc44c88b110420f8c14b84a700ce) (q (ReplayFast.packedGroup 6 0x19b447385bd0b760b0c003877b006a1aca13fc19d0026238c18188b100ca210c13f88e5055209fc47283031162019400988e300b621741a0876b13960d8c1a4823305810d8e13f88e50026238c18188b107ae115c2d682c08693230400988e3108608644db8826868309fc472801311c6016c42e830311620194421821907ae19b44b288e7084a08cc2d688c1086e209a154c529069109fe154801311c6016c42e830311620194421821907ae067424a892d118209fc0df85ed0a2e153c46f834112ca10dc2148827119e051c742836305d10aa61548656872f0ea43b54393967e360a181c19d0026238c18185170a7e149c42188df038226a42f68c6111150c0e1818335866a23921c4c1c1072d0d8e0d286c88607067400988e306060d2646f85b505810c0e181805b10ba004c471834112ca19b421688e70c2a233a1a0c19d0b4a249a15dc3d70ab6178a074c0e904ad067615d834111ca067400988e3111619b447386870fc10aee15d88e106920f5469f888a86930aec47083490af600d41b188dd0b3a09ac4454363857623841a088e50606067400988e300b621742fe836310860ed40e086f5104e17ac45884390a2e09421b1c34111ca0c0c0ce801311c6016c42e85fd0a6a19b44738d93119e29843b58627084a10c4273834f828e209a1a4c2bb11c20d04472819d0026238c2f481b90fc20b021a0c2bb06810cfe58d853514c50bee17d87a309320f542c984e305be17a217dc2fb067e1eb42ef8b74867f0f546758d830bc2059217dc1f30cae264c3d642bb833a0aec4728ac311150b8633988e685b3272461588dc85a31e8c4c282e5028a0e22154c26d1115067600988e300b621740ce82e10406086410d88e510ea210c41382a9054e239c52981c1079e17a40abc1570385067600988e3069e239c16c834f11ce0674149805b10ba004c47182d105f623842f485eb03e616342c987ad0a2e352446e87a3028a264c27384a3084a0cfc4b288430ed215444c38e5d11bd0bee1a7834911cd0b461a788e705a2222c16ac29f06c50b4600988e3079e294a0cec34f11ce0b440ce8357079e0bec00342d185a2004c47182d511c20e4c1d2c67911c90e4e3298c030ca10d5e4708349802619cc47142fb8542222a16ac2fb05a90cfe00988e300b621742fe85350cda23940f9865709ce15ec2128a6316350b5616a819d058604cc36484c711ce004c4718e39170e0b6633688e485ab0b6416a801311c6139427184d711ca0d3c160405b8026238c02d866d11ce0cfc30988de867f0cfc470801311c6016c33688e7060617dc1a485a50b7a16ec1618005000e04fc4f688430a52142c4a1876f0c4e109427283d50bb2354435943498026238c02d866d11ce0d3c1a440318062189a1a4c33f11c2004c471805b0cda239c30b83030bee1f846c981b9119e0d241c988270862189c3b4892906ad0e4e11b81470f910d5e43a87c703e10d3e151888a869b070411a82e48693145c19f88e10026238c2f58b83168a354445884c50a7e00ac0fb8842867f0aec02dc8e500b60cfc4724341866a238219fc77312ce06544964335970e222a191c9b316310c760ee8408862f051c22684131aa23772181c2e103f6004c47186790cda1cd447088e70c2e21d4107820d104e210c0a383b50382267c180c3931aa10b86170885c82fb11442b4817c85c3004c471820305c221d217dc29d11150b8600988e30cda185c47342cf83823bfa14ac2950c650b3630e8062858f31c420642c18cda239a15dc0130cf2238a156c2ad0122227c3d288e4855b22ac3d28904852f1c6c4c589cb157619243bc429190d23664466883300f602ec481888106a600041488619150e236a148c92918910a2e11a8be281030204094428383820b944cf8c75024a26a2081c449012221d431e8425089a10ec671810305062964009887d0bee17f443f8d4510a10a0e40d886f002621f439787690c2621e42938a3b10a21e5c43f85f705062afc41b835100d221da141c01310fa19ec4364103802621f443d8d9710de004c43e8539012210ec439844d10ea18f424a867f10da1e943b9835302063132023c63d008d09260008a491191091e000864b146e02444df41f7879e0f5478d8d51133e04940a287f503ed091622181470da908a60a3822904ce0a7417342438372174c3f0423f8546223a11ec2ab055a001c1688035161508e60df8a9e84670f5c2248ccb0586058c27281bf027e335a117c55b062611241eb80d106de0534014417d82fa2a3c00341ff8112105a0fec37308ea11820fcc22507aa0f3c15389f683eb0f5c50481f39eb224b20e1c1c11e0504f62ae81c1038631d2056c13d015a03820f5c007079e12e423341d98e561cf20e8c97500e5073e1ef8b048397345420741b3974e07b20d3cc3505cd068617b8f388337163c7ab418f855a101a088c7c31d8903b624a8111032e03b20c6c333079a0db20bec027046220141828dd909a5016e02d888a82ef17a41e783d50466001a0b7c4ad0b11059e66080f682a7212c43e882f164202d445c4129827a333406d410b8b121be2082c1331911030600080c1135e127c510410390ee181c42840ff875e178a07cc4970819025618a809481cf0c5c6f540e5811e391c02040d18626112468a8404819b156c5f740c18002193c328849d0f45) (ReplayFast.packedGroup 6 0x2182155c2ab058633c41cf814708f6215c24c83cf09c608f40e18033106a14fc060449999e20aac161847b10ae0e7c43185390c2a1264060447b8796115c67b40c181820bc630a82f08183214423d876b0ede1da44a1892902b218f406081ed052615845ff885a8ac312ec6c98d730b4a142c430447b81820e7c23d862685e30304431856505e111ee1cf856110c6185442d8431085210b440c885908f6215a220c4410585158630a82f182b2216c1ef85cb01820e7c2e987a50c260bc4430863d093200c43138857086210a440c885905ba34e224cc1590b96174c31e8613150a21843d2881110be0bc442d83df01820e7c1a98033093233c46328f2d14ea0bdc42b832108ae009c1e58366893300cc1cf8353028e07ec2e9861301821584168873d0932115c6f8455980660aac0da85588183108406081108acb1dac2b0c1590c2a327c42d455983f62d8c1a945498b760112102c90f07e208141fc44c782b21d3a051c5470146187444e40a38a8e2eac42a821b103e15840fd80a31132115c2ac84ad821e107a08fc51b1141028e2a386170a8e242442a821b0aca228c2b08bab103e131c4558549085a149c2d4871f14be1c64256811f014516a677b88aa8a930f6c1ef889b02b211343d9841e898f0c8430e800d126222721d5c51f07550a0e2a8828281db03b41c544a18a9216a20fec63d03f9117e22f84c688df117c25040fb88be03ea02dc46f00b511a6234805a88db11b402d4097812e016a077c0ef00b50dfe1bf805a8923124402d40eb81d6016a07ac0f500b50df61be805a891f123c02d44b7896e016a259c4b300b512c6258805a890f121c02d4485890a016a241c48300b51206240805a86f70dec02d46058c0a309226fc4e909bd0a0e11a828281db03b460e44518c12263216ec45105b919063d287308c6b18244da463189d218d2315c03d0ebd00e61168038893312643d340118bfa0042314c1971e6105e617781788c4311644ce4511886a2e5206ac44901a90aa62ae8b4e8123024415441fd87ba07f21b2c215125d04ae288812a857b0af41b245578a7e1b2a055c557015506362a7818c8c3f10e455f4611806a18aa307c451184d089e1138be28c1b18f461f460b846a25ea064c5490191181e2268774836300fc0d84085810a0d3a2ffcae707d917be3d68ca08ba7322c1cf42f185e20e7a0afc15f07ed17466b683628b9b26e41f145c59406046a2e1cc1907c5170675a811a8b7f359c1b145b59d460d3a2d5c70b074915d6690811a8ae3394405d456f972e0f8a2b6cb9b01750d5648a839e85a70bbc1aa4125824a0b4a2b3c6fd07f115862b085468acb186c2a345618c2e35e2235c46b00b511c6238805a8ab315a45478027015a0f5c4868007077a0eec2f18bb3143a1ebc26e410f8ad22a3c087424790ce0f8c10a88a88027004c123454d80262fc20d6c0130359092600982488a8f004c2b74033802600ca088c013022114f600987ce82a7004c0a9452f8026277a291c0131d391176009845c8a27004c4e64505802631ba280c01315a113d60098a148203004c08044d78026260226ac01317a1134e0098e66893f004c5e2428d80260a3224ec0131cf5122e0098b6888eb004c57644598026385222ac0131afd112e0098666886b004c763442b80263b8a210c0131c2d107e0098d08880f004c609424f8026093a1fcc01310950fde00988a6849b004c12643f1802621f21f6c01311f50f8e0098900878b004c45c43b78026235a1d2c01311910e7e0098864872b004c41743778026187a1b1c01311e90d5e009856c869f004c47643498026241a1a3c43110610d062b48a0a806310b4192803081af004c6a7887d01ae229a19ac01311ae22e419a88c8809b004c46b88b910ca01344764335959223b2193c3d106d108c649580911bfd05f62de8006821f009c2b4823101220f5c22b82c3015a139426e836f021e0e6c0be84a0860711445f542e18026235c62a8ab6834f069c17541598122016a054c0a902b10b6616a8252855b0e7c245411b8236224a05dc0bb12050aa630a8a8082ab099c0f281e1046a055202dc01311c6016c44f867f0026238c02d889f11c219ec19a427f97ca0c5428181dd081906b60f281e1029e3baa0cec3d70ab617aa02dc01311c609fc47082e1055209fc470819d0b4a004c471805b10ba17f432c866909760b0c467819f0b7e237c290830305b2209c21886270ed61dbc3b489c912420c9c0d682e9099a194c1d241ad8026238c162867911ca0ab413688dd1a9630ac0d642d9833a0aa416185bf11be09fc470801311c614840cf86690cb2169402d885d058a051c17582411086142c33c873d055a0b62181c19d05520b0c0cf866900b6217400988e303f6086c1a782ea8553016c42e801311c60aa447383030406185c43a43038552239c13f88e10026238c33c88e50682067413f83030026238c470867911ca1e9446e805b10ba237c29085a50bfa0d1c39e894313922c0c3b78a8912ca0f9421288c114721db41ca43478026238c290850a835b15f4290893b0eae1d445448b9106ee0e1438387050da21c240d685cd068e0f121a0ccc119b50c0e154861311cd0aa61ab827f833a09fc16082a911c90b062e885d30b261eb43d1849b028a0ba427181a502660efc00342a9833a09fc2e9801311c6))) (q (ReplayFast.packedGroup 6 0x46c1d283dd001e04e405d817503b215ec0e5828907ae17b40df894106120a8469f80e900810a261f883dd01760fe40ec8363064e1cac69f873d0dca29fc4e1852b078a0a2415d85c9077e1e4c7428425087e0e541db84a7082907660ec848e80f304e405d8193039603440ba83f901860e9423b800f0c7e0f7431e811b00020fc42bd80fd07160d8c235804100f20c9c28b89a0864f0f541b183f907ba18f42f685e303720b5c00383bf077a31fc15e83c50a56268203cc3d507f20e9409b813f028e0e54014820b00f20ebc2ad8311057617b419381b9077a001a235c0fd074a0f7401f81bf08de0e9c09b8147072a082c03c83af07ff0f5c3a043af872a0e9400083c509ea1e621d3ce55153e2a8c0bb80070baa2f24271438b81fa03440c9800f023615ec2a28941027e0e2c11c80408717064c068800f0af6046c184c54512820a8409f8b1318fe04b412d41cb81a2003c2bd85a50a9a15144a085e50bc604640df83d50b66010407e8042832704e40c9417582ea0edc30c81ca84c315740e0813f13aa2a7a0e5c0d1001e157409c811b0af6064c0e0806513aa2a8c69f86e50346051459e41938c7e107a0bac0d1001e04e405d80c3074a0f7431e811b00020fc4253817503260e7c59d849f12e5064e253847707ba19c4559897307ee0e5414983b482eb030c1d2847707ba18f4000857702e904e6068800f0c7a030c000857b0c2a184c1db83630326169415d83c509120fe44f88729073e04e41fb419382360344061800f0af6184c1b18615076e0e9423b83dd0c7a00041f8824914b21b8439e870d0da6064c1fb81cb073e27c410289a10a1e07c428b83ff1a2d072e38a83f08327184c1b18615076e0e941518193076a0d441ca81ad95760e7a0c9c3a502b20f7400083f91342143c28b852b06420f141eb82bb057a332c2dd82f70586001c79c8e85027e25ac21540eb81d611aa094c2010729030e2bd8565018604a40c981cb135a15142488fa1010e06b45f2811a8397064c2bd8565018604a4184811b06c60fdc1e289f107f2081429581cb02b218541db83df02a63bec04681e309260e9a0e5c36307e202ec24f854d128d064e06181290ac20f8c11883f7073e108433880bb027305641f8861504c20eda094c57b01a20e2c1f140c38aca030c06887a507c5030e2b28139018600f401f8c2e818704e42bd856502520c240618503032614640e540c397822c4c1b183c507e2030c1ca83170386140c27e839f08420fe40198517075e0edc1928bb912c50ebe0a38bb71a56345403a8c1b03aa0a4c108cca70da5030e5e08b1306c6030c1db840b00ea03941cf84210c2a080405d84fd0a2e07544b08a7e81872f0458983c5085e030c20041398af615940948b1306120f141f88425087611341db8395075e08442008139018510061b1832507c602d459a83f90e360d44210879c87fb0c945da40c38be20f7c240840d00ea030c072839e8187027c1e2820103aa1b4c36d89290d7224e406180030526007c09b89ab07f10ebe2d48139889a0e5421d83b7135a0d8c2ee838907f104a62b283090af60c545e083e30b0a04a42d483f1089a0e5421d83b7013e109418a8bc104620c341e28139179611d41b18421064a17745da83f907be05640d14139889a0e5421d83b707fa1004212831507e213e42de81c1037e0fe4020820b003e03f40a2811707821b0409c80bb02b215fc1ef80b506c504e607e84f907e2027c16283af128204640758139187516f651e85ed09b616e617484ff85aa046a094c565062a0c242bd85b9025202ec2f08cc90d6613fc00384f90b7a17922f0c1bf0372345402082c3028a138227fccc90d66134c003864105d22f9c3354129862a2f04094836304620f1432c854d075e068c1fc852b14fe250c3c584ff0bc2179c6e5460985260ba417281470499179e0a2849705d213841498a768bc306fc2f08d1512da051427341a3838615740e0872900562a8c0d18184875f196418a84f9075e070439482a9154606945ba43af89f219641b18315061a0fe42958a7f0e8a1a3c1d785e51546069417482e5028a051c577824c875f06a40df816b008207ec041803282530c541868545128204fc1d784971a2a100c1548aef037e00b4176812904990ebe4a0813f00aa1384273873b142217640e083af155916e62b283150b5334fc08d457f8a8a1cca184c3090acb135c1178561970e046a184c449019a0c4c068830907c5152e1248c7a8a7309b408d451593ba3e846a942d383c207940a7824e836f152c2dc815d036e14542f382d309f912662ae8aa30bca0694129428987e20fe40fd820b00660e544ee8bec81ff36644d685450922186c69f828905420a7c4d4816101fe2dba144c545179612441448255009e2bba248c30d09f911ee248847a891f145c2a282f088f7123c02042f194fe0d8a155c6510c9e123c3d1405b88d21f0402d422f87da15f41a740d18afe0fb2060c0c110a50336066860f0b3a36da066c22f01a2164406640c185562e1c06040318a4e00c2060c0c110aa2be41cf42ab818221546c5839e8183185c1cf82ab05e20d540608499106a0d7442b852708f512661cf82ab05e20d5424c80c086ab0d4c1da803285570e7c1558353018214e430983548a73145c678839f0b760f3c2f581c1106a1266294847b8c26) (q (ReplayFast.packedGroup 6 0xd8c28b861d076e14144a540fd871601e204ec043074a00e457281b6808700e403c81150086027427183cf054e0b9c11681b6813b010c0a381b6808704541f0800100f2010c242892d0c7a0f740df809d028e0e541c582e503f60894670839e813b010c49681bf00f204541c582e8808b17b451e84d90421010e239811500f215ec11884d700860a242a2857f12820a9c05d813f05d20b9c0df822d044a0b7c1ca839f0c320edc2538abb0e1a046c37b8b731885010e26b8231022a00e403c857b00860f1430e836308e60edc21380fd013a145c2ae83f9008a16942eb87b90e7a262c0d6838b853a046a0d6c1ab05ca0e5411281ac808b011462080bb12960b7e2418487008103f61ea83cf09b20a9c78382e907f206fc2ec852b00820114243894b017502761b183b707b60f8400085ed0bc607042d28f4f07f1010e1b184d707c200e403c857b07ae156c15d8e850bda06e416f83b70856010c30b85c880873a141ca85a50af601941eb83e3046211cc1f080010a920ef405d82bd07360bdc07e84871516010c253870d07f627e437b809d19610bee1b683bd19210b7e2ad83d70bda06e40328e8500520aec30b843f0831045603c861d02290496032802b1f7e2a8a08ac3e1007215ec0b783cf022a0e2c24584e309ae3a1409282df0f46275c17d8eb107720e8208ac57b007205bc03c854901760edc08a828906c615341cd83a31a52135a1cdc3cf147a178c0e081bf077a0fe402084830736129c15e83c50a562caa1d1c5170ab60f1426484830b510a261e7857b0b6e07cc2f1854509ad05be1db816f07b60a220b7c3a502de046a152c13f135105be01c8d3f04d2124c322816e851301e430b83e1076e00e403c857b01760a241cf827d03f2354426b83e303960e2c152842519ee10aa1c5c4e309160b7c3a042a58176120c1cd84a7162605d44ea85e303721722144c0bb076e097401c8079023634fc13684d707c60e240e583f905120e540b7807b042e11cc4f38aba85130f5430d8147142e0d8c27183c50a561324241403980f215ec01c84d70a72195c49684cd099607cc0df83bf04230a9c17440398f4a01e430b807907c600e428b855b0a8a0d8c2ae802d0422187405d81cb078a01e415281b90356015402c84a3076e117c59583a5090206da108c3c5094601e42bd82c30d9202ec1db81cb16560e941088007079e12cc1df8c41129634542128b6d0a09084625b894b084a141411680ac807301e42bd81a9054e186c01c8007037206ac2f684cb036f05bc08d41a9879e0efc2f1403986c6015c02a84c1096e12f416b80bb076e1ca415d83f9078a14ac4a580390a0905d628b85450ab60d8c57f83c482e30f3c1dc89931c4505be03c857b053a39dc26b83e30c2e02ec0e5825301860e7c69f838907f20e5410b861b0c3a27741b183b7078a14ac00f894f0f7104662a2894081870a7465b406f81f601ba03cc57b07e2030c08d807902b202ec08c816f0f4a0f8c06881cb02ea099c108819f071605c20cfc483090e1fa40db4171872a08440ac8327128205c41eb82bb0bda067c00384b3077211a20b8cb3b07f20d8c1e2852b0a161d0c3a286b90d1e05c40d489d50511084659d83f902b202ec28b85450ab6123c1e287450d1e08441c584ef07290e2e1338147046e0c2416a82e682e3007c105817085130f1459d83f904ce13141d3839509ea04dc0a2801f0416010406381511e15084613381590906121c02081bf02a213147198ecd0126307c0bb879b0b922f2423841758232046c03c816f0f4a0f8c06881590176072c1f8857b032605d424184871a7e01040df81b70a2e15142ae83630c12251a0dbca3d0bda0b540b2417587e20e7c03c81590176046408d816f0f4a0f8c0e580d10c72030c1d280010af605d4149828904220e543bc86d912860c9c0db8145091e25041b1863507b60edc258846d08d220344e18321084610fc72f8f9e836f0c9c18481b7000e34fc0dc89d505d61574126432781ea12dc236421182b202ec31c814706120c9c00384b70422138c1ea8d3e864f1ab41e28147037239541ea8c4713aa305c29784430a2e0d8c79683b686130f3c25984e2851301e40ac80bb07e205d414c8293073e046408d816f0f4a0f8c06880c30af6097413180430b120e8c0db81470dca001c108c0f504a906de0db800704c204fc0ecc24d05cd06de0ac81b905ca09340db849882eb15ec08d811902de01e43d283e301a2064c1f8839f01860e94000864702e9064e1cf83f1006608042ae81c1072a28f416a83b482eb056405d863904221de41ca814719a60f6c29783b7096213820b7c11900f2046c2bd84d7090a39da08cc07902b2030c00083f10af60fdc24f8119073e151c0b784d7090a195c12e82110fb905be03c81590176046c09c827707c504e633883f6823315ec08d80790232056420f4119890a171a03cc11b00f20f8c08c8277045d046608d8079170e0f8a074c6e5000d01e606183a507ba00042bd800f01a204e405d817507f2064c0ec8079028a04fc4a083630e561cf453f89c30a560c841e283d70bda0af40df8f6a80f3030c00083a507ba18f4581807903260344061800102360e941ee800f027202ec0ba804303b215ec0e582891282046438d80e9078a05bc30c83b682df0f74213816e81d3064c06880c30002) (ReplayFast.packedGroup 6 0xf7c44442158c7a14cc62640a3842a028a147cb8701ed0a2624a81ad04d317ec1db83c50a0a0e54134809f02b218f41ef811107fa0a06309836284d334ec07b42458c7a313211ecb87047a220a0d6c1ad0f2e148a11ec675112d08be45e853311e1084628d88f083970dfc0e542058892005a0dbc323008106b633180f682570df404340fb84b204ac07d4193938a220a0c4c20512220fda0c1c54d1b620d8a0c0c147089a104a0bac581017617f45ed41298a3a2562026ccc1023500ee3278653032e11a4236894d1a3500ce0c081830ad200aa004c0090a8e05d40fd803302520b3c0a3803b02b20ed40d680458b52120c6dc830905a900ee0048547006605d401d83e3038207ec49b81b68077002408d8547006604a40ba81c103f600ec1b18551076a25f416a403b8012046c2a3803b02ea064c004839f0c06062431b811b0a8e00cc094803b02ea08442b881fb00ca0edc1ef8b030e36129c1e2804d008a051c1678425074a104c69f42118382332426983b4831300240c4811a840706b41da41898066151c0ba81c1007604a40a383b508860b5414f81778f2605da0bac009025200cc2a381fb0406084411780bb047a044e0ac8027028e115c5be818902ea328c089846f09820f4467b418988ae051c5be8189048908f6004822f0176080c09480330a8e185416e422f801208441f1866f07d906260898445004e29f40c442118a8e00cc094803b040602a60548d2906360f443d142038012080c2a3853904210866226872c8423151c0198129007602a4101c009078a0fb4210845502b206ec30a873d193e0eda0ddc6130c2a0d8c57883b6836f002408d4059995e001a02bc0ab00ae0162054cf030cae06ec49640098012080c0608869015206da100c4850cad02a601981290a8e07ec0e08eff0012080c06088690252151c1aa8147035a33f201dc129001200cc2a380a902ae00ec10180c1028333f4434403b8282151c01981290152055c1f1823103f600ec0e08111028e0ed477f81cd006a062c2d58201084a14bc108828f05aa3ce423b8308842304a42a38033007602a40ab8c108403070477f8035039a051c0ab8c470b45062e0a3844d0826168a0a0c1fb006604a401d80a90a8e070402582f70202051c77f844d039a104c01a8c5d0081012e0138569009606540c5412980120d4c094839e815308442b8803b0402144c05485b5022215ec01985470b3618e40e6814702821134297810118c9084601d859b02ce151a100c0330076151c22b81b5828e166c0e6859f073229ea0a0c92d14f618ac1cc80408153002410180c1036e21a201dc0090076080c0608869036e0304434858d19f900ee054839f0076151c0198009040216740fd839509fe05040e082e304d6046a054c0a908aa00ec0da84ff0a8d06d62a38009073e08041ca89af02820a040fd82e68313111426140a98a8e059c2a3803b09a600cc0fd80a90382163c59840a98a8e00ec2698009073e08041ca803303f6051c1758611036a001c1618f6d09c60e641ec403b801200cc2a38189007603041018201072a059c25f8147039a0844054866a842312fc1d98fc709c507360dd81971e0506de3398b8e8077062401d89af08a900ee2a38189007a00ec3d285a083130024019854703f607042ae8189073e08044be8394831300cc2a381c103f625f41a940a98546046a004c547006607ec1f88353001202a443d81c10aba06dc440818f02fa16342c78189166105f60e08c75147a05f20dbc3f1036e196401980a910f6151c0e083f110a20d4c0fd8365028e06b477f40a98012151c3d280a8839712cc234406d84d209ac617400987e201b45c780090ce615c2004c54707e200241a981fb028e0b9c0c4c2a310d501b61f8835303f600242a382cf006500261f8885106a600cc2a3806d001221ec2a8887906ca051c0c48571035a06de336887e835b1e8c140826d0f5a34a41ea8e391afa33b41c9418986a6151c0a38559058600141e7823d09c5002603680090b9606241ab406d87e206b45c7806d1b2d06b6019854703820fc4428835306ca051c4ae82d510d501b6036854683130fc43398613110105d6070868509c102a66cb83f080db09b4435400987e200241a940598ad2070402c83cd07a601b2004c0330a8e0fc405481fb02ea00241e882d11b2e2e3a054c35302ea0024019854708ae07ec0c480a90ae106261a985470ab20b0c67b40a988ae051c17581bb14f63e22004c45703f600cc0138547028e038c50c812f194606b40c48367001212e436487f5036a36b405441898066151c0fd83d10796001c0da87f5015306240c085190151002622b80270c5e0db41b381130806158c0048a2e835b00cc013845703f6151c0a38a19025e24f4651417586a600cc2a383551d0a0034082805e8217042c17f416f839a08642b341158ac60c0a068c56308922faa03cc07901a20f8c021822e80f301e401c85610c2e107a07ec09708d902764f883d70ab63e8475e4045894e395a01fc03f007611ba021c277023500e603c8043074a027424a83e30c3a00e430b81cb017500e601c8043074a027468a81bf00f203f40d5849509ae0334240857b076e14141ef86170176129c0ba816f008900e602183a5013a34540df807901fa06ac24a84d7019a0f1424080390af615241448a3d0176))))) (q (q (q (ReplayFast.packedGroup 6 0x22240d3804301da002c0088659009a016c08885050f42059202dc05b01d9069e1008042809b010c0d681b5111e16bc0218011035a22240d3804d008606d400880ed001608041818b17035a132444241b581da08ac0e0855101da06d43d185931e8a193a0dacd2501d906b6076822b04da0a7450741a781da1ea4021405b828e080c0e1404d8ac2010e02680550085013602a80ed034e0154076805b009a02ea07bc05502b20fb41b185a70a95016e02d8055035603b202dc05500220edc03c834f07da03dc1b185a7074a2bcc1e2805b00020fc400883b7072a10ac04f81ad02ca097a0d6c001073e002401d41658c76073a07bc05501da069c07b816500b7115c02d416581ee01540d686130176044400883b70a2601e431c8157089a06d20abc34f074a040476440f780aa06b400480ed0c2602ec088839f069e00440d5803b8c720edc1ca83a500f60f6c2fa86dd1029004607b861500760044076855d0b1a1ca42fc8164807703b413e8957133d004607680f700761ea4008403b81da051c0ab8241088628a46238d82802303dc076800b0c32044430a84f50076086443488f1119a20cc47c8b170022086c03d8da5090a1dac4e489cb189e0d5a10cc615017500ee30e861901ee03b40058561162e13d4088803b001218ec313876b13ca044467a416581da07041608aa3154a06941ea87a302ca360a008c869117a23340908833002223e2100c0ed055616543d6847b1441071e16a82e882cf296c17e40fb81da059c07d811a835b0ce407640f780aa010c07b41ab892a1fb408d40f78c3203da0d3ccf9023503de02a80f706c6185405d863900f20d3c1f681ad0eb103de21d827680ab03b40b3805481df103418680ee81a7086c61e40b19046086c42c40a999f203b2024c46908da012474b405581da1e9402a80f7084a071c4668437106610cc45e805b109e10a446d80ed059a21a447888ff0afa326431e80d319b5016e13980ec80ab092c05480ed00aa016c0d38201028e08b456f80b1005a0acc15381ab186e3632100c0f700aa0a520d3c0f701da33e4736405b81ee18741444055815203dc21280ed092a016c10c8201028e08b430e8ae509ce0ec4153845f00aa069a100c61d040108f61c38566843302a430e80f7084a06d4100c673191906d624a80ed028e06d410c8d82815308f410080a905fe19cc475887b11e621244638cd510c50bfe10080fb1c9d02a607b82010ce6109407688c70bfe10cc0da80a9116d0a5633985fe840303b424a87ed1c9d05ce52c872f0da6331c64a40d381da09b40a38485040205cc18d859f07960b540694289884a03b41b58273085508f607b8673047909de24a87f901d908f611e8619057103de07b8277112e03dc125c2771c9d03de125861d01ed092e14488f111fe15f429681c700020a54004824a852b03ec44b42898ce60a541a481c7118e23ac47986390512002443182d1872e369214ac61901ed0a260e3889101f703b407d87ec84e706d4054425f81da12143b940f781ee097c0768cf9112d097e07b867301da33e4448410787ba2d0a07bc10701ee00240e380010ce623c42be852d049714c43134107820e03dc00481c701da23fc46388eb1bda218c31c85db1092337403a807b133220b2083c0f70012071c00085130c4e1dac4e484cf038e03dc00480010a26189c3b58673000223fc6f68caa81ef071c08380f701f7126c07d835a820f041c076423d81da12543f68890838f03b424a81078fda03de4488673112d016e07684950fda0aac3d28c1d032e041c3d1805b157903b611e80ed04ee03da076c23d0c2e08f413980c105fe0fc4004815901da0e941ee834f07ee000403c863d038e0b441b182490252296435286e1078a1cbc369875116fe097c30683f90c2a0d8c21280ed074a0fdc11e8273018200041db842b04960a241f68b8706ce0f5c1a041c7847a056417f863d00f209cc06083f1001203b41d283dd069e0fdc00082d106c6092452c86a50dc21c343a88313038e18341e0829503d90bfe11e861505fe0d940768e6c86cf08f425f8a6c86cb08f40768b870c2a057c37184290cfe235217fc23d0c2a0b44139823d0182028c0ac865901da00045c58365170e336c58182fe86cb028c0008349152d0a1619082bc849f093c7ce427396ce08f43cb828501ee12d40ac82730ca624b43268c6900df096415b806e86b709cc32843579556074a1a9c9cb1bee2c0a06ec63d01b90c4e1ee84791ecd0c0e1b588c3118a22fc456851b129500ee24284b100750bf621986bc85c73ba444140fd81fa0e82081c3a5076e0f6c2158102851318cc2c483c106b60bf4580428789461d7207dc273125a121432680fb00fe3e6a008c3dd002109a625b8006838f0f7417e8c14835b1d341248b9106e20436258848508d103f61be80fc82071a241ca40ed820606b424a8c1d0eda1124076840f06260eb4518828707ae0434273410384d216640d6823d0182125460e876d0c2a071c5978287021a116c212861306060024081828915c20b8c4b243038c2e08f2171c76f1286340c4ff4269847a06b417184950c2a185c13483f085ff1dac4468da5111d0b8e11e828f05a208f460e825d0c2a12540d680c1014604441a48f410bf60eb428289650ed6272c60481d285a3184c11ec523170e046c11e8522853f) (q (ReplayFast.packedGroup 6 0x2164051800902de19f4058405f80b6059c46686150016016c02f8167119a03740e388ca81f719ec44d40dd8016232c00788c308b20cfc33d883f06ba226a02fc85900be02c202dc00b00aa00ec22c80fb02b203041ee80dd11de19ec450888d0c2a0a8c30b810506d60d5402d41058016015406e88ef01f6056422c803b0cf6228406083dd0c2a0d740b781c70099037601d80fb01ba04140e7c61506d5041630a81590182041423b867b07ba2c5c528800f039e07d43dd8899028e08040fd800902de07045264201801601540ac80c107ba116402d41f580aa319c45a41cf90422094318882a820b002c58b815907ba116447b81b50e7a18544e840dd801600ec07d80dd1a5e146c1ae85d081bb002c07d8105001e116406e8615038f002c21283d702b210ac33d815f063616b401f87ae81bb03040ac83dd08ee294433d80dd00be094206ec159103e0d7411e80dd102d041600580fb007623dc28d861500aa002c07d810502b20f7422c85c31231041600580c1048e0d740b740fb8016044407b803b01f62c5c08281c7039e19b445e843313e61dac0f98da4838f002c58b88bb0866071c4b281f38c3a00220e3c00b0ed627247da410580162c5c22c836b020a073c33688db171622f419281b51361069e0da876a820b002c22c89051bf622ec47b88d9036a1c6c39e8a5f0cb636c207dc00b01ee00ec22c80fb020a071c0d3851b0a6a07cc47c41a78016015422c803b01ee03ec08281c707ae19b40d388f883e7115c1eb88470ad2009c006836f065a28bc33886ad1145071e005805507ae23dc28d81a7883e3a1425886c907ba06e43898afd1341041607b80fb00be00ec0d381f3038d017e051816f1d0a003402f81050769071e02a866d11f2236c21482d0834f002c07d80f7034e07ec123816f059e1ab401a8064834f0154005803b11ee146c2e182d101ed03ee07b803b01f6187400481a7038e07ce28d81cf8cda23e20e3c055034e19b447c8833086e01ec6d28cdd0be61daa0d3c00b00aa20c447b887f086e146c1cb8d5481f701540d38833171603ea0d3c66d001601544188dfb01f7086c0d3403b8c26186407d83a5073e0edc1ed803b0c3600240e340ab80aa02aa0e3c00b00aa0d3c22c80790157296439786d3198e13ca022c05507b6308c4048f388077002c02a80fb00f20e941db83db01760d3c1f1803b08b202ac08081c707f219c479c83f708ee051c1da80450385071e0058055078a01e41a784590a6e055a055c00b01760f8c22b81c7004e063433880ab07ed071e005805507ae153c1db83db01760f8c33886a507ee24ec74284f309460bdc14289ea81f7184c07d41b580aa2c0a0d5c8cd02cf002c5bc40fb80161e7c07d8619001610a42e1866d11b503ee0d5861902ce03ec0058167007606d40e38551083e19b40e08241076a25f416a8896838f002c22c856b185106d6005803b036a19b40544167801600ec6fd81670357186c00441678016015447784590356071c0b388ba838f002c0dac00d066602ac20f41ab8016015447785db109905ce0058cfc8077184c01d414180162252094c8870d22226a088c8ef01f719b4478403b8c32186c00480fb073e00ec05d410d84d6071a01dc00b069e116401d40fb8c36002c07b879f00aa002407d866d1716069c41940fb801601544188dfb034d03de005814081eb19b4434404388ee010a076c0f504b502a6005890511e20c7c42740558462002e00587a501d9002e07680550356015407d800a80ab002c3cb8054801703b400584950fda046c00580ed0f520152021cd5d136d002e0218055069e0e941cf800b0a7a02a405d861301ed02a602a83ed00160fe4615872f0e9618e45bd837101520f6c1ee810d076d02a60058c6b07f1010e2b082010222002c054812902de06d4021884f107e1854309863d07ba05cc42041b5801602a4094816f0222230c478863d07ba185430988d102e710a40264043815204a4088800b02de18f4021828f119904a60608868815303b400586590c7602a40f480090252211441a883f07ba09d441e83d7034e205c0a386ad08ae05cc694849b125a07cc3d681bf0f2617246be82e8825304a431641ad85aa001c09f82e682e7115c0b9412981520444094417381da051c35683d70a9e07d449682c117e504a65c381e9001218ec4298043110d02a631d800b01da05cc0a380a9106e159c41a883f045a28a4356856b13d220f2054c12910ee02a44464129970e05cc31d8111001604a40b78852825303b40a38129084a06b40218871045a180451486ad09c21b241b541ad81da051c4288859045a10cc51486ad10ad05ce31d800b047a05cc41a883f0536205a0d3c07b19b905ce5c3881d170e2234005823d158204a606e888680331dac4e58018809b34bc48c404387ba14d40b980dc802314ac4a5400b81da1e94021801101da013400581a70f2e04440048129076e236c42d8b870f52184c66d8b8b039d04a60d3804301da002c0268011022200240d683df036a2e1c3d486130182336c09481cf86d6016a094c34f00720f141d2812906c506d60048111017623c410a88bc835b010c02681591b01069e02180ed001601340da861711f202ec21a88f1117a146c100801111b60f7c02181b511f20c9439589b080b72c5c596404d80862e1c02187970022) (ReplayFast.packedGroup 6 0x48c39e89430ede1e2c6d2812911b203d4005848109622bd457280c7117503d6005874d139223dc1f080f5117628ec41881c3030234fc44a40f5801601544828e1311ee0d14032857b01ea1234306810b0af104a60058431085a20c403e88ba8247002c00c89051c26331447b4049887612042588ae515ea187402440f580aa002c25586610532187443f40ab868a0ca2054c00b015600646978023001e03d422a841f0cda19ec33c884f0152006c397873912be24a4347812311b6187447c8881067607b4285811d02d616c41b0412380aa10b421888bd10661ab40938480818f28ec41840ab8016241433a801910ce002c482884d11ee34bc752805d9392272c02e8b7e8033002c00c88ef0cda184c478404b8fa20c6200cc613003100be224804a8033002c0118455083e00643368869018e07040178533117a1124355402f8016031c22c80ab117a3a6c01789648157015430c80ab11b6120462c8174818f02a4212804b117a00be216861911b50066005841f08aa008c22c89050032186c43f80c70a66188c45d8619015600bc46c84811062037604f8164818f002c22a841f10ce008c22c80c70af6298c4b280dd117610e441881cd031503760058619005e0d1c46c40c7801607042a880dc8033002c433841f08aa008c22c884d0ade006419f84250096048c45d404b8a9e0f5c02580c71a2a065c0c885eb135204fc3494019801615ec2c180c7117600644b28123885a186446c4019858a0062081c4a70dbd037e4e4845909d9037663a85ed1352318444a40c78a9e012c1eb8bf31a2902ae50682a50de902960a2810c80bf08b40a3844d0c020c2405680068097153c22486ad1d8200a44d4818d168a00ee0dc80068047002c22c802300760d3c025844b00aa002c1f183a502b20f741b183ed0d4a24ec1f5403b8016008c01d8b23119500ee0058023007623bc02bc67911d500ee01d805700b7185c004405780160154011804b007605641ee845900ae19e44798b030ed6369430a82b880af0154005815907ba116447b8a590ed2369430a85c28097184c01dc00b00461152017c61b0096015a012c18f02f9008e02d83a500460094004803b078a109c017403b80160094004805b073e00ec1fb840704260fe425683948077002c012802300b60e941cf834f00761164052805f07f102960128009004601f430e842a80bf002c02a81fb06c60f8c28f8217072a07141db83db14b21cbc36984f109da0fbc32381d6804b002c011805b074a0e7c1a78459004a01e40ac83dd01550096005802300b60d3c01d8459004a0404059800b00aa0e941e28427076e0d8c28e84f5084a0e7c1f1805f07f20ed40e1829304ba0d4c37080a500ea0e0c36c893b067902966ab8bbf013607bc1f84025801600ec011805b069e0d8c1d2839f08b2009428f83f901660194052857b07ca02aa059c00b083d0296005805b00760d8c1a7851f07f20e941cf845900ca01f42bd839500f607544c484f2804b002c02a805b00460e941cf8459004a0f941f78c4a804b002c01d802300b60d3c1b183a5073e1164012805f07f2107c03ec04b00c9017e02a8ad718a61cbc1f38a58804b002c02d803b004610941a78363074a0e7c22c842b072a01ec62983f9083e002c02a83d708b2019437a857b0b4a319458783dd064212c4197842309ba139451781230c3a02ca011c00b00b60d3c01d8363074a0e7c22c8023078a040428e807d004a002402f8055155d01f600583e302b20f7423b80790f7500961b1851d004a2f0c4ad4025801601541f1802507ba0f6c1db84b10a3a01ec1f483950a5e18741f8807d09d6107c49d8467028e1dfc1e784e10c960b7c12e81bf0b7101f602a807b00fa162c1e086af07521b840f881ed023a0292012c0551225008e005805b069e00ec1d2839f08b2008c005805500f20f8c0ac847707ba0f5c1b180c700f600941ca85170a3e115c1fc802703420dba063c00b00aa05641ee8ce507c5009602a815907ba111c3454023801600ec02d8363074a0d3c22c80bb004a0024011805f87b600be30e83b6804700240fd83a5073e008c005805514b21b4c1f1851f07f200bc33881d707ee09740e0838b05c900be02a807500f60e5422b8027001a187406f8321076e026c5da4023801601541f183a514b21c3401786d30e5e2c0c362800903d20d141cf85cb00460fd4239805f051a075a02fc6ad072a085c1fc8c4f00c9008e00583e300fa01ec1e086950d9e1bac0118671044606bc0b640258016016c01d8363069e0e9402f851f07f202ec1eb8345073e0f8c22c841f0ce2019437a85a500960e5403d80dd087e04a408183dd096239a42728473026e26dc36c86db0ea2265c35c895307e6031c1c280248207015467040dd801601541d2839500f60f8c1db83db1606296405886b50e361c3401783c1004a1b0408183c680970704120804a80bf002c1b1839f069e116406e841f00be04a6005805507c6098c23e807d03a61b5c3be80790c95017e0058055087e10441eb834507c6017c1ee84b11d0a13941ca813700f60ea440a86b50e7a1b64063893b1d520f0401286fb0755037600583e3076e0f6c02f40b184c611f403e845080bf015457d405b80b6017c0b388cd0162073c06e4105879e001206ec00b1196003c4618459067e19ec094883e8163))) (q (ReplayFast.packedGroup 6 0x4360e083891a7e12642ce81450612043206dc231036902e63f288b480b31dbc4a1805c809710f43e28fae803b0074309801902460164146801d0aca0e7c1a7802303660d8c02583f9017214741e283d708920e0416184dd08e6075205cc019003a15940ac834f036609f202cc019003a0a0400c801d0aca05641a780230366012c1fc835d0c2e0f141f8811b01ea18541ca8505076e027c1ef82748097056428f827c803b012c00c80bb069e048c01181c70b96007428380b300fa05a430d83f10236186407a8059076e0e541ef809f04da063c0b2865d05321d4421789530a860dd42c4874680fb0fe40178537078900760258517003202ec1cf834f0246008c0e383630a3a147c1e283f901661bd4032807d0af60e540c183f1023602e416b80db08e60754131822d076e129c1ef826d03160a64393801d02d508b668a8035180a0b5464b82b283ab1e0455440db83820f5c22480db09ba143422f41838032008c08d80bf80ca0704115829d02fe088a025c04b016501c668a8147030234fc020860700e202fa025c019017602a402581830c320edc1ef834f038e01e413b417b853a051c0c0822d02f5060e00c80bb050a0d3a06dc0f50876070403285690a1a0b5402a82ad1a7d015612b8bf718f1012e00c839f069e048c01181c709020a241db818300b20fe40178069078a00b4397873912521a3c36e811b064e01541f881d500ea012c1ca809f0de1012e22681470302036c025840e80ab120402f805480b3006401184810382154408d8327135217ac1e782d500b1060e00c8079073e0d3c1b1818306b20fe20f6cd3f159d060e00c854d06c60a241db8023069e046c07a839502b60fc404f80b9078a14140c1841d0e8a197c37481ec81730a240118481141a2bd405c814509660c3c02082d51809056e01180f50902070414e822b05ca056c693803282b70c9c0ad800704b6072c04b4289804618640244285824638b439e82f084fb18541db83df04ef2f640c7405592de0e52026c0550099055e02a815684eb01541fe400b8016100201fc00b007d044e0058112821f002c0874273801611ba009c055002509b602a896884bf01544d040b7801602da128c00b09bd092e0058b64848f002c2e9423d80161fc2119c00b166d08c60058dfa8447002c59842198016188210ac00b1d05080e00585d08403002c2e641f580aa3ce20f8c0551e5907be00585c283d3002c2e041d7801616fa0e9c05509a9061e02a8186839f002c24e41cd8016384a0e3c00b08b106f60058e528367002c21041af801615ba0d0c05513d1065e02a8a2a8323002c608418f80aa1a920c6c0550ec1062e02a872482eb015452c416d80aa118a0b5c05508c104a602a8660824f002c43f412380160f8a08ec00b1151044600588668217002c41841058016232a06fc00b11f9031e00588f68157002c4824085801622ea03bc00b11b1015e00588ee8037002c42640198016006c47780570016006c47780190cf6228200cc01b00ee0064474885f004602ac0428d2f06ba288a042c0550016056422c88d107be2c0c3b58c4d12ca22cc0428233028e060474284410b4502ae30a80778016006c088405d801639e200dc00b00ba127403b861500160154055805d003201dc060801b0a36056422c867911aa0f7c3898a590c8e34da055c00b00ee017401180190182006c22c80ab0c2a0154005851b02b223641ef8c4d160622ec3b58da5086220c430b82dc8157002c06088fd02b22134055805518d5017600c80770182006c28d805d018e015400781590cf61854093889c818f002c02e807700460064060801b08b2031c30a800b02b223641ef81a71b4a10942168431117620c41eb8569004e0e0417d85eb058606f40b140c780160564055800b00aa213445480c1034e3694212861710fe06cc165894880bb01dc01180190182017430a80c706ba006c06f876b1b4a1094282814704820ed43e4800505860f3c67b40df8016003c00d851b01bd031e005800f0036116430a80c70ed63694212873d0dc21b1416285cb0a360414420861710e63b840d985b103e205ac08e8360820b01540ac83df0a361c4a063c05502b227245bf861517fe210202ec00b00ee0064060801b08b201741ae88bb018e369451d8425025220c446c8147076a12ec08284e4818f002c0ac81a701570f7c063405d801601dc16285cb0032030400d851b0cb2213402e86c50ed63694340878d0d3202ac063c61511b102ae216843117bd0176005884d058a017400dc00b0b7e002c2e8823f00361dac055835d076a22d458b882b08722592055c00b00aa23dc00781591a5e185409388d28037002c02a88f702b211644e4801b108e18541ae88d3116a2c5c626407780ee02a6005845480ef002c20f80190046042c024800b0046042c00c80c70cda23e428d8869001e02a422c816d0e7a1dac03b88bd147620cc07a889680ef008c21d841110d2003c37a807d0246169441982f70a12144439787390e961b74306895301560dcc37d8077078105b628d8a6082470f5c37a8a65065d042e00c80c70cda23e405488db02161dac6d28431085a20cc03e88bc8217002c47c851b001e037a07ac1c3030234fa05cc00b004611241eb86f500ca01f4197840f077a304405c8342818f002c20f8455003223dc43380a90046) (q (ReplayFast.packedGroup 6 0x186c0b88261054234fc0ec4081935a113404081c319ce0aa2040c44d1b3215140168a4309220202038c01d002a36644d6804b00be01c428280a502e234fc07f859d092e051411585df1326128c30d82530526042407a8395076e29c41f8410991b622045388832814b007400a8d990096017c0388505135226b42a2861b03820aa42f58497028a0f3c003845f014a05742708b6f02f210343c88293112e046c07ac66d00ee042c3fe812680e326a42a281e314862baa025c619002b02cc00a836301760e7c091817100be00740d9804b076e129c07a83a508ee01b41e284270f9601ec1ca816500e101b61d2839f036604241ca842b00d904262ad83d70d5a3a1408482a1025a0b5c2f1803504ad042674286ad0ab60edc05d84a708be15340d4859d006a042412487870de604a207ac05f002a012c1db80bb06c605c400e80cd078a015428280f504c201c207ac0cd078a02ec1b183b700aa14140a6807180220fe202ac0cd01ea059c0168070809700541b180bb073e05c402f801d0366032c02583a500aa0e5427a806d80f6048c3d58ad90e190156124873d01960f140b28fb907f1012e00e805f02e2032c00a80bb073e06cc21d822d00da015424b8d15009616740df81350e7a123a09ac9cb033213e41644055887601b41168c791426001c16a81b9158a015200ac015016502660f680aa80b3062c3be401582e2017c00e81b300b223e4434813511b60054130884f0a52026474688bc81330f7c05583d70ab60334466847708520264528862705ee20cc3b482bd1d0a27e4143401591b60f7c05588f9027222f4293842d0c4e1dac3b7876913161bfc4fc84a514be12a400a88cd08ee0e440b28e1b109d005647c88db117a0c942e58167029a20cc00a884e8273236c1ef80ab019a233423b8139072205ce0ba870c827302ac06688cd08ee156c1eb88db1d0a059422f83bb109e0af429482f7013104d602c8869015623e40b8805f003a032c45e852702720a841168135119a20cc23b87628273016447c801d00be05c406588bd0a4e21a405581b30272233423b83dd030629443b588331396051c0f58a930dc904e647c88bd0a4e21a421d81a5037a01b424b8d150b3a06fc0e28833045628ec26c876f1882250c2d2850a80b301640b94071827e05ec0c0823900e101660d9805f02720164103414d8712070469f814d092e051472a8176829b0e242ce8041029a068a0bbc1c10aba001c0c283cf161a264a0b3c44d02f603d40a38181005a34fc03886e50b2206fc0bb800680b304e40b8805f003a016413082a1045a04d4336810b018e021400d810502ce28ea09ac4bd027e110c057846709c204d41ea810904e508b625e813f0876104c2708a27153d016609c817100be00740d9866d018e021402c810507ba20040c14059818e02142938411016e069403681bd1a2a06fc0e2810b00b228ea115c2ed05d20a7412641c5828e3bfc37282e9000e1b2413241bd887601b45098409000e0b540dc8ac505ca187412641a5887601b42ae80f50096284c20482d517ee095209cc17100be19b400e80cb00ee129c06681ef020a0f7406381b302722d3400d4139871201940b281c11a7e16740a282ed05d208ac14981bc8197032c2ad8139034a08c401481c5045a34fc16d8f44846304e421f80cd0ab60f5c1b682b1066209cc00381b9014908b674281470dca1b220d2c139087e03341c481c10dea09cc0a287930149032e09f83d7019506162ce855d1545032e25e843f09c9012e21d8d15037e125c2ce85ed0bca28f4551804b09b2293c0d2802b0c3a0bac60d81850499012e02584910bda28f406584cb13c2108a103c66d03db031c03b8085006f149c2168cbb006d04e621f83d7141213740a286c90b3a06e41ff405f803a017c0f681230176081c0ea8138840f046c0f6c01d00be043405981d5833e03b615080ec833f15144d481d5028a067a0eac545135205ac0cfc59d0bc617941ea87e882d7121c13580e9861203a20b2c3891a7e070a086c16b112d017e059805f02ca0e941b180bb073e05c400e81b30a9a04341fc819f076e0f6c0ea83c50a5607c20eac3a507f2067c1db812307ae156c0d8839500522f34370873d1cd60fc40ea820706d1075618881ec833f0e940b4818f078a0e542958d871c6905960b8805f003a06cc0b28869016602ac46688f9021a213c294819f11b62e2c214838e833f23340b4818f117a20cc0c1816780f61dac4e58f5082cb05cc05981650cda031a0b2c05f0366067c0b381d50cda02140b289830305075602f8171003a04340cf81b3036210ac3368231003614a40e4c1a70c4d06c674281470d5a12cc25b82df0362001a0cfc171003a05a40c7810d0cda042c00d8085147614a402c410d871215740868d3f090e16740cf418f8962051c233844309c20f541e782df1a7e0b54622417182e2225a0c1c5270866189a0b8c11b02d719b40a04169896239a40b484870b3905a62588e6907fe06fc16f405f80be02ca0b2c0c7010a01dc0e68f6481fb14a4293883c80bf007402f811b003a017c0a0801d1d22017e240810d019a00b4240832702ca001c0dc80a505aa167402f8c85049a0bac172806d1a7e136c268831501f9017e0b2848100be0a740b48315058d05a669f81c882cb12041e784b3132611a42ce837b02e1) (ReplayFast.packedGroup 6 0x1194004406d801207e41128ba3090216740738315074204ac206405f801208942ad851480b703f445a853f108d012e004843b15d230bc13c81510b3a3a62021c009111e14a4290883906a2224201cc0871c6500c60188084806b08140044033801236940c18437010a018c08540238012052c68a81b6804300240e08317046a10ec78d834d13da0f5424982ad063a04fc50985e9149e00ca00ec21111f1005605980490151002600a8009039d006656d815880130064309800906c600640ac801507da0e7c09181b3003a18541db83df0c2e1e740cb873d07f206ec1e2803501a2008423b83a480430e941db807107290076004801902b200541f6812303660d3c1a4858704f9002600c86130011006600a80a8801300540d9801d018e037c0548159004201dc1ef8009032e006a004c0150152056400e802100ee0f7c06f80c70a4206cc01180090032010c04280d103de072200ec015015219e412381d7003a20b401c88490a52012c3b489290c2e185443d8e6b11a9012e00a882d043606cc3138615191900e600a82470cf220b410d8019015205640d986170c2a21ec46a809f07be297445b80d1118e11dc038401d802a19e4054815903ae091c0d9802111aa0f7c00e816f1092185c43d872b002a14a433c88d50366324a00ec0150152056433c802111aa0f7c0eb81b30046002400c801d006a2b8445b86270ede1da44a189f903d2297c15184a319b23d9201ac24101a2044a011c0150c2e02a2010c0150c2a02a200ec01d11aa0ae42168115116d007641685ff0872034445b4015802a002430d801d00b6005200ec015001207ec00e839f006a0e5410b821307f20fdc0e0802107121574092859d04460514153895d05d9008600e839f002a00d41ca821307ee085c1fc8021076e0d8c05d8009069e008c1e285050a3a252c0ad85c48047008c1cf8015072a084c1fb821707f2002405f85c4806b02cc010801d076e00540fd8009007200d4025802d00be0e941ed83630ace0f1429580bb036615340f8405f828e18042268181015a038c003808b079e1e4c2ce8e228097007408d8039019a0074010806d036100e600e80150012008c0bd811a803b03dc00a821b02de028c01a8833002a086c0b780a3003a00d60e0801500120ed40e18147054e25741e7855d004611343c984e7006a17a2010c1f300290076336810a802b00740918021051a00540608159036600e41db83df02ea0bca00ec0150c2600e400a80210182056400e81b30096047403b80c707be1cac02181750dc2021436983d7019a07bc0828b4d00360e04161805f0216185c52282cb0429017e066855b07ae115c0138a1709ba0ac40a18272809700e40108015018205640d9804b020e017c33d823d1136227440f807182e62aea02fc039004206cc02f867b04062274018889880bf00540ac80210072012c038805f003901c608381b30cf6080c0af8b4d1075017e4ee845707ae0d0415484bf0286139202ac67b114622744368899107603f423f404b803a033401c8015004205640d9867b040622740218898804b16745b580408043005400e81b3004200e401283b707e2184c0ac83df0e561b840258395001639ac1e2835d07f1012e1b18159000a0f1424483f90aba0152012c039004200540d9802500ee049c0258613018d012e0ac83df0e561b84021808506ba001400d8e6b0215010e2938244804b00543098039002a03040ac81b3004a017c038804b11a62314021882a809710ac0838081169a012c0c6883f00f6265c23b893481032d34420407182b201c411f88c5108e020408488b48103051c1eb84570d5a16b401a824305d101c60ac8107000a0dac07e8a96800b051c1eb84570d5a3a142d68035097e0b0c0028e3680bf009400a80c102b200741ae808100bd01560e083b5048225f4002823e804b00e400a8159003a06cc066802500aa01c446988b5108e14fc12240718a0a03f4313876b193e22bc41285571081015600e8039002a0154447844d148616b40c085e11992051c00282e919ce010460d86410cd6132c6424025803a033401c8021002a0564012808100e2223a040c3890aba0a8c1308d3f02fa087409e407183660a7c282872b0dc21dac3138527115e076c437402583821574521802480bf22144438b250341012e4158b4d102d00e630a80148043185c00ac0b30102017c0258071020e005400e8021015602ec43488db119a2204214847700720a444198391117a027c14b8a510e2e106c35d834b01a500e6010886900be012c0388107119a02ec46d8171003a00542a281b302ca213c01c84a31d0a042445e4039909e02ac05d842908ee06d438d876b16b625c419088bd07ae0af417b81f480430204038804b00be008401c8123073e0e541d283b7122e0fc201cc42b01ea19b432f8077020a042c09380730e36272c125402182e2020402f804b00e2041c00a8507003a13a40d98165014a048c1cf83a5076e0fc401c83f9094e02f421380b1036a1c6c53c80a108ee062c0fa872705f200840b640bd876e129c05e85cb036a1b14091847703161c9c3be81fd1552098c22983c30e921a5c2a08bde814b00742a281b30cda044403b81ef020a006c0528085021314fc0d040a5894e0f5c22b86ad08e60112040c61b002901c60598015003a26b4038813f0102)))) (q (q (ReplayFast.packedGroup 6 0x58c097803080b7056c0aa40318876008a010c05b039e016c002805f0c2e02bc01089110286184c0468615018e000403b809d0061050e00280af0042017c30b805b0bee184c30a8055013b115c1eb809d13ba167409c814318e6139a004c24f0011027604e8008830b0b4c0044183898e00220c0c27f001105f6191800882f70d34004417983ee002200bc017001105560aa800882ef0a0c004417583fe00220b9c317001105c665b800882df31f4004416d86a200220b3c4c500110596250800882c712bc0044087810e002203fc07f0011057e574800880a3014400440cf819e00220aec38d0011056e5fc800882a3182c004414f8c5200220a6ca830011052e72d80088283323c004413d9aa2002209dc9f5001104e65f28008826b33a4004412f97460022096cb3b001104ae4f88008824b267c0044121844a002208cc27b0011023e0478008822b0794004411383ce0022088c1e10011043e1378008821309c400440fd84ce0022078c2790011039e0a7800881c708d400440c38476002205cc237001102be002805f0c2e196402d81c70c2618540468b8b015e07bc02b80f10172031a057c05f0cb2001430a808d1716184c0e3861700b602bc488867b040622840af80b9834e3692057c05f001e001404686150c26056402d800d02110236004808d1df6357c32682bf1ac60ad433289ba80c31dbc4a1805d01550086004823b0041017e059805b8012001435b80a90012016c05580051cb6018411b8bed04ce078403f830b13b600042c7805f162602bc0a3822905ce1b9407e82a103d607b202dc0a90012018411b800517da099c0f0807f061601d44ed8e5b0b1e017c589805b028e08a41ea86e505ce06b4150837903d60e84336847311b623342a98596815f0024030800504ce08dc5f681e100fe0c2c2c78b1306fa0bd403d8377066e0b5465b40a18ede250c45e80b9107901ee061800880c3001403080a900c71adc00440618012001403080a100c608a407e406380120014050813b00c208a407340618012001472d80010142018402b81af020a018c04282fd0ed62724000825080c3002400280a10276396c000823704ce018c016856b00f6189c3b5898b028e131437282e7054207ac077866d00c101ee00480051cb6099c1b5814700f61b9405781ea80c70024002822900c502860048005046e099c1674005821e038c0508005023a087c085410f81421492086c6150855038e00280a105c602840e780e3000a07ec01040e3800a0284171800501c602840c940e3801218741af80e30c362c5c0868057020a021403b80c704660c9430289b0821b02840868159001e0426101867b1142227444d823d15922262071c0a1021a043c0e740a1800a028408686170ae9028608480e303d2028408641098c2e0432044c009028e27dc0208a010112268a083c545020e0f542274107801215142b940a7801207042a880a7062e0ed41678d5107aa2e0c7a289a90266122a07ec01b041a049a07bc127041e042a07ac01b0442042a078c11d0412049a01ac00903f2112401a8d15092609e44fb8c7d054e100c5a8808681df002418b81b9037e03ac16f80c11db2122a075c4b304d1039e336855281cb213c110883281c7001440e820f10d5011e02388da81c3156c5a94005800a050206cc66d109e14fc45e40b18a8a13f472f854509fa02f408c84b7027e02c463f804081a700242a2828a81a3002428284811df503060048237098a051c0dc81bf06120b9c003812f096e036424580891b4102fe090851080c32334090806111b502f67d0800881630b7c25b80ea800b00143098e90815b00242a78fa113ba010424380090a9e3e844ee8041028a186401780a3061226a400381b9033902962a789a912822d140c881b9037e0104003839d0791028e09f84b708b9022e00486f5054a267a017c009005e01440324005828219e444880050281009e0008add02090036004823b07ae15a422b800d004e0e041b782ef15060b0c0b18bb08107080c33d80f0808715741138008800b001429240219b3a0022002c0210086001202fc00900be018a002c88f0012020c002802106a217dc40e88850aae20e2041c10d000a00842fb8159019a18542158627020e069a002c0090bee043418b80050c2a0dac31380a30ed1008629280211a5e022c0864021911e00842fb810d0106189c30a842b000a0daa051c10d02b218540838174814300240e08235028e0ed418082ce8043223c004810d0bee008469780a10c4e0c5c30a881d08622222050c0211a5e04343b78769128624a44fc80090c2e0c5c435881d0a16169405082930c2a2d7a050c1591b2619ac44484a30dbd0086086802101170d7458b4021821a00842fb80830c4d00860048235084a0c5c1ae8ae90a0a00ac0118021097607dc74781de8107003c2fb876b139213b4446408187be02d203dc009028e08dc22180e0807b00240fc822506a2156c02f802900f600f413d808313ee0c1c153832b06d101ee004835100be00a42ad81f90b3a039c15d83ff062206e431283688077002411281f9174616740738315092610341d0808706f2140c15381dd05ce0b9409f803a807301ec038859d0102002418a830d09f200e2040c0090902140c20680e5010e0f541be84f680f70024240814504f6023c077811680e3) (q (ReplayFast.packedGroup 6 0x14c01c89dd000a04e40288047006e008400440538006145c01c8019017a277402080050272008401b802907ae051406486e50006145c01c8019017a277402080050272014401b804f02c2095c69682d480a3186c00c4047803200e400180371b3200ee30980d8807300643098037000619b42b64037807200dc02981ce807302a401bc0190006145c0108005006e039c0678033082e163c0848f9b028100de00c86130166000c01b866d045d00d60718034806f001400c80fd011500d600280fd00423e6c088402580a200660018019018e1484294852701be006c01280848033000c00c80350cf6247201ac0530069006600c8005025a073c00c8005025a000c041802580320014010803301ce009201ac0190006001401a80c70a52006c09680b2806b00d40594025804a3e6c08a40258006145c002810f0212009201ac01900060014096866d0aaa23e2013c0fd01da009c2ce80e100b9009e0a2816a803b023c03840198006006400e867b023e080a00ec003162e34bc1a4835d003219b400e80028033000c02b851b018d000e00c8613004200ec0858003020a10dc00c861701ee009c0ac4003808e00ec00c80370006001401a8033007204e418a803b018e006430b812700360084014810b02b20f7c218809f0bba301c04283210ab63e5201dc03b008f00d40e7403b806a008400c861701ae00ec2fb815900060434313876b1316011c0c280750f5603ea023c019006a001430b85f7000604e42c786150256277402a403b806a073c0028003007204e42c78493030100e600280030032185c0108159030a023c0378252806b001403180198152008400c810b0072041421b8001007603dc313876913f2000c02380b30042049c08580ab006a00c2023c0210032042c01c8105086e000401d80f700c2189a01dc03900b602ca01cc0b3000600e40548005025a03f42a289ad017a010430c808f01fe045427d80f8807302cc00c80c70042042c0018005025a006c054803b019a012c093808500ee020400a403183aa001200cc66d0042000c00280b3025a03942fb80a9007200c4313884f1066011c2ab88bd01960062023c66d0042000c00280b3025a03942fb80a9007200c4313884f106600640b48557117900e6002812d109e008441985f7019a22f430f806b008e00e2035c0cd117a00ec47c804b055d016e00280fd00420a740b7809304ad011e30c80468067039c2ae812b012a1674047814080332e2c0d3401580da0dda001c0210006042c00a8105086e071c019861701ee00643134033816600cc0018021021600540828437038e016c07b86270ed6186406d405d812e0962019c05b0006031c05581cd002a041402b81c7004203dc493803280b7001407e805a802b00540e7800500c60054054404d82ba124c0be4023852605c200ac0150c2602cc01180150006008408581c70c260144055801b0c36049c01780850c3e1da44fc80358c32040c03b402383060084001810b002a186403b8431000a015c07e80510c36006c07a81271636027c3b886b9090200bc1938085003e031409b80e8802b000c010810b002a008c08e821f016600d401bc61500ed00d600180210216071c1ef84310391008e00a80030042042c0e3800501fa008c30b82a30c2a03dc0bd807707be10c40264023802a000c06380210216071c0558023003600a401a812700ba1cf43a1894313921c843b781030c3e01dc05b808501220bdc10c40358042031c055802301ea00a430e8121006a0262011c00501fa0084071815b02c605ec09780d5053a008c04280f7006e02da00ac1590166000c0ac80ab039a001406380570042042c00a80770862017c00d80f50f1e2c6a02fc0fd090209640bd809703960b52001c05f0c26000a02fc003004219b405980a911e201ac0438501119a0f7402f88cd11e2001407e808b030e22f2043c021106600bc02888bd109e039421c831e80d719b447880a90166000c010800500d614040438029109e039458d876b139202fc07680a4810f001407e80210aa205dc07181c103223e6c7af81ad02a216dc5c1406b8cda02cc01088f10152000c017861900a2034402fc05f109d016e567800480a3001407e801780a205da001c0210006005c30b8b9f0cf6016c41d88a1103e185444e8431063d016e02980178152016c03580170006071c01081ab07ba19b4072804c80b7016c035c0870042000c03540878166109401080030052001407e866d11f220cc218843911b622f40af83d701aa06fc04882f7060a1444397895f0a1616942f48195010e0452048ccd108160cb404340178006005c02d802100d719b442788f100bf039418f405b8cda00c60108030802f02cc00b8005001e000c0e3802100f62e7c313876b0ede27244a1806b09d60bdc336884f11f220cc0248481055e101422480a0802f02cc21280210092120400b85048063157c4664003800600c402980210c2e035c0e3810d0c4e02440d3405380c60012018c0b3000a000c34880fd038e0084007866d015205ec4788833053a10dc0298c9c8007071c01080310006016c0ac867b113a207c30b843107be35340e4405b8166000e0028063000a016c03a80fd0062003c0e380210cda02a40bd812511e220cc46d829d026e13b4218888100a61cdc35c80028063185400280b301c6) (ReplayFast.packedGroup 5 0x341d280010016007c00a80790aba039c06181750226074c12e877d00250036001801b07e2002c06683c5000e056400f83b707be0d8c0118395016a0fe4019811a80170014001800702b2007c1db801506c601e40e3800b074a11dc19a8025001a0e5400d802787e2035c0018005074a0edc1fb81d304da1df41658012804b000c0ac83df00f2185c1f8818900b2000c00283f700260b2c079400b8006071c0038159003e0edc1ef836300460e5400d83f1013e046c0058007002a0f5c224817f02721a1c161814909ca0adc738825a8047000c003808d0235007e30a80068037185c0034015800e0046031801880170f142828274800f02cc0018015074a002c00d80bb06c605b41fc801f076e0044001800b0176007c1db84a7003600541d283dd000200f41f880070b1e164409d8021872a01cc0da871a800f001400180bb0016006c01e83f107ae156c00f83b7094e05b400a83a508ee000415d83ff05ae06e400383bf077a3a1415e839508560bdc03989331815007e00180bb001615341b1801b02da0fe400a83a507ba000400c80cb078a14ac12f40158166000c00c801b00660fe400580bb06c6052c066804b078a00541db4011878a109c00840158a0a0042005c0b30006007c1db8015074a0f6c00c801b02da03f403d83f1004e0f14016800b072a03bc0b34015803e006c00a80b2803f02cc001801b01760d8c0b683f902d20f14295801900f6063c1f8839514fe082c00f894e803702cc001834f0036006401080bb000600141b18023069d0086002800301fa02ec1b18125038605ec03c854d028a0e54149829d05aa0fc401283a508ee0f740108031076e129c0e881288043000c01083a4806312e40718065056639a42f78134804b000c0ad804d01aa109421d83c5076e14744a54021878a13d43dd401b800600141b1834f0176006c00c802100473a4c1fc40218006153403c80fd074a0d3c1b181c1024a070c0bd8f5f028a0b540758021076e2bcc1e2856914363e6c234848302a10086001800506c60d3c01083c502021474491402181c60194734814f05bd006e001834f01760d8c0b98049072a0edc00c805f07f201ec28f83f114fe1d14374802300cd0066001811a800b048c001c005000600dc00c80df040214ec00d812d039d006600c86130166000c28b8019004a02f401b8005025a006c29f808513ba01046cc8021028a186407e803118e61172018c0250006145c00c80bd006e0014096801b0a7e02144ee804101fa00c4309861b028a1b9430c86ed0b9e117a018c0190062009601b8003035e009401a40378032184c0548039006e006401d80028073))) (q (ReplayFast.packedGroup 4 0x1c2a7800b001a0edc253801700120e9423b800108ae011200bc003001a0edc00483a50016001c2128501084e02e40a383c51412153c742803f0f5e250409982e701fa046a00ac0070aa2038c0e082cf024a00ac09f8179135217aa007c0030ac9002e0ac80b3000600141a78009000200341db800b002a0f140158017001e0fe200bc009000e154407181c102f205342f582df014626a200ac0030016001c00a8029014a03b408d4015800e002c006800901161bd403280f113521ebc051400b800a000c00683b7069e002400080070172029c1fc800b078a003e29b800f02ad002e05c83d71d0a1ab432a80ea8013001c30980b30006001c00489ad0a8a02f4020801d027a34540a2840d022e0c34027811a801300243098006801302cc0028003003202ec0048395069e001c01780fd001600341db8505094e0f7c00983f1156e1c6c4e4801500fa01a200ac017000d004e30d8006801b1864003400b8032120407e8259012e072c16c40098012023400c40098166000c0a5811a800f000c1b1800702b2005400f83b707be002c00680130036046c30b800902a6277409c401b8006004c1ca800d0002002c00f8007002a01e40ac8043004d004e001800d0002002c0038159003e0edc00a836300260fe408d809d09120f12009c003000a) (q (ReplayFast.packedGroup 3 0x2a4000c0070c2602cc00386130006004c1f88009074a00341db83db000202ec00584a70042001c00280d30a8a02f405c8147020e16dc4d480890b1e066c1ea8b1309c60c2c098807f1345002e0018009001a001c00280d30a8a02f416f800b005a02c42ce81190182028c0cf811a8017001400381650159001600386130166000c00380050c2602ea002c0050006005c009800d076e003c1f88009074a002c23b83dd069e00042538019078a0404605870d0e2227e43be82e117a62aa41ca809b04ba02e40a3801513460fe403a8a668033000c005800d076e005c00983f10012000400c80dd07290066002800307ae) (ReplayFast.packedGroup 0 0x81cf0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464787 : (runProg 6 (evenMask 217) (s2464787,get4 s2464787 0) p2464787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h64 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u48 := (R u112 Z2435 112)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464787 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1378,Z2158,(R u57 Z2952 57)⟩,⟨⟨Z451,Z4076,Z451,Z451⟩,Z1523,(R u112 Z2356 112),(R u64 (R Z3288 u48 48) 64)⟩,⟨⟨(R u6 Z651 6),Z4165,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1716 u2 2) u33 33),(R (R Z2591 u113 113) u122 122),Z3658⟩,⟨Z998,(R (R Z1901 u69 69) u117 117),(R u53 Z2758 53),Z3879⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4020,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1395,Z2214,Z3052⟩,⟨⟨Z493,Z4095,Z493,Z493⟩,Z1563,Z2380,Z3376⟩,⟨(R u71 Z714 71),Z1746,Z2652,Z3722⟩,⟨(R u71 Z1153 71),Z1952,(R Z2803 u117 117),Z3916⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4038,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1418,(R u112 Z2255 112),(R u64 Z3160 64)⟩,⟨⟨Z550,Z4114,Z550,Z550⟩,Z1585,(R u112 Z2418 112),Z3470⟩,⟨Z777,Z1797,Z2668,Z3789⟩,⟨Z1207,Z2005,(R Z2853 u117 117),Z3954⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4057,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1494,Z2297,(R Z3237 u59 59)⟩,⟨⟨Z578,Z4136,Z578,Z578⟩,Z1630,(R (R u112 Z2484 112) u128 128),Z3574⟩,⟨(R Z945 u81 81),Z1839,Z2688,Z3839⟩,⟨(R (R Z1318 u89 89) u122 122),Z2117,Z2904,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1382,(R (R Z2166 u105 105) u122 122),(R u57 Z2956 57)⟩,⟨⟨Z459,(R Z4080 u29 29),Z459,Z459⟩,Z1529,Z2360,Z3333⟩,⟨(R u70 Z668 70),Z1724,(R (R Z2615 u49 49) u59 59),Z3689⟩,⟨Z1002,(R u6 Z1920 6),Z2765,Z3883⟩⟩,⟨⟨⟨Z188,Z4025,Z188,Z188⟩,Z1404,Z2226,(R u123 Z3086 123)⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,Z1567,Z2395,Z3384⟩,⟨(R u71 Z723 71),(R (R Z1768 u3 3) u33 33),Z2656,Z3749⟩,⟨Z1163,(R u7 Z1973 7),(R u53 Z2808 53),Z3926⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4044,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1422,(R u112 Z2260 112),(R u64 Z3174 64)⟩,⟨⟨Z554,Z4120,Z554,Z554⟩,Z1590,(R u112 Z2462 112),Z3512⟩,⟨Z786,Z1803,Z2676,Z3799⟩,⟨Z1214,Z2038,(R Z2858 u117 117),Z3962⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4062,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1509,(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨⟨Z609,Z4147,Z609,Z609⟩,(R Z1637 u128 128),Z2541,Z3579⟩,⟨Z951,Z1848,Z2692,Z3858⟩,⟨Z1322,Z2124,(R Z2909 u128 128),(R Z3988 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4012,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1386,Z2170,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z468,(R Z4086 u29 29),Z468,Z468⟩,Z1533,Z2365,Z3341⟩,⟨(R u70 Z676 70),Z1731,(R u123 Z2628 123),Z3710⟩,⟨(R u70 Z1099 70),(R u70 Z1940 70),Z2792,Z3901⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4030,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1409,Z2233,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z510,Z4104,Z510,Z510⟩,Z1572,(R u112 Z2409 112),Z3427⟩,⟨(R u71 Z730 71),Z1777,Z2660,Z3776⟩,⟨Z1191,(R u71 Z1993 71),(R u53 Z2818 53),Z3936⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4048,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1457,Z2264,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z567,Z4125,Z567,Z567⟩,Z1615,(R u112 Z2468 112),Z3551⟩,⟨Z889,Z1824,Z2680,Z3806⟩,⟨(R (R Z1291 u18 18) u25 25),(R u112 Z2048 112),Z2888,Z3974⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4066,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1513,(R (R Z2328 u105 105) u125 125),(R u64 Z3268 64)⟩,⟨⟨Z616,Z4152,Z616,Z616⟩,(R u65 Z1673 65),(R (R Z2565 u18 18) u49 49),Z3603⟩,⟨(R Z976 u19 19),Z1852,Z2696,Z3863⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z2138,(R u57 Z2917 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4016,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1390,(R Z2193 u59 59),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z473,Z4090,Z473,Z473⟩,Z1553,(R u112 Z2369 112),Z3357⟩,⟨Z686,Z1742,Z2648,Z3716⟩,⟨(R Z1105 u85 85),(R u70 Z1947 70),Z2797,Z3908⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4034 u29 29),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1414,Z2243,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z525,Z4110,Z525,Z525⟩,Z1581,(R u112 Z2413 112),Z3437⟩,⟨(R Z763 u48 48),Z1784,Z2664,Z3783⟩,⟨Z1198,(R u71 Z2000 71),Z2839,Z3946⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4052,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),(R u112 Z2268 112),Z3211⟩,⟨⟨Z574,Z4130,Z574,Z574⟩,Z1621,(R u112 Z2476 112),Z3568⟩,⟨(R Z896 u81 81),Z1828,Z2684,Z3830⟩,⟨Z1307,Z2060,Z2895,Z3980⟩⟩,⟨⟨⟨Z434,Z4071,Z434,Z434⟩,Z1518,Z2336,(R u64 Z3275 64)⟩,⟨⟨(R Z627 u69 69),Z4157,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1704,Z2583,Z3632⟩,⟨Z990,Z1879,(R u53 (R Z2721 u49 49) 53),Z3874⟩,⟨(R Z1369 u89 89),Z2142,(R u57 Z2948 57),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1379,Z2161,(R u57 Z2953 57)⟩,⟨⟨Z453,(R Z4077 u29 29),Z453,Z453⟩,Z1525,(R u112 Z2357 112),Z3320⟩,⟨⟨(R u70 Z661 70),Z4166,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1720,(R (R Z2592 u113 113) u122 122),Z3660⟩,⟨Z999,(R (R Z1902 u69 69) u117 117),(R u53 Z2759 53),Z3880⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4021,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1400,(R Z2218 u105 105),(R u64 Z3069 64)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z4096,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1564,Z2382,Z3378⟩,⟨(R u71 Z717 71),Z1751,Z2653,Z3724⟩,⟨(R u71 Z1155 71),Z1958,(R Z2804 u117 117),Z3918⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4039,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1419,(R u112 Z2256 112),(R u64 Z3169 64)⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1586,Z2422,Z3508⟩,⟨(R u112 Z778 112),Z1798,Z2672,Z3791⟩,⟨Z1210,Z2011,(R Z2854 u117 117),Z3956⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4059,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1500,Z2299,(R u123 Z3254 123)⟩,⟨⟨Z579,Z4137,Z579,Z579⟩,Z1634,(R (R u112 Z2485 112) u128 128),Z3575⟩,⟨(R Z947 u81 81),Z1842,Z2689,Z3840⟩,⟨(R (R Z1319 u89 89) u122 122),Z2118,(R Z2906 u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4009,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1383,(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z460,(R Z4081 u29 29),Z460,Z460⟩,Z1530,Z2361,Z3335⟩,⟨(R u70 Z670 70),Z1725,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3696⟩,⟨Z1003,(R u6 Z1924 6),Z2770,Z3884⟩⟩,⟨⟨⟨Z189,Z4026,Z189,Z189⟩,Z1406,Z2227,(R u123 Z3087 123)⟩,⟨⟨Z504,Z4101,Z504,Z504⟩,Z1569,Z2398,Z3386⟩,⟨(R u71 Z726 71),Z1773,Z2657,Z3756⟩,⟨Z1181,(R u7 Z1977 7),Z2811,Z3928⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4045,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1423,(R u112 Z2261 112),Z3183⟩,⟨⟨Z556,Z4121,Z556,Z556⟩,(R u64 Z1591 64),(R u112 Z2463 112),Z3515⟩,⟨Z882,Z1809,Z2677,Z3801⟩,⟨Z1215,(R u112 Z2042 112),Z2859,Z3966⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4063 u29 29),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1510,(R Z2324 u105 105),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z610,Z4149,Z610,Z610⟩,(R Z1638 u128 128),(R Z2562 u49 49),Z3582⟩,⟨(R (R Z973 u18 18) u19 19),Z1849,Z2693,Z3859⟩,⟨Z1328,Z2126,(R Z2910 u128 128),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4013,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1387,Z2179,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z469,(R Z4087 u29 29),Z469,Z469⟩,Z1534,(R u112 Z2366 112),Z3351⟩,⟨(R u70 Z677 70),Z1733,Z2639,Z3712⟩,⟨(R u70 Z1100 70),(R u70 Z1941 70),Z2793,Z3902⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z4031,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1411,Z2237,(R u57 Z3106 57)⟩,⟨⟨Z521,Z4106,Z521,Z521⟩,Z1573,(R u112 Z2410 112),Z3432⟩,⟨(R u71 Z732 71),Z1778,Z2661,Z3778⟩,⟨Z1193,(R u71 Z1994 71),(R u53 Z2820 53),Z3938⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4049 u29 29),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2265,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z569,Z4126,Z569,Z569⟩,Z1616,(R u112 Z2470 112),Z3563⟩,⟨(R Z892 u81 81),Z1825,Z2681,Z3823⟩,⟨(R Z1292 u25 25),Z2049,Z2889,Z3976⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4067,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1514,Z2329,(R u64 Z3269 64)⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,(R u65 Z1679 65),(R (R Z2566 u18 18) u49 49),Z3610⟩,⟨(R Z977 u18 18),(R u53 Z1860 53),Z2697,Z3864⟩,⟨(R (R Z1347 u19 19) u59 59),Z2139,(R u57 Z2924 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4017,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1391,(R Z2194 u59 59),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z474,Z4091,Z474,Z474⟩,(R (R Z1558 u23 23) u29 29),(R u112 Z2371 112),Z3372⟩,⟨(R u7 Z694 7),Z1743,Z2649,Z3718⟩,⟨(R u71 Z1142 71),(R u70 Z1949 70),(R Z2800 u117 117),Z3910⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4035,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1415,(R u112 Z2250 112),(R u57 Z3117 57)⟩,⟨⟨Z526,Z4111,Z526,Z526⟩,Z1582,(R u112 Z2414 112),Z3439⟩,⟨Z771,Z1794,Z2665,Z3784⟩,⟨Z1200,(R u71 Z2002 71),Z2840,Z3948⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4053,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2269,(R u64 Z3219 64)⟩,⟨⟨Z575,Z4131,Z575,Z575⟩,Z1624,(R u112 Z2479 112),Z3569⟩,⟨Z929,Z1831,Z2685,Z3833⟩,⟨Z1309,(R u57 Z2067 57),Z2897,Z3981⟩⟩,⟨⟨⟨Z437,Z4073,Z437,Z437⟩,Z1519,Z2346,(R u64 Z3277 64)⟩,⟨⟨(R Z628 u69 69),Z4162,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1707,Z2586,Z3644⟩,⟨Z992,Z1880,Z2753,Z3875⟩,⟨Z1375,Z2143,(R u57 Z2949 57),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1380,(R (R Z2164 u105 105) u122 122),(R u57 Z2954 57)⟩,⟨⟨Z454,(R Z4078 u29 29),Z454,Z454⟩,Z1526,(R u112 Z2358 112),Z3328⟩,⟨⟨(R u70 Z664 70),Z4167,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1721,(R Z2593 u122 122),Z3661⟩,⟨Z1000,(R u6 Z1912 6),(R u53 Z2761 53),Z3881⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4022,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1402,Z2223,(R u64 Z3071 64)⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z4098,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,Z1565,Z2393,Z3380⟩,⟨(R u71 Z720 71),Z1754,Z2654,Z3733⟩,⟨(R u71 Z1156 71),(R u7 Z1967 7),Z2806,Z3920⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4041,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1420,Z2258,(R u64 Z3172 64)⟩,⟨⟨Z552,Z4117,Z552,Z552⟩,Z1587,Z2424,Z3509⟩,⟨(R u112 Z781 112),Z1799,Z2674,Z3792⟩,⟨Z1212,(R Z2033 u48 48),(R Z2855 u117 117),Z3958⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4060,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1505 u22 22) u29 29),Z2306,(R u123 Z3255 123)⟩,⟨⟨Z580,Z4138,Z580,Z580⟩,(R Z1635 u128 128),(R (R u112 Z2486 112) u128 128),Z3577⟩,⟨(R Z948 u81 81),Z1846,Z2690,Z3841⟩,⟨(R (R Z1320 u89 89) u122 122),Z2119,(R Z2907 u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4010,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1384,(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z463,(R Z4083 u29 29),Z463,Z463⟩,Z1531,Z2362,Z3337⟩,⟨(R u70 Z673 70),Z1727,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3707⟩,⟨(R u70 Z1095 70),(R u70 Z1935 70),Z2790,Z3891⟩⟩,⟨⟨⟨Z190,Z4028,Z190,Z190⟩,Z1407,Z2231,(R u123 Z3088 123)⟩,⟨⟨Z506,Z4102,Z506,Z506⟩,Z1570,Z2399,Z3390⟩,⟨(R u71 Z727 71),Z1774,Z2658,Z3763⟩,⟨(R (R Z1184 u22 22) u23 23),(R u71 Z1988 71),Z2812,Z3932⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4046,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1425,(R u112 Z2262 112),Z3204⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,Z1595,(R u112 Z2465 112),Z3545⟩,⟨Z884,Z1820,Z2678,Z3803⟩,⟨Z1269,Z2043,Z2882,Z3968⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4064,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1511,(R (R Z2325 u105 105) u125 125),(R u64 Z3265 64)⟩,⟨⟨Z612,Z4150,Z612,Z612⟩,(R Z1639 u128 128),(R (R Z2563 u18 18) u49 49),Z3598⟩,⟨(R (R Z974 u18 18) u19 19),Z1850,Z2694,Z3861⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z2130,(R Z2911 u128 128),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4014,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1388,Z2185,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z471,(R Z4088 u29 29),Z471,Z471⟩,Z1540,(R u112 Z2367 112),Z3352⟩,⟨(R u70 Z679 70),Z1736,(R Z2643 u113 113),Z3713⟩,⟨(R u70 Z1102 70),(R u70 Z1944 70),Z2794,Z3904⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4032,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1412,Z2238,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,Z1575,(R u112 Z2411 112),Z3433⟩,⟨Z735,Z1780,Z2662,Z3780⟩,⟨Z1194,(R u71 Z1997 71),Z2837,Z3942⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4050,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1477 u89 89) u125 125),(R u112 Z2266 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z570,Z4128,Z570,Z570⟩,Z1618,(R u112 Z2472 112),Z3564⟩,⟨(R Z894 u81 81),Z1826,Z2682,Z3827⟩,⟨(R (R Z1293 u18 18) u25 25),(R u112 Z2051 112),Z2891,Z3978⟩⟩,⟨⟨⟨Z421,Z4068,Z421,Z421⟩,Z1516,Z2334,(R u64 Z3271 64)⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,(R (R Z1687 u105 105) u113 113),Z2579,Z3613⟩,⟨Z978,(R u53 Z1866 53),Z2698,Z3866⟩,⟨Z1365,Z2140,(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u59 59),Z3994⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4018 u29 29),Z141,Z141⟩,Z1393,(R Z2195 u59 59),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z481,Z4092,Z481,Z481⟩,Z1561,Z2372,Z3373⟩,⟨(R u7 Z703 7),Z1744,Z2650,Z3719⟩,⟨(R u71 Z1144 71),(R u70 Z1950 70),(R Z2801 u117 117),(R Z3912 u29 29)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4036,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1416,Z2253,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z527,Z4112,Z527,Z527⟩,Z1583,(R u112 Z2415 112),Z3441⟩,⟨(R u112 Z772 112),Z1795,Z2666,Z3786⟩,⟨Z1202,(R u71 Z2003 71),Z2841,Z3950⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4054,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1481,Z2273,(R u64 Z3220 64)⟩,⟨⟨Z576,Z4133,Z576,Z576⟩,Z1625,(R (R u112 Z2482 112) u128 128),Z3570⟩,⟨Z931,Z1835,Z2686,Z3835⟩,⟨Z1312,(R u57 Z2070 57),Z2898,Z3982⟩⟩,⟨⟨⟨Z440,Z4074,Z440,Z440⟩,Z1520,Z2348,(R u64 Z3279 64)⟩,⟨⟨Z633,Z4163,Z633,Z633⟩,Z1710,(R (R Z2588 u113 113) u122 122),Z3652⟩,⟨Z994,Z1883,(R u53 Z2754 53),Z3876⟩,⟨Z1376,Z2154,(R u57 Z2950 57),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1381,(R Z2165 u105 105),(R u57 Z2955 57)⟩,⟨⟨Z457,(R Z4079 u29 29),Z457,Z457⟩,Z1528,(R u112 Z2359 112),Z3331⟩,⟨(R u70 Z667 70),Z1722,Z2594,Z3670⟩,⟨Z1001,(R u6 Z1918 6),Z2764,Z3882⟩⟩,⟨⟨⟨Z187,Z4023,Z187,Z187⟩,Z1403,Z2225,(R Z3076 u59 59)⟩,⟨⟨Z501,Z4099,Z501,Z501⟩,Z1566,Z2394,Z3382⟩,⟨(R u71 Z721 71),Z1763,Z2655,Z3737⟩,⟨(R Z1158 u85 85),(R u7 Z1968 7),(R u53 Z2807 53),Z3922⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z4042,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1421,Z2259,(R u64 Z3173 64)⟩,⟨⟨Z553,Z4119,Z553,Z553⟩,Z1589,Z2434,Z3510⟩,⟨(R u112 Z784 112),Z1800,Z2675,Z3793⟩,⟨Z1213,(R Z2035 u48 48),(R Z2856 u117 117),Z3960⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4061,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1508,Z2311,(R u123 Z3256 123)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4139,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,(R Z1636 u128 128),(R (R u112 Z2487 112) u128 128),Z3578⟩,⟨(R Z950 u81 81),Z1847,Z2691,Z3854⟩,⟨(R Z1321 u122 122),Z2121,Z2908,(R Z3987 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4011,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1385,(R Z2169 u122 122),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z466,(R Z4084 u29 29),Z466,Z466⟩,Z1532,Z2363,Z3339⟩,⟨(R u70 Z674 70),Z1730,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3708⟩,⟨(R u70 Z1097 70),(R u70 Z1938 70),Z2791,Z3898⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4029,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1408,Z2232,Z3098⟩,⟨⟨Z507,Z4103,Z507,Z507⟩,Z1571,Z2401,Z3424⟩,⟨(R u71 Z729 71),Z1775,Z2659,Z3775⟩,⟨(R (R Z1187 u22 22) u23 23),(R u71 Z1991 71),(R u53 Z2817 53),Z3934⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4047,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1426,Z2263,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z566,Z4123,Z566,Z566⟩,Z1614,(R u112 Z2466 112),Z3546⟩,⟨Z886,Z1823,Z2679,Z3805⟩,⟨(R (R Z1290 u18 18) u25 25),(R u112 Z2045 112),Z2886,Z3972⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4065,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1512,(R (R Z2327 u105 105) u125 125),(R u64 Z3266 64)⟩,⟨⟨Z613,Z4151,Z613,Z613⟩,(R u65 Z1670 65),(R (R Z2564 u18 18) u49 49),Z3602⟩,⟨(R (R Z975 u18 18) u19 19),Z1851,Z2695,Z3862⟩,⟨(R (R Z1345 u25 25) u59 59),Z2132,(R u57 Z2915 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4015,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1389,(R Z2191 u59 59),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z472,(R Z4089 u29 29),Z472,Z472⟩,Z1541,(R u112 Z2368 112),Z3353⟩,⟨Z682,Z1741,Z2647,Z3715⟩,⟨(R u70 Z1103 70),(R u70 Z1946 70),Z2796,Z3906⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4033,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1413,Z2239,(R u57 Z3111 57)⟩,⟨⟨Z524,Z4109,Z524,Z524⟩,Z1576,(R u112 Z2412 112),Z3436⟩,⟨Z739,Z1783,Z2663,Z3782⟩,⟨Z1196,(R u71 Z1999 71),Z2838,Z3944⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4051,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1478 u85 85) u125 125),(R u112 Z2267 112),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z572,Z4129,Z572,Z572⟩,Z1619,(R u112 Z2474 112),Z3566⟩,⟨(R Z895 u81 81),Z1827,Z2683,Z3829⟩,⟨(R (R Z1294 u18 18) u25 25),(R u112 Z2054 112),Z2892,Z3979⟩⟩,⟨⟨⟨Z433,Z4070,Z433,Z433⟩,Z1517,Z2335,(R u64 Z3273 64)⟩,⟨⟨Z625,Z4156,Z625,Z625⟩,Z1693,Z2580,Z3620⟩,⟨Z988,(R (R Z1874 u5 5) u33 33),(R u53 Z2703 53),Z3873⟩,⟨(R u123 Z1367 123),Z2141,(R u57 Z2947 57),Z3995⟩⟩⟩,⟨⟨⟨⟨Z161,Z4019,Z161,Z161⟩,Z1394,(R Z2196 u59 59),(R u123 Z3050 123)⟩,⟨⟨Z484,Z4093,Z484,Z484⟩,Z1562,Z2374,Z3375⟩,⟨(R u7 Z704 7),Z1745,Z2651,Z3721⟩,⟨(R u71 Z1146 71),(R u70 Z1951 70),(R Z2802 u117 117),Z3914⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4037,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1417,(R u112 Z2254 112),Z3158⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,Z1584,(R u112 Z2416 112),Z3446⟩,⟨(R u112 Z775 112),Z1796,Z2667,Z3787⟩,⟨Z1204,(R u71 Z2004 71),Z2850,(R Z3952 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4056,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1493,Z2276,(R u64 Z3221 64)⟩,⟨⟨Z577,Z4134,Z577,Z577⟩,Z1627,(R u112 Z2483 112),Z3572⟩,⟨Z933,Z1837,Z2687,Z3837⟩,⟨(R (R Z1317 u89 89) u122 122),(R u57 Z2076 57),Z2901,Z3983⟩⟩,⟨⟨⟨Z450,Z4075,Z450,Z450⟩,Z1522,(R Z2353 u48 48),(R u64 Z3282 64)⟩,⟨⟨(R u6 Z650 6),Z4164,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1715 u2 2) u33 33),(R (R Z2589 u113 113) u122 122),Z3656⟩,⟨Z996,Z1889,(R u53 Z2755 53),Z3877⟩,⟨Z1377,Z2156,(R u57 Z2951 57),Z4001⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464787 ok2464787)
