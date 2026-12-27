import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 56628003266595) (lf 16912810024) (lf 56628003266595) (lf 56628003266595)) (lf 7121298999747529801888) (lf 140202699612375)) (node (node (lf 1695879) (lf 3490121) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 1867988) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 132506789404901)) (node (node (lf 31338296188951) (lf 10200743941) (lf 31338296188951) (lf 31338296188951)) (lf 34638307581975) (lf 16040845519) (lf 132507192090855)) (node (node (lf 10805829787) (lf 2064391) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 123709622509721) (lf 16980353213))) (node (node (node (lf 172037) (lf 3440927) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 102266795671606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907571876035) (lf 123710025212065)) (node (node (lf 1812127763) (lf 3391835) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 131956025983066) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 59930564976683)) (node (node (lf 101715631349909) (lf 14362386518) (lf 101715631349909) (lf 101715631349909)) (lf 1515577) (lf 123709085556937) (lf 1974385)) (node (node (lf 53330676293661) (lf 13422362641) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244527) (lf 14832853147) (lf 8658083905))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 117660227125306) (lf 128104984289447) (lf 128104984289447)) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3539303) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (lf 6241755205) (lf 130307900350669)) (node (node (lf 102814874558611) (lf 17046741118) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 120960574849172) (lf 132507057660081)) (node (node (lf 8265006124671624741008) (lf 16107044881) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691372703) (lf 123709890928797) (lf 141304224555201))) (node (node (node (lf 1679505) (lf 3375425) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 128655746220096) (lf 129204361732267) (lf 129204361732267)) (lf 7896134315035445444742) (lf 130857454854342)) (node (node (lf 84023517546408279781031942) (lf 3449251) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7084346957107568115856) (lf 6376005711) (lf 62129856929895)) (node (node (lf 10805813397) (lf 1736711) (lf 10805813397) (lf 10805813397)) (lf 1414164371814563866) (lf 122060220711062) (lf 2089213)) (node (node (lf 99517413499043) (lf 15302066200) (lf 99517413499043) (lf 99517413499043)) (lf 35738222010417) (lf 52232909938767) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 12886376512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602264933327044768) (lf 8265145767599913156766)) (node (node (lf 927837191354318982) (lf 3440975) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 2064596) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 132506789404841)) (node (node (lf 48932092846103) (lf 1474565) (lf 48932092846103) (lf 48932092846103)) (lf 11437260579666835849238) (lf 62127843434569) (lf 132507192058031)) (node (node (lf 10671579287) (lf 10200743953) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 119311307448473) (lf 1153060608667254972))) (node (node (node (lf 1220741) (lf 3391779) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 117659958689846) (lf 57727649128487) (lf 57727649128487)) (lf 117111747322053) (lf 123710025113761)) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122169894) (lf 126458870415456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410282221763) (lf 1630362445917274154)) (node (node (lf 7969822190145161576596) (lf 15033475168) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 8265082710607389065360) (lf 62129454063665)) (node (node (lf 87046201075363972919820304) (lf 14362001425) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823350956063) (lf 1810525) (lf 8657969249))) (node (node (node (lf 6198790635083801870468) (lf 3424567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 126456320278586) (lf 128105521225897) (lf 128105521225897)) (lf 98531217785703672605851654) (lf 129757741613220)) (node (node (lf 7822122132367603810436) (lf 3457387) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 16913399920) (lf 62125695672361) (lf 62125695672361)) (lf 14832738507) (lf 139104396091621)) (node (node (lf 837756402579759250) (lf 10201653272) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 1540282755513507862) (lf 9445818464107210014896)) (node (node (lf 2886000675) (lf 17046683665) (lf 2886000675) (lf 2886000675)) (lf 105015911309487) (lf 139103053717661) (lf 1157564759124213952))) (node (node (node (lf 918828892453732484) (lf 3506497) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 14228717640) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 130857387475110)) (node (node (lf 100615985504407) (lf 3359103) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447589) (lf 6375989319) (lf 69826572574823)) (node (node (lf 14832345237) (lf 14630469639) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 53332287348761) (lf 2089195)) (node (node (lf 125905692598437) (lf 139648178307096) (lf 125905692598437) (lf 125905692598437)) (lf 70922862469153) (lf 69825364451359) (lf 3211529)))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 14631207002) (lf 100617059377319) (lf 100617059377319)) (lf 13356277955) (lf 1843297)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 15302574166) (lf 15906349229) (lf 15906349229)) (lf 8560262138234951729288) (lf 128108474212521)) (node (node (lf 84628054252196339615170568) (lf 12482723845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101717107859607) (lf 62128917192777) (lf 140203773452495)) (node (node (lf 14966579351) (lf 1474577) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 1794139) (lf 1720445434923302974))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 89464347790445215167578120) (lf 126456051843126) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7822338331541218279556) (lf 8302034753247350751392)) (node (node (lf 1243008891726479364) (lf 3473761) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040468655) (lf 15436906598) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 1269787) (lf 15436128358) (lf 1269787) (lf 1269787)) (lf 4362543145) (lf 8855446076609772716176) (lf 111225898279995991730552880)) (node (node (lf 123708011454623) (lf 15033171985) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705583) (lf 123709890978005) (lf 141304359002353))) (node (node (node (lf 368657) (lf 3391803) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 139650460008506) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007083520195) (lf 1612349146718330950)) (node (node (lf 47830433718291) (lf 3375473) (lf 47830433718291) (lf 47830433718291)) (lf 91882494649641645491191824) (lf 15906513101) (lf 139104396091565)) (node (node (lf 2214830107) (lf 1474695) (lf 2214830107) (lf 2214830107)) (lf 864792845495894168) (lf 122610110881991) (lf 9445818463007429755056)) (node (node (lf 11476983971) (lf 100065759117336) (lf 11476983971) (lf 11476983971)) (lf 7084410014100092207262) (lf 53332690034775) (lf 3195139))) (node (node (node (lf 253959) (lf 3227973) (lf 253959) (lf 253959)) (node (lf 1417261) (lf 15302459464) (lf 1417261) (lf 1417261)) (lf 48933703852041) (lf 62129454243881)) (node (node (lf 118208171532435) (lf 3473791) (lf 118208171532435) (lf 118208171532435)) (lf 103366442524836) (lf 14027448519) (lf 69826572574767)) (node (node (lf 2214846491) (lf 1867783) (lf 2214846491) (lf 2214846491)) (lf 1423171021246398492) (lf 6510288969) (lf 1925307)) (node (node (lf 8412490009117514285188) (lf 109962437656616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96718788228420168508112928) (lf 123710025195727) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3490073) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 15704948842) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 106390194929471084095537184)) (node (node (lf 1450129) (lf 3473751) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 139652339056726) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 1049465172316979368)) (node (node (lf 101715094462613) (lf 13422862408) (lf 101715094462613) (lf 101715094462613)) (lf 104465954168982) (lf 123709085573325) (lf 8855513644349823500462)) (node (node (lf 35736342749209) (lf 12482723857) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697948) (lf 1558297154291458122) (lf 1153061708313116862))) (node (node (node (lf 1237127) (lf 3457321) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 139650191573046) (lf 97318121824421) (lf 97318121824421)) (lf 47833655337027) (lf 9445746396616225063072)) (node (node (lf 99516339626131) (lf 3408231) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 17047519358) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 1639371844329504812)) (node (node (lf 10404224882845128286226) (lf 16107217008) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 121510330671253) (lf 132507192107185)) (node (node (lf 123708011454617) (lf 15435874321) (lf 123708011454617) (lf 123708011454617)) (lf 96111964126363120197550110) (lf 139103053766869) (lf 141304358904001))) (node (node (node (lf 630789) (lf 3309885) (lf 630789) (lf 630789)) (node (lf 58827831877675) (lf 119859653066816) (lf 58827831877675) (lf 58827831877675)) (lf 118211393151171) (lf 131407277777095)) (node (node (lf 47830836371475) (lf 3482023) (lf 47830836371475) (lf 47830836371475)) (lf 106114751766697) (lf 8707854109071898132676) (lf 9298240007368015970476)) (node (node (lf 10805813403) (lf 12885426183) (lf 10805813403) (lf 10805813403)) (lf 34638576050203) (lf 122060287959238) (lf 860249)) (node (node (lf 1315075282931302404) (lf 14228324376) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 9371806279240076607646) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 1433745) (lf 3375433) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 139651399532616) (lf 4094042157) (lf 4094042157)) (lf 99135754527527676485877768) (lf 7584161865)) (node (node (lf 7895918115861830975622) (lf 1105925) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 14966972619) (lf 69826438324303)) (node (node (lf 4228112411) (lf 15704342535) (lf 4228112411) (lf 4228112411)) (lf 106115557187741) (lf 123709622509781) (lf 17249050845)) (node (node (lf 56627600613411) (lf 123156577386536) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389089) (lf 123710025162911) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3358995) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 139649252048936) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595545776) (lf 122610245099679)) (node (node (lf 1433759) (lf 3539273) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 15436775526) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 48930482233367) (lf 10201636888) (lf 48930482233367) (lf 48930482233367)) (lf 1396149973103861798) (lf 8781650092566125297862) (lf 140203907735787)) (node (node (lf 10805829783) (lf 2064519) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 119311441666201) (lf 141304224653533))) (node (node (node (lf 303109) (lf 3522847) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 105565330604086) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 117111747289283) (lf 123710025179345)) (node (node (lf 1234000593027235859) (lf 3440987) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4228243495) (lf 16913219674) (lf 4228243495) (lf 4228243495)) (lf 113813212455107) (lf 61030076604459)) (node (node (lf 119309428007061) (lf 14630469637) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558569) (lf 132505178579145) (lf 62129856913489)) (node (node (lf 53330676293657) (lf 13422960712) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244511) (lf 14967070875) (lf 70927023743073))) (node (node (node (lf 79790579942186610048679940) (lf 3211569) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 119859250413626) (lf 128105521160359) (lf 128105521160359)) (lf 56630151012419) (lf 129757943210180)) (node (node (lf 117110136316053) (lf 3359083) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 131957099724906) (lf 35737416622121) (lf 35737416622121)) (lf 7315628109) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 1187847) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703145) (lf 990910679573102740) (lf 141303419314385)) (node (node (lf 1335331) (lf 16107315312) (lf 1335331) (lf 1335331)) (lf 140200686117047) (lf 139103322218701) (lf 141303419248833))) (node (node (node (lf 1417373) (lf 3408193) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 131954281152576) (lf 102815948431523) (lf 102815948431523)) (lf 8486430125394151096454) (lf 130857454854310)) (node (node (lf 87421443301523) (lf 3187075) (lf 87421443301523) (lf 87421443301523)) (lf 8855234388183685070992) (lf 7449747535) (lf 69826572574827)) (node (node (lf 12684894365) (lf 1736839) (lf 12684894365) (lf 12684894365)) (lf 12819341499) (lf 1777753) (lf 2072811)) (node (node (lf 125905692565667) (lf 126454038577176) (lf 125905692565667) (lf 125905692565667)) (lf 35738222010401) (lf 69825364451415) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 13423247432) (lf 96218610196643) (lf 96218610196643)) (lf 9445602263833815416992) (lf 9371954918371161129118)) (node (node (lf 1187857) (lf 3490127) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 17047388286) (lf 15906250925) (lf 15906250925)) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 48930482233353) (lf 1474693) (lf 48930482233353) (lf 48930482233353)) (lf 1396149973036613654) (lf 62128917192783) (lf 140203907735759)) (node (node (lf 12819095707) (lf 10201735192) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 123709622395033) (lf 2089087))) (node (node (node (lf 1351813) (lf 3178789) (lf 1351813) (lf 1351813)) (node (lf 57727112241161) (lf 119858981978166) (lf 57727112241161) (lf 57727112241161)) (lf 125907840344261) (lf 123709890896033)) (node (node (lf 84672462880915) (lf 3375457) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702699) (lf 131956428636256) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 1630363545428901930)) (node (node (lf 7969822186296669536392) (lf 1867781) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655849) (lf 8855378520966094717072) (lf 111225898279995991999184976)) (node (node (lf 106113677910173) (lf 14362484822) (lf 106113677910173) (lf 106113677910173)) (lf 34638576148527) (lf 53332555817037) (lf 8657969217))) (node (node (node (lf 7379382255801213173892) (lf 3473719) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 128655343566906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217821735768159698950) (lf 1062977070777794724)) (node (node (lf 7822230220957885309060) (lf 3539307) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446957) (lf 139654083887216) (lf 62126769446957) (lf 62126769446957)) (lf 15906480331) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 11274616839) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845495992488) (lf 1540279456911376406) (lf 8892402629997261095088)) (node (node (lf 1306066984232058915) (lf 17046839422) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 105015911309471) (lf 8265136760400524181660) (lf 1157564758318907584))) (node (node (node (lf 253969) (lf 3522881) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 117661166649416) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 1908841)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 7449862223) (lf 62129856897103)) (node (node (lf 14832607389) (lf 14630838362) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 5973401673) (lf 2089179)) (node (node (lf 125906229469349) (lf 12080971816) (lf 125906229469349) (lf 125906229469349)) (lf 96718788228421268288241712) (lf 69825364418639) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 15033860192) (lf 127005338443943) (lf 127005338443943)) (lf 13624713411) (lf 70925010313249)) (node (node (lf 663569) (lf 3359063) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 128657222615126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 84628054252200188107210760) (lf 12885426181) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015642742935) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 14966841503) (lf 1474705) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 52233044189259) (lf 1720444884026638398))) (node (node (node (lf 319495) (lf 3375401) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 128655075131446) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412634141899923931268) (lf 9445746397716005191840)) (node (node (lf 86321931657363) (lf 3490145) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 15705342058) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 50031738724379) (lf 15704342533) (lf 50031738724379) (lf 50031738724379)) (lf 4362543129) (lf 121510599237829) (lf 111225898279994892218925104)) (node (node (lf 106113677893785) (lf 15033573472) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 123709890977997) (lf 141304359002337))) (node (node (node (lf 630801) (lf 3440955) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 109964048269376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393167559) (lf 1612349146718330918)) (node (node (lf 30238650343447) (lf 3408241) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 14832738501) (lf 139104127590605)) (node (node (lf 2214830101) (lf 12214255623) (lf 2214830101) (lf 2214830101)) (lf 864792845361676440) (lf 122610110881943) (lf 1056873)) (node (node (lf 93469629776035) (lf 102264782405656) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588751548590) (lf 53332690034767) (lf 3219847))) (node (node (node (lf 647215) (lf 3211591) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 126457259802696) (lf 3020251173) (lf 3020251173)) (lf 99135754527527676485877828) (lf 7047274569)) (node (node (lf 118209782145171) (lf 3506559) (lf 118209782145171) (lf 118209782145171)) (lf 103366442524820) (lf 14966989007) (lf 69826438324327)) (node (node (lf 2214846487) (lf 1867911) (lf 2214846487) (lf 2214846487)) (lf 1423172670715166748) (lf 53332287234073) (lf 1794235)) (node (node (lf 8412526040113556504708) (lf 14228455464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421881) (lf 123710025195679) (lf 3293453)))) (node (node (node (node (lf 873787397950718084) (lf 3522841) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 16107602032) (lf 127005875298467) (lf 127005875298467)) (lf 1459208065340948484) (lf 106390194929471083827036192)) (node (node (lf 1712273) (lf 3490135) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 1080992019110232232)) (node (node (lf 119307280507029) (lf 1736709) (lf 119307280507029) (lf 119307280507029)) (lf 101167352037526) (lf 123709085573321) (lf 9372026984762365821102)) (node (node (lf 53328528793625) (lf 12483436602) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808194401632412) (lf 1558297154291458074) (lf 2105473))) (node (node (node (lf 1368199) (lf 3506473) (lf 1368199) (lf 1368199)) (node (lf 101716168335525) (lf 105565599039546) (lf 101716168335525) (lf 101716168335525)) (lf 56629748359235) (lf 130307766132933)) (node (node (lf 117108525670547) (lf 3424615) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 128658296356966) (lf 16040452263) (lf 16040452263)) (lf 6241755211) (lf 132507057873125)) (node (node (lf 10404368998033204142098) (lf 2064389) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 120960776315076) (lf 132507192074449)) (node (node (lf 7084274890716363292816) (lf 15436226662) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405495) (lf 121510733455517) (lf 141304358772929))) (node (node (node (lf 9887797121271134814212) (lf 3277119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 123158187999296) (lf 58827831894059) (lf 58827831894059)) (lf 127007486173379) (lf 131407277777063)) (node (node (lf 47832446984211) (lf 3506545) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 1695823) (lf 9298226494919463764140)) (node (node (lf 10537361557) (lf 12886007872) (lf 10537361557) (lf 10537361557)) (lf 1414164371881812010) (lf 122060287959190) (lf 860217)) (node (node (lf 95119098552483) (lf 117657945423896) (lf 95119098552483) (lf 95119098552483)) (lf 1581121) (lf 53332690001951) (lf 3416479))) (node (node (node (lf 1695889) (lf 3408201) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 14363033686) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485861384) (lf 7584161833)) (node (node (lf 7896026205551489900678) (lf 139269) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1499191) (lf 16040714443) (lf 69826438324271)) (node (node (lf 4228112407) (lf 15704580202) (lf 4228112407) (lf 4228112407)) (lf 139101174472891) (lf 119311441764553) (lf 17249050813)) (node (node (lf 30239724216359) (lf 15302197288) (lf 30239724216359) (lf 30239724216359)) (lf 106115557105825) (lf 140202833862863) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3391763) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 12215287862) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595545760) (lf 140202699579599)) (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 15705210986) (lf 15906218155) (lf 15906218155)) (lf 128107132035271) (lf 128108608659625)) (node (node (lf 31337759301641) (lf 11274616837) (lf 31337759301641) (lf 31337759301641)) (lf 1396149973103861782) (lf 1712209) (lf 140203907735783)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 123709622493385) (lf 141304224653501))) (node (node (node (lf 565253) (lf 3178785) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 109963377180726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840311491) (lf 141302345490649)) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 139652607492186) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 1630363545496281162)) (node (node (lf 6789122479188201341064) (lf 14630821978) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558553) (lf 132506252353741) (lf 62129856913457)) (node (node (lf 87045020344130017658339344) (lf 1736721) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956091) (lf 14698504347) (lf 70927023743041))) (node (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 123157785346106) (lf 128104984289445) (lf 128104984289445)) (lf 56630687883331) (lf 129757943210148)) (node (node (lf 117110136348821) (lf 3391851) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688745) (lf 16913350762) (lf 62125695688745) (lf 62125695688745)) (lf 14027432139) (lf 139104127639757)) (node (node (lf 102815008776339) (lf 1187975) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703129) (lf 1761367) (lf 132506789224625)) (node (node (lf 2617548835) (lf 2064401) (lf 2617548835) (lf 2617548835)) (lf 140200686117039) (lf 139103322218653) (lf 1157564759124345056))) (node (node (node (lf 1679517) (lf 3440961) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 16913006656) (lf 129204227498147) (lf 129204227498147)) (lf 8486466154191170060422) (lf 1071984270166769830)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497320592) (lf 5302214727) (lf 62129856929871)) (node (node (lf 14832378013) (lf 14362001415) (lf 14832378013) (lf 14832378013)) (lf 12819325099) (lf 53332287348809) (lf 2072795)) (node (node (lf 125906229436579) (lf 131951596797976) (lf 125906229436579) (lf 125906229436579)) (lf 35738221944865) (lf 52232909938719) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 1736884) (lf 100616656707747) (lf 100616656707747)) (lf 1597507) (lf 9371954918370892693662)) (node (node (lf 139273) (lf 3178833) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 119861129461846) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 84626873552489231146975240) (lf 12214255621) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015777091751) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 14966579355) (lf 11274616849) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 1008925627905638552) (lf 1720445434923434078))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 31339370061833) (lf 123157516910646) (lf 31339370061833) (lf 31339370061833)) (lf 125908377215173) (lf 141302345441489)) (node (node (lf 1220629) (lf 3408225) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 16913268832) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 16040960235)) (node (node (lf 7969822190145161576584) (lf 1867909) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655833) (lf 8855446076609906966672) (lf 111225898279995991999184944)) (node (node (lf 106113677910169) (lf 14630469649) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148511) (lf 53332555816989) (lf 8657838145))) (node (node (node (lf 7379454313395251101828) (lf 3506487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 131953878499386) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 113812943986883) (lf 1892455)) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 17047715966) (lf 62126769446953) (lf 62126769446953)) (lf 14027432133) (lf 132507057823917)) (node (node (lf 981886983952629915) (lf 11275395112) (lf 981886983952629915) (lf 981886983952629915)) (lf 864792845495992472) (lf 12617996333166656798742) (lf 9445818464107209818288)) (node (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 9298167940976811278492) (lf 3162371))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 119860189937736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48933703852103) (lf 7584161895)) (node (node (lf 118209782161559) (lf 3408255) (lf 118209782161559) (lf 118209782161559)) (lf 101716973625493) (lf 100949364644900102929465414) (lf 62129856897071)) (node (node (lf 8117414157133615939732) (lf 15033171975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 48934106505241) (lf 2089147)) (node (node (lf 125906229502117) (lf 100066832859176) (lf 125906229502117) (lf 125906229502117)) (lf 96718788228421268288241696) (lf 69825364418591) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 1867956) (lf 127005875314855) (lf 127005875314855)) (lf 13624729795) (lf 53332287299617)) (node (node (lf 1187977) (lf 3408215) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 8560262142083443753096) (lf 1080992019110461640)) (node (node (lf 84628054252200188107194376) (lf 12885991488) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855785096552431766) (lf 101553901283135817486237712) (lf 9372026984762366017742)) (node (node (lf 8191210140627843104918) (lf 12214255633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 51133398212635) (lf 17114718399))) (node (node (node (lf 581639) (lf 3408169) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 131953610063926) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8412670172895966150788) (lf 9445746397716005126304)) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 16107995248) (lf 12819226795) (lf 12819226795)) (lf 1053962173263995074) (lf 62129722712141)) (node (node (lf 50031738740763) (lf 15704563818) (lf 50031738740763) (lf 50031738740763)) (lf 3825541145) (lf 121510599237781) (lf 141303419363565)) (node (node (lf 123705863938201) (lf 1867793) (lf 123705863938201) (lf 123705863938201)) (lf 69823216672815) (lf 123709890977949) (lf 141304359002305))) (node (node (node (lf 237573) (lf 3522875) (lf 237573) (lf 237573)) (node (lf 8560118009301034107016) (lf 14228652096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486189767) (lf 1612345848116068390)) (node (node (lf 47830836387863) (lf 3441009) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 15906480325) (lf 139104127590573)) (node (node (lf 4093911069) (lf 12214919222) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 119311441649815) (lf 1056857)) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (lf 9371810785588751548574) (lf 69825498701915) (lf 3227907))) (node (node (node (lf 9961593105864873607174) (lf 3227975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 131954818023496) (lf 7315234859) (lf 7315234859)) (lf 99135164195684672269221896) (lf 7047274537)) (node (node (lf 118209782210711) (lf 3539327) (lf 118209782210711) (lf 118209782210711)) (lf 101167217803412) (lf 16040730831) (lf 61030076833871)) (node (node (lf 4228128799) (lf 15435874311) (lf 4228128799) (lf 4228128799)) (lf 106115557187765) (lf 6510288921) (lf 1144052859522465978)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 123710025162959) (lf 3326221)))) (node (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 2064564) (lf 127005875364007) (lf 127005875364007)) (lf 112713432342723) (lf 106390194929469984315408416)) (node (node (lf 1204243) (lf 3539287) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 15302606938) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 1080992018976014504)) (node (node (lf 119307817394327) (lf 1736837) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552431766) (lf 132505178595529) (lf 9372026984762097385646)) (node (node (lf 53330676293663) (lf 12885426193) (lf 53330676293663) (lf 53330676293663)) (lf 1564735) (lf 1558297154224209946) (lf 8658083953))) (node (node (node (lf 1630343) (lf 3522857) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 109963645616186) (lf 92919941079177) (lf 92919941079177)) (lf 47834058006599) (lf 130307766132901)) (node (node (lf 117110136283283) (lf 3457383) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 139104396091627)) (node (node (lf 87421711769747) (lf 2064517) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719529) (lf 120960776315028) (lf 132507191877809)) (node (node (lf 8264866511433774596240) (lf 15704342545) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405471) (lf 123709890928845) (lf 141304224686305))) (node (node (node (lf 1286289) (lf 3309887) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 15302393920) (lf 58827831861283) (lf 58827831861283)) (lf 127008023044291) (lf 128108608413863)) (node (node (lf 47832447049751) (lf 3539313) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 5436465227) (lf 9298240007367613317292)) (node (node (lf 12684861595) (lf 13422362631) (lf 12684861595) (lf 12684861595)) (lf 1414164371881811994) (lf 118761685827734) (lf 729145)) (node (node (lf 99517145063587) (lf 119856968712216) (lf 99517145063587) (lf 99517145063587)) (lf 35738356228129) (lf 69825498701903) (lf 3449251))) (node (node (node (lf 1302663) (lf 3424585) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 14631469146) (lf 7315365933) (lf 7315365933)) (lf 114912455614661) (lf 62129453998121)) (node (node (lf 7896026205551422750854) (lf 1187845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930791) (lf 14966972615) (lf 69826438291535)) (node (node (lf 6375858207) (lf 16107044871) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 119311441764505) (lf 16980484317)) (node (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728433) (lf 140202833862815) (lf 3260687))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195157) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 12483723322) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595480224) (lf 140202699579551)) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 16107864176) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 132506789404873)) (node (node (lf 48929945346057) (lf 11275378728) (lf 48929945346057) (lf 48929945346057)) (lf 1396146674501730326) (lf 53331750412361) (lf 132507192058063)) (node (node (lf 14966595743) (lf 17046757502) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 123709622493337) (lf 141304224522429))) (node (node (node (lf 1122437) (lf 3277089) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 14228570166) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 123710025179297)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 15302656096) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 1630363545496281130)) (node (node (lf 7969714099905612644488) (lf 15033171973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362543159) (lf 132506252353737) (lf 62129722695761)) (node (node (lf 87046200935750735069642768) (lf 1736849) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956087) (lf 999920078253801626) (lf 70927023611969))) (node (node (node (lf 110512261243017) (lf 3408183) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 15302344762) (lf 128105521160357) (lf 128105521160357)) (lf 56630687948871) (lf 127558718357668)) (node (node (lf 6641530511650192507012) (lf 3441003) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 139653681234026) (lf 62126769446959) (lf 62126769446959)) (lf 13758980293) (lf 139104127639725)) (node (node (lf 120407194820755) (lf 10200743943) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 1540282755513507910) (lf 9445818464107210014928)) (node (node (lf 2885984291) (lf 2064529) (lf 2885984291) (lf 2885984291)) (lf 140200686117023) (lf 139103053717709) (lf 1157564759124345024))) (node (node (node (lf 1679533) (lf 3473729) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 139650862661696) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489772093574) (lf 127558852591782)) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497287824) (lf 6375989323) (lf 62129856929839)) (node (node (lf 12684861589) (lf 14362402902) (lf 12684861589) (lf 12684861589)) (lf 12819325083) (lf 6510288983) (lf 2072763)) (node (node (lf 99517413531813) (lf 16912678936) (lf 99517413531813) (lf 99517413531813)) (lf 35737953509409) (lf 69825364451407) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 14362771542) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 9371950412022486253726)) (node (node (lf 270353) (lf 3211601) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 123159664394326) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 84628054252200188107210772) (lf 12214902838) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015777091735) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 12819095703) (lf 11275477032) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 1008925627905540248) (lf 1720445434923434046))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 15302311990) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377247941) (lf 9445746397716005191888)) (node (node (lf 15944596496403) (lf 3440993) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819243183) (lf 139653010145376) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 15906726059)) (node (node (lf 7969822190145161560200) (lf 15435874309) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953443865) (lf 8855446076609906933904) (lf 111225898279995991998988336)) (node (node (lf 123705863954585) (lf 14630920282) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705591) (lf 1567305453124812828) (lf 70926084087873))) (node (node (node (lf 237585) (lf 3522871) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 16912957498) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118210990497987) (lf 61029942616103)) (node (node (lf 30238247673875) (lf 3285391) (lf 30238247673875) (lf 30238247673875)) (lf 91882494582086001678942224) (lf 14832771277) (lf 139104396091597)) (node (node (lf 1286173) (lf 1474567) (lf 1286173) (lf 1286173)) (lf 833265998702641304) (lf 1540282755446259734) (lf 9445818464106941382832)) (node (node (lf 11476967587) (lf 12080840728) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 1826911) (lf 3187075))) (node (node (node (lf 647185) (lf 3178821) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 123158724870216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 57729796874311) (lf 62129454243913)) (node (node (lf 100615985488019) (lf 3441023) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 14027448523) (lf 69826572574799)) (node (node (lf 1302559) (lf 15033491552) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 5973401625) (lf 1925339)) (node (node (lf 6641602578041397330052) (lf 105564391079976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96718788228421268019740704) (lf 123710025195735) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3473689) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 15436513382) (lf 100617059360931) (lf 100617059360931)) (lf 111063963566275) (lf 106390194929471084095537232)) (node (node (lf 1319057) (lf 3424599) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 16913186902) (lf 3288719403) (lf 3288719403)) (lf 1663051) (lf 1080992019110461608)) (node (node (lf 88520954929301) (lf 13422362629) (lf 88520954929301) (lf 88520954929301)) (lf 104465954168998) (lf 101553901350691461298487312) (lf 9372026984762366017710)) (node (node (lf 1318945) (lf 12215001142) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 52232909840411) (lf 17114587327))) (node (node (node (lf 1122439) (lf 3424553) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 16912924726) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1630279) (lf 9445746397715736690848)) (node (node (lf 117108257235091) (lf 3359079) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 2064612) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 62129722712109)) (node (node (lf 50031738707987) (lf 16107044869) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719541) (lf 119311307415701) (lf 132507192107217)) (node (node (lf 123708011454621) (lf 1867921) (lf 123708011454621) (lf 123708011454621)) (lf 69823216672799) (lf 121510733455565) (lf 141304358904033))) (node (node (node (lf 368645) (lf 3277117) (lf 368645) (lf 368645)) (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (lf 127008023060679) (lf 1612349146650951718)) (node (node (lf 47832447000599) (lf 3457393) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 6241394717) (lf 12482723847) (lf 6241394717) (lf 6241394717)) (lf 34638710399003) (lf 122609976533143) (lf 1056825)) (node (node (lf 24741763391523) (lf 109961363914776) (lf 24741763391523) (lf 24741763391523)) (lf 9371810785588751483038) (lf 53332690034719) (lf 3252619))) (node (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 16913072200) (lf 3288703013) (lf 3288703013)) (lf 99135754527523827993837576) (lf 57731273269289)) (node (node (lf 6715326495144419672198) (lf 57349) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 13893198023) (lf 61030076833839)) (node (node (lf 2080595991) (lf 15436144742) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 5973286937) (lf 17249050861)) (node (node (lf 30239321546787) (lf 119858042454056) (lf 30239321546787) (lf 30239321546787)) (lf 106115691389105) (lf 140202833862871) (lf 3162383)))) (node (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 17047126142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111478853827) (lf 123710025212121)) (node (node (lf 1812111379) (lf 3359067) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 119309428007063) (lf 14362001413) (lf 119309428007063) (lf 119309428007063)) (lf 104465886920854) (lf 132506252353743) (lf 9372022478413690945710)) (node (node (lf 53328528777241) (lf 12886089792) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244535) (lf 14967087323) (lf 8658083937))) (node (node (node (lf 1122313) (lf 3440943) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 14228602938) (lf 128104447402149) (lf 128104447402149)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3506535) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 16913317990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315529805) (lf 139104127639781)) (node (node (lf 120407194837147) (lf 17046683653) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 118761551593620) (lf 141303419347153)) (node (node (lf 8265006124671624773776) (lf 15704662122) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372719) (lf 139103322218709) (lf 141304224686273))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 126456722931776) (lf 96218878664867) (lf 96218878664867)) (lf 127008023109831) (lf 131407143297191)) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607913) (lf 5436465223) (lf 1957999)) (node (node (lf 14832345243) (lf 13422878792) (lf 14832345243) (lf 14832345243)) (lf 1414163272302936090) (lf 999917878962077846) (lf 70375724220472)) (node (node (lf 125905424130211) (lf 123155503644696) (lf 125905424130211) (lf 125905424130211)) (lf 35738356162593) (lf 69825498701855) (lf 3482023))) (node (node (node (lf 1433735) (lf 3457353) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 15034122336) (lf 11879686315) (lf 11879686315)) (lf 119310502125765) (lf 7047028777)) (node (node (lf 1253401) (lf 1187973) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 16040714439) (lf 69826438291503)) (node (node (lf 86441664369572614550798358) (lf 16107233392) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665309) (lf 123709622509769) (lf 16980484285)) (node (node (lf 56628540153895) (lf 131952670539816) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728417) (lf 122610245099727) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244c486819716ce24ec0cb89090f8223f447c83bf0782022400e838b066e102c178831b050e073411c81f105c60884364851f0d022c3c3a34b679276244c48687c112122d961c5833708092d8616f8408965b000c06b890d020604040d1892711fa0074495891b121224ec59685bf16c224dc3de86c90f120e441c98069085e15045b1c2ef0c912d865ad8b5f968e24125aec42f00d12d6e33d875e96b31f7c41c4b578ec224ea5a9c4230a75000e001839d019a246c484893b16a6244c3b0893f0ece24441d78b4b12192d5636a806896a7247c06681a30272249c5a4893e967f073c135413982ee015400088f7074a0e9c09c80e1103e23944054073853a08ba001c91f0006040c0808177019a015447d800111ee01cc48680e11012202c3e787d3104a207c09d8b47123624ec4828b3f0fca1d84474893f169a06a45a8c79f169f17543c84b4d83461e8449387910af2173c2ad4b4b866e0c625a4c5790bee156a5a3c8fd003a24ac48d890912760ce40f582f107220e4c034842f0da61922039c073120a2cfc5a1c7e5108a0c0a59fc023003e20cc11986750cfe2c864978b21122d2cf63018560905f1e8449f420783d60bc2039c8fd003a0c0c42487dd11de01cc3358207122624ac48d8909127607ac1a1838b0c8a0be436986d5018a01a240ec2df0815081e0d18927103a24fc3d087910b9e081a40ec5f7040f246c102c5790ab501ce3af8909125624ec0f58b2d12260e2c002c34305e1000e06680050006035c486890503ea2cfa001c005120a07d40668b43040a247c002810302ee033417d83010cd624140fa80ff167a2d1c0cb81a3124e0f6c497866b03ea04c447e88f900b2015447d8025003e000c00088f70cce198c21b845708be1b7c48b8679126e1c243828089127e17e43d081950f1e0f4c47483550fca04e443c881d103e11d43e787d3111a20bc28b8073040d2cf633581f501fe19cc4958917167a2d1e4188912968b0e340344205800a24140fa80cd040a2d0e4868b3f92122cce19c831a840b0014081810102ee03341024b258f421d7a102c905123e03fc10281a3124e2c940fa8b3312562cfc47c891b127615e42df855b0aba17d42318b41884e14ea59fc91f12562cf60d18927167715fc48d893b167310b42df853a9667198c3af87a10f5624fc3828936964b24ac34789370f561d7a126c34303d6093258fc79d0ebd2bde47588e8840b244c48281f5040a20c647e88f9003a1bac495891b12122cd402546eb925624240f5834304a10816482805511f623dc3758831125e081403a87f70f9e20940d48b2512551bae418892f1666245c495843f163e1a3c43c89370fca1bac57b4b258d1e2c9259bc92b12362cd60f5842d0c8d2cce348892a964b24dc440c7a90ebd20c6342892a800b0334002888101ae243433581f5032e23f447c867b0cea19fc49b892f122e199c33184550e12022418f83c11226068c49385271276246c3de85bf0b0a18e2104c8fb000623dc03a82090ff6237c4184881800a07d448f85d38cea2c944974005800a035c48681f50206040406685d2800b040c08080cd000a2202598c917165f115c1f44881921a07d42e9c75f121224ec18d8b2d066e244a02bc42d0929001606681770202040c0fd81ff000a015c2e942298fc2220202bc1fb020604040bb805500021d7c48480570f9e24ec40e813b04521d8c4994b2d8f422cae3b0893e9653225c47088ee964b19ac33f891710eb115c3334005923e24bc47d80250046007c00288f7046e20ec3f088811642245c58f847700ea112c3fd88df10e92c8622b83e91235174e47d88f70ba5184e19b8b248ba701d459087f687d315ec2ae422989b6035c48f81ff045207d40818101032e033447e849b0ebe1e6c1f489131652245c58f88790fca227c495891b12760e2c2e985990b52184c3c489270d921b4c2bc852b0c71174e2e785d30ab615e44934b29923e24bc22b892b0d06199a593c7050e9d2c7e012801f163d2c961c5840a96431f3c5904b23871624ea590c75f00af2104412805700aa23ec1f481a90f520b4258fc47709be11ea58ec8eb116d2c6e05e853c963310bc29b82f707122c5e1c38068962b191c32284d50d9a01a2589c6470c8a13542184b0d89fe2c32588c71309fe0222587c2bd0e0e0222461c8eb11852c3615e8088961722dc475883281b7037406d820296130c0c3298b07909622f646c88bc960b035c1824b0383fe0c0a580c5830ab92bfe3fc87ed80b61f4c3f64afd8dc2194a3e6c7cd000d2bee003805b0f9a238c3f54af991d6211257bc8b70ca11b1e36386c500d12bd61d7878e95e7115c2ac420384060814578c00700ea1f4447287f895df1fe403a4aed81da1572574c2150ccd2b96061853e95ab2bb45318a2315ca2b54195832d064227bc4ea8a5d15d22952576caed146a2af4193875f0cd62b4c339864314ea10b456f4aed95ca2bae190832706620ccc50289ed13a228bc5138ae983d62b9e06182f495cb1d7c3358ad30cda19e43218a83085a29ca571c1eb0c8d2b7650b866d14352b6656b8ad915ba07ac5118ae1866227b256fca830cda2a1a56ecad906560c9c0f589ee95b72b6c547857114d52b6e2b3856b14dd2b6619082f115af281456ac32714112b4e558866d15692b465488567154d2b3e53d856714fd) (ReplayFast.packedGroup 6 0x246c484893b16960cdc1c5839d077e0f0418d82f305e2022406280bd039a07b45b6801b00d2249c21286d30b8e128c28c84d8800311d406b890d01aa2dbc0008b471276241437587a10046008400f87650ec61d9c49189331222178c1d2879111d223b43f287db102220cc42888a1022a1d7c1b0835d0b3a19d412d83e509360824117480b8cda1f76220865088eb247c06688fd11f200744848475121a1f744898b4b066e0efc1e080891256246c49d838b05e60bc406280bd03da079400d806908b210945b447dd88ea243448f8b6f019a0ccc5a3891b120a1f743af8b57105d1f7633a867f10150a9627082a488eb24245b780cd11fa00743ee8475122624ac48d893b0716207436a86d300d21724062853d0a82190458c481d91fa00743c485c70b9201a40f686490a720bda406c34316c1193e1a1881c88eb247c49d8b2b1236009400f83a70c9e065c0d18b4d124e23a459d85790b7e1f9448b855d0c7221e423a464f8f420cb4327875e88eb10dc28284748fbb247c5b780cd0f361f74489893b0f7e203449b481f8cda1d7a406c32d0ebe19b433c8b2090172cc449747f986ea0bc23eec79b065a247c5b7893b0fba068c49387bd167624dc48b87df8cf21d7a3eec79b065a2dbc3af864f165a24fa327c66b003e008408a88110fca23a41d38b430f1e07d432786df0cc624ba3ecc0750fb220023ebc5110c351f4e45b88eb10f11c96208846282ef1bf43c6413b8d9601a202cc7e31079000e47088368003000c0bb80cd00b2035c486856f000204ec084c335066624144848913064204222e9cb4b121104ee00f8021022a205c3ef8839073a2d1c482813b03ea0c7a09dc023003e08cc335867f0cf6245c49b892b1276246c3648103885a190a000c001122604ec08144db8d9e1d4218ac6cb0ea1040e00089130206008400f8115102e1f7c41c8315120a242419b88fd11f2008c00f8b4b06360efc1e183c103ea24fc0448233045e2db433586750cf60b04493892f126e147c587874e862b242419e8108853b1b3c5c04103820604ee1908335120a0424484413987862d2a084cb2305e207ac49541038f36008400f811510221f944748b57127e24ec3c887c102050006010801f0666045440888150fca1f74474886509b61e6c3af8001127624fc3d88937168e19ec48241038bb2249a070c3bb063101ce10a8662800300041f740558bb21e42000c05511f6000447b87910f1e17ac2f1829d0ff101660018177019a015400088f7123e042417d80e11012202c40687cf0fa61f5c446881f0ff604ec5b7810300b20e7406689091696244c5ab8139127d016618a80ff0042007c08a8811102a205c3f287dd0fbe23a4432883910fe242426d891316960f0c49f80730f3e1e7402c44db8e4a1baa02cc92711fa23e402c88fb004a007c5a583bf0782022426d85f50a2e158421b845308ea245a039c8fb0046007c47b878f0f22174c5a385e703ea241403980748e4b1c9449d410396de01540bb800111ee042417d80e110161f4c40f813b000603343cd8103073a2d6c190831896b70e7448f80cd12122d2c18c89130ebe0ce409c866b120a24fc33a867f16b624bc48b89370e0a20c622b86608207040c18ac33516bd040e010801f022a204440a87e50fba23a4432810312261bac3cd87910baa2dea081c79b07de24ec4848315020624fa18ac79b062a1e3a271caf711550c0615c80888213247c48683011226042437583af12221d9c49d42a589c61e32084c00302ee03fc010801f16f2042417f8b6f022a20443f288e9054a1bae5ab893e8ba723f447c801d0ebe174c335883100910a96152892703ea23f447c801d16ce012c2e9879d127624dc495891b12121b242df838b0f11174e3af866b0ba61bac48242a58f3e0a925b3cb770f3e2d9a5bfc5ef0ab52dde1528b67924e2cee59d892a8213000c5bf80cd02122d9c2b1875516ed2e06368806896fb2be44194b79800605dc010801f0f362e0417f8b7d022a20443f288e916f2249c152893f0f6a24ea152c05511f6000447b87910f1e17742ea82a50ff12e060018b7d16fd206645a881896ff0cb45a1c021003e04545a1881096fb15d45bdc92716f31f0449d4b778ab6173c3c88b7591de1f74424830296cf2d9c49f46578de6195a5b9c4290a752dc642288eb10c10c061808b6f8ac615d42bb891b124e245c49d85bf0a7610b44954b678aea246c5a489268603243419280030042007c08a88110fca2114180893b0ec224fc59bc3a706050c5614e8314965b1e6c3d889370ebe2d6c3358679120a245c59b8908860305dc180893b102a1f7443288110fca23a459687610e4a24fa3fcc07502761fe4472881e8e4b1e841f7878f0ebe0b0436f866b0e4a24dc49586c90e912cb63cd83ef05320c5449f810312110c563cd805511f6000447b87910f1e13ac03a87f90fa6207c09d85d5124e1ef449b87250ebd040e3cd87b1126e1d7c166866b0cf2241459b891680070334081800301ae2cb4489890d032e23f447c8b67124e0c541ce83c3077e0f0449f808916db176447e88f9003a1e7c3c888ef0fba225c2a3892b1236242449d843707160cdc17982f1017a03140f681e5003601a45b5c42716d3128c20b43159226243449d88fd12120e2c19b8b6508020bc418a87bf055a0a1c11c82e296cf)) (q (ReplayFast.packedGroup 6 0x10dc2a348bb8f52026c04a85d50f1a23bc47488e111d622ec4558baf134610b424684370ca11c7646c88d68117022c03c807b0e3a1afc3b0871a8e3b022c4e186df135e1c744dd87611396269c3ce85a90b7e26cc2ea878d11d223ac4558baf1346250e34181028e3b01ec04580790c9a1d8438e4801975e2ecc2a3470383d6264a045c6df054e26bc300809b012e017403085a90d922e8c34f87030e02272c4dd84a11366172c0458571134612de346810289431ef431b408b8baa250c04c809501161e7c3c688ef11da23a447088e711d622ec45088ab0c2e18645e3875f0642194c32885990b3607d426f840f096e05c4250888710be200403a81fd131e1a3c1294bc78cd619cc3218ba9885a268a5d1c6c90dbe0a9c4d7809b0132025c04a805d00c216a45d186810e0a190c3a889cb0f361efc3de899f1366172c2ea842d0a721e344d188e90ae223ac45586190346262c09783210ebe19fc4c7834713252e8e03c807b0ec21c7a5c7c4370ab12d3e2bc89a6966307ac3428646964f0e943c7489797521922449c6e9088211d43c647fb81ae0c945c083a708df2e2c18242a788de0a9a3c3c7fb00e91e0e220854a8e471a04321446f938e0f762df89a6854f158c4d78097012a017403089b30b9617345a782a707ba04942c48321134611bc4e58b270ebe1eb44c98345133d11be2be89ab0b12268c2b1879f08de1f7c4e1446f8f3e16a42b185d108de1e3436f8ba30c2719ac3af446f91de23a447088eb112e22ac2a3875f08de185a1eec3dd0ec2272a1eec98b0a6626cc2b185a90baa1e7c1ee857b1346264c39188b3116a23cc30947238132025c5d786191386068c4cf87bf0716102c32783210fca263a309c79f0baa1e3436f861313862ddc3b189be8c272e8c335875f066a26dc347898e87bb26cc3cf85d51316158c4d5858f0c26238445788ef07b9184e04d8095112e151c21b848f0cd61d7c19a89b70d22263a1eec5d50f3e18640d1899f0c2e01541ce878d0132025c3c18993132e0e2c19684070ebe1efc39189c2854f03343b089cb0c2617542b18943011616a407f857d0b1226ac4d1879f0a922254449889b11ce23ac45a88a1115623cc2cd8baf0c32185c02a878d138605440b882a50dbe0a9c5d180750cd61ff43af88cf07ba209c0d246138ec2272c2ea80cd0ac601dc4a285a91316184c4d580fb0a92224c44d88eb116a22ac47987838132025c3cf80550c320e740d18993133e0e2c19b84008c27272c29985630b5215ec4d186130f0e1e0c5c7899f1662264a5c7c79f0132025c3df89c30cf22ebc45988b511e61d7c3c88321073a1002598cba7166219ac33f89b70c9607ac4c746139396262c2d489930c261d9c3c08b8f05e60bdc5e383508c271e7c309899f0346266c271861897931b243a647cf866a1f3c4c74b278cd619cc33c89bb164e270a5e3c1eb136d2f16204899e978722d44594bc1891a268a5dfc5b9134d2ef617982f703d60d425ddc1a317022e265d9861897070c9c1998b89132e262c07280c317052ece08488aa8c03271c30089a700f601dc2dc85bf0c1118063008bb3138d2ee63958bb791d223ac4684bb5818604ba5d9c9a700f601dc2dc85bf0c152ec63708650975f1ea428885710c2d2de621b8b788fc31f844594bad8aea1d7a300c60100ba01842fb87610b992eae05e82f6975307ac34d4ba7812e025419083270666265c4c580ed0afa04b25d2c571116d21fe076887e86970d2c06183509747026c04c874f0f061d2a5d0c1a30c312e7e0ff8652973b144430b4b9b8f4a0e9c5ba85d2973323bc424c8e110912e5e4778b9591c222ea5c9c097012a2e46076833f02592e3e04c809700f201dc30983d9080d2e36076812c8c27026404b86128fc32d5c3f088da9717226c45a884c9713025c04a832106662e1e096898a970b0b3411a4b83812e025403b894501f203f419d812e9703035c2a44b7b859a1cb25bcc6df0ca12dde371878c8dd71e9c3754b6f8336186a3e7c099012a0c8419687ce96db086c3344b678436199a5a7c06100ba14d42e5499b8ece1d944cd89af10d70e945a747e38fc621aa5afc6f30ca12d6e288872a96af1ebc2888732969b1bcc3294b47866e102a5a2c3350ebd2d0e36f8652967716a420c854096631eb43af4845908a23ac40847d191ca1f4257fcaff00e92cb6190875e88e71f4c2394b2b8de60e9c3c74b27813602643d88b268fd71fac02d47cf84a608544cb47cd8f9e1f32591c4410a8d2c861e184089603096412e859b0b3204cc09b849d09322bea442c0ed16010e664718884872f0e640318396862b149418a4b0f871e2d12585c4d1099a190a49fc7090432198a49bc33d062d20be22f882e8db7135c03485c50db504fe09f85a69247134c21849178e121d3a488c9c30f46272a486c183031e101a482c38b05e523f622a866091f7173c3c848f98cfe22de198875e90ff15f42ae485b8bea18ba41ec6870cc5082e10582509073083418d483791b221fa417c7070cc120762b1875e8fcb19fc3af47db875e0152375c5d90ba70e9c3c845198bb2015423acb290a8d0f964708896845f2c2c119410991d6224a000c1090001082603a83b90ffa233c42d401d83d61a3c322400188ea035c4868b6f019a0004489801d127e0f0c2e9401d922623f447c801d1256) (ReplayFast.packedGroup 6 0x308e1d983b115fd2bee09b8afa9843144423c4c1f8126023c30d4c1d954e2a442e88a9c935f26bc009800f0022022260dc84f06052fc60d287d5104d2f6e50885d1141d2dc6504833113d52c7e4f5832b140927b62f18a8e92b717542ec8a8c929b256c4a6450f8c0a181c009450b8a1e142c57f49df818a0e24179499b81ae15324c3c98713da0cd44e84987865a0cac4e64983866a010411b497f827601a4217864892f70adc15d81d292ef086433449738d0e19824b7c4fd09f2105a4b5c03d007215724b3c4f30a5d258e27e846892bf0e941d78a2292b71e444a48bf092ab252451a8b771465254637086a4929b28ec2e98a2092930ebc3c849458a22010423c493d805600a417a493597160c1a498c9310ae215dc4ef493194de15d44eb492988521232026c09500992496553857513c1246648c8a8f0ade277a490c53f02d214ea48ec0f3063124662b3857513b52456450856711bd243e5098567141d241e01e803b0cd1240e17a82f3051a07c247fc39f06460faa475c1a3065e0fc2473c39f064607fc1818b7107d523963d3899a91c719b458f401b9272006a46fc92111c9233e48e88e2916b245446f48a9921e233a452c93d1169228649488a8913f2504452489b926a2282445c919113d2226485889a90db240c445485f9262222242ac92d10d92146483885e8113249442a403791fe2142013c027006d0136013804c8093009c024404b804e012a022c08d0089010e0468042808b00bc0224043805e010a009c013011100460088088801f003c044401b92fe006a472c9670035238e4b1801a91bf256c00d48cf92aa006a45ac983003522a64b7801a914b261c00d48a192f6006a44fc95f0035226e4a8801a9117252400d488992ee006a436c9730035217e4a6801a90ab25ac00d4851928a006a03fc07f003501f603e801a807b00f400d403b8076006a01bc03700350206040801a807300e400d405b90be016a03ac8a900e91fc646787f08fab233c3ea400791be001a416c8df1059201e47288069013238c40441cb91ce072a051c8e7014520fe47388a09053239c42847f591d61fd2411c8eb113d05fe436817e904321b442a481b90da206a276c8b509d9201645a88a4900722d444d44ed911613b23ffc88909d90aa641f82a8839720a40e5417f904605fa3fec82102fd028e40280a28feb200c05140758ffe01d23f8c7fd00e9016e3fa805a8fdf1fbc02d47d58fe2016a003c7d5000d2c660168b1881b700c406d42038066080a5c1cba717052cae3d08b2a96231b84405444b867e2f6a168c03d16210b3e04882d083b3024416741a5811e06920d4c08f0351069e04781a68163008405840238046076206fc03101bd112601a844a883700d42244025804a106a289c0930a25011600f80448087007c02145178126145a28ac0930a291fe61a187f897b3026c5ec4725807a1c92491c02d124514be04d852e88d300f42344461807a1182232c03d08c9119e01e846688c700f4231404d806e0132298c09b0a6114a604d85288a5b026c296452b813614aa063c029018d032601480c885c7026417142e181320b82173c09905cd06ee04b81ba8383025c0e04049806e0122025c037009506f604b81bc961b00f458640f7807203da07cc03901f103ee01c80fa844700ec111421f8076087a07ec03901f910c60168430819700a406542e581320b920dfc097037d089601d8224844300ec1104435805a10d2219c02d086507ce01581f283e300ac0f841ef805607ba209c4c7082530662b78b80982f06cc2054c158e9213d43a848d98822199a464c8d91191304e023812e98231b245444c0f95ee2dda462c8e7118930362108416981710ac3254c098a4a18d23fbc7f700e9301e2fd87988bbf177c3c847f380b622a43f94c058bc6151a601c2c104a91f463e8800690e3237c4384c01808e04925ffcbb70e592ff6379878c895b12b420b4bfb8f86149c3a747f983d61fe25fcc42b0c8504ee366813a97ef085418b4bf5875e0d725f9caf50f1e2fc61d28a2297df086c18f446f80ca018c36b43d581ae11bc5f443d387aa020c1e94bed8bda1e425f5cbb915e92fa606b856d0a952f9e5e4878e97cb17242e3806897c7170c2e2806897c30194033839497bf064c1eb4bdd85ea0bc40b380c897b70f04074831896272c4c016864697b313442944bd786462f561cf830297a7077c322430180760c025e8c28907292f3e0c785608fef238c3fb4413882612c2407c07501be1ff4467880e9783026c04a843708822f02470c23b0ccd2056470881497932f24478487d91c221f25e6c57b15e52f2e2d889a6909f21b44274bc9917a19425e3c5b9138d2f160f58648977f271c5df805d80ba26da093c539024d2e8e2a38651173b22f444c48678e3a219a474c565173922ee5cb878c80bb01744e348b393460a9e2bb875e811719ac33c8057134501763bc808b054e26bc300809b012e017403085a90c6e26cc2e588e913861ea445d8057134619e428888b30ec2263c4e585d517461c0c3224ba38d661afc4df86e317722dda02bc09b012a015a474c09b01322f2245dc66b117626ec34186851346263c459c09b012e18dc4d985710f5202643b089cb0baa2ebc45988b511e61d7c3c8832106620e745e248bb8136025c31b89b30ec2272c37488ba91af))) (q (q (ReplayFast.packedGroup 6 0x25fe004897e80ff002403f407d801201f201cc0090071020600480808077002401d496b801225aa01ec0090079241e004890697cb00245f2413b801204ea5f1c00917c52f760048bdc8db7002436d429d80120a72587c009161d2c560048b1480d3002403446c780121b1a450c4d50865226e2f1878c90a30a241724089801200ec01c8851063633e43da87c10f36349404488a885ff0cac3af40898012227c450801b00fa00ec01c803d00fe02043b287630112182c44d871b0baa15843348b7711be245442f866d11c623bc1f28b9500520bfc5a6485199f21f04450879b1a4a006c1908343068a21444368bad8cf62eb267cc0091a4a006c1c5807f0102347467c832106860d14171886d00c60a2c14387630f121d8417b889f0e36032448385bf10be22842ba88e299f334741c58cf9001200dc17882871a5533e60048d1d1a4a0e2c03f8cf905c60bc40f588549a3b002401d80391a460c6c0048d1d00fa01fc6974d278186233a691c0091a3a01f403f83371a5d0fe61c583f91a4d3476692801b0716100c203832106860d14428886d0cf6348c0db8d1d175a2282691c009071601f401b81bd1a4634d43c44d2580120e2c03e807f0f7e34946948345066e34c403186d10f1234bc20381bd1a6b16fc4674d318012349419b83431a521efc1c5807d00fe00dc6988789053a1b243b0876703e20f6417b8d3382c2101a698c009006e34aa697c7610ece0f62696c165037934a63df838b05ba34a436488549a53002401b8d2c9a4b002401b87bf071601f401d803900fe349416f82dd1a5234b63c48d2b97ca233a694c6c903e20bc2692c7bf07161d9c69284029a4f05841794d258ec20c6c1ec4d2396aa2152690c51117d5347e2ec86169a3b1e74485889e925b152c2748548821f035c0874009801224b268ac5e316ed2506344807282ff04d41d1817e927303d418f402d8bc61522015c5e30f2100a62e88548801b1104678400b842a2fdc12582af05c90026006800b00122294014802d0056250468a893892831e743b089409a3706ec31b4d09857208822efc2bb044100a62ef8d09005a00a4006800b00121d7c2b1853f119d34660d886309a2f0ce417a4d158d921922689c2cd0a221cc2688c6890cc5306e0ff8c1a8bd717ac21e85469a1f1b8c3c74d0d8ba23062434c81910d1342e0888845060d1be637c87f69a1300b4015866b0c8d0ede1db80d30609341e3ea885687e70bd41f982f6927b213c18340dd81ba1522485c7611149177e190893d12150ece1d985de91d317444744d0587de05541f54d03845221a2680c66119ff199c384821e99fb0b3447f4cfb88822ec2657c491195e125267cc3910f120a3c1784cf78f5e23a267ac5790a7933ce36186c100d133c62a58cef973a19521efc1ff01ae110433b804117d2226444e8b591036213c11a811307be0c22676c391072601a2675c41108d133a60f5864499cf0b3433d873099cb061c0dd4ce383d61b0c36082f105ea059c0344ce19366004400788a085470c141518306887310e42a54b5d8a7a14fc0b58b5c962f277c58b4cdf808e124266ec63d0c7e136266dc4291969336600880130071216e28f885a8e4710bc3914cd78126023423d89a099ab178c5484cd38a4a18e2668c0a5018d333e280871e999b1b2454e4ccb8b7e16c45514cc9890210442194cc78c6618e4279852a998b17e42fa8c609987024c048873087630ec4378c6f10f1d2d563698b54997f058431c4601997e025c04d86010c7133062df853c972306e42c08b90997f025c04d8636997b144c02d8890997715fc59c4cb98b0a2bce2d88c8090e315fc5794807804a21c43f740b1900e02c2648c3a5192132de2168cb58af614ea64fc57d0a792f2614d82348dfb16e429e41a7993e069a0bbc6fd087e2f240bb4cb3885a14fa285c0930a15208e41188aa99630e943c84caf89e214b2656c4f7096132ae35d8642995310dc43f4ca78d021b243224ca58b5a32920abc5650a2223a40ab861a8a1b143435a872a994b04cc2cd4ca3808211da650c18d015506960d28c9f8fe2209a64ec21d0cd1326e10b8316993320a44314c21806a00bc610895c992f294c3df8a74984b1bc46124c9587660ec45774c938cd619fc50a8103141532460d183ec9113264c007801300222222647c567153132360208112991700444284c8990520d72643c2dd0ea10086283861a803f008400f800102213216216864a99072684640c42d0a750286050854898ff19cc4fe42a58bba0a9263eca1b0dd2285a63dca190dc6286a63cc687106131de0e8826898eb065c2054c7394ce0e7c51c4c7181da31b2637cc6b043615842ff8c6098db160c22b855c98d7086c22f8c6098d302340488236854b0a9430b4c67956a1b8c5594c658e5a1cac162850a98c7061c2034c618026003c01d4c5f808208d262ec6c30c91316e020847a98b31a043224c5798a20d7262ac7010cc1314e3718af498a3208447a4c4f906e205a626c5110dc61caa625c9b912ea2bfa624c67f14e1311e2be8c4581da156a621c1fd03f22bc2620c57d0a7530fe3238643051e07ba61ecb0b0a5130ee16683ea987303b418c4c3783fe2d3261acbc30c2d30ce594878c98631f8c47a4c2f88822e8a616c3af060930ae27f846098531a0450b4c27884e105a612c2c50e61) (ReplayFast.packedGroup 6 0x2446674888888e7022c4d987af116d026e33c808b136615c402e899f0f5e144404d8419122219e42394911974e26aa377c05f00c233ac36c87610ddd11ce588844108e51bbe4e1867919d626fc359808b1366144402e899f122226ac3778bb880bb271c3b089b71326026c02f806100ba19046ad8ceb13861b6433c838b17720c84178405d9396022c4d9879f136e264c2b889c7134e0e2c02e87890f7e270c33c8bbf0ebe263c19082069773022c4d985711ab6220644089c2813735cc4d5809b136e190c6ad89c30cf230ba488c9c3011626cc4e58911177135ce04589b3136e026c3218d5b1386144467589bf0d661ea433c8d7313962ee63718bb91add35ce02f8061136e33ee3218d5b19d61d8436c41058f522efa04dc09b0cd626dc08286850d02270c4c7807900ee01ec444808b136626ac2b28cfa9adf17645bb4cfb811626cc3d489c7177f1d7c1908331066a269c4cf898b0e070e2c6924105813626ac335846b136e26ec5df89c30d361c0c0828b1d19f626fc3248ceb99d626da082c08b13661ea428889ab0882159404c809510f21d7c23c8321134e092c4c981f515ce33c4082898a8e072efc235869b0e0626da5dfc09b135619ac4db868f131e2efc4cb832b1add2efe335809b135626ec04589b30aca11044db868f1ab62efc6b7cd6f13961d844e34d6f811626cc2b28d72977f263c4d589b700f20c841988993133e19240f28221011626cc18b831b073a0f0c06689cb0f3e17642a68b2900a9026e4db8d6f13861a3c340898f1ab6026c19083350656264c4c5899701da2d0c32481cd1aa1026e6b789c31ab626dc34089bb0d1e263c3358079132619240f2822101362efc6ba8541134d35d606189a6968703b419d831a813726dc6ad864903aa022c4d985711316010404d81ff1aea265a04dcd5b013602641198833163a1d7c3cd8b430e9935d604589b30ae235d44cf87ad174d35d604589b30ae20cdc18b83c3139635ce3cf875e9ae300540634d5b9ab626da5eecbdd170e00546a84d6f8cd630be03c807700f6222404589b30f5215c45d3899f0ebe0c845df89b7134e14ec2be898b066a263c0f58c2f05e12e9e3af86ef974e269a2eec5dd0dde354a626c67d189935b60618d6b868e0bd26b4c1eb0009359e49e88c09a0f159c01443719a0e0dc26b2c563177e35644d34d6381860bda6b0c20d062d357e1a385890186304a6aec333054d30be1c589c697970f0c49b483d8e0a20f25e3c30716fb2df41194bc1802e031a3f4c0f3015500862ee8020808b1fa40224ba9839a07c25a7c7c90e992c5e3d385d50ba5266e2ec8569160a2e2c4cd4ae98b0e2ed2045c08b138d1ece33d898e86130c9c18442c7858e2c5a2f6c0d50bda1522275c33d17ed13860f282f687bb1384275872a81170f743cd87b30f7a022a459c3a7160918063428ae887bb1d841ee809b012e18d4300807700f61d945a7860e8117272c4db87c1133e270c045898b11660c84198898f132607ac3bd82f0916722cc4d580570ac6162c3af8679134522ce2c089a71326030c660408b8f82267c1998bc113562ea44d3808b197622ca5e0c7c1133e015c2b783330ebe269c33c858513452ea62bf89a30cf20a9a5c3c2f5014a2f725c1c0b502492cfe13d83ea95e70c7c121831880bb16e402e47cf8ad630ba02bcaf313761f3c2b589a7134626dc34180568f9f2bcc4dd8b3f0f9e03345c1866b136e1a144c7875f012e02545c34b838f9e03345d489a315e626ec59f8b830ebe271c33c867f136e264c4e1898f0d9233a25c1c097012a2e0a3e7c9a7178e2f2c5e085491752268c59f809b01320f9447787cf0cf226dc4e1878d0dbe1d2c6adc6c9138d1f3e57989bb167e025c04a875f06421f3c4c98bb513152f2e5e589a7178e14ea675c6bf138d2f2e4d389b70c7e2bcc4dd8685131e19ac59f875f06420cd44c98ae713152f1e5e3805c97532ea44db4b8786420cd45c34bc18136025c2e785d90c6226ca5d4caf313761a0c02b89a697070c8409687cf13152bce3c585450136025c03b807b1706159c2b589a71366268c4db8af30c1e01743184b83979615146758b3f0132025c3af89b70642269c4e389931706267c1c5840b0f7e270c3748ba308822ea45e04bcb8136025c03c807700f6173c2f185d9135e26cc5e5863099d7193404d809500f619ac3398ceb13453566061853c99d7124c6758494967f1e6c3cf860113650aae1dd833700c6355c0ad816106d210043b882ab167e0bc26abc33705e5355616f87489aa71e743c64d518636342418c4d4f82d2248c6a6c017019132661cf88ff19320d6a378c2f505e2059c3784d4b85e235261be837f00d1351e17a82f10c8a191c0b384d50de30a44034429b85361bc2402c80511e535162b68c2e9a87135c0b5806882b3169c3b9818102b205226a0c6b509321a9269fc7891a7b150432082f69a77149c2c2862e9a731a2410986629a6f064407b4d358f7e0b7c3a84d318b6233d2695ca650f422b32694ca65149e2f5451b4d2581860bca691c5270f8618e268ec6630cc2114410d803c90db262c0088013001e21b267cc48b12452c5e1658afe8013002458b4ced801233b2662c009198933660048cd896ab00245aa4cf3801233ca671c00919c52d760048b5c98d700246354c6180123182637c00918dd)) (q (ReplayFast.packedGroup 6 0x3442702c45d0079380e700831f18c236dc6fc80389c030f3c49c4dff8cfe37f62b8875e9bf703d41e0831e9bcf117c1e083bf1bcd37e622e86689bef18e42fa852a9beb2c3c3c44df395961ea45574df1855e1d326f7c3351bad227e0078013113d37b63f28a029bd715dc5a24de98782018419b83bf131e0c6a6f3c0111bb5379653387ab1595378e3a7874705160b826f0c7050f721e626efc33917ed37760cc8afe9bb7117422f800f007937660b181ba91bf004c007801111bd36b619c8dac980f087402f8711180d375e33f82a69bab1c2c45a4dd386de142a6e8c4a30a06133420b4dcf871206f26e6c67b13f9372e0b480c885cb094c128828705c9372619c898a9b8b37140b48ceb019137166e280c91b8f01a4217853a9b8b01940b0852b0c61370e498875e9b830a1c1714dbf89e211826dec58f0a7936ee2c38ceb0a7936e60f282f49b6f1c44389898e9b6b07b437886488a1f143c2b04db39582280c50f8b3115711bee15682e28df31bec37c4db18de61f3a6d7c0bf05e536b610a831a9b570e241c380689b5303040344da786721bc24e8cda713aa0c9c4e84da786660cb45114ce58c7233943174da5850609b26d1c3cd1b43087418b4d9f83be191a45dc6f311762d326cec1dd05e130ae3318c2b0ccd366e043897b0cd2198c34184609b332b6c3af43858436083434d43798e8618ca1bbc37906ee01a203cc68300f10e0e1c2838300d1365e24c8afe967f0bc41a582f684fb09f459f4d95864607dc59b4d9386420bd458f4d4393f619d45584037806e350a378c0370de1352e01b8d4a9a8f00dc6a34009806e0022676c03719d9331601b8cc496ab00dc5aa4cf3806e33ca671c03719c52d7601b8b5c98d700dc6354c6f806e31ba4bfc03712fd004601b8010801f00dc0074013806e004a287c0370a1d2f9601b8be4827700dc09d4be3806e2f8a36dc0370db50a7601b829c961f00dc5874b19806e2c62168c03705a12c5601b8b14809300dc024404b806e012a586c037161901a601b80688d8f00dc3634d918d0e1c1c22a8664971b0d045c64d8f806e16ec2db80689b1b17445914d8b8afa14fa6c4c3330ade1d7a3c1c56b0f05361e3b08765154936161a08c389b070a3c17b4d8189fa14045b64d7f806e2f9436c4d7d806e07ac674864709aa1bc25f3c3a7060919be374866f17cd35ee3198637099e14aa6a4c0371a9135e6146816b073535de148828f05f1322e01b8013191535d601b8ced0d922fe2497c0370636199c49786629ae719e46b7c3330ebd35962ad8d5b814a03da283c43f0a0e11e269cc2bb043d33ee29e85410b0a10ca675c0370b7a17040344ce78aca2c8a66cc037085a320432186471242135c1478068992322fc40185650bb22c8a63bc1ff0cee1952257c4f7082a12ba43ac68b10e93186079831e9897077c4bd4c43802e03e24c9c189132530be0b081ba977f1a043314bb988a615625d3c6f3143123f634988fc97270cb45024b8389c601524e5c3cf079a22224e3ca0b0ad6283a4e1c6930ea126fe0c98634937717d42fc8888936f03c403e430b875e0c2a4d9c2bd062d26be0c88193063126ae1d28a08926f084449b49a7833a142a4d1c20f04a1267e10e8662932f08640e94993815205224c7c037001e33624c5c211062d07060df81c102c2011c0954983806e0044009800f114910d62488493099a10d2497c18f16192446023825491fb011c12948b58576017a459c0f50ab5017e01b805e87bf15b41ef4881864a22ca38bc7a31add1c5638a80870e2d0f7e19183de90bf00cc62147cf8ce61f3a3d9c7a71921069604781a48e4724bc62544738d961c8a1f3c7ab19cd0c0633f8982820b1bcc3c7409b8e1234e204cc5791981025e1598c76812b12442788494811700dc008800f0026217a03dc0370022003c00988b480f323f403bc037001e004c008890680c300dc180405f8022318201bc07b00ee01e401b888880bb07bc3244057885a150201bc3e70132263c01b8331133d00de1f38099131e0cd44c58321136e00dc0f28ae7134d00de03083e70132263c1958997064201744d189b700f200dc210805f0d06088402b87b31395015e02e89a30132263c44089ab07ce0cd44c580570b12269a02fc9b700be190a030c3e70132263c19a898b0656265c1908097012a03945c1405f922202644c7809b136e022c4d9805f00c2356c675864113861b64239810492230f9c19089b700be018417886450716356c67586d881330f9c190805d134626dc04c809503d61a4412a488187ce01744d1832b066a265c4c5858317250f9e04d89b700ba268c04589b307ce19ac346888091cb0cdc3d9c3c3062d0f9e02e89a3136e1ecc4e583e7011626cc3cf809b08e61d7a3d9c9b700be018467d89b700ba0f9c4d146ef875e0c0a239c9b70c86191c6ad81eb0f66270a1f3c42d134d026e04589b30aea35944c5405d80ba26dc04d8d5b00f201dc03d866b0cfe24444c7405d811626cc02e899f0f5a15c404d8d5b136e1d7c1988993003a263a04dc09b1396022c4d989c30a2201744cf85710cf2271c04589b30f5e01e403b807b0ec61d9447289bf135e23c447986e30baa1c745e1875f0e620f9c30d409b81361da44df409b93861bbc33c808b136615c44db805d133e01e403b807b013626ec239898f0d0a) (ReplayFast.packedGroup 6 0x346476fcb19143924e672781490ed61dbc544842d0d360214209842f0a56020c38d863f0cd61f1c1738ed312723b7c30185a7027e051c0c4806900fa15842ad865d0a6e3ae450e4edf95b638e475bc75f14020cac51b4939810a3adc230865d12713ade0418b6d1d6e09bc0a380ef072e02aa76ec1890b4d3b4e2f98ed30b4d3b6e2d3813f028e0604034807d080e09fc0e94ed996ee293276bc629080d3b560b680689da7060431a4ed1818236ea090c53d0c7230bc09080b7022e0c741c2803a9d9f0ce41784ecd9b760d42765cec91c9d34662f98d189d9310b45444ec795b62b5213dc73104f61caa762ca7b0ade2762489c35d06be0e7c1d583ad04ba244c4ac8af09a67059c699497780ee25dc4834ec3814a00e2481c35112053b060ed81d29d7f079c1784ebd95e60ce418b823f041a00ec0528d169d7713ec2094eb983c2074c14182f69d6f2db44834eb594760e9c5104eb38362348a758c55d014a25aa757ca97157e2c8c53b4ead873e28da755c319062e00e410b898e98630ebc51349db98621eca4ebc9db0ad6275a754ca4f075e28da753ca4f14ee2afc51b8a9713ce0ebc3ee832d160e2c12243c48b090e18ba752ca4f157e2b1451b86f315e92dfe2bc8b7e9d47291c1d28a5c9d43169c4c98af29d3f293c1d28a649d3b292c1d28a609d370b5c3a64abb9d361ba43718aba9d372af43798ac282931dcc0a44e998e16140a744c68f0d2610ca742caad0f5a299267cc53319f137ce7418df28b6b16d4034466f888219ba0a4c1490eca3a141e9c427151105ae0b4816b05ed0c3e0428e8882931dac0a48e570b7214e4742863f143a0c3c1f983d2861f16e429c8a1d1b1e16e417a82f7061a0c3c14181d30b4202ac4524e979d26287272dce5b14353a565628a77152e2afc5888ac89d2736ac7184bad86662eb2748ca650f562b22747c33b05e9062e0c580ab00f93a366d582f29be30af46f84e8b955a1e9c5324e89810e0f62743caad0ace2a5a742c149150216e455b4e838f3a1e8453141498ede0522726cd4905ed3826517832d13c105263b98148820b2e5c08241498eca393c544842f084e1dac0a48e090c7e393474183d900fe28745d5cdab17553a0e7278a89085e052431f8009943a0cdc00482f09d032b1451b8abf186e280273fc71b00ed39a6534856b14f5399e2b58a689c732b343ce8ac898f731ec50f46259b560bda0a4c765029238243b583d7010e393415782b505720af41e98e4f0c7e2a24213842d085e01fc1cb853d1cd2168c055830f0aa60394334860d00961894125869a872f02f405d8397052601a2480c0b901550526704876b07ae021c2098e4d05720f4c727866b0b4e1d9405381490a7a109c2b1807f1a5602a473f401f803e2402704c0850826399a0a4c76b07a6393c1eb80870572104c2d380a70292005c0548143063638e4190863f0cd634ac50e82f706760e6c0dd84310916121c3188e089c7318fc2b0848108620e6c71c414987ae021c20985a7014e18fc0a4815d1c7139fe596831a9cfb39f42d34ba7974e285a73ec0a70a79189631186250e9939ee20884609cf32b143798abe9cef0d1c1794e75890e13342944e738026003c42a4e7183fe2bf20adcdf30f3a1e7c55540a7814e056a737cac914ca1ebc5564e6d82b218c21cdc06500ce0e6a735c1e1052539a62a884609c8f24c4723426784ce074a732c9fb15622acc5178105172e30da726ce4d1c9e18fc732876f082539967328e678326062c2d34e658022018415a81d29c9b1dcc72b876b1c9a122c2148085010e0f641eb853d1cc2398e72a80c503c201a20adc15b029139360428773010e1dac1ec83d71cae393431f842f1caa39863b28a1c9cbf392c5664d81810e021400a876f0436074c6c0826d00c605242d384f709f62db2726c0850ee6021c3b583d9003200541ce843300ca131c0a485a70ede1d942e785ff0be236047264e5d959a2b1445d8abe9c9b19ac5668e4b0f2223bc5ca8e4c9cb7285c5078a191622282a72cc7611511395e3b28a889cab36ac729c33705e1394600c80150b4e05240328431091612042ac4e4f8eca2ada726cab315222ac4538844116bd392e3cf8aac9c930d146924e47930e1d7a722cb710ebd2d3e1708b4e9c8329dc7208ac89c872b3454b85d9155938f671e8a909c832b3454b8ac5155a2afc6488b109c7f0dd41bd8a1c991f323c5574e3d8bb22a9a71dc2f105ee0d1c0644e3985ee287271bcac90f522ab271ac4cd086138ce1d583ad15dd38c60f5834305f138be0fe86f70ca5227e008889e99a71f0c6694e2d877e1022715c2df0d12094a262c41d091e131420b4daf80d236ac6d749a383ba268a714c4d31b55389e3478d7c9c4b17442b385469c4716147054db781ee36dc00a86610cd21a1410f4e21963e1d7a70fc6790662385270ec57d1ab1386e2be8e17018614f42698be519da38660f382f89c2f030c6c549a7934e0fba70ac7ab1bf92bee3428662826704cc57d4c3b8f560cc461d4e138572087a706c6071c1938465e68b2f0c0e18144c74e0f822e356a706c60500bd382e3418cd89c132b3c3af494593ce2b244a28aac9c07087418f8e030aae25da703c0ed0b02156a5dcc57b1771031e29f8921018d380615389ce8f2b380470183cd0f2a376c334450f802611642874d118e0a)))) (q (q (q (ReplayFast.packedGroup 6 0x370c335868f143a2a2433783371442363c29d85410ac6030c63747458f860cdc29287450a3e36ac6f48402997337a418c4a2180ce36d240ec7650ee61dbc6e1866b1cc2207455d8cb90d2207ac32486b31c82288447788f1172a1c7455f8ac514ca2b2453b8a3717621cac193846d0ebd39066d3839b1d9d32e63b28dc30d362b245448cb91ca229945008aad175a279a4e6c3310666273240ece610eca370c335868f103a19243668e41027520763b281ed1512363c5328a010a760cc440e4e7d817a150273ac75f1bd737ac4f54a2197e62882736c8c911e1399665c8aad1c9e39462c48ae49c9f279c2ba8c6e99c707ac67186489c8f039401c44e993ce0cb415343dd87ba13a446a8b9516bd39065448d81818a360228bc7d91122145a6f5c335139d2f260fe8bc88a2f11dc23c84bd0a2d306e5008abf1d0228dc75488c10656306a6f2c5b10445370e31d80049b7b2aec3c74da5918a1a926cdca7708822a5a6ccc70b0f3136066c785409a632b145d88ac887ff18bc1ff86309a330d146d745b58022004c00788df0ad6222a2d9c5b30b6931ce2d8853a98df1d7c500833513cd2ffe29d85410186163a5d1c1ed1c990b3e3fb8841059d292e6f589e694931bcc5d1495f92be2dfa510ca4b14a2292451d8b2b1441048e67681228313112c0c44bd794fe1444534462b8c56101a5d2c9f303fe289a51ecead149d289651e89f114e628942d18a529707140438d4b4f9d162b3259ec33905e50de61bc8630800b1d940024b2d94d215c453f400980121e32579ce831bc928ce51987a10f3e296a519caaf0f5a299a518c327065627ba1e9c4f30a021d32002c00507a62ada4ebca610ba628ca4bbcabb0f19255638687b91d3524e65bb86e317fd241e27e85010cd11f2656486e31599167e52f83a7146100163b98004857f28bc52e83a71cc9099e1ba8e4882470bdc09182f08293004410b8267002101de51783af1cc900163b2876b1c9e1f240028683124614e467c84d30c7e052403b8625143901de50e85b11b1e1a0c34085a912720bdc14482830b3e156c2ac865d0cb2117c15f8eb9120e03c403b49399c6e2b3454b8ac9155a29dc5328e9f0bb22e0c67b47c9800a393c3b587c91cbe38e42d8868d12451f2600284d31c9e18fc33587c90d1a1a3c49185390b6228743128a01155a29dc5d28a648f931dac00284d31c9e18fc76489230d3614e42d88e97143a2b3468b8abf159229945568a77146e15c419388e28be31ba459345a383fe2f5a1a7c3270ebd04fe074898e800b1d943b58e4f0cd61dbc09f80050d1a1a0434785a3151217c41a78e5f159a19be7408b971d4917c656685f1159a28741118abf158a1bcc75345a3943a19ac3b5876f1c9e0014346868f0b4618fc09f8a89069e10bc72a8e5f1c3a24c42f9c75f14ca0cc450045a38ed6393c00286810d1a1dbc54485a3159a17c65568abf152e29dc56285d91b61168e335863f085e168c50e45a5862e046418f45a39caa34ac1118a65152e36244f3439793ae15dc2b78a6a8447161c6ac40098f22002474e418980be263c18e40098de624e2002c13f0ede1dac72780091d92088c5448a1d031210bc31f80051c7219ac1a78e1d1c8d0d3e2f785791cfa104c27b8558831338e433587c7143a38744e881891b85088e7648e3904460d3a002cdab00090d3e764866b1c722a5c53b856b1d6d0b9e4aa8ed91495088e3428acd02432b2455f8a9714ee3aa433740a98ad61d7a004c13f0ede1dac727814900123b2409080a90d35062669885ef0af2051e6178632824318fc0a4812101e600e46c084131cfe25ec4bb85570aaa39f47284121828e31bc18f400982920024054cebd14390026727863f151210bc0048e4f029218fc3b5876f027e3b2c544842f0d3604842988189015236040408ec301ca36f2054c4130c1a39fc2d3821d1b3602a401c418997de051c1738e7f04de020418f83970cba196c05585a50b46140a090c76b1c9e052431f876f027e3b2c544842f0d3638e43358189024217c46c080811d8602a429e85a70ac63aec27b866906220bd472241218f8e2a2434d8e390cd639fc295821d0242158c59683168313393c0a4863f0ed61dbc09f8ecb151210bc34d8e390cd62fbc0a382e71cfe09bc0408319072e0c8440e853c82b308a446d4147843a0c7a09fc76f0ed6393c31f81490cd602140418413031204fc34686810d1e118c59e8a89085e05641118147069e397c771434f8be61f0c0d88af31db618cc3a28dab0b0e0d3c20441478106393c09f868f0d021dac3b78085082606243468463167a18fc54481590e3e051c2d385f31cea2d3c3e4874d051231ca0a3c0830446051c03e81d31b4a31ce59f8a1c96ff31cc5284159885e18fc00480830d021a3c04284130312052418f8221002a0c64190868d0cd634ac6cc8d2b0cd617cc0ac8b7f0e8620743194b7f8be634ac335881d1cd92bce3e18ed2927329241d28a5e827f1dbc042841303121dac727863f02922a24217842d0a5604fc342846315e62cf449c8edf1a32390249cc7c71da638e4763418983223b7209fc76f010a104c0a48e4f0ed62a24216842f0c7e1a6c49c80091dc2180c2d3813f028e0624034807d0ac22dfc32e87c51db60a0c0e94ee1885a38e431f866b1dc23b8e56d8eb69dc30214216842f0a56) (ReplayFast.packedGroup 6 0x1c943214f43801e3d0a7c7cac91f1b19b43294f8b9222073411249a79a0a269a7c4cced1e093e1e140826a85970b2c35b872c95f7085457d4f6f81d23dba164c6b705921cb246cc68511b22cc27c2c6791f0719ec4f84f81956a3dfe33d89fa9ebf3d7c55a45db962a07a403440dd8bb60372570c32715c13df61b687ec901f00c44074aa9955219cc5374f7b9eca2ac27b5cf6b14e619e455e4f799a5a101a66fc58919bd20f610e883c9b0700dc6c14d9f8d22367a5c9cb93139d3d567aa8a5c9eef1a0c7974f7583ca19227b9c549152d130654b89e7183228da25ec4c1097a185a7b8c451082d3dbe19d83189edb19cc3af4f6b8cda19cc53a4f698ce61f727b3c1e30c893d963398a709ec72b743af4801957e2a5c53b844110013d861a38d7c9ebf19e45384f5d85b2100411d82929eb7161c6374cfd959228045bd8a6490cf219c67e480195922ab454b880114ed3d661098afa9eaf084c3324f1d83462782172c2e5116a3c727aacaa713c228bc523810f152139c67388abe9ea711040ff832901ae359c63b4f5188c23cea7a7c4f7082a3cea7a6ce9b037d23ae5328a0111d629da7a5c71108b619827a4c93f00213d1e53283a7146d0ade27e85010cc10ac615882ad0cc50ace15982b70cc53cfe79f8a8698cf319c55c465f8cbe1d2a7a2cf3b00c22c343314e6d8d4a39b43c7403b807600f43334f43802600447954f418cce198415d871a9e7f1b8c5424f3d874e2dd279dc667116a198227bc4fb09ee198279cc66309fe199a79bc4f10c6d3cd608b86309e670a243a84f319e5e190c26580689e5f191c147864287bf2a5c55f8a7713ce28041ef8a369e3707b417b407780ee291a57fc2d7077e3c6a499c93312f226f457f4f2d925625c44da8afe9e5700f401c85609e53084412945a3949e299450085a3146d3c9e3a8874705620b824ebc0f5131d167e4eb859f0f21275e5fe89d696bf186c39483ee85cb017c17240cb82d2032a4c5cab111762aca1e4c3c9131504160828b5e9e4b0c8c4f54f238c36138c5fe4f2194be27bc53081ff11753c7e0f486449e3b0ac4129483981da20e278dc4090806058c0de4b7596ea1e3a78cc6cb17f13c5e03280630db13c5603181ed16293c4e6a48d4b05e607b405f8068908b19240028644888b1114328419f833e1862192c25504a20ab4112410f83460c946818845021d3b1e4f08a2f1d432e045c58d029ce33b1c54b4bd997b21d22445c00f002600444454e1b8dc22a12701c4d10a59136e29184da928b00544a24bad8f522eb26bac3cd1c0531963468d748ce319c47384c1f868e386a563c721158d0aae1bf82aa96df307c5b745659986319228cc5650a3138560138ea0859f02441674e038e26380a626c6791c291e8e3d18c4c9cff0b6473f4ac78c9a2b1a788c5f71c0d35fe26b8d7e9b1b15946c64c6b843a31aa4afc35512bd3a2e3df8e8a9d971ee47654937877e24da787c3371209353e29c8d4e806f0a4401b42018fda1fac57782010f9924461a489108ddb1afc32242018dda08043294f0d8bb22ff23c2c785181633b2785c4cb0dad3c263a88c150a513c1e78181eb04aa094416a82249e0b07ac7674f0383ca351a46ec05911b93b9e0f28b129a070c94773494581e63542475cac9059a2ab44f389451a0623aa780cac90dd22b326bbc1ed1aee1922750c03d01023a82563cabb0dc22b1a77fc28705120bda49ec0d712793bf60e6803a8a33110428c4efb802e03da618cc31147d3be65d38a1e9def2a143798a8a9d8f293c53b8a0114ca3b1c51b4ef58d222a02779c0d706520c1a778c8c311a13bbe36a81e30c913bb60f686489dd707ac68b4ee98666273a773c39f16093b960f38ece9dc713fc27d841701011c6604280830e313b86142826c9dbf14fc76ec5630b1231ba76dc34319c504b60c2818f02593a361a18e8c9db30f141e389829da70b642004ecb8e1a3b261e287989d8f110475ec5a3160e31da732c9b91cca2682090c76b024139ce0088e7287a30214043870b07a21e6275dc1b70c693ade1a484089b03018c6c04ead81ce00e265ec4df19793aae4ec857514fd3a9e5098575139d3a9615981d104493a86296848c9d3b2ab42ba89e69c53385c74b8e291c9117c65648a650be2293a74dc16102c60bca74bc5891ab1318e0c98c629d171b44741c38d0f1133860098ce09cff0d0c0f3824a82431d940904e6b940e32c45044e65812602344d4844108f1398616f83430f8636ac2014e51988e2b5a639c56318e6394272bc37d1d7d39462b18ae5126136d61a481b908152dbe02d87ed11222bbc28a8b6e8243048455b4d2184ca39aa645c08f01220fba60dc00f1915207619b8453089e37a448e8eaa8e8b00d401986548cdf1ef43c441218eca048456645b38af214ea090c7650ee61dbc0908e5f1c7234ac50e868f1b8619ac60d83370e8a28842d98a8913be39f409d806912fe13640f284a9114904863b287730ede370c335881d0cde2aec6da86911cc20d0c0f58a210c920bd417886d9006e1acc0b384cb0242395c29d8d2111de23c45ca871d159229dc74a872b0af214445564d218ee61dbc6de8977073a173c750412195762a2429d81210af2293c5648a77146e34845564e4193b215dc5344db58cde1d946e1866b143a1a6c7328a888cdf20743b287730ede)) (q (ReplayFast.packedGroup 6 0x1d9417a82f10722059c67687810efe1494672874d05c2021c04182ad1bb219a431a85510c1d233e4458a331a56229452a48a995ae274452a8a23146235b40f58a5c914b030c44fc587198111d62f184750055222e3b08a64838330dc583898e830f1b245e24047808e31140768b8d030e070201dcafb007608543008b0d031e0c6a444c6070c0a242a42ac34916c118762b386188b6b1a44081408b8bc62922044ca39113628a203dc3cf001d00f670d8a86804f2a4452e8ec7148d006e26a853a802715a45dd4011834615cc30e400f801e00440098089113e22a401e801b114a30cc03d87ab004d00f6044889f0022004c007803d1216022c3828f9310a9022604487a111bd02264c180130022003c2da808900f516d64448c1b0662009e4448c1b0b6a004c008800f0fca39cc4458027119d2c9602085169217222460d8c3300f60cc433a85b512162c9444f498f865607fc37748a99112306c4c780130022017c0078331115201ea46fcc3300f522a6190832b11be22a2444c889113e242e0098011001e242a444cc3300f61e843c585b50026004400788a519c20c9c3af8dbf0cd639cc44481eb0dda1c7c653871a99c30044009800f131e017c4548ce1063536fe0088013001e16d4452803d00be1d7c467866b1ce61994013808b0ce6222a13fc27f049d338619c88888faf1ea43eb4c338026004400788a5011302244444bf397c61e224b5c2df0d262fea494c1ff16e9245601685e31865237e1e1831c90db148449445b58022003c009856312d60044007801311be16d448a856f119e21b44448e970b7e260a093c621024d123e2b1853a804f2ce4192808100fa01fc2168bf300363384013806500ce1b4c07286490cd61a4460d81ef01121ea448a88b700f5009e040807d00fe10b400d8ce1007a009c2968e15091e158c2c4866b0d2221b460d87a916892fce65a857b0b8e385259cc58516712d3e54b8b4f17e52c6e0c88b1b01f134e626684d30c69349e2c38b4098230a74062809895bf304456f4c6190c22bdc3c88ab881cf03ac0738f4900712f6641882b10e122f622abc55703223cea625c2b71e7606442ae4bef9a72199a01dc60108ba08543428f3915f6318401d8bef1896275a680c62f0c6e33fe0b281ba994326b43b589c8991f2b846fe4c35986a23ca449c5e31125304e12d835a98030dbc7be4bf9959a17545514bf393ce299451b8acd1c86174c440c8ef109222025bfc4111a01245e2308dbf010e245a4afcb7f12be3ad24d1c5251e4d0bae17580c902d21e2248bc7071bc52446210845116621cfa480c95f060520c615889168e7f33fc7c9437f86fe0da232fc13d120103c60788ca10ab51836331874b0562087a304c5f70c5d13d65668f010f1912c61088bca837f058c0c081be887f15742ac8191087d12465f98eb50f1d11a675f8068887f356c07b853d002e171c219443b83da01a221ac019083b073461543258d9212da16ac43b087e2bc20cfc5ad033d0a0655785751f32323a0f9c4f7096106b6039860107822c3208dc4510842123a072c06916aa2fe2071c0470692084c16f8e2b1222017c0d680e3051e0a041468f5d081604b43df832481c7011c07182df069238ac488820f01ca06b403481f302363bf42288421091e0b5475b840b031e059c09242d58e7e3e8a08dc34901663e9a072c06500ce148c0f9842b0276197c24740e38236162477a82d501c6046c2c4843505b201a423480b501ca022420e8ae3150111a61a48904886b3ed408d43258b122a2217cca7b1c4a29f216acab704a71a447b040e381c60d2405f81b31801082e3488d7c82570d240238f8b04a5046e0718047069204ac0618ef51ec22a0208bc0b51a4d03f6304876b0c1903a673f806881c7046c07180c30a7e3a5c2698e8c81c73bd407140e583ba0e2c71d40e381ca0d240d6804701c603a46af8f0715010396071811b0692011c07e8c131f5a3edc0d98117131e114c22684f11f56125400a80e5064a079c03484291501045e08d8fad01c60d2402382d51222094c0ee821108d2039c22785571e5503f6071811b0692011c06180b5017e045c1058ec305f21244226844f131e03f416a8f28841700640ee8f03041600447d5845308690be6761841d1b5601a416c8fae81c7046c1a480470d16084c071898f08aa3eb424980b509ea01cc41880fc81c71a2c1a480471346046c071818f035a01f46098451017e124c24884cd1b563b4c034421384260b54129411b9f52046c1a48fb105f20e2c6d58ab708562cc27d4c0470692046c7d48fb79dd61a447834fb59f6224427d9c1eb1501089615d82249f6307ac7d44faf9f5e094c200831304493ebe043808305aa094c03084009f5b0d240238c13092612440d984cd1b5638640344469844a021c04184689f5700e407e81dd041a0942234c469002e03f27d4c58915013e9e07181ad18013e9622884c497ef2fdc10a892e9f471a0c3214f438ab603ac7a14fa1851e01a2522c5e30baa29042bc8a449a771ef469d46718ce223bc5458abb15ea28fa338ca83172a19c44f94f9f82ea05cc18248079c16282a25ec4bd100d3e76196875e9f3724943af4f999c3a27a20d3c1ed0c8905c63428ce882a305c40a881a69f2f27bc19a89d49d6f06b475b4f958d9a1d2a7c9c6810cc134461078d109f23) (ReplayFast.packedGroup 6 0x2a2454086bf0d662a1c3d5867b1e7e2dec4688af7164e197a022c2f9150e0b343d583310cf62a04544891b134a19143b0876703aa2a2c51f83a50ec62a1479f87651a1e29f447788ed11e223d400188c50e3a1f8c11b875f1a820b243988d0507de1fb4238810b00890be65408a89141a1a0436482051e2a0be43de8be30f120e2c6768b0b1e4d0be653f843114aa1eb45068a89150208144f9833105f229a459687e485f3283417c8a7f086229543d68a810d022a24364864503ca190c78a8765084203946328a7d00fa1d84545860d0bfa0f94477886b0cbf1d9c51f460d81720bcc4b986670e120c4432f45fd886e115c4cd42f994fe10c452a87ad150228343408a890d9219140f2820513e6190c78a8a270e7e2dfc21b85fd1e4e18343d886df15160e9c3c788ef07ca2404534876508ae0be24cdce2514f524063d6867f191d17f623e8e34886329fc5408a0d0d022a24364864503ca08144f986431e2a1efc3b2838b0ece1d843c48a8b09a6172c3cf8d1902d227647878335144e1cfc5bf8c31086e10c4480899b14f517ee2fd85fc8f472edc3d14c3788760bc260dc40508160abc1714bcf8ba23a822fec5fd001d2e5e3ee8b9711351c6e27e8191001d13fe00a8b671a3a13fc38d4bbb8326003a5d5c7210c22299c6f98d12971b021404383d68c0f181c00740118f5e144400840bb817601f227ac4f5157d06f674d81bc96fb1f0c75d47e98ede12bc358427f878e0f146194265885a367a0edc1db04fe3b0210cc45d01e315642fa855d0aae1562002ca5f0ac6001423986811e2a01a47058a491261001652f856304321a0c3428931072e292427c806703da00143b7877118ba109c13280bd175603c417a8351029a1fa2132c07d04ca2e3227ccceb1b8d001627c8a5f04321a0c1cb89310d0a019c0f68649000a109c5be80990c4a393417a82f70eea0d441418b490622074c3ca4b7d80ce297c4988563017a14e403e8b8d03a2097c5be845f0a56003c5c1c5f90ab6060c3184b7d8ab219a42fb8b8289f3158c52f82190d060e5c31d863d16fa14ec63980bd1afe135c1428b8d00fa381420b855909f212ca5c6c1d3043619742ae8d370ab1086652f85631c1624c41cb8a4916c233cc5be80bd043217dc5a485591c0a117c0f28dc50c8e019c29c852b0c6218bc0c187bb03752df629e8d831afd2d86322864303da10bc0344a49818a170429e42198ac6297c7058931149201f40f28f030c8e10bc58686610cc6117c10d820f0432003c29583510bf218940d885390c612c364bd8b830e3613fc2ac4a498032109c5244a5f9c823b1452f85630aba15640c88a81160f1a0c5314af3851e07c2531c2b71e7529863428d7c94bf3b1422b8e4094b72ae455385d51539295e10781d28dbb01940318389017e38c436e4a499c0a19847718f40937f0e2c2348343137d28ee3318f390e3526fe7d982f08d8b27a41968a3889a3064c5e744698686020426a84cb09a2135c5988e7d08d21b3c3b086c507160bc469281dd00fa3dc420b853b0096116c7028a3b0426003c5ff87c1036226fc2024a3b8ac610dc1a1838b05e23494122858f0eca1f04201839d15722a4451d8a490f3a2a82524c5e30a8e0f944778c670f2528ee23a8a9c80ff37a46ef407d80fa01fa234c08109aa2cc455b40818686277c6d5846880ff020403f800e8e131c24383800e946315e42ac4a298f822c3c2024a2388aa25ca4c1c33b1871242e74287611465233e3048b490bee170407a8d1a915314ec29e84291117031403447818b0a32020b7c78114a6222c531816f1152299452e8a0914aa1d842168a67119e1d7c471867b14be2cc44f748cf94ca1d9452c876114ce1e045298a5d14aa2ce452d85d50ec605bc51185630eb2336470586911e411e064458a6302de22a433c82a70ebe29543c08a649117299444588cf14a5240663c84570d0e1b7c33381f516e9233e52e832514a9222e532816f1152222c4f78a5d040a2822445c67f0fca0a9c52a87818ae2275452d88a514111df62bc87b7169217dc31981831c1d12863828c7886031edc2fb879882df05bc50440c788c61c9400b80c685a732fc672416f8f3622a451188cf13aa05bc18089ef06a2222c5338af3146634ac3b2876714b2257c1698a570ade00b606b8b05171600b2169c5270afe0b4c3be85f90942060c2ad477d801e17d43c042d38ec629843b38a3b0106240431c8be30efa0b4c3a687510e1219ac0e08a5e92033a6c0dd4781894233fc317430191162bcc1808d2a82df233c3cd8a531116299c5798a331a561e743cf816f06032974102c6c9003905be3b18a610ece257c51d8a6713aa288c4f783510cfe070452f878102de0bc43bf8c5914b905be3b38a3b0dbe081441b890114461d8c530867f0382297c3838709001e05bc020876514b215dc45481d5060208cc16082991306242c0f28a5c930719fc2bb899d12b2212447787930b9e179c2f18a55164a295c2bc8b8e92171c1c384800f0ece28ec6168b05019a295c2fc8561086e381432c84790cbe141414e8750840b288c454884b11e20812480ca23115220cc57b8af9040b1e4c6168b050b9e033452b820514a9237e0e6821e8f03288c53389ef0ec629843b38a3b0cfe070452f89d500820d44454878103aa237c0fa8b7d1201237e5df8a5c8f03))) (q (q (ReplayFast.packedGroup 6 0x23d43f188ef172a19ac5418a81123626944b086e91876194432989f3053e072434882d514d102d60228a83007a19ac72c8a8b02162a1c37480c914fe1e7c0908a7d0baa1e344778b950ca6194447688c5107e20a45408a89141a246c4d289610ec61d9c5428a3f1a823294101823502320f6c0e280b51e0a27ca08cc7ed192a1fcc42c837306ba04d408c42358936110c355859d039204ca101c6b704b21a9a08cc7eb0fe6308c3fb885904b60dcc1ad410b819229fc72c8a8b0f3e011401e812114fa17543358a8315022a2450686c90d1e1a344f98a690ec61d9c0e28a85147e29540e08db111761efc5138a7b03ea1e2419b8f0f168625146e540c995121d84022803d024229f43358a8315022a24506891b134a2584545811901920dac1c0838b147e29541d287a10f1e23bc47688f5172a20a43f186530ca20d741ad8137026a0a7c0e482d514d21a4434689f318762a1a064ca8b007a2a045448a0d040608d452a82371d9e27cc06486c9021503261018a0d007a2a24540823514aa08dc178833b13b20bdc54587a10cd609343c482eb002e02943248cf9124612042ae80c8849b283401e8a891502080c11a8a55046e0bc419d89d91d9e27cc19080451506046454587bd150e0b343d08045024229f43358a831512246c4d289610ece1d8c51f8a85074a2c9c08288ef11da23c447a8b95118a1c743f18e2f1a820f9c1658d0507de137c6ee423795161e845068a89008a2a0c08c866b150207540f5863d03da18fc4f98be306621d9c3c48763147e1ef454283a5164e2a1c34d810511de23c447182cd086e000c38e85630e6208dc282803f091908d63e0833705e218f40f68bf284072834544804515060464545803d0cd62a0451380b50ec62a143b38a3f038235a44f941198ec63bda05aca2714aa0e9c3d08a8115b200f43358045150628345ba8ba503d61a44178875f068e390201ec04515062a045448a0d1236269405a8a5502321acc35f86c90da62b7c542803d150e33b43d587611516042c4f981eb1b4e1bc45138ad9068e276459583a716ea23bc0828e6d1092103c2728305076e033c101412d817e04b208cc0b502322a240228a8314aa28345408ce913e6069c3b08123038b2a2c3d083310cea1d8c3b38a85147e0e940e08105144e10dc3af8eab159e221459641238f7a2f8c79387890a4a33b208cc045150628345408ce913e619d454481a7016a295448d89a5150e1eac72c8a8b0dd21d8c3b28767150a29f451f8123074a2c9c534810511da23c447a80e5118a1c743f1814f1a820b2c1f38119197904b619d82f28193362453d40b5808a2a0c5408a89141a02d40648a7f0ec21d8c3b28767034e33a4321864515162a1453e8a3f13e607943cf85d50cea070445d8a2703ea0cdc787831b1d8610942108d1914d237bc4ec40c987161f043c481a717c502d65448a0d071601145418a810d661afc3648b5515be2a14543803d016a1d943e081b714fa1d843b38a8b0f3a032447788f1172a1c7457e872d03ea0b041268b47174902d65068a8915021b543698d1913b21afc02286c9150e2b7c53f8eab0f5202d40f58b4513e502d654387a9150a0e2c72a82f1144e0d0c3b087670ce101165408a89141a0be4543804514fe1ea40968a55016a26fc36986d513e619ec2fe89f2816b0be4543804514fe1ea45408a89141a05c44f981c51f4629a405a87610ec608d454587a3150908d63b087630eca2a2c5428a7d045b17545bb40b585f22a1c0228a7f0f522a243b087630eca02d45458a8514fa21e42ea8c0e816b2a0450681c50c92079417c8a87008a29fc3d4817113e619ec2188a89025a29547d18b2d0ebe0cac5138f0f016a01f42068bd714d2246c4d287610ec61d943b38a8b150a3cfc53e8a3f0d6e17545bb88ed11e223cc41f871d1786329439884bd045a11ea0e2c2f9150e2a04506817113e619ec544812d14aa0e2c0228a7f0f5210c41a2890505e202fc05a81ed03ca01a4212807c825b04b472c8a8a825b0be4543804514fe1ea4544878b0ece1d9451f8a7d074a21ac47888f50e3a1f8c09681190c1a27ca08cc7a90cf60cc416683e70ebe18541f7404585f22a1c5408a89141a011434289f302320dac1c0838b147e29543d5876115160e9461d886115ee2c9c096c7631e7d046654080450d0a27cc341804d14d219ac17c8a871512283448d89a50ec21d8c3b2876715162a1479f8a7d147e1e740918a550f8204b43af832105e218f408c878881932a243e08a0d0f1e226c1ce8c3114f62d9419b8f0f130606dc48e80c8825b1f042b180051cce0d140dc8a7b081610145c882af025a34ba091c79d06620b341d28b2711de23b447888f50006231438e87e30ebe350416483e71a0a1fbc238882d046e08d40e2802282330be45438a890ec22a2c3ce8a81008a1a0c3358a0d0b862f8c0f6864905e20bdc49183211a9e104409181190aba29ec733875e808b2a2402289f30ec218365068a89150205c44df8a550da607ac6d38a27064e0be454387ab19da1afc5428b550d662a2c79f83a716ea343c0fa88ed118a1a9c12b81eb03a60bdc46c80b9817201f2022ca89141a2a040d38be305f22a1c33d804514aa0e2c3e087610f122a2c369879d0bfb3464218ca5f168a27620d3c6d5034d011617c8a89008a042c3b08a8a8217) (ReplayFast.packedGroup 6 0x28545068a1d125239141538563100d24a633d8c930d92286a442c761143d1e964e7878b110a282450287a11252285c3c788ef109228345f38b05019a283c5978dd714151936504878b14361e9432641db841e076a5f5c1e9049d2f065e08d711d6125ae41c896a8c9b282450b8a051e4a19323d3c1ff0f4d2f7e2fb85591e6e35ea5eec06919d618bc266853a97b706c40074bd7933e2d1a171c1b1080a10241c382e2976f179406a8548976b17d45dc48b38bf222ca5d9c33b1a492e96032852509a63392303c6050c0d270e3e182df0a4e270a590c34305be0f0c49b8b21168e0c5c0d88dd486270c4c3344b8b810224dc19e8b4b1ac203d4079800f08b2108c5b44b898e92305438f4529899e14a2073c45d08be039a5c3c58b1a452dfe1df83c1001d2df66f4898296cb1f0c6d58405080606dc16e8068968f17ec3cc46158e0a1a0462c87b9177e185446f4b218f762c82596c57908be1562077c1b101dd2cae0f082f6964724bc18b4b1b8d0a048257fc58115d921560dc87c310a92bf60c780f883df07340f748818ba22e246c646eb91021baa0a3c52b010a13cc0a34adf83720cfc204496b9686381c1088cc4901b0b7c3dc83c3027225ac40681831b9d25ae1e1833d08051b6e16f85270d2625ac3a886bd0d921b4414e86db16fa06dc2808c63080e0af46194ad9862a1b245878c590f1207a45f14a89807a293c4528a0687530ea45f641ad8d0a06b42754a8799e62d8251fc0c116aa190c2178427147e01a2542c64516c207b4062853d0b92363c3ba4a5783be295a541c57b19b129fe2108f7094f711a46744a69800e1f443c38e331825297e0f2807c81e3115c2bf80f094ab33042df80c116822d5427c8a3f9ece02da4f9c039134f04f4055491186822fda475c52b09e217d42ac4801955a144456442018e8a0802337c66f142d1ebe3d789a68fe739bc47543fb87f62b323f7cadb100115a62b487f28f4f1e943f741c58f4e0712435c01912211f5e2b58f6c8e7f1eb464741c18cea07020a5c7a710d505162b887d6821f15a408740bd8b7e34ea03ec0bd00f905060a0807c827b04f403e40f7828a01f2079c0f300f902ce059807c816f02dc03e409d813a01f200bc0170295005600a80f681f3005407c46dd93ce13d65008def14ed04a601e803f8d7e00fc53286bb1d2204a45648abf0cda13d42b1857d0be735bc4f344f5825200fc3b78cf30d821afc35d86b3124210b43b48a771d222b2455f866d1e021f1c0d98aad09ea2edc5ad41b38b8233d40b0873e807f04a435f8cf30be600fc2bc8a49143900fe09485f30d761afc5138ac9157e33cc36086b3147e2ab433689f3124210642168a770a222d6c2b888d510fa11ec3af86dd007e287419081b3176928fe35d86bf0ed23c024f9c5630afa1b722f9c6bf151104a635f86bb144e1afc09486bb15922afc67986c1152e279c2b7866d1b122a2463785f314c91b763368a8918de17ce50e80c51d2504a635f86bb15922afc3368cf313e638dc74381290be61d7c50e832b0db917ce09486bf13e63a1c35d8e3715922afc336834e82531afc51b8a8913e61aec35f812919e638dc74380c115922afc33685f31dd6287245bc8b7140104a635f89f31d0e1aec71b8a970ede2a8c55f8ac919e606cc19f8a8901821da45668f01122a0fec0668589025127ce35f86c313e633ca513c7691c711b7636e8a0093fb03042e0842d0a8527ce7688a8893b32a8c55685d1152d13d65fc84f493372b245668abf154629dc4f38a970adb15b44494945836e331a491cf47159922164428a04923b2ab453281a313cd15965ad895d0ac90f7e1ef8a64901707940e9434f869e29921fdc6e9155a2a5c53b8c911015050e0a1807c81733c0c05c82f2855b1afc50e40a5923a36ac1c3831702720fec15686fb0bf6377c6b082390f3234e43b48719116a3b8c05282f4923b0c5c20182ad05e208e46e0491b89ae10142018165051601a2480c46902e123660618e8e917723b43c846658e121992442ca09074e287a205c40b08060614696485988ba1982416c167051a0bbc1ca47f38c362ecc5c047ef8dd23cf2326c64d141227ac50f8c7d074e24a23f0c085036217e46bd47a388c613c40428d008e7f37dc319473d8baa2ff2338c49b1b2d19be4e78a0f1df2351232fc44119de2c8a2e1c5c3161d10fe2ac855d087e06446ad853e8c5327c44fa8b2313f90f1e04280830e3d02ae055807c81df0f1c203403981de00e2310ccd51539185615d82ad0e9118360dc87c3081517f60418afe897b1a3478c416387860c5c0b185fb0f32378438588b5044206c40e684091caa2f7439e85bd0c69058e1e1813905ae3b2c2388c9b080617dc314862702c618844aa8b1b02762bcc5c343fd8e960ff43a3447185ae38b2218cbdf07ae18c4042852a874316fc337432987420e8c1b68dd285f31b8c5f542eb97de1982126c7e1002108de1c582358f821e220e2cc35196104665078bdb0bb21dac50f410b81ae0ca45c08b8b1859032600c8ee6816b035c686832903fe24d2022c28705c100f65408a89141a00f433580c914fe3964545879f016a0e2c52a8045150e1a3c34689f3165a22da022c045007a048453e8a0d151202d41c08a3f1cb22a2c1c58a55074a0dac0648a7f0baa1e7c65888ed10520d7409b813506b6)) (q (ReplayFast.packedGroup 6 0x19e44d0820b136924ce468899d064e26544c883331312129c4d887ad0642000c4c6806f00da01ac029808f009e024c02889c9194224cc4d485d10c3622bc43e83e5005203346d683190e460f3c3368e65007a3d346af493391a226744c88327132a0ccc4c4898316860f34706878491a323444e248dd83d611c2039c71d106e01ca468c32113220e2c1788003131a20ee037806d00d6014c027805103d63cb2039c07319851e16623803c8cc3000c4c6866b136a04ec67444a7800626342538989066626444ce803d010216f44e289b50da608da258c7bb078612c45a340738dbe000c4c6808d01261ba44dc82150cd201cc21b868b08f226820c4c0c31ada079c6dd400383120cac1988335132226544ce89890cc226a400185630ad6159c66389a5134226c466b8bb2800719844d4880700d601b4028806f009e014c0018723011e024c3c289b10f3e17647918cbf13791e160c483350e672624253c991094e2692330c189066a2624195899513220c84001822716862f140e68cc5138906264e288070cc226743d081888cc3201c028806f00a601b4027806b132219844d887631266000c3918767133207044ca86f30eca26b433a808d011e3c3c19b8471015a0754634883310762bdc58e8819169a07d418b831b073a03343c9810d0b9e178c4c48e071351062633089b1132201ac036805100de013c02980030e4619d43af803d136a062445289888cc32644403806b00da0144037804f00a6000c39186750f3e1d7c01e89b50ac615c42c18c8288e30e2c72941898aee15bc4d089a9197626920b1c33702c606242fd81b908e1112e2e78c4687fb17544bb4231884e323a0d3c41f0a75000e028806f00a601b4027806b1e5a000c5ae89c1134a11cc403811796ba27043cd87a10f3e26744d889c50b7e1b246fa40038006201a05fc7611389000e0d389a10cfe02fc0ea805100de014c036804f00d632fc4998091011a1e2c08b89c10dc6330c46a88d100062bdc63482311a1e0c8419581f5073a0c5c4ca4117834e268433f8cbf0d02045c01e89c513221d7c36487670ac62a1208bc681017e0c841958331066a26444ca899d131207b40f2844b1a321c2458586cb0cc20ff432182f30822045a0d3c0bf0e66069c0ea89c10d0619ec5ae8091011a199c33081f50dbe08c446e8cc28e6726944a186b3034e270422a80bf03aa0244049867b0f0a000c46a873316bb1e74403cce113891e16048808d18d208c4190832b066207d44ca899d16fe0c5a0d3c03d064a271205fc991138a069c05f879b16ba26741c589b5007a03142c18806817f331405f805100de014c036804f00d61e147964cc586420cc4178838b13391e163af87e50cf600f44d083251381069e05f81a713120cd467c8784834f02fc0d3899d06622d743c2c9c505ee00f43af87e5136a19ac4d0878518b92d7667789c4834f0d1417a40bf80a201bc029806d009e01ac5ae8cc51342271479680050d0602fc0d380e4998b15dc6624cf9938a0bdc1c5899d19df1e84670c76113912d762b189c505ee0e444da8b5d0079335e6d585bd0852150a62ac5710aea159c4d289a119c22622263c41919ad12be35d8cab0e021dbc35884c7095e3152670ce291351331e2b78cc5934a030c4c444a78186227c4e2426984d2129c3584cbf8ec6271265ec96911362592306c3450c19326e16c806896e701a46758b72992b04ec3668ed099231a3c6aa4189867e0f0c76587990e160622639c42f1e1131963b58968978b2d0c6848c3882431a040904201833e03441004015979a2cbc0c8801495e315ec70b8cb50a7e2484024807d00d2113c5784ac79d5a02aa545c6431e5e1b62008c0111599299e341812080231f2c5658aaf143e319453c8a6715721d8c6398c91158e2a2c2c18c8f0a8227a4062801116aa2f145014c919c3e36ca647c58301861502639ca8b0b0631b62178ced0f1234fc0628b5498cb287c3e58ab9007a3176216858316c715040628b5516c61e2262dc25b055104fe6d0813f0631311601e8a1d142a161c2df8b4095eb1e3444d8af50b9e283c7038a04986b0a340b380689757020c6e04b3b885612524d3c9b7134d2bc6267848c91b7030c607467d83460cbc08945738a4a16f467240d581aa0344578401194ce19f45d588db065e010433e81a30ae6144440c82291786045462d8011015a2cea009c5d100250ea61d48b290bd905fe06a817e8dc32ac455986e1156930ce55f8ac90dc22b12618cf01157d304e2fa800e95bf0f0c19f81b915be101414486fb062d303e17a81ed16ba0bca5feca6514ba27545044bf38bc217943c34bef8642356467a8b4115ae20e405b49d593aa160e5f283910b0527564ea8a5396aa27be06283931a7927565f780c313aa2fcc324864303d60bbc4f787890ec21e6c6f78a5316721a343e54bf397de030c4ea80c5085e10b4676806914a61e240f681a705e21e6c3358321054d2fbe29e85410ac610bc2168ced14a60bcc3c482f706421e6c0f587e513dd160e5f281ed0b060bda583c4270c91160e5f281ed0b922d5429c864880bb019c369805c81d731b42c180eb160e1562403cb550f111e9650e8885143a201c5028a091e4a27ac3d28763174d2fb63b38a0697cf1d8c63d48079412201c50e876112531e8450f4807940a273c5048f2513d6) (q (ReplayFast.packedGroup 6 0x1d844c040bf8f4202fc4a585d912ca19f44b68723128e19846f7895c8cc300f42bc808f0cc225d2391c03d0af222cc047897510fe31ac5a1894e8cfb17644b2808f12ea19f42b8857512ba31c44a3467d807a17644b280bf12960cc43d0897111f21d7c4ae866b1505176605f894b0f4200f401780310e4625b42b380eb0bb222741f2881b11de19f4658894712ae253c4c0838117651c8e05f894b0e4625c43d0803d11f225742c2803d011e382c4ba4723811e25d401e85630ad62574330ce0b12e102fe047897512e21a1405f8947068235f44a740bf92e20ccc330803d102202fc4a7466192e219842a2808f12ea2bec36f87a115ee2c9c65e877312ad1986047897512ca00ec19c894e8caf0cf401d454f85be1a2456c454d85ba2f8a075c031006a153401485d918ca2612047c0eb011e25940178035007a26044a789710b06317470e895d128e19cc2bb8745117e08a423b841916c50c5619f83c31871061e3028d98823317d4703410d868220e2075c0eb021a1f044c0410d92da04344b8894f011e25944b0857b1902160c4c0410d830e04344ae85711842046443c418781d625f43df8980822f0d0c103868f03d60e2458a410d81d6253c335866d0ce619d44be895d129625c40f58343040e36ac3658c0a81d7253c4c0897101d619ac33686730cea25f44ae894b0d9207ac642803c81d725640758953064e00cc01880351ace1952075c98112b2253c0478965006600bc075810d129619d408b87b112fa2e144198119963a1d1208bc981022e1d9c4ab4117930a04344a58675130225643cd8035074a04143b18978821b253c4b8898103d61dec76740eb92b20ccc19889471296307c01e40bf805e00c40f5820b1dd635b44ae80ad128e15dc088408f9302023c049c7611309024664281e917c9023e048809312d2023c0198031006a178c2a78899117a195c4bc866d0cea25f44a589710d7633a44a7409192c202442b5895d12e2158c0478cd881271d944c04091806600c401a8cf0811f253c3358033006200d4678897112c215bc4a3856b12ba158c2168ae480e7050c055406f842a377c19c892e80db0464509406b8d263552029c64708222c4a028c45701d5013e3648b0f0741011e2bd842d1241000e4d28073008e1e6c001898d009e2d744e0810d136202fc4e487a1022e267416f8314809f01bc036806b00a6013c0288f2c811b1df429e407380062634037806d00d6014c027805100e61a3c7964073808e2d744e0404780062634037806d00d6014c0278051030e011c3428f2c808f01bc036806b00a6013c0288f2d030e02344d880731312000c4c6803d008e045453d8a1c80e700f440389a1008e061c0398003131a0a9c4c8866b08d233a44da4047812626a404689b1100e2684039899d008e262401e8579054e264433c8a490cc22702023c093011a26c401e89a9008e265404783a7073e27243b68998811f1604023899500e6024404783ef10ca21844248af70e46033418247239692156c47d89c8830f02344d888071342061c2bb87328ad3147c00744c78b7a334a1e4c7bb17bd061e035806d00a201bc02780530e46201c0c389a0812701bc036806b00a6013c0288f2d100e024c4d041158b0e2952049c0730006263401e89c5132207ac41d80c50fae2d540b889b8811b011c4ca8003131a023c049808d079200f42b489c5132226d44c481eb018620ea046c807134215c40398003131a023404789a9007a27144c889b503d6160c70e8989107602b40628115040a2d5440b89c10c9220dc33c84c69077160c2a0842f19da0bda23cc2df08f1201e001898d007a26444da86db8d222cd2253c9c30db61b3c5874479869223f20c3c0731ed9011e0238990821b1e7c40340f989fa2dfa023c0470006263401e883b11b1011e001898d136a082c0398989011e02340238003131a26d477580ad022a205c41b810d13620ce4037806d00d6014c027809300a2268407c803b0e4619cc153847b0f5210644e2818713810f262e885d91941043601e898900062634037806d00d6014c0278051021a03e4796820b8672082a07cc98900062634037806d00d6014c02780510792377c6d6818f188603e47618eeb1e590f264d0804700e6000c4c6808d00de01b40358053011e013c02887230ce63994441881b022a02b477589b4821b011c039808d00de01b40358053011e013c04980510af222cc08685f5176a15642ad8b2d134210dc06687230ce611e46278112821b011c0398003131a0234047800f1b9208441e6839d16fe2ccc4e4899d019a1e8464588690225011e001898d067201cc046808f0ac6011c4c485750aee15bc4d889a5134226a44598bb5001e0f246e48211079a0e745bf8b331392267406687a11916219440a810d015a14f466082f51af20bca023c003131a011c4d48567136206244d240478ac6000c4c6833912d626c462a8571008d01ce001898d0642129c4d888d1133a0ccc1938989132a01cc2b185670ae226a4023c047134101ce03989c113220c84001898d1c4e26d2039c8d1133a264419389950666262425389b10f5a000c4c6806f00da01ac029804f00a224cc4bb89a913062d0c1ce82150e4619b4374807311e21e3a4bbc93311a226744c88327132a129c4d887ad0642000c4c6808f0126176430d88b100e6) (ReplayFast.packedGroup 6 0x10bc2138069028601cc0b68553023e189c2c7420980ea2adc50e806302f901d655b8a1d007a363c0f6884480871dac5668ab7143a00f402180750ee63a7c754833713be05f42db8d8f03da39520bec03d108a2d840f68dc30242299c034853b09b2188c4b340758ee60e7401e8e9f1d520cdc4ef8845169607b44c98d8f0b4d010e03a87730ed62b3455b876f158a28740be813b0f922b246a988ef07ca0e7401e8e9f1d52082414d85b70a76010c2b18b4b019a154c7b9429b8db20a3c72a420989aa190472a417d82fa00f203ac76b159a2adc50e803d00ea05f603280c51b021dcc32086251d3d01d62e7876b159a00f455b8a1d0276010e1ce876b0ee63a7c75483371696264c2d385b1006e1f1448d402596ee139c687817d0f1600f401282a10faa1f74443849f0b2234541f984b90b422d540a786590e8900963598b7709ce1b8c01e86a7118a234c01283b105361cb439786790a2622341cc849f1a2a29143b383f2804b1b8c35986a7118a234c465882116ee139c2b18d0f02fa1e2c01e87d90faa1f74104886f111a21dc4438025093e164468a859707e612e42d0844916aa053c3a280430cf2144c397827906be192a021c07510ba1f6444687e70d4e231446988cb1042231c43e875f0e5a1cac16482cb04f2144c1af847707720cb402142098ac600f46878b7702fa1acc33683dd0dd21e2c3ea87dd110e127c2c88d150b2e0fcc25c8b55029e16843a286590d4e231c46588c5172a20844698b4d0ebe1cb416582fd04f20d7c104465984b2192e3b38a448b43249c2bc891e8973296c2bc8a9087e72a5c2bc8aac804b12e401243dd8dd20f743c688ef11da2e54462865109ca25421cdc0c510750d9e36f8afb15750d96365864a86c727842b78a9083170794533864682ab1ee41e18798829b0d7c1b081550fd504f622f845d027a01f4062879703ca1e54323864901061974679880b06ca3b8209ec45f08ba0d8c0c58f450d0a04f40798ead0aaa303c29f8351085e18fc312413d88ba0d8c0c580ab06ce04f42a0815f0b42053209ec36308be1174217813d0cb1062e4db818a86c7117c0f28db90f2a0bdc41d83f30106063c0c9836b06c60e6c2ad86590ac615e42be86af14ae202c10d83508d5f018c22b843704da1abc0b88c590c8a19ac3f9479780fa14dc3ca818f0326156a3cac00f00c20ad4405465980d207b422e82f505ee393441d862505060a440b88b61108a197432c8eb90fd21dd43ca879706a215f4756855a827b02ac0ae813d05ee18fc7a246eb94ba1bac55342cf800e1e1a13bcce71415080613b82ce8007000c100483980062fc2017c02f00062fca06ac02f00060352419c02f000629a2338c003005e19c2104c02f0006082240bc00318010ca6017832885ab00bc00182d4901f00bc0018b2482a300bc00181508f5f00bc3d748078006203a163c02f00060b1a167c02f059d1fde0178b6e8a2f000c01785168fe3000c48947ed800600bc7194133805e000c09946f9805e000c37c437180060dc23f5c003005e308a0d2c02f0349142e017850a8fa300bc3e84007805e001a3e6c02f0f991f76017800315dd1e1e01780030f0d1f66001802f0fed1f5601780030fb11ec601780030fe101d6017800300e91df600187d480b7000c02d474580061fb2399c0030fd51c8e001885e8e2f00bc0018b0081b7000c06d46fd884e050c5b0467d8cee1f72330cc4913f518de38683008bb307fc500456586362bf418b448f8f422ae21c6cceb111633ea0acc1590a750c2e675858511510c266758cf482b32e9421940eb8cea2af205fc1ff157d023e04783871c9200f2047c03d0b12030c68c84290a7d00d62fa85f9001d00ce0dc8b868063318c31b402f930200bc4ac803d011e25d44b880350062250c019897d0f7e11cc3408b0f01273c243c482dd17c900ce01a896d011e25d44b8803d0062250c4ae85710f5219e4610887915ee1d8c3b2876112f225a41168984806300d44b68971005e256401e808f12ea1acc36486bf12fa25e401887b5130a1b8c0498e0b0066158c0758b290e2d024e3d4895d0ae219e45ad8159184101c633c8b5a806700f44b2808f12ea1a0c5414031806a25b44b886c912fa1ea45aa814f005e256435f8979007a1acc0478975006601c401888f70eca1d9c4b489570ec226142ea86e316ee23bc47888490e3a0c2c4a981ad129619ec164894f18ba159201ac971005e256401e808f12ea00c43e087650ec616fc3b0896912f2261471180930f121b243698b5512fa25143ce86e30ac615e401a409392e200f40478975005e25643b089850ec625e43b289690b7e00c4587838d071e11cc21784f912fa123c2bc879d0dc600d648a8964805f260405f8953006600c4049803d006a02fc4a98327011e25d4019802f0062212c5ac8971061225f4653832503aa257433f8bc6861300d405f8953064e00cc017867b1709024e18483a7012500d601e8981129600d44a380bf12a60c9c0478975006600bc0188307129e25c4426800503d6206408880ad107500d64c085d9130a1dac4b4894f017e254c193803d006600c401a88a5183e25b44b289351c49176601e894f018602fc4a9803300620e9c184884d1092200c47785d912da2c5c4b48981183e1bf44b2856301d5176601e894f114a260205fc0bf130a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e429d80f109aa020414fcb4513f50a6e50a876115722ad43ce838b0d6600f4553829b145e3c3c72980c5051e1b1c0348ab318ce336c5bb8a7100e323c438e8070853728543b08ab9156a1e7401e8e1d13c20cb447183b082971d840a542798cd63d7c5698e1108ae1c4c7ab414b94ba052c55a87ab053628bc1dc8a15007a0bb470e89e1066605bc359892b00862ae41d385d3173623bc47688f311ea21244628bc30fc60c141db80cf04f215e452486c71566319c24e849b0d4e0a7c0e482ce84f31eac4f08333154e24940d18b5f0ebd052e14d8a2f0772285401e82ed1c3a278452e833302de24ac021829d0d7a30443b0814f15662a9c4928a33157212640d1814b074e0d5463083ed07de09e41b8429b8772285401e82ed1c3a27840b7876115720a6c35e8c1115662a9c492876702950a6e52e876115721e8450a829b19da2ad455c86b30ec61b5c633878d051e23c4767871d07310a6e55a87ab007a285426a85b305350ee650a803d05da38740b780430b220ee43b085cf007a151452d84b919ea14ec4598559185e1044318847d11410ee602185cf007a0bb450a8e1d0a8a05bc2c887610eee296c25c8cf50ab618cc0c18d6485db010c2c882ed0c420e8a176c76705d90ec6558875f137e3dfa15fcd43057d0bb617683a38ec22ae21cdc8a310ca068c65283ed07e20e8c163439993f63dfc5bd43738e520b1c3af83a3026a0f841ae419d833a0b1a17ec76315650bb63c58a47152205bc359892b142a010c01e87630efe2acc24e849b05da27841b182fd018a0a7455a8c670f3a2ddc48a88ed118a1a9c12d825d01a90bf650a816f0efe0bb44f087631566291c01e854105fa0bdc26a828f0dae0dcc1858aa702963c3c7468a2f021627ea1b9ca71114236c400c841115622bcc34488e085db00f40618e970a820bdc73b82cb91420826147801903e105be50a80430b2200f43b387611572082431082ed154e0b2c0618e9714e20bf41a3833b068a198439f816e85fb1d8455c876315662854179890506d6076206cc7330fd60d8412d825d0fb203643e642ed808616443b08ab90412188454887631566126424d849d142a1d9c523892b007a08dc4528a5d03b227841b187a119620dac40b88ef074221cc1f28ab5180a362433c866d083508263b08ab90ec62acc50a8767007a38744f082cb046e15e452e8ea30a761e8419982090b9e156421b841105da1ef405e815885db03c40828ab110e20a9c538420994ba0ccc3b08ab90f42184402187631566126424d8a47125600f465888ed11e220fc38e81d906d60db41b788170742016c4478ab518ce229c07885af054e166c2898135058e1cc2078c66b1ebe03c456941d9948e29743d08cb111da20fc4148ea31256010c0ec82088597278402187631566126424d8761157228543b38a47125616445538a5b124a1e7c0a583db07161e243df8ab518ce2ddc4768829107e231465282030efa1fac42b837306ba07661ad85950e2d052e3cf80430932126c523892b14ba3a8c19981a3029623b447988f510522f0c3f1875f0c32186c1f683ef0b2a0db440b872906c2210c447825b03b219fc28a42c98b12150a150c3e500521d7c0668ad31b5a3dfa14dce1d13c224941998cdb02433d7c3af404380861d940904209948e2974751835d18a232c20aec3a518ad04860908043092e00f45088a9d0b06062c217815d19da1e6c3c4418b807a160c29d8541018a2d8432481ed03ca0bbc034807d0f1213646138743090a18b4278852e82bb010c5088121007a2a74216842f14da33b40ae806916c207b4335883b05e2030c190817d854e27720aeca9d008600f45088583085e33b42168a6d018a0e6c29e82f303d6158c19087e513ed0486021803d0eca284454e80758b06294a039c7651999010e24b803d143a2adc551876b00e604840218e391a5604ec6c08a490c822c62021c03d143a04846f289e7156e125c021807300ea1e0453b857700961dbc56286b30ed62b340ae878f11de23b447888f507ca231438e87e30d4e05f4564867918de0a9c39681eb16360c84601417d807a28746f289e7156e01d43c08a770aee18443b78ac50ed62b34390813b0d9603146c08a490ee619041f98a4f05ea17ac2f6825b04b20bdc31283210fb20dac53287e5108207641f5415d8ede2b143b5849702ba00f2090c497008601cc03a8ab70ede2b143b58acd143a00f4725812102bb1f24351813b0d9603146c086411c9a0bdc527836b02ba0d6c2d388290b9e22ea090c76b159a392c5568075156e1dbc359803d143a1e3c47788f111ea0f9438e87e3024204ec36580c51b021dcc29e842d0c82293c2b18a7705ea0bdc312832106d629943f287b3140235ac4f341218ed62b347258aad007a2adc50e8ac900e229dc640842d1d2e32d453385630a822a5c72184c10a8e082c0c58a8b086e0124262807c80eb2adc3b78ac50d661dac566803d0b62135c2dd8aad1c9604ec56487c91a1e23c438e807114ee10b45338a8a80e701d4039876b007a2adc50e85a7108a07ac0f2817d0c8614ec2a0866b0242158c0618e3918dd05f66e186fc80e72adc50e803d00ea082442281eb140201cc14d80c502f90a6e3b5803d156e287429e85410ac610b42178a7700d2277c69588f914c901ce0f2803d05da0ba429e8541085a) (ReplayFast.packedGroup 6 0x81447c89f481b700f403a818b084e1e6c3df814b152901de30880130086125c01e85450ba201dc42483e50a8e10dc61380db02e601d43cd818b085a10bc0d0827787b61efc078814b0102325c19082038fca27fa0d0c1730ef61d843b1803d00ea1d9c3cd89d50f9608140d083211a4a27320d0c03d0ebe19ac54286450b1e07945d982eb144a1f94314407580ea00f20a5c03d0b0603c40a583210686062c3af842d1f0905ce01e858318ba31b45ff410182961e22078c03d0716241452f82f081b700f400980430ba201dc1f28547081e13942a48b951212080c3b08a1f0f3e03c450d81a107b6036c4a18277141612ec2d686790ebe2f9c28886790f3e1e3447888f30e3a2f0c13d814502e6040441c40db9212033450b8add18fa1d7c329832103ea036c18d8a0484ef174401e8943141623a44558af716ee05ba078c0130086174403b83e504061d8450f8611092e00f413b80f1161e1efc3b18789143212dc5f28a0b05ba36c46148f0881e3004c02185d100ee0f941018761143e1e7c2a38437141200f43b18767143212dc5038a0b074a36c450b86811f2603c433386df0eb6324c0fa89eb16ea18045024277807a10bc2e384d908e6148c13b8a1684f30dac5048a1f1212010c1c18a0704f20e944768829107e0d741ad85950e2e05ba150c68d190906863d48547086e00f40d0894301e20a6e33c8a0a834328243d487210a8e10dc01e8a1715ba339c7228d890342282a101c0130d92286c3d486bf14322d540a786b31212010c2e8807707ca151c20784e50a921d8450f8c7b1a2a23b4414883f118a1a9c5f680d98932080c38b859501b10686216869119be273a078ce450ebe180456b4077808617443088013092e00f4477807717fa03c40d086bf0d92286450d87a916ee22120d0c4970026184402185d111de00f403b8bfd01e222bc42981a106d60dec5878a07085e171c26c87610a0a287c3cf8d1f0f1a165436f835f04ae1a8c3588a188343125c009861100861744477803d00ee2ff407888af114606844848043007a1efc3b087630ece1e2450f8a19140e16a45f2879f0f220a9424c8ca504e21faa0d0c5d114361ea43b08763143e31ec3c640f18a8a00f42c1838b0ec21d8c0a587890ece062c3cd87bf085a10bc21380811c92163c29e807d1cc60b9c53c8a031bde27a203bc013092e00f403b80f1033b33b421786d3031503c602187ad07b623bc2e880f082df1d8c50c4077808601dc2d684bb0b521eb447788af0ba21844009803d0ec60a6c3598b550d92052c4848a191436126c0ce8a0b02de03044e781a30342186a0cec8d5115e19e40a2819d16ad0a6e3b183db0a8a00f43c487670ec21f2c25b8279040a0a6c4a6800917661a042c78a84853700f425b8a7911f2280a13cce6b143d06863b187ad11de219442985d1007a2d54364814b1212286450d85111a2a282c50f816f0182273c199876d140e0e6c194837307dd05be02b803c82972d544f7803c80ef1eb447788af008617440098619034601dc3b389d319621d844f440778f5a22bc2e88619032e228c2cd813100ee0f6c47780f18ec2287c3b38e6a80ef00f42c18c8f018610bc41d8ced03da3b52009c0430b2200f450a80770b52171c2df8ced154e09e45488c1d15a203c452e87ad0026052c55a816f115e33dc30e8a71032e357c5d98f7f15c21d7a0b7c76104f22a440218591007a01dc2df8c1d15a20f942a3840f1092052c55a8013154e03c452e87ad17ca09c450a85c719da16a44958ab905361d8c47688f3156620fc5e184990b3633dc30e80a114e2065c0d08d5f0e662ecc4fd87cd1b2a28ba009c03d00ee16fc55380f114ba1eb413c8ad10086164460e8a91142a16a44f0816f0666004c4578a2f02960a8455a40f1807a01dc2df827915a22a9c50a85c701e22ad43d482ed059e2782176c03d00ee28542e38ced1c9109e601e80770b7e2a9c2e38a1502962ad413c82ed018638a460f8f0f14e23d7c4fd8a2f06560b2a176caa7156a1ea450a803d13c22494167c08113f63dfc5a2427982962ad401e80770b7e2f9450a85c719da16a4021859114ba07642e78a5b04f20b3c17680c31b1615f42ac855b08222cac75642ed94ba27ec55a8aa7175a2782167caa70f5200f450a8c1f13c224946b741d994ba2ad40ec829b074509e613c8f7e85971ea46fe429b954e2ad43d48b7705f9076655387a9007a285447688f3107e2f0c2cd8baf02de04c453880c31b16107c17b81e1158d05be55389e1124a2e820a5c0f114ba00f403b85bf154e1d8455c879f0086164452d872117ca09c42d4892b0ec61d9c5598a4709320764658836f11da1ccc02d883f118a23342cd87170d7204d437c86a681e300f403b85bf154e28543b08ab90f3e010c2c88a5b0e422f9413885c719da24ac16e87bf0ec61d9c55980811c92291c24d849913f62784492840b066a0cdc517894911de23b44798849107e2f0c37787e5194a07ec3fb4077942a010c2c8803d02de0bb40a580770d9e0a74062853d0c4a3a342a0857b059501de50a8761157200f470e89e1156a1e7414d80f10ac61d6449285770a7a14ec3b18a7109aa1d9c185841f01020a3c03e8471002a01da14dc03d0a8a173c52d84b90f8214ec31784d511d611f42ac40f1942a1d8455c8ab50f3a00f470e89e10536)) (q (ReplayFast.packedGroup 6 0x279c54b893b146e130406b8895113a20a441f884f0b360c141838135026e0d5c0fb883281b31e6c50e803d018a04ec71c8e911c6e00f42c280c5027633cc06189e71c4633643c084f9157e30cc31e86910b7a00dc1458e55140203bc51b8d5b03fe2e7c5a488c1127a2a5a04dc013156e00f42168a1d01360364078815d818a3bb403440f1807a10b429f8585096e38da06cc067007a10b425b8e370b0a33ac29d409b802600f455b8943157e28740128a010cea10b404d806701b207945788a9701e2030c4f3810d8ade31ba078ca1d007a2adc012842d12862afc50086751dbd036601e8ab7085a192204dc013156e00f42168649007a2adc4a18abf143a00945008675085a07b40348edd124100ee61380aa804b07ac3488c848027125c01e801300760094216809b1672284a04dc075031500960098497007a009403a818b085e33b40a5879b0026009401e849700ea062c2178ced0296160c213809b0076036411b87bf010203c453740d9807a009400989d5092e01d40c5842f19da026c01d80d90742081453788f913f1036601e89d500ea062c2178ced02961d843e588a5021a273406c875f1f0629d2086c1eb02e23b3c56a40d9939a1d7c3f2867913fd009604d803b007a282c50985bf021a273c0ae80250f120e843cd87c1143635cc50440258086004c01e803b142616fc3b18a190932126c24e8761143e04344e78a0b1212026c3598b550da61b240a78a1b18f619e43ce816f17fa1f044a287670af200945038a0f11da178c48a8829107e231406c86a682df1e746b7415d821a273c505809b002605745aa86c9071e286c50486790f5635ba0aec03d0076284c2df801300861d8450f87630ece05bc0ae8a090f4206720aec03d0ec216fc587838f085e057432185410af219ac6b8866f0d0a01720cec76117c209e20b7c03d0b9e178c5078cf50af2156c0b38cd082bb00f4033806509f1043601d8a13188a00f42c385bf1212026c0098043113e045429d80c10ec202dc31d842f00d2287c0e1827102ba1d8c50c8767093a126454481330219057601e879b0f421e245878bfc821b2a2401e81150ec20b3c50f85bf0b0e14ec217863b0cd62bd447788ed172a20a43af810d0f121f047228bef0d0a0e8472d410d86d62c3c4d5835c8137004c01e856300ee282c01d8a130b7e14ec2178577139e14f4060806904e21d8450f8b41016e070c08a863b12121d54021876301361d9c50c82cf0742013c544849d09322bd41b58a090266057204dc013007a158c03b8a0b0ad600ec50985bf0a7610bc2bb89cf0a7a030403482710ec2287c5a080b70386045431f8a0f12121d643ae875500861d8c3b38a19059e2a2424e849915ea04cc47788ed10922e54414809b021a2814623821b1376053612f81d2821b0ebc5ba836101b707d412b81d28137286c50b869b1762043421b8a050aba033461640778ac600f42c18d59168214ec29e8931072e001421780c500fa33b45aa806916c207941d0869b05e223ac767824917060a4c6b2825f182500ee0098497007a184401d85670ae201dc56d89311416160c70e4077807a158c2168c810a7e2f942c18eef1d4e283c03880b68077004c24b803d00ee036c507819d00761de465b4071889e309a01dc077092e010c00980db0406125c009807701b605bc24b8043002601dc06d8a0b038a06743cd8a0f1212184434f849b09321d8450f803b0f7e286c0388b770d6e1a8447688f310522f0c5d781450b2a1d9c0a68a068077282c3cd80130f9600ec7b68a1701361f944f5409b802600f42398c590d1e20bc32181e903be01a404d84270176269c007403b941200f4190833315ae2dc401d89cf10fe1a3c62384fd1f2107160ce879b00ee125c021801301b6283c01e86b316aa1afc364814f1432286c24d84990cf2071403887b514121d7c190833315ae273c43f8c39139613f462341c58cf224242e785930baa175c50f87b514120b1c1268c4d1ca2273a0cec077092e010c00980db141e00f43b1819d0d662d5436485c9196e282c0e282038baa22120e2c76100e3286c3d48a19143e31ec0388b76833b010c24b801300ee036c01e876314321264484819d0f1216a42e38be50ece1d841388a07143e1e7c2ea81c507b6080c13b82cf0f1a23cc1528bc313d61d7c30c82d9064231d2167ca1f18f61a045d342a591da23cc41f8bc30ebe32942cd8619066a04d441c42778f3e184401e81030c8a282c1438f0914362ddc2718bae840700f43358c930c8a07a44f541c58baa1e7c5038909141239ac1d281c511da23cc414883f118a2f0c652859b0e2e1864399805b026a0d6c37c88cd07c61a9c3af87270d71067603b84970086004c06d8a0f007a06742178b0f14121eb43b08a1f0baa09e20cec611007a0674587838304062f941468648840700f40d0c541105a19220cec03d00ca171c66d84d90a8214ec2be86431ae2334402e868f0a5e259c278856081b700f406d819d029700f4080c5830201036e01e86110f3601d40c5842d085e109c06d8277034103c607883210296080a0d0c03d0b0638743bd876100ea1e6c30889d50f9608144e6803d0ebe19ac5b08645018a02e40f28351134e05cc0d087e518fd0686539867513e105ce4178709133e003a06dc03d00ea1d840c5842d0f3629ac06d89d50f96) (ReplayFast.packedGroup 6 0x28dc01d8a77143a00f4111854113ce02b4051c04101ae04446858813102207dc017caf9021200ba006c03f0eaa1e6c3088013007629dc55b8a1d007a028c71c8e91066e04e447283c3019a07d4052840308120e1c6d581b119d610bc603817b001a2afa051c013143a00fc0388a010eaa00ec55b8497007a062c051833713be01a4217810c814700f424b8013156e00ec01f875500e228040c58ceb01461e6c50e80431a561da4562849d0936034436f870d0e0a1c2c2fd8abf08c601ec0078f6f13ce067420c8a3102dd06760ce803c81a300f467580d1033b05442a040d1807a33ac11189e71402184420c842f00d20314524830907e6034455f8681122e3e4a068ca771276366c6518879163a042432a854b176e0344391418b943a1e6c53b803d00ce018c0f686cd11b2395462c89e71a562afc020864908323c540c5819d0e9a3bfc29c853719c9067653b85050a3e11ec43c810900f60c043cc85cf1d5d01ee1e6807a8317279c01e86df0e7605bc0bcc579119d05be53b8a971b3619f43e98ca28147287401e8427014605442a08ceb1b063bb2051c03d084e28743cd8e391d222b7c19b813911ca0f0c4ef8a210df613e420485790362310a038c03b00262adc50e803d03d601c419c88d91a2e35f4342868f1c723a445138139179612c41e183850e3201f45c58c4280e3004c50e8ab703d61d54308803b14ee010c01e8a3700e233ac0c489e7014605bc21780690102031453282f719ea39341b58a97149e05e4750839f108e165c64440a3956e287401e8ac91d2202041a1842f19c62cc40bd8ac5157e035c5888b9d0f0501c60318067143a07ac3cd803d01020624748804b0d1e04ec16d8c591ece093c1128748807f004c01d8a77156e287401e8071007e10bc0408a65031235744f3402f8a8a004c01d8a7713ce15dc49d8043146e130406b8597054610e40518007005d05e60f58eeb1c9a28dc6818a4e807f004c50e8ab700e207ac3248013143a2adc038816f15922cc455f803d007629dc06c81eb0c22010c2c8803f158a05e40bd8b11117e200c3af832115ce29dc55f8783019a11042a28a1d007a279c4cd8be91b1228dc09c8bfc82f700f41f9853a82f3287455b803d01b207ac26b80371b4e28dc0bc80c309d105e655b8a1d1c620d3a0b7c1eb0d1e191a077c0370a8101c6009803b14ee2adc50e849700e203bc0a8803d143a03647ad853e821b1b2c2de810c82a300f4062813b0c9207b46758069021b149426c40ef802600ec50e803d013601c40778013007629dc6378ab7143a00f408681ed1b7504365008a1d007a23646c987e481df004c50e8ab7007a10bc5008611007629dc2b1875d0aee279c6ac88db0186325419d834519d628dc53281ed18b2393417b8abf149e0dac2d18ebd073e239c423884909ca0b0c414886506ba05441f640718026280401d8a77156e287424b803d159201c436f810d02de10bc07785630aee279c6ac88db018623641a28ceb1c9a0bdc51b8a650522293c1b58283059a1ac464c86a3158903be0098a1d007a00ec53b8a01021a026c0778a1c82df004c01d8a771402043450e803d01b21f94637832115cd053e01e83f30a7d043655b8a1d029e00f2038c013140200ec53b8ab7143a00f4038810d029f07b46758223149504363598013156e00f4324842f0026287401e803b021a36ac72486dc821b004c5648a0114ca0b341988ab7007a00ec3598a77143a191434d87e5000a030c46c8e4d05ee28dc527836b193223fc3508861158a2bdc3b48491159903be17a83210fc901c6009803b156e287401e807103da33ac11186dc80e3004c01d8a7700e2287401e80ef146e23644f3857718dd03c6062862481df28041958a1d156e00f42178ac9054e279c06182f70c4a39341b58a6519fa219c527409b81861b72038c03d0026287401d8a7701b201c404d8a3681b315ac2bb8a971c2e279a04dc01314020cac01d87e514ed01c65008a77143a00f446c8def13cd00ee0098ab7143a010c24b803d085a026c06c803b0b0a02c433586830d222b9401f89e7158a126c24c810d156e287401e858501621a44500863d085a2b944f383350d1a1a0c01f8f17158a30cc55f8ac90cd61844359846b152e14fc27c807100ce0a1403e86f1101607d47c788b911822e54462884f11aa1a9c67e872d0e560a5c19b8513146e2234581830702f61f6201dc0d90136004c55b803d085a2874556803b016219ac31e86911c9e030c17b80370a8502c666c803c8077004c06c809b156e00f42168a1d008616442b1857b0b12276401d80b104162804637867b15921504062813a8163279c54b8ab7143a00f451b84c1065a035c44e881b109e0c1c3af866b0a8202b408886470456027e0f58a008077010c2c88013007a15ec4ec8a970b12158c55680d901362adc50e84970b52135c29a80370b9a053c0af803b1c62355c4c3809e80772ab455b8a1d007a247430e88af07ca0bdc712802903ca10dc066803a813f004c4f38a97156e28740218e311402355c51b84c101ae225444e83e5107e206c42788af0b360c1415183070c2e1d7c0bc822b09ba04443ee809f0161036604d8013156e00f42168a1d008616443a9875701b2150429f85a9006e15ec2c285891c6e397c74289d90d7638c45628a010eda127424d8a4f1aae))) (q (q (ReplayFast.packedGroup 6 0x58e590816283d31a3421685850a4e0b3c24a81e900910b4e5aa80c10a7d0b3e2c28ceb19010b1e1a48c16854b0cdc292851f16fe2d9214bc2df1b690a560dc85bf0b0e131c7458da90a790a1e03389a284f3003c2fa8d0084ef35d43034207840e2cc42158daa828f0b4c266814684e3144c02d889084c70fec5644259839a088212bc0071cd9093622c84ac8493172414e422f845e243a11ac3411c8e0c6a117c919159e030c2b1853f045e159c56d8acf085a2a9a117c919159e2b6c2b1890f018614fc2168a908457115428e849281fb021c04180fc844b31ec50f8a19044a1d945084225800e10b44a18683187e1acc00a86a5141e2324478889a81270c940494205883a1912101c681095d07566098d6483933b6c2178080838f025c358865b0bbd0176032842f00ba07166b88540833f3294411819e83872c3c11a41a598f22f3459786870e0e155a0cecc110741024e36487bf08e61a04587804f0125022e220808a82970e2c0a540b18d1a02c20cac25b04b219c20c5cc2f030a060c18c417b81e63542011c1c70045000e5db800281231a442e48090808f1a4465b804701232d5404841778c0a2ee201dc1ff007505d61a38e1882df01f429e4151810e020c7a8414f85de1502086c29d0f122f9416e840a81a30e2c4df87890b8e020205fc6eb145d029622e8c2681471624058409f81860d1c0f582f4813b11041ea4043885e0d9201dcb1717322cda017c28b17d5004e18880aa801b018c7ca82871629001e01e80430026287455b803b14ee001c33587530eb61d6433f86790ce628045648abf03d602342398c590d9a1aec5988a37027611a45628427018a299424e849b093235ac72682f713ce012c527836b073e00341f583ed05822474127830903ea083c54b8d29013a3a84423859710521fc2006ca3714ca293c1cf893b10ca218c42488291a520d6c1ae8259039204ca003c013001a2ab404f89e7005e28dc01d8a770ae2001c7ce409f802600bc51b8ab7143a00f406180a306420cac04f82f481470034009803b000e29dc6fe8aac805f001c009803b14ee00345568571156e28740218497007a00bc53280a301863bac45b40a394ca2ab42b885f28137030c19d857d181d0236347803f867235f2017ca1d14ee2ab42b88ab70b2200f41ed833713be01c4217803f1dd6355c1ba8a4f0a8216a40468473005e2b345fc8e4f14ee2afc0bb803d01fe385c54b8eaf172e220428c88950dfe05d441f8ca50349023650e8ab7007a0cdc4ef8071007e10bc6dc854109ae16a46ab8375149e3bac50082fb14ee2ab42b88591159220040468acd17f20b2c5d78335115e22b445888ab13ce0f9441f871d15ee385c2cd8c250bba0ecc54b8137100e00a2046c33713be04e447284f513ce385c72389d9184e1fbc32e8b6080e310ec72a403f807a2adc50e80c3085e00fc1e186dd03d63b3c324803717162ffa01fcab7143a164401f87f91db61dd201fca1d013600f2003c00d00262adc50e803d0f3638dc72f8e85000e0cdc47289df027600bc06185fd101a2d84340822103ca01c4731402f807a0cdc4ef813b11ca3bac6ab8db9007e36ac2a08473099e25541104007801a004c7428e370eae00ec53b8aad0ae22adc50e80430b22125c01e8007005e0794312806500e3019c4bf402f946e3a1472f8e370f3629dc50e803d005e2a5c4ec8071007e15042e68473157e045c2ec865e807f00fc01e4071952e28dc7428e5f1c6e29dc50e806500c63a4c50080710c4a346432089e70c2a3d4c55f407180c6019401e853f1a32163a017c03d146e29dc01780651d26280403885410a7e362c0af816513ce01040468c2708b215542a88ed91d960654287408d9d26280451b80ab0c4a03342a989b70aaa07545e38ecb1b6e02fa038c065007a109c31289df0c8218fc78482d707ee269c0c3800e805f00f4017803f885e36ac78d8068805f04ec01e85411b1617344f38473099e2afc08b895514022224020802f184e15844db8e99001d00be0ff802e800f004c51b800d1d0a397c71b8757007629dc5568571156e24ec50e8043092e00f405680c3018a279c09d801d0c2a280455f80411ea607fc54b8d0b0ed2033406980cf158a127424d800700fa309c213802f886e192463b81d5045d001e01e81c303ca001c3248b190f0e156c14a8888801b004c01d8a77156e287401e803f0f361d543ab80711402003451b80a3085e109c05280d1015a030c062853700fa279c03481c3008200bc54b808d1a5636ac086402f8026279c51b80d7005e0442046c03d011a23ac304410d943a2adc0f28acd1c720b7409d8d21052631645628263157e070452740d1814a287401e8427085e28dc5008a7719ea2a5c06886251b56075431f8e4913ce01047a980d7157e2f1c0fa8c2a81a3029401e8cf5084e1e6c50e8e9104460d441ef8db90d02245c17540a5943a00f42178a37140229dc29c853319d6360c0f68e4d0c4a293c6958a651d22316455f8e711d7a17dc5c740a380e21d5c3aa879b0c2200ec0098ab7143a125c01e80a501460fcc54b814f1c2e054471c8e910fc2356c5a440a38026287401e8a37140200ec53b80d1015a030c05189e6805f204c017881081a3287455b803d19d607b42de853f1aee161c3128350814b004c0388a010eae1d54009861102f6) (ReplayFast.packedGroup 6 0x73601e8a15143a16240e643bd941a0ee625b8a0a868312dc2168589124204ea076c0ed06820c6a1d3cad3131502ce75680b301550e7e3db863487330c040c3870d001d0d9650e808d156d0d6e382894086a72ff401e41df83be391a158cee9141108961c58100840f3bc435241cf88161e220e6c091190104ce099859c837b1dac01c419b9e3a29720cac6a7032a1a92069c19b01a60eb409a830710921ff20bec1cf1f0d052e0a8821e825b02ec4d3401b89ae006a03ac0070b3101ce16d8292807300e452c8a1100e60cc419989f713ba01d46b6803c80eb28440f58a9c80e72a8c0398a9b142201d42b8857514fa29b44ee8e970b062a7208dc33b19da04b461b4075954600e452c807315361eb4508875f153a01d401e866b06ca33a44fb40fb8af632ca077c0c31ced00e6508803906b6081c07d8aa080732a7401c814b154500e6551803914560e2c0be80ee807301cc01c822f151a2a6c551811b1486052c0de895b0fb623bc1f28b810ebe277453e832b06a506f63b08aa4829701cc54d879f1b0d046e3b38aa2807300e407dc14b154500e65508039040e0d6a01cc07315362a843d4803915460e2c07d811a82971efc0a58a9c82371d7c53e832d153a160c70e89dc80f30ebc3598256807301cc54d8a2b056201e40de8039044a046c0e64039866e117c22e821b043a376c01c8cb8839b05f453e89dd188e13f45be41bd856228ac0398a9b15421ea40de8215153e19b40be8a7d13ba387470b84d3010106f603c82b114562a8c03984710716073454e81ed0df606f46f38d08837b0cdc4c18b4b080203d40de407980e62a6c03c811b8f3e046a03cca2b00f20e621cdc5fd0c0d0e660be8a7d10fe277203cc07906b72a7c112866d154101e633582b114562d9c10a8207043a27dc550867f14da2a7403c835b09a22d2a158ca2b05620e6403b8dfb154219ac5bf822508be1992112ca9f0cea089454e439994562394552807315361e7c5a1817d13b90ac64728aa500e62a6c3cf8b4313ba1c841cc817d80e62a6c2ba875f15460cd450883a708e101de19b831680e729f403b807302370e7c55240778562046c52c4073953a0ac452c87a1073601cc53686790ebe2a8c03b8a1080e72a8454e8073145605f44fb808d142105f654e807314560ac452c87a1073629b453e867f142205f41d8c5870676236a039ca11073629b403986790562296419387a114fa2a8c452817c80e70ac452c83270f420e6c5368a7d15422a8c50888a513ba15dc3af866b07622a74039864487670bdc17981eb1d990ec61b283a7953a07ac4fb4353813e27da0d3c0b700fa0d4a0b7c1a702dd0e7e3b08aa2873700f466587811539046e08d8a1085630ac45084399954219ec33c866d13ee29b443a8a9e87071cdc39c87c30d9e0a7458785c5036e101c31a82bd0326140400743758f8630240e143738f822c3c5148403036e326a1b8c7c30a3e14940078dab1d960f1416b8ed686cb19fc33a8a6d153e00dc54e435f85be0d0c2014207840e2a72159cf9f0351081e33d867913ee29b41a1820685632a8c54e87c1029509965e68b2f19ea17e46ad4225822e27da0f7c44d16d5060e19b8b7f080206f40c18cb8838b2d4c0b741ab8372161c2638dab1c91046e198833313ee06244ee40fd809a2e4207dc57501df29f472489dc81cb1a4466c4057807a00de3418103006e015c35f842d1662287202bc0370d06040c2168f7701f635fc02b826501ca019478b80bb0eca03bc7b840e58d0610b401b8b311eee039450e40fb806e10b4598868306c901e6384807881df13dc25940378d0610b4323810302361b2401b81e5143900de077811b0d062a0c7118cd90b1210b461f8103027603142a0803705e60d4407e815f1b021aec3648f7702ca21ac055877501f60ef41bf40ef8d06040c08d813b085a0d7c0d580ef0e0a20f461f8f931446003c062845113e506ae341810302361aec09d86c9085a3ddc1af80ef187e03146c085410eea057c0b2837f061a0f2c3848bbe82cb0acc13540ef8d06040c08d813b19b21624216864703ca086c49f8353177e36440078b7f03561cd439c8d3301de101a08dc68319b21624024842d1eee191c081811b02ca1b4c35f8b5517ca150406280bb186a05843b081c506be13fc1a9877705620efc20341c58d063364081816516aa10b47bb8be50a82031435f85891c46056c11241658d0633642c480490236388c2168f770c8e040c0e281e503de1da454386ad0f8a03142a0803702ca057c17980ab0cc60c4470986fb080e0d4208dce23085a1a0c081811b1ee213bc70141ef8d0610b432381e51eee040c6bf8f170a823cc47b8807c838b1a0c66c8589085a3ddc323810303de30fc1b88d7f1e2e07121b8c68302061ab433142258ec208921b2c10306c31b2450e435f8d062c8c2168f770d06191c0818215043607bc66c858900920d74062807d1f4a01a21aec0ef05e50d6e341845701ea03cc2108f4f082d0d5e1a18d7c836701942bc81b286ab29ec04f89d0869f20ec29b8648869328fc29e40fd8e0a2efc709821f01fa3782194c42f191d0c1622c8dd085fb368c7a5800e85db27347cb40e993f228b45098f89154d018628f85250f8639846d5864f030a06dc03080e8843315fc10c42d9866a317a10cc4570d0e2d9c10c80f30ab9)) (q (ReplayFast.packedGroup 6 0x2b5c50d81cd141601b43b18a19093a287c3ce8a15058e284c28880dd142e28541638a131212287c3b38a0718a60be44768133083103762be84a50d0a2f941a4406d839a282c502849d143e286c3ce8909040e2e4c07f8ad707b6283c2b58a15058e284c03685110f1a23bc47888f30ec60f9438e8bc31432037413d861b02ae143441c42c78b7e161c29d842f0385081e1038a14855b0b7c14e87bf058d081e1568207093a0d8463d420797262c7c50682ad040e282c1a080e8840f0d84235849d055a28645068a1f17260dcc3598ad714361e7433c838f1426081c5ad438f8372161c50e86d50da614ac240437b8e263d621b9c49d06c20dcc308815b0d66286c0e68a0b0cf2144450e86bf143231ec3958207800e081a0e6cb93039a2c7a1b9cb1f15ae0c845098a1d0da6021c0428d2f06e50b1e1c782c686eb13e4060830882571f0c587838f06f60a742e18525061e37c45dd837481c711e434982df057604ac38380e289031f045f18638888315ec65a8e1708ae2f34024848d099e13cc296443582b600dc50b8abd0cf61d7c01b8321066a278c2c488da865f332c3c040e981d20cbc216869115c600dc17083171672246424e822782b63d8a074c03705c20c5c1978691085a2b8c2da86d30d662ce41138b9305f61d840ad8ef9142e286450f8a0f01d23c34212c8ed073f001c6d2432f8db6287218bc69101450b863488a82858701d42ea8a12855301f4524880b04be13e2143c3e50ffd096e6d089d7063108fe3db8085010e147c385839f0e9a1d1c0dd868f00c60b8211cc32f008219dc220867d1a8a22fc4608b950bca17841148059101e096c5e482c303fa0aa20c5c5f505d1047628f80870f7a1e243b0876719da0e445c6811d050e0b8434c83d3090e1d3208ec51f010e0ce418b831903162e241e9823f0239062e19c851f048208e4253811d9a2e18d4317811d03150a26293874d0e8e0a2434982e085d31ef43c48579013214ec0b382e90e4a0f7429384811e650ba604c81670af21ef42ae8aff084a3342022c7091282267c007851f008a1d2a0a8c68103d211cc1ac8c59051a30d40348309086a30ac0a889f3042a0b8400787090a3e1d2a10ec2f5031618d44d7849282470e4417481230d122ea42b281f082472fdc09141738af2069429d88b3001e1c242578173043a32746fc815919920c8c5f044b5810e147c383874d0e8e0a2434482e089670cec78944b188ba105a257c68102e512b603d8636890f121c27d84d889531f0c293868d097a1d442a681c2894f147c2808746882b1054656442587d633b21bbc4bd1e2a36ba175c4b70d1e0b7c639864282d7166441186188167385c213857d1c2e3564269849102d6057c0f280b2840b0bac79d80f5078905f610a8a3a81ef10940bd400d806e11cc3408359001a1a043218c59006e03dc73d843505d503de043870711be198a006c37718b21a041dd8151040a05f41b480f702821c247a880691f2613c4006444383fe3bca1acc4270c8509d609988ed0e7904ce2ea80070de620fc46280750b3a329435584c3026a096c13a825d06b2016c3a2850b02661e4c3ee88f3088613b2252c6851e3d052e261805a823700dc04f80c3065208c464785831076327c08d81e50c7e052c615445f8af610b465a8f751242160c57880670921111e35b86b50e65016e02d88cd0d7111162918b3a8877158c7558c811261053e217814f12fd109625e84251a9a11245a08bff08e6105c2aa8d50883b10ec20e800e8007389468385d115a61b845598ab113c2111435b86b5088e000a1dfc57b0a790e6e18a8155066e1ee40b1839a862708bc1cb83b11cd10b3e7c289ff0cfe29d213bc07b0e2209dc22f83130ac107a60f483bf054304ec25b41e983d20b3c36682a0893f08bc3af43bd942615c41de449d8ec2287224dc21b1645126639684bf0e610c8e5a182b9130505e6788817883331a14191417f833205fa24bc5f51659124e2c8860e892316442e644858b221dd223ec5910c1511ee2c885ca802f164400b44778b2212d20a1c591096500e60a1803888ab16dc01c44518b7600e2226c5b90071112625480388877180c01c442b8bde00e220ec5ff0071106e252803888331d9401c440f8ee600e2203c76f00710fee00c845d05d5051e6a78146840b006410242e381060b8a013c363004d0fde48b846487e3021c5ec43559d2233f2191c03f06a905fe2f2817e80770c8c01d43eb80ca15ca1f1c06512890f864758530824f187c09343df9d2217c21eec58516e50f5634785da85b319fc16c42cb8cf20b2a06ac3230f4d000600080d4879b058c40640e38d16038a115c6870455058e3db8162878b0cdc65c43bf8b1227f21cec7c1094d0c762c2886c84e71c145df41df8b8e336a011c2730045064e2358f7a81db169c01c405f96e2282419989cf00be0734505405f80be283c1df806d045e284c01e8a15143a22145048333139e1eb45b88ad7064203b436f8afb142e31f45d385190d1e0e7465586ed063a109c0ef40ed8f9e1e3450b88ef0c020f9446b405f96e22b5c0768a090666273c6c28b7115ae08445048333139e0f143c2819309fa017a1e2c3c515ad03b656b8b7114120ccc07689ce878b21fc01e43bf8a8a01b41178b7115ae07d410a8a17077e282c339865e877f2dc45048333139e) (ReplayFast.packedGroup 6 0x2a3a037c02100b61f2c3c4846f0a820bdc2148fa0804316fc2c2853c802b002400580c50042077c034806f00b6005429c80731dca0124090857b01b61a5c6574073802a11342d4800900de016c062802103be01a4005814d049206943b38779023606940f3869305b601cc5c4874912f6053a0bac8ed107e01d42ea8aa6829f15ec03e826f089e021c0418d5b08fa157a0a6c00900b603140ef806900222a9c2ea81d881b715ec22b84410d16081a00ac00900de016c062802103be01a42bd800b02de10640f080151dca036c090c1a50237350c7cd40db961a036c22b8b6c802b03140378009004232d40ef80690af605bc0f0841900b6005459f80db053a1a4c16d807303a2097c127848909061d2c667855881b71f2c0088aa70f12175414283a703ea074a037c0c5001200840ef80690af616fc0b781e10ece01bc4598bb5001e085c0a6406f833a002c0048b390b7e2ae42bd816f04ca257c5698abb1b7a23b44628007156628bc5588b0900ab036c35540218042002402a805b82020c943e5405580421d9c08d8919001601bc3908419000e0d4c55c892b13c22a9c5598e3d1522291c75183a9041a068c0cf805506da05ac47685ab118a1ccc02d86f90d4901be3af866b1f0201bc569411b80422464062800b0ebe19ac05f8b5516c102fe55c89e1017e2a42010c009001616fc2c2816f16720d8c08d811d029e008208dc7670832009e55c8a910bc6009a010cf810ebd0026004858317ca16fc01080c3176605d43308aa714ba1cfc538402180122f942c185bf001624c40108ee5023d0086004858317ca0084056c2f703c202b2010c00b001216fc2c18931024200845f285350496012c21f845d00fa078459f868903b5008600485830b8e2f94010853908660064056c2f703ce240a010c0090b7e160c2c7853f015a1d9c4988f5480131d8c3b0800b00422ecc08d8931001229e411d8230801300845d9811b1262084420c8767001606ec11886c90ebe19ac0038643150a2d8432283590a6e07944d380f3095e02ac55481310baa1674402800884632ecc0eac9310461049633586611eca0ce4037812514e506ee5d989310016075208dc2110ece00845d9800b023a02642bc811b018a22cc29d81bb028e1ddc11a8631006a090c7828b41150a0aa403e821b0d3508d626683e084231d9c0108bb300160e5c108858f0a7a03140ea829d046908ee7828dec846b2ecc1cb858f046a184c5424235872e08c63af824b0cd601bc330421180422ecc1cb800b023a07563af811b8cd63d7c01f82ce821f132c23b40218042043c11183970016046c0808bbd0eee084208dc021021e088c1cb800b02420e8414e86cf0da203141c682f30a820bdc20883510476091c333824a821f00841a9800b15b6046c3b38419021e03bc08fc6610ebd00ae5a8802b151d043e2c7801f0a7a28e455789e915322944056810e8237008456d82351ab2030c08d809f04620bcc2708419023e02ac09881d5147229e45608a030ce60bfa0eac24513da08f2010c00b1c3a00840ce81d504a33d7c121c75f13c215dc53841d58af214ec04c80c5033a2d0427c8b5516c210bc0f68b3f05e20f841218b8305520752010ce1d06a6002c11a876708322ae400fc931154e257c5a885d511de23b44798c61102a212441f8bc3003e01d44f08a71145e066c52385ab00422f541db83ed07de205c14c87dc84973dec3af42458baa08f62cf88ed107e001c2ce42359262002c08087cb0d922ef4108c0c50c262d82106c3a513b60152032c0c300c9068667683810da610bc0d0414f83ba3b3a08ec7bd07420404368829d0d9e03141c682f7167a0822005c761023a0bb40a785c7052a0c843b3800b03be012c10681c5048a1b4c0f5834e841b077412541bf8632372407a800f1ac2064e0e2807d0a6e15545b441258cd62fdc0c9400b86420a5408e82ed0016053c092820b048904962e3858f041a071208ec14f0b8e002c14a832111b2030c5d9811d03ba15042118e47015606fc092823d046904760a7832914ba0cc44fd406588520b22005c8a505da0aec0a7806500ce0c8414a82ed07ba012c175811d00160844369834f09f10846025869504aa0944108885085d70a541908bb305e20bb415dc1eb048b297419989e0829f0a541908ced17660bcc17880c500d2079c176411d8b7e0c843de811d19da0bcc3c480c5053904762df82230ec21d8c20c87bd052a0c8403280670a4a1b3c1f583dd0f1215e40a78245043a12d408e42458f7a1e243b08123023a091438f82bb136509163a3874d048a1a6212ac04b0d2a0952106c20d0ac90abe224807c849708346b0831b0496063c15783d682eb0e440ba4295852a0bac1a942f986d633b45fa85c70262150421182f503ba02aa175c327145d0a564e889d5013e2b8213dc6491a9e0bda07ccc47187203e443f420f899211da017c0c502e21a14598842f084e01a403e820f005d081e6258558839b367403e412b825621520abc7bf07ea0c3c1ec87890a5237c2099c5890a75038e2c080e280db01b450a40e3806a3d0a036c06d163e127450f80e30d1e1a1463e40e380da12740718c7b0ec62872071c207163e01b436f8ad705be1d243df8a1c80db1d6c01e8a1d163e081c5c98ad700da0a543df82eb14290376071806a80db28141038b93163e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc11b89df051e0f741cb4065805a002401e8a150eaa1d8c2df8c67156628bc3b3823700f2291a016c02d0079017e004838b1ad1016e3ce82e70bc62a4c520879d0dc6017a016c0090f8216fc0328b39005a15e40d984f916aa3a0a016c00900ca1f040568b39005a10643b18099035a016a05bc44703290266004806500aa1f040568b39059e286c50f879d1ce901960168065142a02262bc80990b7e002411b8471018a006c7d04065942a00b420c80090ec61f042df823708e20a3c185812500ca022455c879d152229c44498ab081132b2c5618a9514ea022c55e406580120cdc23880d10d3a126c0f8402d8b7e00243e0802d0af214ec0328b39085e06cc037cb550385019650a85bf005a15e40048e1d046e006c040806e805b106400487c10ece00b450a80090ec6022456984190f8216fc3b3838b046e39243598ab500ca0c844c38ebf05e602040e6830b1e16135420b8467061e100c16086c50f3a2acc55c8cd51271022620c80090f821d9c044802d967202b40368055005a02dc3ce8a1e816f01b4005402d959628d45268a9513ca0ebc016405580120b1c2c38055022902b611280088113285400487c107160344724806f9f02261c032cab50ebe1e7455c405f98a60222015c33914c100a63808bbe802b28641168a12802710ac2ac4011893209c43984009807a002424e8353001224a4004849d06a6005400886c900560024009805f142e0ef47b683b8802300ac0048013002a004401487630ece03a402f8a1314362b7450b864d1432281c4f583a5175a238c08289cf195208ba015c015006e00a434086c906b211cc004801300be287c5058a13077a1d9c50383a5083217545a888ef11da212441f87e5000e27ac2ce8bd307aa04c405d802b128227cc384402b8d021b245e9835908e60f5405d8009140e287c5028c2d019a02aa014c0090026017c5058a13004f15c400540138ec2004c2df80290f7a00ac04c85791166009c0328015185e1b24257818b0c65009e04c85bf0432009c5da82e901820a72032c5790b7e14ec04c87670f7a2bb408c80c10822118c14e8173074100ae014876300260024032841900de005436483a102a2287c004802a80df10642c387bd0b7e02f42938639036a06bc14e84930742021c280828880cb00a43b180130012009c00a86c90742054420c805b943e00ae50c8a0b141e285c2f18db0804f1ef42df8585004d00a600985bf005602642bc88b30a7600a457681190822003c05b82170b4a0ad400a837503c6074a014c009002a2ce40148a0b0aee273a015c02b1672005202ac63b05a500ae00a80130b7e1d9c01585871a4e227c1a4853b016e030431f842f070a13e40e9825f0b4a0f5c0d78430805700241cb80298562002a009c01300121272009c5bf0012004c2c3802900561ef43b380bd0a4e18e40da81af053a0e84099839517a20a0c146841f113e0f4c3a680b7116a074a015c009143e00a40098009142a002401b83170c9900a601480090026287c00487670ec6161c2df80150d92349c1d0853b17c20d247448681140e27ac50b8a1903822812014c7630012287c00985870b7e1d9c4af80090052310464f806d142a349c1ba842f016e078c01588ef11da2124462800706a6286463d8a0500aa2cda015c587129a36f42e784970a563cd42ad4029801201b44e3800a804f149c672863902c214f2009c0130b0a002400a80e50f49004e00980270f7a16fc00480990af20fac01486c90f12059c61a8ce51782329c28f80c6805315e42df853b0f7a0564208843e804f00241cb8353143e28144e78a0f0ff6178c20c40138b7e005400985790a76002404c804b069a08d45c18c2f1ab618c42ae80350bea031c013866b059e0b947ac402780da38045054021800e286463d86a4802700240368012802b002450a4013872e002e3af829b143500263b080090016123c52e400b8012242c2df879b03420402004c761001233b42e380131c3a01940d0800b002a2b6c010824b0ebe19ac4888660804300241c0895f19da171c00980651c3a005456d80c30342002c20c8ab9005623bc47683e510521d7c3308347154e2a445178a470052033417c4015914a004e3b08013001233b400a81df0b8e06841c0836b00160d4c55c89e1154e2a441068a46802b004c00a800919da171c0d0800b03a9004e004839307220f7400a800919da171c0d0800b00261ef41f585630af233b429286cf08321ef4125875f024612d433083390439007e21e85e10a8d00563b0800919da171c0d0801500420054004838119da171c0d0800b08322ae400f83528043077c05f401580120e0467685c70342005400987bd08320fac2bc8026802b0e4c1c883dc8027002467685c70342002c12840098ec61d84004801301862ecc2c4802101de358c02d80150b5211345f281e10a7e107c03780ad1d5a2cbc15f8ab8815b2ae40ba802a80df1d9c4af401580263a5c004401380120054010805b002611345f2806f0af614fc20f82f7015a078407983e90ab602ac229818d08f901be009844d0b52002400a802100b62ae448c8007154e38f40cd816a8027005400483bf00120054037802100b6002c20c82f30a7a150423f848b083e02fc59e8ab902362d9c4b986670dbe004c098807311da20fc0038e3d0b3901ce44d878d0baa) (ReplayFast.packedGroup 6 0x5161cc8579116504fe02e8051009e03447b441358ad209e2059c6f90fb20ed43c74003800602ca099c003090904c600184908257000c51e412580063a72091c00306c90486001826281b3000c06c411f80060fca08ec0031c9d046e0018d9a8233000c5454115800630c2086c0030db9042e0018b4e8207000c4914101800634c207fc0031cb903e6001835481e7000c73840ef8006168a074c00307bd037e0018e9081bb000c63740db8006390a068c0031cf1032e0018e38818f000c72f40c180063aba05fc0031d0102f60018e948177000c75440ad80063a7a052c0031c9502860018e368133000c6954093800634a2048c003127501fe00187c680e7000c562406f80061f12036c003146d01ae0018a1c80c3000c4f3405f80062b2202ec003157d016e0018aac80ab000c5664051800629da027c003152d011e0018a008067000c527403180f6147c0bc402d8b0a1a1c293802d006633ac148828b0e9e1c240d8803080671f0c343802d0a4e321c675402d8d0e16140198eb300921c241158bfb004f0b5c0074009956e000e0018009004e0e2c01680470d9212a411b8be305ba07b4306827a804f00240168047007a009c0278002804f00b4023803d00aa16fc013805c808f00b450a8003007a00241c580270b7e0e84745829d0d9e03141c6820905ed00b63b1802d007a002402380ad0f7e000a023c419007a0024016838b00a2009c00187610ece011c724832115722a9c3cf85d5145e27ec5598a47124a27840e0810b15622a440d2811e80a3000c0168009066e00f4023c00907161efc72489df021900b60048003142a1d9c3b184190ec2284c50f89091432281c3cf85d5007a024c77c8a170f1a09d42124027800601440168761004d00b6030800900060144364868f1a6a2f4c3df876305be30546488419008e017c26d805b161e050c3b08789005a024423d80cb0e1229fc0af890d01550186004800300a21b243478d350f7e0b7c60a833d16fe100c5858b0e80bf1d8402f405b80121efc15680dc80a30e8c028800300d600241ce878b00b6012c50a80090f7e0e2c327835f07f201840d8829d1be234ba02dc0090f7e016a035c0510f16000c50a805f80121efc1c583430c9e0d7c1fc8767030a0a740ab800905be1efc34984db01ba2c3c0e74051807a000c0288a1500120e2c08e40518012000c19e80511429016e0dc812b052d014600482df0f7e0e2c72480810d9e073a023c0090f7e1b2460a8c3c804f00243df868f0ec61b24648854f004d00b600482df0d261efc26d8b0f00d62e243c483c7057a3de2013c00905be1efc1c18b891a6a0af42928b0f0c56070a010c1b107821022001c761007a011c013802d00062b2c0ad858300420a044f4805f140619ec5a2404780062ae2013c003143d002e21380388007002c001803d004300241a28702802b027c01e4003883200f450d800b01fe00b40ad800900060bec19f8763142617540038909143231ec00a88ef11da0f9441f88c50586167401085ad088e03e43b38809045e283c5038915014204d406f4003804e002c001802d02b61d8c0238a0513d631ec00a867b11de2e545cf8e21142e08bc2b880511415009e00580ff000600b40ad800907b61d8c074802706ce016c47688f3107e23145e18a130baa1d9c00382c3004216744848a191416281c2d685ab0d6e04d441c814480b71e342258072804f01b4001876301d200b40ad8047004e282a005c03d0016000c016800900b60e2c46e8f0f08e20cdc056858313be079420c877716c201c403e81c500ca354434d845f03de310c5d5818280cb00dc2c780a509462dfc12d405b88321d8c001802d02b6011c0328deb00b600dc216807f196a0ff42d488ed107e0b0a02dc0651bd600b40ad805a80cb011c2ea87630016000c016815b001203a41b3804b0f1a23b44628767140e01940108909143209d450b4065867a1a14109817c808f00b4509400b807a002c51a89e5065a00b4032800302b61d8c56180470ece017c52689ff038210d4167875e808f286c005c03d008e261c001802d02b6002c056858308761ddc3af866b02060b3a005c047130e000c016815b00de08bc005807f845e00dc113406f808e261c001802d02b601bc226843b196e002a037c763008e261c001802d02b60054476883f00b632dc2d482c2808f000c02f803d0ec600b4023822f00da000c0ad80e90015011e01e8003005a01b40ad804700b724c40054003956a016c0048a15071601bc016815b00063e04492829f13c1000e3b1805b001228542388f0f005a056c0ee892b154e24946338ab300fe1c5404c8e3d15222ddc47788ed11e6001c1f28b95118a2f0c352800308310266004838b1e1e026401e407f9bbe36b403f821507823b0c22d8669120e310c27d84b1007a14dc2ac4099866e02040e68b8b08462dfc4b7830481130c8c12c8b4280f32dfc09f406f97662a0202dc05b001228541c58e491501016e02d89871f0200b40ad8f9a80b700f4016892500b501964f285751555016e20c876700ca00b450a806f0ec62ad402d88ef1c7a28bc4f08a9107ca3062037c00903be0202032cf5f005a056c704875e805b00b42b1806f157200b42b1806500df00f400487c10b7e2ce429d83e3085e01ba032c02d00ca00f450a85bf00120e2c0448471066e)) (q (ReplayFast.packedGroup 6 0xf4018c06b01861624659401380d60d1406182f503da277c68c8b61085e0d72000c01100ba00cc03a80a3013a011c33a803b001203a401e800101de03cc42588bd002500060308051008215dc02e86750c220d4c3b480730e4206f4018804f023608e436f86f70dea000443c851702fe22745db4001837a013c02e811b00c201442bb86750ed22c74084865501821e0c0fa81f90b9e0334000831f081a01ec232851f0a06083c087823e8077027400880a300ea002405680b101e600ec01e40b180d60ec401e40ad8b1602c204ec0a300ea0d4c02e8011002a0184004868f01a201b409580e900a200f4056809d009d02b63db85f707a202b2051c07500ba242c02d80b5008e19d408e80b5008e016c03a890b014637fc02840a380121a34051803c816b016c03a890b00ba004400a8061024a002405a80510ce60a9a05ac68f00c20d4c01981bd017201b401e8a83179e013a00ac06b002a002203ac06b00ba004403a816300da02d403080d3008e002407480511ea600f407ac035009d03a60f4803c81a701ac067c117001102d60358095835600f203ac06b07b60174008876900e600cc39081bd00b6025402886730ae2002408b8047016a018402080e900da07fc06780d310960c0c03a83ab106a21ec07a40d3808215c43398b59106e22f411982d90a0e38bc10040cf8bae034a03ac5711ea6013c0ff80410ce60c0c18383ab075a033406780750caa22fc460822900b203d6283823304020b6203ac8c5107e001c048843705aa158412e85cf03961aa403a8ca503ae052a074c06b00b615c402e8673037a239401281f501d102d602885710ce606f405a806d03fe00f40af80e9809e174432f40b580d6239409c831503ea0334027811b19e10256035805b00ba06f404680610012045c0238049012a01b401e8131016a013a04ac06b022e00940b0809481a31a3c05cc03f00d500c63db8031028902b603585790ab2292409d8f90811f389c035408d811e01aa01dc06b0076161c3db85f71c2e15641e88724807701ac06188d917660a346dd40138f6e17dc2bc8b490ab2004c3d1818f08b23bec2568134804b01ac3dc83c311ca04e41cd80f5030e22d2009c5f70af20c045bc8558802301ac00480b9013201740198055015a004c08a805f01d219b447188ef11e223d401e8563172a1c743f18f8d0ca2004404f80e502f9004602f866d06a6024402380f907ce30ec16681fd04fa137c236836f0f5e0042009c055017202b41a9803300ba02640048013007a0344028802500da023402380ef01e600ec75e88490a8a047c21b88ef129a173c2ac408d80d6002405c805d002600f404c803300aa02b406880510ce6027c0c2402580d60234012804681a300f402e80910d1a07a4216805b19560344039827504ad0096035867501320a9c0b783b100c1004e035805d0172002401e8013004a19ac339867500a2011c0f48a8304a6042a012c06b002601b401e8055017202b4019805d0132002420380d100e6070412b80470d66027c012817c802701ac01e8055017202b402e8099001202340238675080e01cc082875f0ac602c4028811b002605ba05cc03d00d601740b4805f0cda04540658055001205ec05c806d01762dd40ff804702ae027c0bec18500a102e600480b902d2032c02e805f0cda05ec07b813282f705ec3af4169807a01ac0048117008e01740b4803503d206ac013804f00a201847a9806c82d301ac0048117008e02e402a803300ba031c02d85d502d201b44c78b99129105a603580b9018e01740048117008e19d40b4849e817300f4035805d0172017c33680cb001205f41978ccb00a2088c0c2c2a700c105f605c805f00aa017400488e302f708bc0af8124817300cc004803d00d6017408b804700aa02e403681c102f3101c039416f818e37f402d40f780d60cdc4ef816f00e102e605c80f702e905be21780670d820f740b6c06b112e2d82013c06b0f860cdc15289df027601c421785bd1eea150426c807d094619245bf82ef080a100c0d8802682c301ac19b89df0541002e005816f027605b4035842f084e18fc0b0416d80d6332c324854102ba01f4292844919b9002e0358ccb036e0e24062816d0a821384005416f80d604ec5b040b980d60a9419b89df199604ec038842f1eea13641578540812b1a340bc858d00921114035817900921a3419b8dab00e202e42108495012a05bc321417980d60cdc346837682eb01ac19b89df027601c42178455096e2ffa075c0eb13fd05ce035833700c60e2474d8f05183505be3a08182806b01ac2bc8a4909f2019c038838703da1f0c09d82dd160e0a4c75286250552057401a8b150a72216c5ed837882d701ac19b89df00e205ac0b7869b150e04ca0b7c06b196e135c22f416b82ce04ca0b4c06b022e0cdc4ef80710276019c2178f7502f60d6409984ab049a071c5bf807682cf072403540f780d6045c0af833713be04ec038842f08aa15047ba80f682c301f4312415f80d60d142be88da82b701ac2c2816e802715e4665853d0a7610ac4598013014e03b4203841308361052044c06b011223620acc3c309d5003e3dd85f70af2125c2ac87e1001e0b4476440fd8cae31c407e41578b0a03920a8c0e500a104c6346857b01f610b465b8169092a148c098414f91be2c4a0a6c44f1819) (ReplayFast.packedGroup 6 0xe24005800f02ae03dc217801b02da15e43598055157604fc039839f1171002e00580290011002e0008015006601ac00a800f00de00b40048f0502e636ac005858f007a006e217801b02d9002e03580091e0a36ac775893700160214053803d0016003c0b5845508361074076402d80d6082c004400f800200b4012802d0002003c01cc047065601b2019c06d065a0182007c00f012e0022016c001005a0c84007801900d61a2410a892f1bbd00b601e806b001e000419089df001211cc038401f808e0cd4030400f8002003c00f802595d60d4a00fc00f0002048c00cc3530662011a007c001001e018419a832d008e048c036400f80d60004007806d0656033c023400f80d60254046803d00d6048c028805b0ae202245d980db1b56002400380c102ea10bc44a8bff107e16a42cc400b80d6275c1e24001800202440198039001606f4007804f0032037c050805f07b618443b4807300ae01442b58009004a01b4014804700ea018406b8041000e007c40881110226054c016803b109a21244018bb7035220943ec83ab0dce0b140fd8c5a80770a8c7cf80b0805b24b42f086e5087a1424143401f81ae230c57c8109160a0c1c151801f17d22edc21c87ed03ea07dc3ec84370fa219a409b87f5015e1b7c05b402980d60d0c530402582b2028a00cc06b0016003c027800100721e6c382805700a215ac012890b001209cc3408f9303ea10dc014806d01262134401854717d2173c03083d10f323d8423080191c2500a6382835b17ae0fdc1e7830d05f9009600482730076086c05d400f8002002c01c802501be02842fb8871001e00f2012c06b0072002c00087050942009448580ad06020024139868100a63e4c15c8859027a053a012c0010016128401280bb0011002e000802d0072032c04c8009005204cc005402d8072032c04c80c70f360004016803c807302a402780b500a215ac01c87df00bd00e603580a9009e02d4028856b00720004004870504e61a047c981f5086e02ac03680bb012621344018be90fca01847b08046817701ac34080970076185406481e502761b2c07840ab80d6013c028856b005602aa054c0090072000405a80510152017c33c875f00d6158c0028571007a016c06c8b49092e038c1ba84271d5a07b412f89968153000401c8009016a014405480ab00a701ac382868110b23e4c0b881eb1a220dec09d8053025a376a054c06b0e0a3e4c34080050ae2039c01e8b4900b5026e035804f007a15bc5d98060807300cc00080550072017c05a80510cf2002404d806d017602f4054806b00a219e402a80d111de212461682a702de1d7c066803d00c2158c06c809f1c3a156c026812681a301ac02886790f222d44687878f0b9e016c03986df054e1d7c01e80610ac6125c06c80c301c636ec2ac842f0d8609843f440bd8cf202f4054c0a9009d02f6036867900aa02f44778849185a05bc3af80cd0856158c2ad40bd80aa343c0bc409b80d6002405a8051000200ac02387e5062601ac3f2803d0136001205cc06b017201ac015804700a21f940b780fd000902e6189875e807300040048029026600e2055c7e5008d00e600480b5007a01ac000802900a21a0403d847300d2031422885410156109c01c893f04da1f9452b80468017002c01e40b58002015e02b8008815701ac2b18d59000900e601c80ab03e603b415b855703223d42058c7b1104e0aca051c06b0f76028a041c06b0a8214f431f8b1880cb01ac0de806f066e05cc0388455038a1504061806500f900ee03580970d021ee4139803b0105025e035868106ad020e10f808307e20dc4418400b80d611cc6d5868100f601a406284e11202002c228854105e614f421383450072163c055882f0aaa0812014c68100f6080c04b8028815b1c1413b830081470cdc1e188e505c6301a03dcf1500d500b6035802d08d2270a01dc06b0e0a0cdc09c81551b46064438d8a62802301ac4178204800300f4056805d0076014405180610022000402f866d016a017408d8051009e15bc02f866d00f601b47a98be9008e226445e800902ce02f203dc06b11ca04e40fa80cd19e100ee0518061015a013c2b780110002017c02e866d007601ec06f875e80f700f43dd80610ade017c02e866d0b0a01ec03680d70012039421680470092110c0ff884b109a33c445e8803086e3e342a4848d0dbe173c28d827f0f3101ee03d8008815b028c030800100be0174336803b002202b402880b1016b037c15340b180a215dc02f805d0cda00f403587690f7601442fb8579169215640d980cd079210dc5ee81970202019c45f80811032323402340ad800200ec00880ad007a01ac2fb857f16921564524844f07ba019c00482e101f610b403e8a2102ba0d2c1888285101502b602f805d0cda00f403587690f7617dc2bf805d169205dc2ac80cd04fe10dc18587990202019c38c88c101022074427804700da07fc18340a38002017401d807501be028c027809d0fae0142051c001002200ec04e803d00d616042fb80c31692385c70e8559061210442de8ead086606246c1869b1ecd027601e8031001101d60468075007901ee03587bb02e601c403383dc80eb01ac2c380c3068a06e40978189009900ee00080a10076017402f8125103d00ee00080a100ba017c02d866d001200ec6fe80508077))) (q (q (ReplayFast.packedGroup 5 0x24400980e11b4200e46e08ec304d610041b48181002d004671f868100f611cc0348057012a01f4014801107f6059404e81410109006e00180011c7e01e4031807d012e019403b8053007a004c038803b0df600e405380ab00de102a00cc579011200ea009c067007e0232007c0210d1e0074021813b00ae0202005c7710001000e007805f00060024020867b0026011a001c003009e00240058019004a003c06f803d0ebe00c42b580508007016c0048001007a006c001405b881e000200cc009007a003c02f800b013e0284018801900b60b2c0284041801e2b4c7b580a9008203aa009c0130145003e000876d001d00ae015806a8157064c035401d803a01aa017c02f00d5000e001806a8153094c035407780ee01aa053c18300d5028e530806a81430ec4035409f813e01aa04ec13d00d501c6038806a812f355c035409589c201aa049c20b00d50246729806a811f2d94035408d9a9601aa044ca4900d5021e0b8806a800b0014035408586fe01aa041ce5700d50206726806a80fb0aac03540798ff201aa03acb3100d501965a5806a80c70cdc0354057818a01aa029c2f100d5013617b806a808b0df4035403f83da01aa01cc1e500d500860f5806a802b0ce40354013868e01aa007c00b0002002400a8013001e00f2009c06b0026005402a80090016026402e809d00a20084027811b0ad600f423a83b10205008600a80010012006c01e4013802a004c01e4015801200540058019008e0274028867f02dd003e035800f0d023c5406184731a920eca007c06b0d020cec2598d470d96003c022401b80d616040618e1706ea10bc5d1401580d60d1c047401380d6332c111400f87963dba005c06b0002099c01e4001801e002c0268000801f002c00080150031002e000801b003e01ac00d800b00020c840048039007a030c6dc806b02be00c4061813911ca003c0098e47085e020c26484170cba08840438466803700f4035801b0002002404f8032803700f4035800b002a0f340008321078635840ac88e50272277c04080091dd6082c01f801b00fa14d412081bf0b1e310c3dd80208017000400580190002002c00a804d86a60ccc030400b801600f2020c66d1b99003e035807100c63462005c00b0002003c00f403b8af213e2016c06b0b7a161401b8cb70a420c740ad8b4112c607941ff8e52801f01ac005800f00020c84061808d009a00b4004815f05ea36e40f680390242017468c803b00f210bc099835d010e1c3c134403b80d601942178d18805b01ac0dc8ae8801700f4035800b00020664004400b807a00b4005800100660624035402d807a01ac0048f051b56) (ReplayFast.packedGroup 4 0x103c01b80550172018c1dd8017014a11cc047400780aa000c030800900ba001c1a98333004e017c009806d11c603542b1857702a2011a009c007004e01fc02f800300c20d4c199809900ba015400480010016007401180150036000c00080190af2019c022803f009a004c34d81470231004e00c8045007e01342bc88b30026019c5da8143029205340d34015812600540418051003215b4027401d80060184003835306660264004801d065e009200ec00300c2001c1a9833301320072013c00300c2001c1a983330132002401181e9004b0a9c02840238006007200dcd89009d001e02e805500060184004800100f2011c00380a50196009c0f4803500da01447a9804e800f000c004800100f2007c023805d00aa018401281150052006c03681ff001601cc05f80ff1172230445e85e90bce231402c884f11e202cc00380dd10560c1c3558023020e08ca00dc00900aa0094001800100f2007c014817b009238fc02e83bb00fa03dc00d807100e6013c04d802d01160142014c0030012000403c801f00c203741538125065e0142012c0030012000403c801f008e017402a805b004a01b40ff802901fe05ec2f180f48053000403c8003025212dc0864025800600240008079003e009c0bd401d824a1d7a00bc0291c7e018c1dd807d012e)) (q (ReplayFast.packedGroup 2 0x19d402f8047001e00f2002c0010eda00f40018009000e001400580330026000c00580330012001c002800d01961d7a006c00100f238fc01b80030d0211cc3b8807b00d2004402b800d009a190429f85410b82163a005c009000e000c002802b003e002c009c0990ebd002e0018007001200ac00f800b0002) (q (ReplayFast.packedGroup 1 0x11c001803c8003002401e8007000a000401b800f00a219fc023400380020084003808700ea13540408003006e012c0174007800a0004004805d0cda) (ReplayFast.packedGroup 0 0xa000402f80090cf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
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
  intro h58 h60 h125 h188
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,(R Z4046 u62 62),Z911,Z911⟩,Z1634,Z2420⟩,⟨⟨(R u71 Z310 71),Z3658,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),(R (R Z4116 u42 42) u50 50),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2674⟩,⟨⟨Z533,Z3903,Z533,Z533⟩,Z1339,(R u71 Z2004 71),Z2833⟩,⟨⟨(R u71 Z714 71),(R Z3975 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,Z2256,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3463,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z4063,Z947,Z947⟩,Z1722,Z2465⟩,⟨⟨(R u1 Z379 1),Z3735,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4136,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),Z2710⟩,⟨⟨Z565,Z3920,Z565,Z565⟩,Z1375,Z2048,Z2859⟩,⟨⟨Z755,Z3991,Z755,Z755⟩,Z1536,(R u125 Z2312 125),(R u60 Z3271 60)⟩⟩,⟨⟨⟨Z161,Z3545,Z161,Z161⟩,⟨Z984,Z4080,Z984,Z984⟩,Z1754,Z2586⟩,⟨⟨Z460,Z3792,Z460,Z460⟩,⟨Z1163,Z4157,Z1163,Z1163⟩,(R u6 Z1923 6),Z2785⟩,⟨⟨Z612,Z3938,Z612,Z612⟩,Z1409,(R (R Z2168 u105 105) u122 122),Z2901⟩,⟨⟨Z790,Z4007,Z790,Z790⟩,Z1566,Z2368,Z3306⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3614,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z4097,Z1034,Z1034⟩,Z1794,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z500,Z3861,Z500,Z500⟩,Z1210,(R u7 Z1967 7),Z2807⟩,⟨⟨(R u70 Z670 70),(R Z3957 u42 42),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z876,(R Z4025 u50 50),Z876,Z876⟩,Z1598,Z2393,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z4050 u26 26),Z924,Z924⟩,Z1638,Z2430⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3683,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),(R (R Z4121 u42 42) u62 62),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1838,Z2680⟩,⟨⟨Z537,(R Z3907 u26 26),Z537,Z537⟩,(R Z1347 u59 59),Z2017,Z2839⟩,⟨⟨(R u71 Z723 71),Z3979,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,Z2264,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3479,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z958,Z4067,Z958,Z958⟩,Z1730,Z2470⟩,⟨⟨(R u65 Z405 65),Z3756,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1132,Z4141,Z1132,Z1132⟩,Z1883,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z576,Z3924,Z576,Z576⟩,Z1383,Z2059,Z2878⟩,⟨⟨Z763,Z3995,Z763,Z763⟩,Z1544,Z2329,(R u60 Z3281 60)⟩⟩,⟨⟨⟨Z188,Z3575,Z188,Z188⟩,⟨Z995,Z4084,Z995,Z995⟩,Z1769,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z469,Z3806,Z469,Z469⟩,⟨Z1176,(R Z4163 u62 62),Z1176,Z1176⟩,(R u70 Z1940 70),Z2790⟩,⟨⟨(R Z627 u69 69),Z3944,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1418,(R (R Z2193 u41 41) u59 59),Z2907⟩,⟨⟨(R u1 Z804 1),Z4013,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1571,Z2374,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3618,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),(R Z4102 u42 42),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,Z1306,(R u7 Z1976 7),Z2811⟩,⟨⟨(R u70 Z677 70),Z3961,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1475 u89 89),Z2230,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z884,Z4031,Z884,Z884⟩,Z1607,Z2398,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,(R Z4054 u26 26),Z929,Z929⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),(R Z4125 u50 50),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1849,Z2689⟩,⟨⟨Z551,Z3911,Z551,Z551⟩,Z1356,Z2028,Z2849⟩,⟨⟨(R u71 Z730 71),(R Z3983 u26 26),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,Z2276,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z4071,Z974,Z974⟩,Z1741,Z2483⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3761,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u71 Z1146 71),(R Z4147 u50 50),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),(R Z2749 u113 113)⟩,⟨⟨Z580,Z3928,Z580,Z580⟩,(R u60 Z1393 60),Z2063,Z2884⟩,⟨⟨Z775,Z3999,Z775,Z775⟩,Z1549,Z2356,Z3292⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3591,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z4089,Z1001,Z1001⟩,Z1775,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z478,Z3826,Z478,Z478⟩,Z1187,(R u70 Z1947 70),Z2794⟩,⟨⟨(R u6 Z635 6),(R Z3948 u26 26),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1426 u124 124),Z2201,Z2911⟩,⟨⟨(R u65 Z830 65),Z4017,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1581,Z2383,Z3319⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3635,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1057,(R Z4106 u50 50),Z1057,Z1057⟩,Z1817,Z2654⟩,⟨⟨Z513,Z3884,Z513,Z513⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1991 71),Z2815⟩,⟨⟨(R u7 Z688 7),(R Z3965 u50 50),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1506 u26 26) u62 62),(R u60 Z2240 60),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z894,Z4036,Z894,Z894⟩,Z1613,Z2410,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3437,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,(R Z4058 u26 26),Z937,Z937⟩,Z1693,Z2458⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3721,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z4131,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,(R Z2697 u124 124)⟩,⟨⟨Z556,Z3916,Z556,Z556⟩,(R (R Z1371 u89 89) u123 123),Z2039,Z2855⟩,⟨⟨Z745,Z3987,Z745,Z745⟩,Z1530,(R (R Z2297 u41 41) u61 61),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3512,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z4076,Z978,Z978⟩,Z1748,Z2487⟩,⟨⟨Z453,Z3786,Z453,Z453⟩,⟨(R u71 Z1153 71),(R Z4152 u50 50),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R Z601 u5 5),Z3932,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1403,Z2161,Z2889⟩,⟨⟨Z784,Z4003,Z784,Z784⟩,Z1555,Z2361,Z3299⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3603,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1013,Z4093,Z1013,Z1013⟩,Z1783,Z2626⟩,⟨⟨Z487,Z3830,Z487,Z487⟩,Z1200,Z1952,Z2803⟩,⟨⟨(R u70 Z661 70),Z3953,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1442,(R (R Z2217 u105 105) u123 123),(R u60 (R u58 Z3066 58) 60)⟩,⟨⟨(R (R Z870 u26 26) u50 50),(R Z4021 u42 42),(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1586,Z2388,Z3328⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3652,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4112,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1824,(R u60 Z2664 60)⟩,⟨⟨Z522,Z3896,Z522,Z522⟩,(R Z1321 u122 122),(R u71 Z1999 71),Z2820⟩,⟨⟨(R u7 Z700 7),Z3969,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1510,Z2250,(R u125 Z3187 125)⟩,⟨⟨Z902,Z4040,Z902,Z902⟩,Z1619,Z2415,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3401,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z4047,Z913,Z913⟩,Z1635,Z2421⟩,⟨⟨(R u71 Z311 71),Z3660,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),(R Z4117 u42 42),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,Z2676⟩,⟨⟨Z534,Z3904,Z534,Z534⟩,(R (R Z1344 u25 25) u59 59),Z2005,Z2834⟩,⟨⟨(R u71 Z717 71),(R Z3976 u62 62),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,Z2258,Z3198⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3467,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z4064,Z949,Z949⟩,Z1724,Z2466⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3737,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1127 7),(R Z4138 u62 62),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1879,Z2716⟩,⟨⟨Z569,Z3921,Z569,Z569⟩,Z1380,Z2049,Z2865⟩,⟨⟨Z758,Z3992,Z758,Z758⟩,Z1537,(R u125 Z2318 125),Z3272⟩⟩,⟨⟨⟨Z162,Z3546,Z162,Z162⟩,⟨Z986,Z4081,Z986,Z986⟩,Z1758,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z463,Z3801,Z463,Z463⟩,⟨Z1168,Z4158,Z1168,Z1168⟩,(R u6 Z1925 6),Z2786⟩,⟨⟨Z613,Z3940,Z613,Z613⟩,Z1412,(R Z2169 u122 122),Z2902⟩,⟨⟨Z792,Z4008,Z792,Z792⟩,Z1567,Z2369,Z3310⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3615,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4098,Z1035,Z1035⟩,Z1795,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,Z1212,(R u7 Z1968 7),Z2808⟩,⟨⟨(R u70 Z673 70),(R Z3958 u42 42),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u125 Z1458 125),Z2223,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z878,Z4026,Z878,Z878⟩,Z1599,Z2394,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,(R Z4051 u26 26),Z925,Z925⟩,Z1639,Z2432⟩,⟨⟨Z315,Z3686,Z315,Z315⟩,⟨(R u70 Z1099 70),(R Z4122 u42 42),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1839,Z2683⟩,⟨⟨Z545,(R Z3908 u26 26),Z545,Z545⟩,(R (R Z1348 u25 25) u59 59),Z2019,Z2840⟩,⟨⟨(R u71 Z726 71),Z3980,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,Z2267,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3488,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z961,Z4068,Z961,Z961⟩,Z1731,Z2476⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3758,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1139 71),Z4143,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z577,(R Z3925 u50 50),Z577,Z577⟩,(R u60 Z1384 60),Z2060,Z2880⟩,⟨⟨Z768,Z3996,Z768,Z768⟩,Z1545,Z2331,(R u60 Z3282 60)⟩⟩,⟨⟨⟨Z189,Z3577,Z189,Z189⟩,⟨Z998,Z4085,Z998,Z998⟩,Z1772,(R Z2593 u122 122)⟩,⟨⟨Z473,Z3809,Z473,Z473⟩,⟨Z1178,Z4164,Z1178,Z1178⟩,(R u70 Z1941 70),Z2791⟩,⟨⟨(R Z628 u69 69),Z3945,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1423 u124 124),(R (R Z2194 u41 41) u59 59),Z2908⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4014,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1572,Z2377,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3619,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4103,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,Z2647⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,Z1307,(R u7 Z1978 7),Z2812⟩,⟨⟨(R u70 Z679 70),Z3962,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R u60 Z2231 60),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z886,(R Z4032 u26 26),Z886,Z886⟩,Z1609,Z2399,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R Z4055 u26 26),Z931,Z931⟩,(R u65 Z1673 65),Z2451⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3716,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4127,Z1105,Z1105⟩,Z1850,Z2692⟩,⟨⟨Z552,Z3913,Z552,Z552⟩,Z1365,Z2033,Z2850⟩,⟨⟨(R u71 Z732 71),(R Z3984 u26 26),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2278,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3508,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z4072,Z975,Z975⟩,Z1742,Z2484⟩,⟨⟨Z448,Z3762,Z448,Z448⟩,⟨(R u71 Z1148 71),(R Z4148 u50 50),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),Z2753⟩,⟨⟨Z590,Z3929,Z590,Z590⟩,(R u60 Z1394 60),Z2154,Z2885⟩,⟨⟨Z777,Z4000,Z777,Z777⟩,Z1550,Z2357,Z3293⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3593,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z4090,Z1002,Z1002⟩,Z1777,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z480,Z3827,Z480,Z480⟩,Z1193,(R u70 Z1949 70),Z2796⟩,⟨⟨(R u6 Z644 6),Z3949,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1427 u124 124),Z2203,(R u60 (R u58 Z3063 58) 60)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4018,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1582,Z2384,Z3320⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3644,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4107,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1820,(R u60 Z2655 60)⟩,⟨⟨Z516,Z3885,Z516,Z516⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1993 71),Z2817⟩,⟨⟨(R u7 Z691 7),(R Z3966 u50 50),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1507 u26 26) u62 62),Z2241,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z896,(R Z4037 u42 42),Z896,Z896⟩,Z1614,Z2412,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3439,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,(R Z4059 u26 26),Z939,Z939⟩,(R (R Z1718 u42 42) u50 50),Z2460⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3722,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4132,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,(R Z2698 u124 124)⟩,⟨⟨Z557,(R Z3917 u42 42),Z557,Z557⟩,(R (R Z1372 u89 89) u123 123),Z2042,Z2856⟩,⟨⟨Z746,Z3988,Z746,Z746⟩,Z1531,(R (R Z2299 u41 41) u61 61),Z3264⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3514,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,Z4077,Z979,Z979⟩,Z1749,Z2579⟩,⟨⟨Z454,Z3787,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4153,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1914 6),Z2780⟩,⟨⟨(R Z602 u5 5),(R Z3935 u62 62),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,(R (R Z2164 u105 105) u122 122),Z2891⟩,⟨⟨Z786,Z4004,Z786,Z786⟩,Z1561,Z2362,Z3300⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3610,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4094,Z1019,Z1019⟩,Z1784,Z2627⟩,⟨⟨Z490,Z3831,Z490,Z490⟩,Z1202,Z1958,Z2804⟩,⟨⟨(R u70 Z664 70),Z3954,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2219 u105 105) u123 123),(R u60 (R u58 Z3067 58) 60)⟩,⟨⟨Z872,Z4022,Z872,Z872⟩,Z1587,Z2389,Z3331⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3653,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),(R Z4113 u42 42),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1825,(R u60 Z2665 60)⟩,⟨⟨Z525,Z3899,Z525,Z525⟩,Z1322,(R u71 Z2000 71),Z2821⟩,⟨⟨(R u7 Z703 7),Z3970,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1511,Z2251,(R u125 Z3188 125)⟩,⟨⟨Z903,(R Z4041 u50 50),Z903,Z903⟩,Z1627,Z2416,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3403,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z916,(R Z4048 u26 26),Z916,Z916⟩,Z1636,Z2425⟩,⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),(R Z4118 u42 42),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1831,Z2677⟩,⟨⟨Z535,Z3905,Z535,Z535⟩,(R (R Z1345 u25 25) u59 59),Z2011,Z2837⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,Z2260,Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3469,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z4065,Z950,Z950⟩,Z1725,Z2467⟩,⟨⟨(R u65 Z396 65),Z3739,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4139,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z574,Z3922,Z574,Z574⟩,Z1381,Z2051,Z2866⟩,⟨⟨Z760,(R Z3993 u42 42),Z760,Z760⟩,Z1538,(R u125 Z2322 125),Z3273⟩⟩,⟨⟨⟨Z163,Z3572,Z163,Z163⟩,⟨Z990,Z4082,Z990,Z990⟩,Z1760,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z466,Z3803,Z466,Z466⟩,⟨Z1170,(R Z4160 u62 62),Z1170,Z1170⟩,(R u70 Z1935 70),Z2787⟩,⟨⟨Z618,Z3942,Z618,Z618⟩,Z1413,Z2170,Z2904⟩,⟨⟨(R u1 Z795 1),(R Z4011 u62 62),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1569,Z2371,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3616,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,(R Z4100 u62 62),Z1037,Z1037⟩,Z1796,(R Z2643 u113 113)⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,Z1213,(R u7 Z1971 7),Z2809⟩,⟨⟨(R u70 Z674 70),Z3959,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u125 Z1469 125),Z2228,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z880,Z4028,Z880,Z880⟩,Z1601,Z2395,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R Z4052 u26 26) u42 42),Z926,Z926⟩,Z1640,Z2433⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3689,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4123,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1847,Z2685⟩,⟨⟨Z548,Z3909,Z548,Z548⟩,Z1353,Z2023,Z2841⟩,⟨⟨(R u71 Z727 71),Z3981,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,(R Z2272 u124 124),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z968,Z4069,Z968,Z968⟩,Z1733,Z2478⟩,⟨⟨Z421,Z3759,Z421,Z421⟩,⟨(R u71 Z1142 71),(R Z4145 u62 62),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,(R u125 Z2728 125)⟩,⟨⟨Z578,(R Z3926 u50 50),Z578,Z578⟩,(R u60 Z1385 60),Z2061,Z2881⟩,⟨⟨Z771,Z3997,Z771,Z771⟩,Z1546,Z2333,(R u60 Z3283 60)⟩⟩,⟨⟨⟨Z190,Z3578,Z190,Z190⟩,⟨Z999,Z4086,Z999,Z999⟩,Z1773,Z2594⟩,⟨⟨Z474,Z3817,Z474,Z474⟩,⟨Z1181,(R Z4167 u62 62),Z1181,Z1181⟩,(R u70 Z1944 70),Z2792⟩,⟨⟨(R Z630 u69 69),Z3946,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1424 u124 124),(R Z2195 u59 59),Z2909⟩,⟨⟨(R u65 Z821 65),Z4015,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,Z2379,Z3317⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),Z4104,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1804,(R u60 Z2652 60)⟩,⟨⟨Z510,Z3882,Z510,Z510⟩,Z1309,Z1979,Z2813⟩,⟨⟨Z682,Z3963,Z682,Z682⟩,Z1483,Z2232,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z889,Z4033,Z889,Z889⟩,Z1610,Z2401,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R (R Z4056 u26 26) u50 50),Z933,Z933⟩,(R u65 Z1679 65),Z2453⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3718,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z4128,Z1110,Z1110⟩,Z1851,(R Z2694 u124 124)⟩,⟨⟨Z553,Z3914,Z553,Z553⟩,(R Z1369 u89 89),Z2034,Z2853⟩,⟨⟨Z735,Z3985,Z735,Z735⟩,Z1528,Z2285,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3509,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z4073,Z976,Z976⟩,Z1744,Z2485⟩,⟨⟨Z450,Z3763,Z450,Z450⟩,⟨(R u71 Z1150 71),(R Z4149 u50 50),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1903 u69 69),Z2756⟩,⟨⟨Z596,Z3930,Z596,Z596⟩,(R u60 Z1395 60),Z2156,Z2887⟩,⟨⟨Z778,(R Z4001 u50 50),Z778,Z778⟩,Z1552,Z2359,Z3294⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3596,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1003,(R Z4091 u42 42),Z1003,Z1003⟩,Z1778,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z481,Z3828,Z481,Z481⟩,Z1194,(R u70 Z1950 70),Z2797⟩,⟨⟨(R u6 Z647 6),Z3950,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,Z2205,(R u60 (R u58 Z3064 58) 60)⟩,⟨⟨Z845,Z4019,Z845,Z845⟩,Z1583,Z2385,Z3321⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3645,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4109,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1821,(R u60 Z2656 60)⟩,⟨⟨Z519,Z3886,Z519,Z519⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1994 71),Z2818⟩,⟨⟨(R u7 Z694 7),Z3967,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1508,(R u60 Z2242 60),(R u125 Z3155 125)⟩,⟨⟨Z898,Z4038,Z898,Z898⟩,Z1616,Z2413,Z3380⟩⟩⟩,⟨⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨Z942,(R (R Z4061 u26 26) u62 62),Z942,Z942⟩,Z1720,Z2461⟩,⟨⟨Z368,Z3724,Z368,Z368⟩,⟨(R u7 Z1120 7),(R Z4133 u50 50),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,(R Z2699 u124 124)⟩,⟨⟨Z560,(R Z3918 u42 42),Z560,Z560⟩,(R Z1373 u123 123),Z2043,Z2857⟩,⟨⟨Z749,Z3989,Z749,Z749⟩,Z1534,(R (R Z2302 u41 41) u61 61),(R u60 Z3269 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3515,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z4078,Z980,Z980⟩,Z1751,Z2580⟩,⟨⟨Z457,Z3789,Z457,Z457⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),Z2781⟩,⟨⟨Z607,(R Z3936 u62 62),Z607,Z607⟩,Z1406,(R (R Z2166 u105 105) u122 122),Z2895⟩,⟨⟨Z787,Z4005,Z787,Z787⟩,Z1563,Z2366,Z3304⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3611,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,(R Z4095 u50 50),Z1022,Z1022⟩,Z1786,Z2630⟩,⟨⟨Z493,Z3832,Z493,Z493⟩,Z1204,(R u7 Z1962 7),Z2805⟩,⟨⟨(R u70 Z667 70),Z3955,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2220 u105 105) u123 123),(R u60 (R u58 Z3068 58) 60)⟩,⟨⟨Z873,Z4023,Z873,Z873⟩,Z1593,Z2390,Z3333⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3654,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),(R Z4114 u42 42),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1826,Z2666⟩,⟨⟨Z526,Z3900,Z526,Z526⟩,Z1327,(R u71 Z2002 71),Z2823⟩,⟨⟨(R u7 Z706 7),Z3971,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1512,Z2253,(R u125 Z3192 125)⟩,⟨⟨Z905,Z4042,Z905,Z905⟩,Z1628,Z2418,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3413,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,(R Z4049 u26 26),Z921,Z921⟩,Z1637,Z2427⟩,⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),(R Z4119 u42 42),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,Z2679⟩,⟨⟨Z536,Z3906,Z536,Z536⟩,(R (R Z1346 u25 25) u59 59),Z2016,Z2838⟩,⟨⟨(R u71 Z721 71),Z3978,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,Z2262,Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3472,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,(R Z4066 u42 42),Z951,Z951⟩,Z1727,Z2468⟩,⟨⟨(R u65 Z399 65),Z3749,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),(R Z4140 u50 50),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z575,Z3923,Z575,Z575⟩,(R u60 Z1382 60),Z2054,Z2871⟩,⟨⟨Z761,(R Z3994 u42 42),Z761,Z761⟩,Z1541,(R Z2324 u105 105),Z3274⟩⟩,⟨⟨⟨Z187,Z3574,Z187,Z187⟩,⟨Z992,(R Z4083 u50 50),Z992,Z992⟩,Z1763,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z468,Z3805,Z468,Z468⟩,⟨Z1172,Z4161,Z1172,Z1172⟩,(R u70 Z1938 70),Z2788⟩,⟨⟨Z619,Z3943,Z619,Z619⟩,Z1415,(R (R Z2191 u41 41) u59 59),Z2906⟩,⟨⟨(R u1 Z798 1),(R Z4012 u62 62),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1570,Z2372,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3617,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4101,Z1041,Z1041⟩,Z1797,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z504,Z3875,Z504,Z504⟩,Z1214,(R u7 Z1973 7),Z2810⟩,⟨⟨(R u70 Z676 70),Z3960,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u125 Z1470 125),(R u60 Z2229 60),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z882,(R Z4030 u62 62),Z882,Z882⟩,Z1604,Z2396,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z4053 u26 26),Z928,Z928⟩,(R u1 Z1653 1),Z2434⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3690,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4124,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,Z2686⟩,⟨⟨Z550,Z3910,Z550,Z550⟩,Z1354,Z2025,Z2844⟩,⟨⟨(R u71 Z729 71),Z3982,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1523,(R Z2274 u124 124),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,(R Z4070 u50 50),Z972,Z972⟩,Z1736,Z2482⟩,⟨⟨Z422,Z3760,Z422,Z422⟩,⟨(R u71 Z1144 71),Z4146,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),(R u125 Z2735 125)⟩,⟨⟨Z579,Z3927,Z579,Z579⟩,Z1392,Z2062,Z2883⟩,⟨⟨Z772,Z3998,Z772,Z772⟩,Z1547,(R (R Z2355 u42 42) u62 62),Z3284⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3579,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,(R Z4088 u62 62),Z1000,Z1000⟩,Z1774,Z2601⟩,⟨⟨Z477,Z3823,Z477,Z477⟩,Z1186,(R u70 Z1946 70),Z2793⟩,⟨⟨Z633,(R Z3947 u26 26),Z633,Z633⟩,(R Z1425 u124 124),(R (R Z2196 u41 41) u59 59),Z2910⟩,⟨⟨(R u65 Z824 65),(R Z4016 u26 26),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2382,Z3318⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3632,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z4105,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1805,Z2653⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,Z1312,(R u71 Z1988 71),Z2814⟩,⟨⟨Z686,Z3964,Z686,Z686⟩,Z1484,(R u60 Z2233 60),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z892,Z4035,Z892,Z892⟩,Z1612,Z2409,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z4057 u26 26),Z935,Z935⟩,(R (R Z1687 u105 105) u113 113),Z2456⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3719,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1113 7),(R Z4130 u62 62),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1852,(R Z2695 u124 124)⟩,⟨⟨Z554,Z3915,Z554,Z554⟩,(R (R Z1370 u89 89) u123 123),Z2035,Z2854⟩,⟨⟨Z739,Z3986,Z739,Z739⟩,Z1529,Z2291,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3510,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,(R Z4075 u62 62),Z977,Z977⟩,Z1746,Z2486⟩,⟨⟨Z451,Z3784,Z451,Z451⟩,⟨(R u71 Z1152 71),(R (R Z4151 u50 50) u62 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),Z2757⟩,⟨⟨Z599,Z3931,Z599,Z599⟩,Z1402,Z2158,Z2888⟩,⟨⟨Z781,(R Z4002 u50 50),Z781,Z781⟩,Z1553,Z2360,Z3298⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3602,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1004,Z4092,Z1004,Z1004⟩,Z1780,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z484,Z3829,Z484,Z484⟩,Z1198,(R u70 Z1951 70),Z2802⟩,⟨⟨(R u6 Z648 6),Z3951,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1431,Z2214,(R u60 (R u58 Z3065 58) 60)⟩,⟨⟨Z846,Z4020,Z846,Z846⟩,Z1584,Z2386,Z3322⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3651,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),(R Z4111 u62 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1823,Z2657⟩,⟨⟨Z521,Z3895,Z521,Z521⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1997 71),Z2819⟩,⟨⟨(R u7 Z697 7),Z3968,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1509,(R u60 Z2243 60),(R u125 Z3186 125)⟩,⟨⟨Z900,Z4039,Z900,Z900⟩,Z1618,Z2414,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3443,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,(R Z4062 u26 26),Z945,Z945⟩,Z1721,Z2462⟩,⟨⟨(R u1 Z373 1),Z3733,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4134,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨Z563,Z3919,Z563,Z563⟩,(R (R Z1374 u89 89) u123 123),Z2045,Z2858⟩,⟨⟨Z752,Z3990,Z752,Z752⟩,Z1535,(R u125 Z2305 125),(R u60 Z3270 60)⟩⟩,⟨⟨⟨Z141,Z3539,Z141,Z141⟩,⟨Z981,(R Z4079 u42 42),Z981,Z981⟩,Z1752,Z2583⟩,⟨⟨Z459,Z3791,Z459,Z459⟩,⟨Z1158,(R Z4156 u62 62),Z1158,Z1158⟩,(R u6 Z1921 6),Z2784⟩,⟨⟨Z610,Z3937,Z610,Z610⟩,Z1407,(R (R Z2167 u105 105) u122 122),Z2899⟩,⟨⟨Z789,Z4006,Z789,Z789⟩,Z1565,Z2367,Z3305⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3613,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z4096,Z1031,Z1031⟩,Z1789,Z2639⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,Z1207,(R u7 Z1965 7),Z2806⟩,⟨⟨(R u70 Z668 70),Z3956,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1453 u25 25) u61 61),(R Z2221 u123 123),(R (R u60 (R Z3077 u59 59) 60) u188 188)⟩,⟨⟨Z875,Z4024,Z875,Z875⟩,Z1595,Z2392,Z3335⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3656,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),(R Z4115 u42 42),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1827,(R u60 Z2667 60)⟩,⟨⟨Z527,Z3902,Z527,Z527⟩,Z1330,(R u71 Z2003 71),Z2824⟩,⟨⟨Z709,Z3972,Z709,Z709⟩,Z1513,Z2254,(R u125 Z3193 125)⟩,⟨⟨Z907,Z4044,Z907,Z907⟩,Z1629,Z2419,Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
