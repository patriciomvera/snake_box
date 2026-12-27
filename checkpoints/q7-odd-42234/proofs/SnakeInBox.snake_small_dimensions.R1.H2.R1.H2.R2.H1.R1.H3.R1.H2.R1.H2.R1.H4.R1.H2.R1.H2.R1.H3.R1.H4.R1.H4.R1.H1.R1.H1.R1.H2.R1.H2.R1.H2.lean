import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 102815948431523) (lf 138553498501216) (lf 102815948431523) (lf 102815948431523)) (lf 981897982156300482) (lf 136904835670185)) (node (node (lf 663569) (lf 15436128358) (lf 663569) (lf 663569)) (lf 132504104607913) (lf 119311307415701) (lf 1080995317645164718)) (node (node (lf 50031738707987) (lf 15436226662) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 122610379350171) (lf 69826438225983)) (node (node (lf 123708011454617) (lf 131953610063926) (lf 123708011454617) (lf 123708011454617)) (lf 1450199766641705027) (lf 106390194929471084095537184) (lf 3277079))) (node (node (node (lf 1220741) (lf 3342701) (lf 1220741) (lf 1220741)) (node (lf 7315267629) (lf 16912466044) (lf 7315267629) (lf 7315267629)) (lf 14832738501) (lf 1941613)) (node (node (lf 46732801155093) (lf 12214255623) (lf 46732801155093) (lf 46732801155093)) (lf 1515577) (lf 14564384919) (lf 141303419314353)) (node (node (lf 4093878299) (lf 116558433779736) (lf 4093878299) (lf 4093878299)) (lf 864795044787617948) (lf 105181121517887267174711324) (lf 70927023743041)) (node (node (lf 11611218085) (lf 109964048269376) (lf 11611218085) (lf 11611218085)) (lf 1630279) (lf 9445746396616225063072) (lf 3424553))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 16040730831) (lf 16980517101)) (node (node (lf 84022336846697872777953286) (lf 15436144742) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279119897) (lf 66526426865689) (lf 2039991)) (node (node (lf 1302559) (lf 117659019165736) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 139103053717661) (lf 141303956250849)) (node (node (lf 100617059360931) (lf 128656283091016) (lf 100617059360931) (lf 100617059360931)) (lf 8486430125394151096454) (lf 16040927463) (lf 3440955))) (node (node (node (lf 385055) (lf 425989) (lf 385055) (lf 385055)) (lf 1450033) (lf 114912858317001) (lf 69826438324327)) (node (node (lf 84122774184073) (lf 1187892) (lf 84122774184073) (lf 84122774184073)) (lf 1116998273120665752) (lf 136903762026649) (lf 16711884985)) (node (node (lf 14966841503) (lf 15033172020) (lf 14966841503) (lf 14966841503)) (lf 96718788228420168508112928) (lf 69825364451359) (lf 3383707)) (node (node (lf 101716168319113) (lf 126458199326806) (lf 101716168319113) (lf 101716168319113)) (lf 8560262142083443753096) (lf 16175145191) (lf 3490127)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 129204361715875) (lf 136354877866086) (lf 129204361715875) (lf 129204361715875)) (lf 6241755211) (lf 59930564976683)) (node (node (lf 1712273) (lf 16644087928) (lf 1712273) (lf 1712273)) (lf 8855301943827497287824) (lf 118761551593620) (lf 111225898279995991999184944)) (node (node (lf 120407060603027) (lf 16643981329) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 999920078253801626) (lf 14093889002892771967038)) (node (node (lf 8265006124671624741008) (lf 105565599039546) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 111063963566275) (lf 141302345490653) (lf 3522841))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (lf 11879686315) (lf 1695823) (lf 68726792478797)) (node (node (lf 117108525703317) (lf 12886007872) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 48934106603593) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736280084) (lf 126454038577176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356244535) (lf 123709890977949) (lf 70926889525313)) (node (node (lf 56628003282983) (lf 123158187999296) (lf 56628003282983) (lf 56628003282983)) (lf 56630151028807) (lf 15906414757) (lf 3211569))) (node (node (node (lf 9887797121271134814212) (lf 3408255) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243495) (lf 14966972615) (lf 139104396091565)) (node (node (lf 118208171548823) (lf 16107233392) (lf 118208171548823) (lf 118208171548823)) (lf 66524279021593) (lf 66526426767385) (lf 136354878636214)) (node (node (lf 2080595991) (lf 128654135607336) (lf 2080595991) (lf 2080595991)) (lf 105015911309487) (lf 9298167940976811278492) (lf 1157563659344281792)) (node (node (lf 8486322021408760414342) (lf 13422805064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 99135754527527676485877828) (lf 1071984270166769830) (lf 3408193))) (node (node (node (lf 1695889) (lf 12483338298) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 6789122479188201341064) (lf 12886089792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414164371881811994) (lf 9150593986187843240136) (lf 2072701)) (node (node (lf 53328528793625) (lf 16643981364) (lf 53328528793625) (lf 53328528793625)) (lf 141300197744817) (lf 123710025195679) (lf 3244301)) (node (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 58829979639883) (lf 136905372803303) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 136355146301546) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7315628109) (lf 13355938164705535279146)) (node (node (lf 10134659219) (lf 1187847) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 1540282755513507910) (lf 132507192107217)) (node (node (lf 120409073901723) (lf 1032209) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311925) (lf 122060489179290) (lf 70927023841401)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 117111747289283) (lf 123709890896033) (lf 3211553))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 7449747535) (lf 139104396091627)) (node (node (lf 1237015) (lf 14228185172) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 66526963769431) (lf 1024121)) (node (node (lf 14832345243) (lf 138548666662936) (lf 14832345243) (lf 14832345243)) (lf 35738356211743) (lf 139103053766861) (lf 70926620958785)) (node (node (lf 56628540203047) (lf 136352327729216) (lf 56628540203047) (lf 56628540203047)) (lf 56630687883331) (lf 15839297700) (lf 3424565))) (node (node (node (lf 1286277) (lf 3539327) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 1712209) (lf 1957999)) (node (node (lf 1253401) (lf 16912539772) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 119311441764505) (lf 8121032761)) (node (node (lf 10805829783) (lf 11275321384) (lf 10805829783) (lf 10805829783)) (lf 864796144299262110) (lf 53332690034775) (lf 3187075)) (node (node (lf 26940786663433) (lf 126458065109076) (lf 26940786663433) (lf 26940786663433)) (lf 119311039013061) (lf 62129454243881) (lf 3547567))) (node (node (node (lf 1433759) (lf 14227767301) (lf 1433759) (lf 1433759)) (lf 91882494582086001678942224) (lf 8855446076609906966672) (lf 132507192090799)) (node (node (lf 7969822190145161576584) (lf 14228267092) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559963) (lf 1794139) (lf 141304224522429)) (node (node (lf 53330676293661) (lf 105565330604086) (lf 53330676293661) (lf 53330676293661)) (lf 7121298999747529801888) (lf 122610245099679) (lf 3162383)) (node (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (lf 120410416455883) (lf 16175145161) (lf 3539287)))) (node (node (node (node (lf 73733) (lf 3359083) (lf 73733) (lf 73733)) (node (lf 3288703019) (lf 138554572243056) (lf 3288703019) (lf 3288703019)) (lf 15906480331) (lf 130857723322538)) (node (node (lf 1220629) (lf 10201653272) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 1540282755446259734) (lf 141303419347177)) (node (node (lf 981886983952629915) (lf 100065759117336) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021037) (lf 68725987057755) (lf 70927023808625)) (node (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (lf 13758963909) (lf 8302034753247350751392) (lf 3162407))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 100949364644900102929465414) (lf 15906726093)) (node (node (lf 47832447000599) (lf 14630838362) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 66526426882073) (lf 1024053)) (node (node (lf 12684861589) (lf 102265856147496) (lf 12684861589) (lf 12684861589)) (lf 69823216705591) (lf 123709890928797) (lf 141304224751809)) (node (node (lf 100616656707747) (lf 117661166649416) (lf 100616656707747) (lf 100616656707747)) (lf 127007083520195) (lf 1612349146718330918) (lf 3473719))) (node (node (node (lf 918828892453732484) (lf 1187973) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 62127843418185) (lf 62129856897103)) (node (node (lf 84628054252200188107210772) (lf 10201735192) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 864792845495894168) (lf 136904298930389) (lf 17249018073)) (node (node (lf 12819095707) (lf 13422362676) (lf 12819095707) (lf 12819095707)) (lf 35738356228129) (lf 53332690001951) (lf 3350935)) (node (node (lf 101716168335525) (lf 138552693194836) (lf 101716168335525) (lf 101716168335525)) (lf 7969930299079227113608) (lf 66528037642313) (lf 3457353))) (node (node (node (lf 1187857) (lf 14630821978) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 6241820693) (lf 131407411994799)) (node (node (lf 50029859676187) (lf 14630920282) (lf 50029859676187) (lf 50029859676187)) (lf 104466222637210) (lf 12765570287955624935450) (lf 139104060407996)) (node (node (lf 123705863954585) (lf 119858981978166) (lf 123705863954585) (lf 123705863954585)) (lf 9445602264933327044768) (lf 1843297) (lf 3293455)) (node (node (lf 58827831861283) (lf 126458870415456) (lf 58827831861283) (lf 58827831861283)) (lf 120410416439491) (lf 15638012073) (lf 3490139))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 15033417824) (lf 129204227498147) (lf 129204227498147)) (lf 1053955576194228418) (lf 9150666052579047833768)) (node (node (lf 1187977) (lf 15704563818) (lf 1187977) (lf 1187977)) (lf 7084346957107568115856) (lf 121510330671253) (lf 1076488969238724782)) (node (node (lf 10404224882845128286226) (lf 15704662122) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738222026805) (lf 121510733373595) (lf 1720445434923434078)) (node (node (lf 7084274890716363292816) (lf 136351656640566) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 13356277955) (lf 106390194929471084095471648) (lf 3375385))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (lf 4094009381) (lf 15906480325) (lf 68727060930667)) (node (node (lf 86321931657363) (lf 12214919222) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558581) (lf 999917878962077846) (lf 132506789224625)) (node (node (lf 6241361947) (lf 117657945423896) (lf 6241361947) (lf 6241361947)) (lf 1135011022429847708) (lf 123709890978005) (lf 70927023611969)) (node (node (lf 774711505958748292) (lf 116561118134336) (lf 774711505958748292) (lf 774711505958748292)) (lf 47833655337027) (lf 15906709701) (lf 3522857))) (node (node (node (lf 237585) (lf 3416479) (lf 237585) (lf 237585)) (lf 3288719399) (lf 13893198023) (lf 16175177933)) (node (node (lf 87421443301523) (lf 15704342535) (lf 87421443301523) (lf 87421443301523)) (lf 35737953443865) (lf 66526963769417) (lf 1892567)) (node (node (lf 2214846491) (lf 119858042454056) (lf 2214846491) (lf 2214846491)) (lf 106115691405487) (lf 9298167940976811344076) (lf 141303956250817)) (node (node (lf 127005338427555) (lf 131954818023496) (lf 127005338427555) (lf 127005338427555)) (lf 8486466157489704943750) (lf 15638257831) (lf 3522875))) (node (node (node (lf 9961593105864873607174) (lf 1089588) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688749) (lf 132506252353743) (lf 61030076833839)) (node (node (lf 88520954912905) (lf 12214255633) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 136904298930377) (lf 141303956185305)) (node (node (lf 8191210140627843104918) (lf 15435874356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691421857) (lf 69825364418639) (lf 3178761)) (node (node (lf 101716705222793) (lf 128657222615126) (lf 101716705222793) (lf 101716705222793)) (lf 1663051) (lf 16712016103) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 138553901154406) (lf 129205167055019) (lf 129205167055019)) (lf 7315497035) (lf 61030076604459)) (node (node (lf 1204243) (lf 16912523388) (lf 1204243) (lf 1204243)) (lf 8855301943827363070096) (lf 120960574849172) (lf 111225898279995991998988336)) (node (node (lf 120409073885339) (lf 16644186232) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 122060556427418) (lf 14093889002892771967038)) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 123710025212065) (lf 3162395))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (lf 11611234469) (lf 5436465227) (lf 13429788191944845393964)) (node (node (lf 702645114753925252) (lf 13422362631) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737953558569) (lf 66526426882133) (lf 9445818464107209818288)) (node (node (lf 10805813403) (lf 128653061865496) (lf 10805813403) (lf 10805813403)) (lf 35738356244511) (lf 121510733455565) (lf 70926889394241)) (node (node (lf 56628540153895) (lf 126456722931776) (lf 56628540153895) (lf 56628540153895)) (lf 56630687899719) (lf 15839592644) (lf 3309873))) (node (node (node (lf 1286289) (lf 3441023) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 16040714439) (lf 16980484301)) (node (node (lf 118209782161559) (lf 16643981319) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 123709622509781) (lf 2039929)) (node (node (lf 4228112411) (lf 131952670539816) (lf 4228112411) (lf 4228112411)) (lf 105015911309471) (lf 9298154428528259072156) (lf 1157563658807279808)) (node (node (lf 8486322024707362447494) (lf 117661971955796) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 99135754527523827993837576) (lf 1908841) (lf 3440961))) (node (node (node (lf 1302663) (lf 12885991488) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 132506252353737) (lf 69826438291503)) (node (node (lf 7969714099905612644488) (lf 13422362641) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272302936090) (lf 8265118743802991411352) (lf 8389501021)) (node (node (lf 53330676293663) (lf 16912449588) (lf 53330676293663) (lf 53330676293663)) (lf 141300197744801) (lf 123710025162959) (lf 3260685)) (node (node (lf 8560118005452542083208) (lf 14362329174) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 58829979607107) (lf 132506789404841) (lf 3424599)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 1053944579064430763) (lf 138554169589866) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14027432139) (lf 1630363545428901930)) (node (node (lf 10403094675) (lf 1105937) (lf 10403094675) (lf 10403094675)) (lf 1396149973103861798) (lf 1540282755513507862) (lf 141303419363561)) (node (node (lf 120409073868947) (lf 1187966) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187757) (lf 1810525) (lf 70927023841393)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (lf 13758931139) (lf 141302345441489) (lf 3277089))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 5302214727) (lf 132507057873101)) (node (node (lf 17044108140563) (lf 14362001415) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136297) (lf 53332287348761) (lf 991317)) (node (node (lf 10805813397) (lf 10201579544) (lf 10805813397) (lf 10805813397)) (lf 69823350956087) (lf 139103053766813) (lf 70926084087873)) (node (node (lf 88858040197222780681601030) (lf 138551351017536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687948871) (lf 129757942939812) (lf 3359031))) (node (node (node (lf 1417373) (lf 1105925) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 53331750412361) (lf 62129856929895)) (node (node (lf 18143619768341) (lf 1032199) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184553) (lf 136904298930391) (lf 8120901689)) (node (node (lf 12819112095) (lf 12214255668) (lf 12819112095) (lf 12819112095)) (lf 864796144030826654) (lf 69825498701915) (lf 3195139)) (node (node (lf 89464347826477860678582308) (lf 128657088397396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 128107132035269) (lf 66527500755017) (lf 3457347))) (node (node (node (lf 1695903) (lf 14228168788) (lf 1695903) (lf 1695903)) (lf 91882494649641645356941328) (lf 8855446076609906933904) (lf 132507192058063)) (node (node (lf 7969822190145161560200) (lf 14362001425) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399583387) (lf 51133398212635) (lf 140754468831452)) (node (node (lf 53330676293657) (lf 109963377180726) (lf 53330676293657) (lf 53330676293657)) (lf 9445602264933595545776) (lf 1008928926708908190) (lf 3211535)) (node (node (lf 32438747504683) (lf 136354072559706) (lf 32438747504683) (lf 32438747504683)) (lf 129206509478091) (lf 16175145129) (lf 3359067)))) (node (node (node (node (lf 172037) (lf 3391851) (lf 172037) (lf 172037)) (node (lf 3020251173) (lf 16107159664) (lf 3020251173) (lf 3020251173)) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 29138736029715) (lf 11275395112) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973036613654) (lf 122610110881991) (lf 141303419347153)) (node (node (lf 981886983818403986) (lf 102264782405656) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 53332555816989) (lf 70927023808609)) (node (node (lf 10773096719422698307588) (lf 136351925076026) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14295834821) (lf 9445746397716005191840) (lf 3211559))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 14027448523) (lf 15906726061)) (node (node (lf 47830836371475) (lf 15033171975) (lf 47830836371475) (lf 47830836371475)) (lf 66524816023605) (lf 53332287332425) (lf 696373)) (node (node (lf 14832345237) (lf 105564391079976) (lf 14832345237) (lf 14832345237)) (lf 69823216705583) (lf 139103322218701) (lf 141304224686305)) (node (node (lf 127004935774371) (lf 119860189937736) (lf 127004935774371) (lf 127004935774371)) (lf 127007486189767) (lf 1612345848116068390) (lf 3506487))) (node (node (node (lf 253969) (lf 10200743941) (lf 253969) (lf 253969)) (lf 16040452263) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 84628054252196339615170568) (lf 11274616849) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1116998273120780456) (lf 123709622493337) (lf 17249018041)) (node (node (lf 14966579355) (lf 14227767348) (lf 14966579355) (lf 14966579355)) (lf 96718788228421268288241712) (lf 69825498701903) (lf 3449251)) (node (node (lf 92919941079177) (lf 14228111444) (lf 92919941079177) (lf 92919941079177)) (lf 8560226109437932765320) (lf 66528037642281) (lf 3490121))) (node (node (node (lf 139273) (lf 15033171973) (lf 139273) (lf 139273)) (lf 106114751766697) (lf 12544200349672429617172) (lf 1080995317913796814)) (node (node (lf 50031738724379) (lf 15033171985) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844155546) (lf 1558297154291458074) (lf 1153060608667254972)) (node (node (lf 106113677893785) (lf 123157516910646) (lf 106113677893785) (lf 106113677893785)) (lf 9445602263833815416992) (lf 53332555735073) (lf 3326223)) (node (node (lf 10994736874783114616866) (lf 128657893703776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 129206509461699) (lf 136905372803273) (lf 3178845))))) (node (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 128658296356966) (lf 129205167038635) (lf 129205167038635)) (lf 1679437) (lf 1925227)) (node (node (lf 1319057) (lf 16107217008) (lf 1319057) (lf 1319057)) (lf 8855234388183685070992) (lf 120960776315076) (lf 1974385)) (node (node (lf 120407194837147) (lf 16107044881) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026797) (lf 122610245001371) (lf 1720445434923434046)) (node (node (lf 8264866511433774596240) (lf 138550679928886) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13624713411) (lf 106390194929471083827036192) (lf 3424537))) (node (node (node (lf 1613957) (lf 3375473) (lf 1613957) (lf 1613957)) (lf 7315234853) (lf 15906611405) (lf 62129722712141)) (node (node (lf 117108257235091) (lf 12483354682) (lf 117108257235091) (lf 117108257235091)) (lf 31339772813353) (lf 1777753) (lf 9445818464107210014928)) (node (node (lf 4093911069) (lf 119856968712216) (lf 4093911069) (lf 4093911069)) (lf 1135012671898615964) (lf 123709890977997) (lf 70926889590897)) (node (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (lf 56629748359235) (lf 15906709669) (lf 3195179))) (node (node (node (lf 368657) (lf 3359103) (lf 368657) (lf 368657)) (lf 4228259887) (lf 14966972619) (lf 16175177901)) (node (node (lf 100615582834835) (lf 15704580202) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023593) (lf 53332287234073) (lf 1892535)) (node (node (lf 2214846487) (lf 123156577386536) (lf 2214846487) (lf 2214846487)) (lf 106115691405471) (lf 8265136760400524181660) (lf 141303956119745)) (node (node (lf 127005875298467) (lf 136352864600136) (lf 127005875298467) (lf 127005875298467)) (lf 1646665) (lf 16040911047) (lf 3350935))) (node (node (node (lf 1302673) (lf 12214255621) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 123709085556937) (lf 69826438324303)) (node (node (lf 101715094446217) (lf 12215001142) (lf 101715094446217) (lf 101715094446217)) (lf 34638576050203) (lf 136904298930329) (lf 136904835801273)) (node (node (lf 1318945) (lf 15704342580) (lf 1318945) (lf 1318945)) (lf 141300197744829) (lf 123710025195735) (lf 3178765)) (node (node (lf 6789194545579406164104) (lf 131955757547606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 50032947060803) (lf 15638257865) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 15436071014) (lf 129205167022243) (lf 129205167022243)) (lf 7315529805) (lf 1630363545496281162)) (node (node (lf 1812127763) (lf 1032197) (lf 1812127763) (lf 1812127763)) (lf 33538930286613) (lf 990910679573102740) (lf 111225898279995991730552880)) (node (node (lf 102815008776339) (lf 16912449553) (lf 102815008776339) (lf 102815008776339)) (lf 35738221977645) (lf 999920078253801626) (lf 1720444884026638398)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (lf 117111478853827) (lf 141302345490649) (lf 3195163))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (lf 12684992683) (lf 5436465223) (lf 13429788193594314162220)) (node (node (lf 954846693886673028) (lf 13422878792) (lf 954846693886673028) (lf 954846693886673028)) (lf 35737953558553) (lf 48934106603545) (lf 9445818464106941382832)) (node (node (lf 10537361557) (lf 131951596797976) (lf 10537361557) (lf 10537361557)) (lf 69823350956091) (lf 139103053766869) (lf 70926621089889)) (node (node (lf 56628003266595) (lf 128655746220096) (lf 56628003266595) (lf 56628003266595)) (lf 47834057990211) (lf 15839592612) (lf 3375413))) (node (node (node (lf 1417361) (lf 3473791) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 16040845519) (lf 16980484269)) (node (node (lf 7896026205551489900678) (lf 16644104312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136902151184567) (lf 119311441764553) (lf 8658034777)) (node (node (lf 4228112407) (lf 136350717116456) (lf 4228112407) (lf 4228112407)) (lf 864796144299327662) (lf 9298167940976408625308) (lf 1157561459784024256)) (node (node (lf 8486322024707295297670) (lf 119860995244116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99135754527527676485877768) (lf 66528037642343) (lf 3506497))) (node (node (node (lf 1433735) (lf 13422362629) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 8265082710607389065360) (lf 132507192090855)) (node (node (lf 7969822190145161576596) (lf 13422960712) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414164371814563866) (lf 9150593986187843141784) (lf 141304224653533)) (node (node (lf 35736342732825) (lf 1032244) (lf 35736342732825) (lf 35736342732825)) (lf 141300197728441) (lf 123710025162911) (lf 3293453)) (node (node (lf 8560118009301034123400) (lf 123159932829786) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12175256455500821782594) (lf 128108608430249) (lf 3473751)))) (node (node (node (node (lf 873787397950718084) (lf 3506535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053944579064422562) (lf 15704506474) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13758980293) (lf 130307900137643)) (node (node (lf 10403111059) (lf 1187975) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861782) (lf 1540279456911376406) (lf 132507192074449)) (node (node (lf 837756402579759250) (lf 92369177608216) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187741) (lf 53332555817045) (lf 70927023841377)) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (lf 14295802051) (lf 141302345441441) (lf 3178789))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 6375989319) (lf 132507057873069)) (node (node (lf 47830433718291) (lf 14362402902) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 66526426882121) (lf 991285)) (node (node (lf 12684894365) (lf 11274715176) (lf 12684894365) (lf 12684894365)) (lf 69823350956079) (lf 123709890928845) (lf 141304224751857)) (node (node (lf 88859811084653856798556166) (lf 12885934144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 113812943986883) (lf 1892455) (lf 3408183))) (node (node (node (lf 1679517) (lf 1187845) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 62128917192783) (lf 69826572574827)) (node (node (lf 31338296188951) (lf 1106046) (lf 31338296188951) (lf 31338296188951)) (lf 136902151184537) (lf 136903762043081) (lf 13872528070709319761976)) (node (node (lf 14966595743) (lf 12482723892) (lf 14966595743) (lf 14966595743)) (lf 860289795624386718) (lf 53332690001999) (lf 3219847)) (node (node (lf 89464347826474012186542088) (lf 131955623329876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 128107668906181) (lf 66527500754985) (lf 3375433))) (node (node (node (lf 1695919) (lf 14362001413) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 8855446076609772716176) (lf 132507192058031)) (node (node (lf 1269787) (lf 14362484822) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 52232909840411) (lf 140754468831420)) (node (node (lf 87045020344130017658339344) (lf 116560447045686) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9445602264933595545760) (lf 1008928926440472734) (lf 3244303)) (node (node (lf 58827831877675) (lf 138553095848026) (lf 58827831877675) (lf 58827831877675)) (lf 120410282221763) (lf 16712016073) (lf 3391835)))) (node (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 7315234859) (lf 138555109113976) (lf 7315234859) (lf 7315234859)) (lf 14832771277) (lf 129758144315562)) (node (node (lf 29139004497941) (lf 425991) (lf 29139004497941) (lf 29139004497941)) (lf 12819292327) (lf 14967054551) (lf 132507057660081)) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 53332555767885) (lf 70927023808577)) (node (node (lf 11342749859) (lf 138550948364346) (lf 11342749859) (lf 11342749859)) (lf 14295867589) (lf 9445746397716005126304) (lf 3227943))) (node (node (node (lf 6198790635083801870468) (lf 3539321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 14027448519) (lf 139104127639757)) (node (node (lf 47832446984211) (lf 15033491552) (lf 47832446984211) (lf 47832446984211)) (lf 31339638497305) (lf 66526963769429) (lf 2040039)) (node (node (lf 14832607389) (lf 109962437656616) (lf 14832607389) (lf 14832607389)) (lf 69823216705567) (lf 139103322218653) (lf 141304224686273)) (node (node (lf 127005338443943) (lf 123158724870216) (lf 127005338443943) (lf 127005338443943)) (lf 118211393151171) (lf 13208364209916567142438) (lf 3522871))) (node (node (node (lf 385041) (lf 10201636888) (lf 385041) (lf 385041)) (lf 16040583343) (lf 62128917192777) (lf 69826572574799)) (node (node (lf 84628054252200188107210760) (lf 11275477032) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1116998273120780440) (lf 136903762026697) (lf 16712016089)) (node (node (lf 12819095703) (lf 14362001460) (lf 12819095703) (lf 12819095703)) (lf 96718788228421268288241696) (lf 69825498701855) (lf 3514795)) (node (node (lf 128104447402149) (lf 119861129461846) (lf 128104447402149) (lf 128104447402149)) (lf 8560262138234951729288) (lf 62129453998121) (lf 3162443))) (node (node (node (lf 270353) (lf 15033475168) (lf 270353) (lf 270353)) (lf 132503030833321) (lf 121510599237829) (lf 1080995317913796782)) (node (node (lf 32437673615379) (lf 15033573472) (lf 32437673615379) (lf 32437673615379)) (lf 103366643761306) (lf 1558297154224209946) (lf 70927023726655)) (node (node (lf 123705863938201) (lf 126456051843126) (lf 123705863938201) (lf 123705863938201)) (lf 1597507) (lf 106390194929471084095537232) (lf 3424531)) (node (node (lf 102816082665643) (lf 131956428636256) (lf 102816082665643) (lf 102816082665643)) (lf 129207314800843) (lf 136905372803241) (lf 3342685))))) (node (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 131956831289446) (lf 102816082649251) (lf 102816082649251)) (lf 5436448843) (lf 61030211084363)) (node (node (lf 1450129) (lf 16643981317) (lf 1450129) (lf 1450129)) (lf 8855301943827497320592) (lf 120960776315028) (lf 111225898279995991999184976)) (node (node (lf 102814874558611) (lf 16107315312) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311931) (lf 122060556427466) (lf 1720445434923302974)) (node (node (lf 8265006124671624773776) (lf 12214845494) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13624729795) (lf 106390194929469984315408416) (lf 3490073))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (lf 7315365933) (lf 8707854109071898132676) (lf 62129722712109)) (node (node (lf 117108525670547) (lf 12885426183) (lf 117108525670547) (lf 117108525670547)) (lf 31339772813337) (lf 53332287348821) (lf 9445818464107210014896)) (node (node (lf 6241394717) (lf 123155503644696) (lf 6241394717) (lf 6241394717)) (lf 1564735) (lf 139103322218715) (lf 70926889525345)) (node (node (lf 56627600613411) (lf 119859653066816) (lf 56627600613411) (lf 56627600613411)) (lf 47834058006599) (lf 15637979301) (lf 3178801))) (node (node (node (lf 630801) (lf 3383707) (lf 630801) (lf 630801)) (lf 3154468903) (lf 16040714443) (lf 139104396091597)) (node (node (lf 118207768879251) (lf 16107044871) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023577) (lf 66526963769369) (lf 1761463)) (node (node (lf 4228128799) (lf 126455112319016) (lf 4228128799) (lf 4228128799)) (lf 106115691372719) (lf 9298167940976811344028) (lf 141303419248833)) (node (node (lf 8486285992611741450374) (lf 138551887888456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 57729796874311) (lf 131407143297191) (lf 3375425))) (node (node (node (lf 1433745) (lf 12214902838) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 132505178579145) (lf 69826438324271)) (node (node (lf 119307280490633) (lf 12885426193) (lf 119307280490633) (lf 119307280490633)) (lf 1414164371881812010) (lf 136903761928345) (lf 1153058409375531192)) (node (node (lf 35736342749209) (lf 16107044916) (lf 35736342749209) (lf 35736342749209)) (lf 141300197744825) (lf 123710025195727) (lf 3195149)) (node (node (lf 8560118009301034123428) (lf 136353804124246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 58829979623499) (lf 15638257833) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 131957099724906) (lf 837765199746654370) (lf 837765199746654370)) (lf 7315497029) (lf 1630363545496281130)) (node (node (lf 1234000593027235859) (lf 1089662) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11363464596172608667668) (lf 1761367) (lf 111225898279994892218925104)) (node (node (lf 120407194820755) (lf 16912621692) (lf 120407194820755) (lf 120407194820755)) (lf 35738221977629) (lf 120960977551514) (lf 2105473)) (node (node (lf 2886000675) (lf 117660227125306) (lf 2886000675) (lf 2886000675)) (lf 13490495683) (lf 141302345490641) (lf 3522845))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 6376005711) (lf 16175177963)) (node (node (lf 954848892909928580) (lf 14227767303) (lf 954848892909928580) (lf 954848892909928580)) (lf 66524816023607) (lf 53332287348809) (lf 9445818463007429755056)) (node (node (lf 12684861595) (lf 136349643374616) (lf 12684861595) (lf 12684861595)) (lf 35738356211759) (lf 121510733455517) (lf 70926621089857)) (node (node (lf 56628540137507) (lf 131954281152576) (lf 56628540137507) (lf 56628540137507)) (lf 56630151012419) (lf 15570862244) (lf 3391797))) (node (node (node (lf 1679505) (lf 3506559) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 8781650092566125297862) (lf 9298240007368015970476)) (node (node (lf 7896026205551422750854) (lf 16912449543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297241) (lf 136903762043093) (lf 8121032793)) (node (node (lf 10805829787) (lf 138549740404776) (lf 10805829787) (lf 10805829787)) (lf 864796144299327646) (lf 1826911) (lf 3162371)) (node (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 128106595147973) (lf 62129454243913) (lf 3522881))) (node (node (node (lf 1695879) (lf 13422862408) (lf 1695879) (lf 1695879)) (lf 91880723694654925561987088) (lf 8855378520966094717072) (lf 132507192090831)) (node (node (lf 7969822186296669536392) (lf 14227767313) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559979) (lf 9150593986187708924056) (lf 141304224653501)) (node (node (lf 53328528777241) (lf 102266795671606) (lf 53328528777241) (lf 53328528777241)) (lf 141300197728433) (lf 122610245099727) (lf 3326221)) (node (node (lf 8560118009301034107016) (lf 126458467762266) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12175328513094859710530) (lf 16712081641) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 14832738507) (lf 130857723322570)) (node (node (lf 84672462880915) (lf 10200743943) (lf 84672462880915) (lf 84672462880915)) (lf 1396146674501730326) (lf 12617996333166656798742) (lf 132507192074417)) (node (node (lf 981871590655615122) (lf 10200973336) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472891) (lf 53332555817037) (lf 70927023841345)) (node (node (lf 93469629776035) (lf 128655343566906) (lf 93469629776035) (lf 93469629776035)) (lf 117111747322053) (lf 9445746397716005191888) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 7449862223) (lf 16980484331)) (node (node (lf 47830836387863) (lf 14630469639) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542185) (lf 48934106505241) (lf 1024085)) (node (node (lf 14832378013) (lf 100066832859176) (lf 14832378013) (lf 14832378013)) (lf 69823350956063) (lf 139103322218709) (lf 141304224751841)) (node (node (lf 96218610196643) (lf 116561655005256) (lf 96218610196643) (lf 96218610196643)) (lf 118210990497987) (lf 1612349146718330950) (lf 3424567))) (node (node (node (lf 1679533) (lf 1089553) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 53331750395977) (lf 69826572574823)) (node (node (lf 48930482233367) (lf 10200743953) (lf 48930482233367) (lf 48930482233367)) (lf 136901614182553) (lf 123709622493385) (lf 17249018089)) (node (node (lf 10671579287) (lf 12885426228) (lf 10671579287) (lf 10671579287)) (lf 1581121) (lf 69825498701911) (lf 3227907)) (node (node (lf 89464347826477860678582280) (lf 136353669906516) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 128107668971721) (lf 57731273269289) (lf 3424585))) (node (node (node (lf 927837191354318982) (lf 14362386518) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 1744981) (lf 131407411994831)) (node (node (lf 32437673631771) (lf 14630469649) (lf 32437673631771) (lf 32437673631771)) (lf 104466222637226) (lf 1558297154291458122) (lf 140754468700348)) (node (node (lf 106113677910169) (lf 117659958689846) (lf 106113677910169) (lf 106113677910169)) (lf 9445602264933595480224) (lf 1004422578034032798) (lf 3260687)) (node (node (lf 58827831894059) (lf 14630764634) (lf 58827831894059) (lf 58827831894059)) (lf 129207314784459) (lf 16712016041) (lf 3440987)))) (node (node (node (node (lf 1122437) (lf 3309933) (lf 1122437) (lf 1122437)) (node (lf 3288703013) (lf 16644030584) (lf 3288703013) (lf 3288703013)) (lf 15906513101) (lf 130857655943338)) (node (node (lf 46731190542357) (lf 1105972) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552431766) (lf 122610110881943) (lf 141303419314385)) (node (node (lf 2214830107) (lf 109961363914776) (lf 2214830107) (lf 2214830107)) (lf 139101174472861) (lf 68725987057749) (lf 70927023743073)) (node (node (lf 11611185315) (lf 12483280954) (lf 11611185315) (lf 11611185315)) (lf 7822338331541218279556) (lf 9445746397715736690848) (lf 3309863))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 14966989007) (lf 139104127639725)) (node (node (lf 47832447049751) (lf 15435874311) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119913) (lf 53332287332377) (lf 2040023)) (node (node (lf 8117414157133615939732) (lf 116559507521576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672799) (lf 139103053717709) (lf 141304224555201)) (node (node (lf 127005875314855) (lf 126457259802696) (lf 127005875314855) (lf 127005875314855)) (lf 7896134315035445444742) (lf 1612349146650951718) (lf 3391803))) (node (node (node (lf 647185) (lf 11275378728) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 88520954929301) (lf 426001) (lf 88520954929301) (lf 88520954929301)) (lf 1116994424628641944) (lf 119311307448473) (lf 16712016057)) (node (node (lf 14966579351) (lf 14630469684) (lf 14966579351) (lf 14966579351)) (lf 96718788228421268019740704) (lf 69825364451415) (lf 3547567)) (node (node (lf 97318121808009) (lf 123159664394326) (lf 97318121808009) (lf 97318121808009)) (lf 8560262142083443769480) (lf 66527500509225) (lf 3342667))) (node (node (node (lf 401425) (lf 15435874309) (lf 401425) (lf 401425)) (lf 132504104607917) (lf 121510599237781) (lf 1080995317913600174)) (node (node (lf 50031738740763) (lf 15435874321) (lf 50031738740763) (lf 50031738740763)) (lf 104466155389082) (lf 122610379350219) (lf 70927023595583)) (node (node (lf 123708011454621) (lf 128655075131446) (lf 123708011454621) (lf 123708011454621)) (lf 5033746499) (lf 106389051217826615441096736) (lf 3162391)) (node (node (lf 129204361732267) (lf 136354475212896) (lf 129204361732267) (lf 129204361732267)) (lf 129207314768067) (lf 132506789159081) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b406884a50a260d6438d814d120e176455a8b56829b1c6c28984a50aa20f1c55e814d0e06092c328889100f22d542e586d5106620c442188470fea1f9c27b84fb092210cc04683ab00c624043bb8a3310461cf43c088e915c203021e3c84b108a20dc42387eb106a200424886d5078e15f2519c5e10112021c32086ae9027211451986d48bd323f4252851311b22dbc48584dd099e23b447a855116521af439a8913094a02240438901075612443f687ef105a202c409884f16ee2d5435586310bd2240a5bbc73512260224043808500ce01a432886830e061c343188723064e1abc47486e506f12ca62a8890715fa11742be8805106e1fac5968b2896eb177c36a44a180ca2254058891306b2128406686c108632dbc48543598aa6129444880790a26034426884df09c223d4476890b0e36124c3f487e70fde210c423880b0fea2004418884f09f62d5c2c0857d157a1c0c483811f028610c4328824b16aa018c2e587770daa208c1ac879302e92dce55c858096e30ce43838b4505292dbe35a88e0956b2ad436a480990162022590c01102262c825b6c173165a16045adca8510012cd65ad8b3500d201942ba85230aed2d6e5ad8b4896d71c0c5b4c68716cf21145b2c84710492d8e340861696b72d6c5b0c6b1121d2d7e358890a96bb1ae44704b5b966a01a4032852d0a6e15ca5acc6530b6d2d5e396845d098615f2065c08501060a8415782c711ca236406584d101e12d5604480870d5a1bb4354475b90221d6c425870296a7178c3404b5191ba2d3e0d585b8969b12ec5a5c45d0af92cd659a8b3d16931afc4854b478e420ccc5568ae0968b212c5a1c8370f6d2d064258b3f906e204259ec6b311e12cee32a861712052ce63f78b3790161eea55acab510692cd6478806900ca15d42bb852716671adc4874b3180d201942ba4b2f8d762382596c0b909252cae136868896531b044724b278caa1c0a571c72315c52c7e29685068bd3172c2f48b1f12012c8e027804b16452c9629386f6964711fc2a24b2188061442544c32d15111f3e428835d0ebf1d7c3e74b1f87562c7633085b69637155c3814b1988ba1a1a347c73308ba1a3a58bc6610b712c5605c8b1386520a523d9c6bd12011e0e3d988470f052c460b6809d01b11d4e42087528ee705c4111c77300c5087e111821f06c12c3e05c829695a72b4c1e44a3b908e28ea575c66115d51d96181835c8ea31d94024474f8ea21d3a586c71112252c2e0fa81f909f613dc07d810107d60f9c51f47dd907e1f72546c73d16122a043238a8c96131bdc37a854115852b162348ac495030c7c5404b07883e106c2d54b0396062c1629d864b0de52c0e54786f30dea14f45404b0194b6100257fc421073d2be657a864b0c9a2be257ec9070e3e244a57dc023004a16ba324caf50c92191c57cca4900b22bde18f86f695eb1bcc37a831d14912bce4f584cf13b529262998a4895e31c7c50f4ab1826e10945584aef847201623ecc82d0fb12bb611b805895d70ccc38247618ec21f9c2484ae98ec2203c2dd4ae78b561bb42424ae58c421a2a571c55715c30ccc3834adf8aae2af456eca6709212b6e41b87ea950b211c3f3486590ca2a144434ad98b9a2b2e1d585b6886310bc218475980c61d643bd486590ca2b2a56bc30b05d12b5622e858495a7203c42387d495a319a43814acf8a9e1c1a566c64300b11e8e3af87a295971afc43a45bf8cae16fa3d0c8370f412b261cd85aa958f191c3574ac58c861aba561c6471561219605c86c110c92b061d585ba957f0eac2484abd8aae1c1a55dc703157329d44004ab784b201da55ac75b10092ace3d787c8886310c438147af90861eba558c64900b11e1e4058786955f19842df4aad90961d6c3db829295570e5c2424aa98f66211c3e34aa78eb620d23c5c83f0f152a9641a88370f952a8e1cd848495431c1c21b8704953f0ccc149478d90821e3254ec31705f12a6e32e870295331d844228706952f0a041bc4a6b8e7629aa54ac39d00b12a4e2b2850a95231bdc37a853f0a822a3e3268058951b14fc37947ad94ea1eb2545c71b1513154c3834a878a46142a542c6b510c12a0e169828103d92a0618e805894ff1c7c3834a7d872a121253dc39b0a6e121253cc7190cae1b543828a77906229d6423884494c716dc531883094e720d441b882894e30ea42db479d905e1e72537c39b07c11d763ae87da94db18dc37a4a6b8c821bca534c70d14cf1fac41b884a94cb19843824a63908e203a52dc41714b529862d785ad0846191402c4a5f8e221c1240cc8471031297620c822f00b1296e20c86f294b302fc05e8a5294af1ee452ac82d1025294e0d781b1146f28dc0004a518226142a527c0b9052929360d58292949716c42d585f7034529262988058948f0c6c51c4a458c32187c11d841900b11dce3b9876780921d563aa87669487194c2dc474f8e9e0002520c3ff0c3928fe00080490e9e20fc3b24a3d908e1eca51dc80f0b6d28e631f863d00b10fe619c8704876b0ed41fc8388946f018c3a988410ee528d63b980629467211c4184a31870a185a517c9630b9a259a516c2bb12e128ae1628936945328a44ef84c3137128a625884b51379289e51289710576254a512c2a9055e255a511ca23144a272c25889ce944b12f425589de9447275c4f384a713fd) (ReplayFast.packedGroup 6 0x22423943c3806a0f0a1dfc035077d0f0601a83c0808300bc0204475811211d2236c08908d911c6044847088df022423740ab804202aa056c021015902be01080ae850b021c1424283810e0a0a144c08705110a2e043828a830702140c14189810a062201ec02f007900fe017803e830b02140c240cd806203320e5c0330395033e01880ce873f00941cf4287810e0a1a0c3c085030d072601981c8839b00cc0e641c78066071a0d1c02303452d960428bb0908b10545c6422984520a1a3dbc17305720d72375c8f110e61bac1a0834313b61edc387884505022d944ec83170dee1bd431a8ac305a614f44eb871b139d2d96140870f116223c443987110e2a275c4e782d30d7a17f45df86e6908b1edc38789db11e221cc4ea87130e3e276442289ce8f6f1edc5b24bcb87fa141a3dbc8f110e60b4c3db82810e8618d45ea4bbf89ca138c01f81ed03de06440e647b791e221cc3db89cf0e8a2f2c4ec8845862e2f4c37b864d17311ede5ea89d5177e1bac1a0897513b60c9c35e89d10cae1afc4e585570e1621144238801109620dc3db82d3062e1bdc4ad8513169626dc5e88be88c6b0c5c31a837a97db1a9c22086ae97d70ff433b861697d324845ddc2a7149d1bae5dd89b70dd6274435e8b648dd71bac2e588f110e6173c2e989d513ae0a04169874306e60c541898059159a2c1c357481d905a20725f3c03b01e51ec641b87b09037210c40d4be582560dd25f1c55717b12f8631c8617082a16aa5efc15b05f12ac6234859c8c6b1bd455886f68c6718cc31a805897bb18843444bd7840a0bda3b8c77100c520ae2ae87068dd71bac5b2476d80921ffc3b646eb91e221cc16986eb17ae2f52375c6bf13962eec4db870f0e861ce43a289db13aa27644e784af08ba155c5ee8b1b109a211441688471056200434386eb0af92f764ed874313aa2f6e32b86bd13a12f6605c82a7052e2ce424b4bd7862e1bd437b837306ea08d4212813700b12f565e589d897772eec1698b648ea71d4c000475584de01243aa87a8979b09141218292978b082c17b4bbb979a17e44ad8bd516ca23c437384e3178a2eec1ba4bd5979a2f445b24bd3862e1bd25e8c60109ce1b9a5e7c03b01d12f365b28bbf92b61ce45df4bcb8d72256a5e4cb670d112f1e01d84e701e12f1618b8bbe978702e44904bc194ce2cb25dfc6b913b12ef60d785b897772ec417c4bb98cc21c0a5dbc20d05ed2ed635f89ca9763053c095818496cb2ec44eb480f8d0e2d944074bb387f60e225d8c6b512b52ebe1cc85aa948b0bfc17b812f14892b363228acc975b0ce41744bab87f21c145d4c32d12e12e9e29686f70f03142c283823b025e296c02c434f81721e045d1434d869e01c41a64ba596d20fe25d1c0b9096e12525d0cb370e092e7e4258704887b0efc21e844b0d512e7612b82109737150429f8058973314ec29e8058972f015402b8320972b107c2364b9385560ca41494b91833a16b25c2c1ab170a16da55bc033156d2e3e010802509111dc641f8770971b0e142014b8b804204e45614b89804200942454b8796ee12425c2ca5705252e0e0258a6f0a5a2ad244ac9010b96173c44a88ec902313744084b818096149c5c047e5906e1f925bfc6bb11e11e1641b8784966f2dfc42647db966e1f6a5bdcb7b16a2242a5c0c523166623c23ebc8370fad1ef63e887bc96ff29542db4b7b96f62d825bec2d106e12dee025852d16792de624885b716ef29543f648958112020c44a806907be0f841c683c296d711745b54b518d7e23d25a5c4af16952cee3288b3a965f2a9c36a4b2989921b52025c04b14df2d7448748118bea2042025c04b08612046044808314dd0fbe426814d8d1a0136416882a80970fbc0268903085a241c0a688f9166a022404280830096013c35e86c10d7e244c48088e511ea19542af8b2f0b3e23f42a28afd164e212c41b87d710222ca45a883e111da2d562e78aca96a3172c2fb8b5096530e2c1cd8b2911d92cbe48988f90d7e23d42af86bd12020fbc0268903085a241c025804f0e1e1bb436b8737164e16ac47e854510960e2c1cd883711da1f5c594c5cf10b312bc3bdc3ab08ba0f22026c04d10b201a402786370c2e1004009838514950fbe033806907de1dec4858b238d7a1a023bdc3ef00ce01a43bd86370cfd1dee1f789070ca223e43bd890112262cf438c85130a6e23f42a98703108a211c4008b5711da20d62f28ac88ef70fbc03380690b6a1a021f7c651029a23e459a8089010a012c02785130c822c8c302866d12262404216890b0ef623f42a283ef098623b43efc5f115911dee39d859e885b190404480870e6a17bc35743ef8aa62244043808300f21c6c381884b1092211441b8843108e204441a87f5100215f42c08b290daa0a842dc85b709ee13ec0d2842d06fe101c0a183ef0fbe1f143bd8063035223742f981ec9653172c2e985ab073623b2591c6410112021c59185e10d5e1cd42184b2380ce01a43414359865a1c120a6c3591216053426c8ab5965e23c2519c65707561fae56e87028fcf02e41568b2d06661e0659c82948eeb179c2d545e98eea018a1acc359029915262f085aa89430b0447043c7816203a21acc6b10d66243c29b88f0829b23e404280830096013c47e85450a922c8c25085e901d20a8448984e11216134447a855109be)) (q (ReplayFast.packedGroup 6 0x122a62ac32d18a9323e1d583c8991b1d7c406445b88b6103c34343a387461242645c39b191313342424c8789a2121a642c52d090d320e2968aa2990310542874b378b5a16c42fa839e95a319a41d48b3715a131fe1cd8488977f02045df4c7d8d7a1b044be47898f12200263dc32d17ff0c0c5ff4c79865a1c1a63bc4dd15451e4e3c9850698eb18bc2d54c738b62215c30e4c718bc219042d64c658a363192637c32d18db0c0c3db4c6b895e31a622e8b4b024e1612633c6371421116622c86250d0d319607d84fa8f27056c287476b82ea1dac3c94c63825a024c0554c618f1e1f225f9c02d004e2fcc4554c5f8c6e1be262ec6370b610cf632f833c98b7137c5514c598b96177c564895898af104c2364c5582e60d72470c8e10012003400587e098a7002c3e24c5180161fe200dc01b1305313e13f8378989b19845044c4b8f2228d40ba84530b09006e2ab86c713cd006600d801910ca036a2d9c39b0b6531260468492988f158c56e8ad0916314b437986f711621e02622c9670cae258a621c9650caa259a620c6f70dea19345244c3f8aae124a61ec66113f530ee4fe865513f530e65568704986f06541074c33986628e457a4c35936a0ca44c348858cae26aa441c6370c82220c32a8884986714cc57b4c3184061862617c30302d60d72616c00d001200ca615c60f0816184a614c5e10b5922c618f8a8114b6108c28788b109151ff602487fd0a411e0637b87810de52e9e51c86f4971314b437b86f304762e245d386370c96016409781390a1e122c613c445108930963be82e89163024c4584c238caa0fe23bec77d10a1308632b83f8983f1174262857c983b117432a868691ff23fc45f8222983706a40d38a369833134424244578a2e115c2be4c178b5e16ac11c81a2960f2c1c2364c1584da0d6a580c63716022e6c3794c1383562c5a608ca0f08ba2702580c64d0dea08dc11685b10c3218741ca84471601303e404857c981b30344e784a91379303625384af136d302e533870298132af43db8c078ebe2142602c3ab16f1300e2f785ac98030ce45264aef8b5e16ac44d864b15dd2ffe13682b706b52ff62f185f5137d2fee16a86e697f30ce414a4bf790921c0a5fac39507110cf6132868c86770cf419d8222947f040451f4bf388ba0f325f7cbef0a8214fc51c8a810de923e647c800d0012002c1264bf184da214a3c6c78d02052fbe37986f7063e28e23abc1750eae1e4a3c6c78d14692fa65f482c5057624d25f4c93b057e255a5eacbd505660afc4a94bd5926a0aa449b4bd197a22f544f6855f13bd2f562a9855713b92f4650189eb0aa227da5e3c43f08920f7a522c20d14892efe22d845504452ec635887f8975302e424b4b03960624dc164891896070ad41598914953b280c28c89f694f32b3402c839d0b61235612b825b032d234610686330c312336319861690f301d4222861f10f2083a464c15f019923160b98582915b22f445648c1865a0ce44b848bd8e0e22a45d448b991522604593897e916b194c30648b182b60452456c98915c225ba454c3390e0d22962268681114701c42ba48998d261a6430b48939126226426184c9124d22664de84c7123d224e4ff892f098a2712041c899112501060418040913f02a424348999132277c25c89269137122409d8484913312c42638922912727fc4f384b3125d222e4b0895d096225a242bc19310ad0b3e48b82cf12a5220619482ab06b521e630b822f0c3d217e0b982c306c1215e11581a290a70ca415581ab0526211e554835a8c6b1cf431a48438e7e2c0a420c5cd14f120fe38a8b1a802b221400a483790ee210a417c873108120b6435883e9047219c41b480b911620ba3ffc87d10591fe644488228feb223c40547f391061ffa3f7c86f0ff11f8643187f48fa721743f947d191021fba3e2c85f0fc11f0e43487d2849b21e43e8408786822a7203dc8570f8900be00f802e802f005c3e14077849a021a020c01f008100f600f803c807f007c01f403980f6009c01c400d801a01da005c00b00ed00260048076802b232400a4843916a0052420c8b1002920fe4548014906f228c00a482f91a20052416c8bd0029208e46680149017235400a47ff918a00523fcc8ad00291fd644f80148fe7226400a47ef918200523f0c89b00291f4e45280148fa322e400a47c591260052036c06d002901ae0358014806b00d400a403380660052017c02f00291f0e429801480df01bc00a403180620052024c7c50091018e3ff80628ed7208c3b5475790461d5a000c82f00011e5e41787968f4b21043d24799907e1e623bfc83f0efd023e41b808e8f7f210c3fa478f90861efa3c4c8470fe504a63e881288efb1f443e147798fa21e2221cc80b08711dde40587f88edf202c3f74381905a0e0221cc7e108710e063e9838082531e3c094408f8efa023a031c77900c51dae3bb806280931dbc02447698ed201223abc76b009100063ab800094b300a452c4a538056294a21ec0350879192639e864896230ae45884aeb8e3a2baa56cc65315b12e5616b8bd084e70b5c5e3427180fe09c2137c07f04e505d603e8174833701fc137401d803a066a060c029018106d601581b4836700ac0d9445f8102117a01cc019007108a639c8bd2810f021c1144b8d81122e5257fc02515fd2bc63968af088e7) (ReplayFast.packedGroup 6 0x2e64561878d86321bd20a5c4fd09ee052c091878c9a331bdc379831b15852396472800b001200344114d178e7a0a043574d158a46334a66cccd90a151f4e46c800b001a00243e94d1385460a4a688c1390155343e4ac896712ba173c1d58b790ca62592683c93512c6254c4b3895712aa2584429c26d0e66214a666c26b0445000e0018ccc996b000c65a4a8f80062a3a668c00319a12e9e0018ba697df000c5f74aed80062bb254ac00315291e0600187809883000c6204c33800630ca57ac00315e930b60018c2c9163000c4584a79800629e2580c0031601234600188d0948b000c522406d800601b2466c003119901ae001806a8063000c018406f800601ba019c003006500d600180348c6b000c31a4b9b80062e6a566c00315992e660018b988c67000c3194b0980062c22561c00315852a360018a8c95f3000c57c48438006210a540c0031501192600186489493000c5244a5d80062972530c00314c1292e0018a4a80b3000c02c4a39800628e2523c003148d340e3298c0499f3157c3814cf389be02aa676c415080133ae097811499cb085411e4c9b8a6e11fe39d86f2827704ec2a2848308fe0f625c7c22b041d223e676882e911304dc0c248838d6620ba43ec45d174921de2ab84a70fcd21a6001886890d7155c2be48698e7e326a433c2cb053d036605c80d890c717f4373485d8cf233aa3f0c55f164d09262af8492804b157c38340238aa2124a00fc507089a185a001cd0711121b04001400799ca1f82002c24904860d6a001c863004621ac433886910fa223c39183330006001400388510ebe007a003c867171e21dc011886b111e21a4571887c800b2e3c43b886910fa223c011886b19f2219a001c007000a000c67980251106217267ccb4310962b8a028c26d00431174346401f90ce21a4012885d004621ac15180510042007c14a80b101d605940c38153029e008c43588670546001c002800306ba1d941808cf899fb13442444b8f804a2174003800500061aec5c7882e99f7082c17f4b8f89a22e3a3cbc797003933e617c87c299bb084417e433185460cc405f829499432a941ae48738ac60e9c248486990d221ca3b2c2a306521d92437c6550e0921a6012885d000e0014001847719423392012c007000a000c6798003000a001c6728003000e001467e802310d6009443e8867000e001400184b30d7620bc681824d0aa21f9c4474025800600140038cf919c9008e00380050006341c44487e119ba202c67c8869000600140038cdd1016341c44487e1111e219c012802100461224439402390fa001400180070fc2008c41b84cf10e5008e25283170e721bdc28980050006001c3f08cfb10ba139c011886e99f7155c003800500060a9c05c86bb105e340c12684930fd21fc43de82950f7e33ea3c1c0db0f060a5a686c1ab1a170eac5ec4d098e8617ec3734d078d6a218a682c6650ee1340e01280211a0314b42454cff8aa61c1c67dc4fb064e03d417c4869800e0014001886919af33bc3fc4ca18006001c002882f09b63282434c003000a001c66e880b111e219c3f08cfb10fa335c153886919fb20dc35d882f099e2e3a66bc003000a001c3f0885d19fa220e27088728047009401186f50b5e155c441486990d20ce42ab8cd699fb008400f800305aa1afc07980ef02ee033a67dc0050006001c3f08cf98d76001c0028003105e13646504cdd800e00140018cdc99ef1ef414b4cd78966335a617c0bf09250cae1958c2e99eb15445a54cf38d6a1fe23f5c5630fd533c62a88cd499df1ad43f04ced8d661fe2675c20b0c3133a60b0815b05f5339e136888099cb1ae44054ce387562d62439c6bb10e5338607980ef02a2061a66fcabf16b62d3266ec6b90fc1336e35d87e09107172c00380050006220c2f18c050fa13366222850e99af02e414a87bb0ede2cb2646cc8d06b933563998b4a99a7132c2434cd18c7618e402c4ccf892a2bbe5bb85ba95230ec41d98a368fb71af436086bf13d61b6c1508aef19861f6c49982d705aa26d45488ccb8d76276a576c6f50de616b409e8aec952328344c389510356244c4478ccb13920eac2eb85bb102e1ef454882928fb7330c57786bd141a1b044c386bf13d61b6c1508913111e1f6c4da86bb1996276c4e483ab069e2a46194899f1522333618c831b1736016421186f28fb72bbc3ed89c919971aec1cd89da9993042c28747db8d7e27ac35e8a0d07562bbc1c586c1130e0a8416a82d31266254405c84b70356175c01b82970fb60f2a663c46b07bd33161c183c295df330c36f86e11226223c35d8aef13b5330e35c8a2099830be417f822d064932fe17c822d05fd1ffe47e800b00121ffa65ec29504920a5a54ac487091204f454a4cbb8bf232e601d83dc8b4b16942d38426996f0e5c6444cb5801600340184cb3899212dc4f34cb1873a1522657c09101551fae32e83a70fd532b611d83209957148c2434ca98a7a1bda653c59b0b4210fc2374afb967e2b2a57bc74509c62cd42fa8afb108614f457b4ca5810201fc3464ca38cbe1c12547c64b151d327609985a0966b2cd464e4ca180420094439853709192cd60428089166a168264fc537090d327604280890b3d326e536831f1085326615f82b71361325e26b852315450b0e161817306bd325619c88409927069c2dc4c9198c6))) (q (q (ReplayFast.packedGroup 6 0x26ba6a9c97b035627e26a8c33305292e8632b85cf1741353e2cd859f083a11ba6a6c04b14721862629c04b001a314a5efc16117bd352e02585350a7201626a4c4af157d351e5a085b89a8b1c84385c3330e15350e30e861704ae083a69dc255041d347e4c4871d133530ce0258739186532c616986bd12c61afc4ae8cb112b21804373873912d6341c68ec6b712b5341e025839b154616ac2d7889b084a08e402c4cb192da218c4b383ab0cae173c2db82d312da218c4b3865714aa21346588ce38bee1b9a65ac8150ede12bc2ab8abe99631d1439c8961107e25aa637c557146531a60d585d70b75218e169874310c5315e1d584b711da31565bb84968887110c1c384009897012c1fb80590a5204142854afd82ae2bf261bc59b0d361662616c161183705642854c05840a18625c7c66112c92e0e2ff890e96ff0ad44a947958f321e525bdc959096a25725b7c2d717cd2da621d8c5696bb030c0354b51865a255a22fc40708bd2d262ab896c882f105c2014b3d894e15442be4b3b85462c4a49bc2a3056e24da598c95712aa0c1c6834afd812a045256cc04b001232d2569c9d1156f1aec4b14ab58876104c2384a9182ca09ca0c4c187031204cc01d80ee864b04e41924a6f8096002c00680091015244e01d81ee921f00ec0f6490b84b601a60258068920f0ab46a1467d8e3e351a33dc04b025a01622a3c67b00ea19f22a1c54300aa151a481c02d152124060158c1a828f12d40a348ff8ba630123b5c72318a901f603e876a91fb21fc47f48f58c8632c2478c72318dd21e6226887891db173c67148e98996327a129c253186d10de22184369123064c5c748118096002c004800d0fa11dce025800b00120034416443180962ada034c00b1859019e00981a280cb068c2d8404b80d2019c03288e1009623b45b7890b10222dfa216c3170ded032e1cd848a80f30ce4149404b809629ba027c3330356344a025c04b085a10c2025c04f019622440258a6f1a761bcc3a686bd120e244c48086570b9e01e40258891019629bc0278d3b0de61d3447e845d07161dcc5a888dd87560f2451d87d48ee7012c47e84af16a1013e03c804f078a0e7c1c2804b11fa23c425d89130196224447489070e661174033806500d22cec3b988f911ea240c46e8901121e2e0c35f8b30921f241c5ae890f0196012c47e845d112201e41c5890b0e9a051c5bd86f291eb019c03480790196013c1e2839f1462237434047738aa6145455d857c879b05ac3b941478bb22b641d58ad28197241c55a890b0bb235144818621009623f422e889111d2244c1e6865511ea032c0a34ab59a8a240c310804b11fa2ad44834891809623f421888910c42347c6a2890712062ad622e86bf11ea0f3435e85cf120129ce2f787430d5d22462188b8316ba224448748dd8d7a10c2448c7390de5215655c886a881f154c28c857c828f012c47e84c30c42347c483845d0e5a1a1c53986d480f310c403c88f516f6347455a4079828e240435e8078879b241c02588fd12262bf41e64079809623f403c85ab1a3e241c22e8d4512061884485872d0bb2244c1e6c65516d2351a132c85705ed051e03c804b11fa16ac3108d1f1a8a241c481845d0b9e194c6718b3f10522d2203cc5cb167a23d45b7890b0bde17dc2f1890711ba240448983ab009623f422e84af112201e442a871f0aae195c51d8801104a1f5463485850d1a1a1c1e683c904ca09b4134840f006e07443b385bd189629540a3884d0e15351e2ab8b269a8b18dc5374d3f801e02aa68fc64114dd2d2657e8686967b2dbc5a440cb81962cf232ec55b0cba349260ec5dd1839333605888d8987f0e542454b319662141a5c0c3331a252d8667b881696bf1d0c5fd4b35802202aa599c221044e0d82586c411081a161a46cc4a7187d225640b87bd153d1d2636e84848b3b1c8c2a98ae0886f0e1c1e040858c621bca025c43711e20214476804b1022242a044cafb1095021648980851702022421b88f10096242c26c85990a9e23643a089070e92167458688f50e06212c35e8901112a2bea586c04b16911d263a488d90e82242c025c04b16c11ece2af8abe8e932c341ab8913120e236402586570f661d22586c8d90096243c474874516bd236621b88f10096243c59a84d916bd167621b88f10096243c3878b3509b216723b0c26719991676586890a89a70eac3b087d4886f012c599442f885e10dc343404b80961cdc21844a187fe141a025cb3509a6242c02584a111b2136c59e404b89a6242c4898d4501120214025859d0a9e2cd425286410c6e241c4818719164e212c5538d3e89a72cd426984e511b2138c6a28089010a012c2ce854f122623b447a842d0c6e241c48186551a3e1eca6a2c04b0de5350e1998a4e9a8334ac245404b8a4e012a69fc6b30daa23c42ec84d711d934f6110835a9a7714b40254d3982260bf269bc48b0126142a602c4b5180934d652a884d107d34ce2e78b189a63044c2874d1f8b9e347a697c6b911c134b635a88e0812303cc0788091019d34ae631850a9a530f7c66283e09a4f0a043534d258e321c0a630c96f133e304c4cb48818652220463082e69947083430e4245848a328a691c2f905fe04f411680588eef1ddc4274d2184ba0d54039867e9a3f12dc6024d1d899e121268dc425027a016268ccd190a7a) (ReplayFast.packedGroup 6 0x27aa720c9db136e27544e589d11c7f0eac5d04d03942a272450d89eb1a062832710cdb31c420d4242dca1f142227144f38a0914ca0eac5a08b1c8033006442d449b93a6272c4ba89b713a2248424d89d49c7b202c35b882e9c7726944d089ab11da26ba6d9c073108a36ca71cc30305d138de71b89d90d7625aa71bc6b91a3938d635b898c9c671adc4ed42e181d60b82718c6610e1938be422838500dd389e26c8e269c5b38146cf4e259c4a14225c7cb8f12c538ae509898512d627a450589310cc22eec5a2870c9c53261c154896c9c4f367c712ce05090d388e36385749c4301d442285069c3f284c3308a0a9b6f36dc4d7872b13f938761e9841b08d9386e00480149c3312ec4ef4a438356290a516ca2d13060a8c4d84a2d944a28b270bc71b13f9385650d8a030e5a287a675cceb0df1384e0978afc8e231c4450f8713142d38160498e049c2328644d9873314011c9e3938a2114321c7c5004d0d9442286439089b2853b0a74616800b04aa10c42d3819698af271c5098a0b13d22864498849b13091c96503894b138626044968d0d13c91c463888724893702e462b43bf89360efa707c207032d38363898dc69c172f5436a4e098e0e1c146ea86571bad381e35d898c9bd7097412a86189b6705840ac8508853b36cc6f5829d07aa01cc0078cd9090e38160968114853b01cc6d9807506aa0d446f585a7073a37bc362829d0ade11142b3844d0c2e3704701c5ef1c010a765e5807300ea0d54362800f19b2045436086c700a6084c14e4e019b9e37fe35c8dfd92c625744b0896d12ce256465a8df6945328a44e289e7095e27fa6e0cdc11b5f1ae46d74dfb92c21c544b64df99442284c3ad8a0a828f11740a34df792c625744b288ed12b137d64a3899513562ffc4b14df381de03c409980ae9be31aec4b34d539aa625126f7ca810df137b63588a1e9bd736cc03a807306aa1b046d9807500e60d446e18dc98df20d943794db380ea36cc66c82f50b4e17cc2f08dc8989b31345084de997d21b526f3ca1f1bcb1acc4ed4de3943e1ac45104de194221d6c504429d832e0a743644ddf943e377635a896c9b6701d46d98cd905ea1af46edc5a7039717dc0e54dcf938e373c50c4dd9944227a42ab8a009baf27e42ab89e09bab286c4f2855713f9374e1d589e29ba328344d589f913c2251c50289290cfa301c1614dcf944227a45098a01141632d44764dcd8cc22de26e5ca070756270a0e5c6c10396065a393c72714361c544fe47278e261c9a6e4c197053a072a393c7271405371e50d8717135d36ce03985a71b6633641cd839d05ea0bc4085819700b2170c0dc8259047a09ec3014db39b66159c6dc8dc29b8b1ae435d89d89b6736cc6e1cdc3143a1acc4ec4dc38d621adc4eb4dc1943a1ad44b54dbf93ce155c4ff4dbd942e36ee35a89669b731be437983170e9936de3948727135136d66da8db7124212cc4e74db7894e12b44934db593be272c25f89229b6736cc1f88d689b67143417886f89b631acc4ad4daf8d6225a26d6c10b02720bf26d5ca53052536a608586bf0a1615c424e800918a236a437c86b114dd36a6004813911c2121c6d3c6bb105d369602c83f71199096612c8352812b055c04a80ce8647015402b832299531ae44b648438e7e32a442146638352198c2dc4d91801636426d1c41b084216826d0c2810bd607b26cfccd9108a143a6ceccd90a1e21142454c1589ae366a51fc0fb147d0b1639782c51829366e2f28d069b33056c17f8bdf045a08426cbc6f7063e2a3a6cac489113602aa6c9c58d0b121212392c72514351aae12786aa9b23002400687f49b1f26d43978a1a9b1b0ffc6a14d8b801a002400588369b13109402c41eb83da07ac11882869b0f01641ce84849b0b08c41424d8389b6352c2434c4b8ad2312a10dc67104f21aa200ec18d048e086c00e4d819576160a6bfc50f0a0e056c2ba4d7d85a60dcc1ba827b026e0162682c6671a0935ee2f58d169af3198447f46998d421a6411e47958a16141c08583f700b100760da8795003935de2a984b30fcd35d618c8bd685871ccc1614d73833a16ba6a3cd470e051d6e330875b162d35c639c8bee9adf0b9c6b6c1f10c310b0e13682c284131ae44ae41c58412002a0dcc1c50372180a6b5c315062601626b4c6f91acf0c6c6b2c31900b1358e37b86f306362a3a6b0c3e70445346639d8d189abf0eac2af89ba9a7b089c69e4d5d90921e3c5d64117822e01640ac83191a37080417b404b8096346a691c04b1a4534660258d1890d3012c43440038096000a547c04b151d33460258cd0974f012c5d34bef80962fba576c04b15d92a560258a948f03012c3c04c41809631025c4c04b17112bd60258af49163012c4584a79809629e2580c04b1601234602588d0948b012c52248cd80962332005c04b001500260258008801b012c0064635809618d25cdc04b17352b360258acc9733012c5cc4633809618ca5c5c04b17152c260258b089587012c5614a8d80962a3257cc04b15f1210e02588429503012c540464980961922524c04b149129760258a5c94c3012c530403d809600f201fc04b007d016602580589473012c51c4a478096291a6adc04b0a5e14ac02c4d598aa22afa2f4c2c709721b5207bc76901ee17a2628c04b001a31426abc04b1736193a6aaca1b0666)) (q (ReplayFast.packedGroup 6 0x2b5c3404dd3940a27046088dd307913a1e4fc8acb13791dee4ac89610ef6258a742c03f05ba0792741c9e1165a24a2110c68d04421a1a740c10500b139fe1888988991f25cc4bd897708ba323a531c3ab14c52f960978be49cfb0b6c0744e7b92e62afc4be4c8f92e6323c4be488398a2002c4414e7993a2272c4e78d49136d39de70389549ce339c44ba4e75836202f44814e738de637bc3a64e718652268a72fce570b1a1bca28fc51f13f1143608a81c5089a1432107ce6f07ee397c30c81ff041d39be30b82570c3939b615482c1123139ae7358657130222a44cc4e6b932a22a44be41b7836e065a618c0710d0230c2734c0710d01399e087806a9ccb1ae44b04e6393120ccc4b74e618efa0b9a72fc1c50c3130c6082810f18620162107c059041e029c0364e5d8a0e30b42874c31986201aa72dc33912e9395e6cf8c85185b056c7024b31924612d448f4a3193fe24bc25f89d6944b2894516895294270ce44c144a1933a0ce44c242f5933a282c50989850cc20fe2177c997065a26b214ec29d05de2cc461682f50942169c1ca86c11cae28c41a982291c6d396672c86570caa281272cca070cc2283a518ca31063238da72bca491c6d30b659882ef053a10842f78c2d0b4e178c59b8e251ab5395635f8e0099bb0e546e14a3184aa093c11e46978692337217ac3850c3a37ac51882f50a22058434b4e53840a1872728c44f0019393e4f1855713f512860b084a09c7b27a44b58985177624c2712cdeb040a186430e83fd0d0136a650f8a11129a282450b8e4f13050d1e524831918810bbe14e8421064e169c1a38deb05de2cc42f785e30bea2cdc291852d0e4e1afc68586b91b51342e4b6896712c6256471f895c90f3264c4b78939133e25544c58995131e246c0d58557095e342a177c01305de21e40b0800c9c3b13fc30b844d0d012cc614e88539b62306a1eacb3112d50bbe00883ff05dd0d1e14e8853185a0e541a386bf07aa37de2938e3687ab05841ea4ab98e722be21b4c369157227f439089a895731c7c39189ae86d3280c50d873313690d464ed834d8d7625b21a3cc2d0026214c0b0829d0b4e10841a38dc11492149c2ba807506a2085457c8a8106d208f21a3cc2d072a0e3c4298161053a153c2d384210a260c9c2b78565001a387412a824f1b8229241a6823d068e1bc43558ab91c2a371c50b871f13fd371e38e8719135d2ae65e589d7143e271450b89ff0e0e2ae45a64db38a520162616c29d185a148c1cd852d1b66178c35f8e029b670a746d88c2c869b0d341aa8af915020da412a823c90a70a744298011070a0bba686cdc71a1936a64e389e91416286471f8a2090a70a7461685230a5e11f42968da91b62178c393839b064e380c42983a11b66271c5058a19174228826d9cca90d72259c4b18ba112b120de03988369b6314b46e04da9853a30b429685ef1b8134ee6fb8966993b284c4e389e9141623b450c4c2d8b4e0a742108b3718372f2c552caa513ad2f2e35a8db097631acc4c64ad7832e01b2552c6bb12d1297e4ea89cf0e66268a34bc44d00190c2e1818696860f0c2c18389568d570974355488f911e280439189b2911f1c5c38a89a890a71f4436384a3108a057441bc07506a91f462518afd0a211a5e4ce8a01130a26cc5058a1910a6253a177c2ef0a2112860398159108a14421eac57500ea1b041aa42ef8262056408a429d853a1f441ea85a71bd60bbc2508395185a0e6c1ce86971bce01bc52f85ef0bc611bc3408619040a016436b8da90dba15d464e84868d2f37ac52887950a1601bc10282f10c3208f434b85c10d010bbe62f831906360bbc02c882d882a1872250c7d11bd60f5414e84a102c2379c41685f5071e223a416c4a102c21f446f5829d1c8e185c226800d105a297a250c7d11bd6169c1ea829d094229442838c1b105e01bc1fb8b370d6631423fac6b912cd0f563e88deb07aa30b41ce883707aa0e5414e8c2d0fa237ac3fa8879001234bc4054a5f80122ec23facdeb064e142c2838bcb01ea04541fe87c300a604bc69d86f90c32202c32887f511c22b5c3c7884914be1fe4416c5ef16a50f563e88deb053a0f540b08879001a32042fa882c906f37bc1a8482d82c238921eac7d11bd60a7419385cb094232041ea83cf0bf20e642fa85f118362f2c41780310f8a1fe400a84a3106e38f42558c5f0de637bc180870f105a37a455282c497972f2c0044c819c8e0e7c02b8d428fa336cc3e886f905e20c6418d8c8100b11f4614e8db3064e172c71b83951b3e044c5d885ef0bc617dc36087d097632ec440547d19046202c3fa87f3002a1f143e887131c9f290c713cb4114c938960068009111d379e00484451a6137265288e2f0a0d36ce6f38dc91b6638dc1cd8dc10d820d5403a88451c4a1afc71385749c4b178c7128e4d8d7e13647014e4b942626145058c13129d38ce7198a209c9332a45104c61932a318449c4a6f8d7229ba66dccdb105d390e72189da8e231c445108a1d0e322862621cc4312d9391e20a8385073d38864ca8657133138364fe89f913f625ec52189449bcf36cc193834d06a201d44228e210a9e383437986f90a1e1c3c18080f51c0a1b1c36b85750b1a32146f3870710921e3c72286b305d22632722c2e9133538361a686c11b81371e6e38e0d0e5226d2721c9c90952) (ReplayFast.packedGroup 6 0x153c1a88bcb1bc10706055885d0b4e170c6e08db90df20c646f385670aca15a40e086c89bcf141c28584150216016266bc97f066626b242ec0ab1b92309c6988cd68b87170c055829d10ba1704522485d8b8602ac42e85e117d6370462f8db906320c6c3ca80590ad20e746f38c819b4e23825e4cb270caa2f220e1cc810386002a2e1c0ab0b86367c1ce810b00b2370466dc3190df1170e2f280ab0b4e391c698850f0b86370437c82f3032e336a6e8cdd1141938463eb884a9ba3281c6e98dd09c1f281c3898a0c98df27045078c6f13f537966aa89809ba726ac199897c9b53083417f41c1801607046404c8f9c66396472087050d6e212c59f8c9c9903383c005485b930626c4199885a9863328c0378c0d8c2e39bc34048a380ea228a162ce5d090d02ae16280ab181a1b5c5c44c0d81560b142fa8aff17e31b5c37947d78fae2cfc7068dd3163a2c5c5f88dcb13c92fc659f87d7191e30340d583ab12812ab64cf8a0d143625444da8bf1130d02ae16285f50bc617bc71b80ab0a461b0435f83d490f326745058a19129e25ac4c284a10356195c1fc82a515591e0e35c896712c624d448b89530356195c1588339155a0fe21eac7271c9236a410486b90f062564257896086170f5418583078d722672055ce37073a0b142fa85f70bc617bc2e583070156384470c8486815702ac25284cf09b21c9c72487831402282c4e38a1918de27a23c1c2090d7225644b3896318de2582055c6c1003e11bc24380991862142c2a780ab0e1e1c9c2d08565030221e439287131416271c4a789e912d626143c189308e4b270c4f28967125a12dc392487990f227aa055c6bf01552bee49a8b4f12a502ae00f8c310a16153c04c8041015615d40aa815f15f60b540784afb99022bec5008a0b138e27a41078a2095f7320410486b910f225644b18961041f12bc51940ab803e30c4285854f013211bc3a28e8b0b4205fc0c080ab0012083c3288afb1416271c4a789e9144225ac4c284a112620eac152834e95f7082443c870310961ae44ac8afb12c521e65068951139225b44c389330f0706ac01b82a5017212dc3c143079c6e0e7416285f50bee178c2f785a70b96343443c8de5060e0bd4510430799ce1ae4183896712c624d44ab8bf112a5386672e8d9f108a384e0398e049c2317d42f18e4c9bcb1b041624ce78d72255243cc6bf0d82339c27084d910f20c2c1ea4db7926a255c440895299cf007c2438c310a161b0423780410dae1b7c67383d50aea05540af80f110f20c2e35c830a99cf007c74585a10266060c05281c5000d2d8e737801f16c532064e189fd13ca259c2578724981b2704521893c830b0dcc1bb82d503092ec66db8e1090a730344dc8e1913950c2e18589b28a3f147c50542c590a60b125c9c52d183522663af8bfe910306ac5c9450d860e39fc4aa42c59b821bcc44085e1058a1d346f7839d18350b1644085e70bc214346e086f30df20c0438785cb0e7e0b146cf8e5f0d8a03d42838ddf108a01cc7028c85094a22644cd8a11142e260c46082e90caa384a44cce0b0d6a310c44c42c58bce178418082c51336284450f8a17129a26c432a835910a21d7c67386c513050b165d88de50d66274c4d189d5127e0cb432a82c511bb301c1ac48818a1a370437986f91d320c0438785cb1d42266c5088a09143e198444089ff11ba0e746cf8a8101ea32044d848dd943e28445048661138a266c1c585cb1c8e275c25d88dd0be619244a689b11d2e0d644258b3f18263456363898291bb282433089c513360c042e58a1708ba23744f3850f0a0e03d42a786c7164e35744c14881943e1c3c39f8e971102211472380731a293a862868dc10de61be4180870f17960e746cf8a8101ea377435a895512ae2e3c640c32d184a0d62440c5650a0d14366e0850d0bc2179c640894d142e22046f7839d154938fe35d89d69103287c4cd86f906021bcc38789b104da1b144408982990314342f385e11b821bcc640874d1bde0e745e54c818df20c04379870f0e7e377c36286b512ce25544ab893512a609b4440cce711021f1c0f88a750c3219445d54899906220f453a875f175624e44cc898912de0ccc162450d9b821bcc37c8e990e1e22642f9850d073a007c54083c10e9a3204750899b138a282450f8a171362279c1968e3e9d431bcc37c8a810e9a007c1e08c810e1e377474f86b512ae0cb46854e9f8d6a2552730cc79110a1c0a44cc6f30df23a64180870f0b4e172c30186490d26226430c8e4703e208b453c812f0272142c642854f1d3e266c50f89b1065a398463c4e9f894a153c6f4883114ea1ad474ec96d1d37255463c89569d330e6c60d4e4b86b2255a17ace4b16820bd2659c2a512d11a8e351837896632cc465984b9137138b64c5832d13410bbe38382ef0cc23a5268ace2d1a293a4635c8962917322e474889969b53286450589e9138e128471f4a139336284c6d44c35986a267a74bc99b10b60cb44d84e95932a0cb44d54e939b7e287a735ce6b0e053a4659389989d1f02a46c1401f87fa007a56bc275047907160e28ad69d1b264c2ab898e910b22144d74c3198623812709c77d07f132062b284cb1c251436723839f1902185c30e8e6f00aa003c28680730d01384e2858e1309453a2e74485691862142a744c3fd0ace141a56bc6191216)))) (q (q (q (ReplayFast.packedGroup 6 0x246c584b50fdd07166f58bc4838714946d9414f864e0bea0a6c3fd0cde185a098c523090904564a289fb182625ea057ca09163a2842003c0ab0d7a001c5c980071b62370a055c0070262149c29481c501560e3c0e180af0a660e1428886bf0bde09d4008811500e6144c1c584ff181a37f41a88e59029a1aec4e78557139504c60038421038614a42d381c501560e141c780af0bde1afc2fb801300220a742e585110262045402c854d00e601c40a78c0d042a071c3a28d4f0dca0dd41198378838f3434144823d06021b0455682f5191e1adc460898c828f1b7436b8d4e815f07140558011000e2ff429983850386144408a807100e6149c524838f0026169c29484210a260e2c2818cdd070602bc606814717963a4a057c529000e2ff429381c501560e3c1c184e90842169c00983851492004429981c30a22045403980710a06053c57e829d0be601040e386c9053e02bc1704383800e10842d381c50156004c1c2838f17fa292400885330386144408a807300e2140c0a78afd01ea149c1c185290fa21b1c27780af08e9140e3248a810c06303413d8ce488eb33741e785f30e9a1bd41808bcb1412287c50b899b1362260c32b8d5d06b1113e4608c3487a7265c4cf899513122bac4b743cf808239f21cfc9cf08ba26da0e2c5290386001c21081c50bea391c288813100b238dc18c86d7188107162b385a70a52070c0038421053a2ff452485330a4e0c64620874d10ba0e7c1e783d30b16151c281838f164207121cfce47073e11d472983830a8e144422781110019140e281844e838b220c08881c500d5159e2f785a70a52070c00384210be2391c1cf83830a2204c4088805917fa0c64620869f0d26159c34c4bfd8a52370a5f8c93f035625d2294c529000e148c5f8852d1ab60a742fa83950156162c72a4bf18bde14a22c5ce530a07140c65f456783fa3942294cdb1000d070e6c785e30385072635d89608387363c0e1800708422fc42f784ff053a169c2fb81c9166d13fe393827506d10726009870f09fe149c29485670b162ff46868059181a151c0e44b53845a18720e1cd8f0d7e070a5a6cdf113a92bd65068951142a26d44c3899f1486295c440451f8fea28620a6c5cb0bee17d4429814d0a3e39e435d877b9a1e258a28fc8530a3e1fb456d87d914aa20143bd87d71d0e1aec66a89b6829b27944e589df137225044d28b4d08ba09b40a688068b132b2c1d58c548a3f281c6e58b7884eb1ce457a41c3800e09d429388a30a5a37246c7854f0b96178c2fa8e1d03863964381884b15b637f435d8e7884eb37246c7800709fe153c21085e30bea09d4452861717e2147c1cf42759b1e17d42fb85e31b92001c27f854f08420a742e585230a52159c2b485890b160e7c02c8c0d001a004c0e185470b86212c59f8c9d16a607243608c8f0d6e39c463041c984ea1b041bb81c9045a097a5a9c5f716a537262f78d8e9b8f3854511c7191c2d051e511814713fe275c4f38a09142e337c4e241478d6627544e989b7139e272c0a389d09b1f306c5f8c395000e1404210829d1a4602aa0e2c20105fd001e0e28bf1000e0e5471b451f8bee1c9c28f4ceb889a19fa5fec5670ad200323ebce3b1359147e36086bd1c66170c425884f1012172c59f8e0d07160e3c42987d7140e2ff44e8851f16992d4e00985e307261b042a381c900b207f412f823305ed21766b5885d00b1223e4478a2114061cac4da41c18e0619840e041c5800e0e140088b53038a143c3c98cea961f25d4587892085df0bbc3814d659a06287c68dca170e4226c2681cdc71b1d337666e8a1f13621c8c4ff4cdd99ba1c7438d89a899bb280c39889b49983275c4f38bb7875612a45bc43918df20e446b24b53800e0e14287810b038a0e4c6b286f895af1c1c0e08b271bc921760fe8ad68397260c19989b0838b337400341c1935a2b844bf40cf8f26007c737800c800f02ac0e080cf0e1e1bcc0038a510a0e379c0e28dc9108a1af410080751bb5071605582050bde0a746868b5306262eda003c0ab0382033c38786f31982309c287810b0f2634c42a7829d000e1af442e8d0d0e4e159c2b2800b040e0bdc6b585cb0bee17d41ce86c100821b7436f80af012a03bc3928c570e26070e7218d02819f070405581c3019e0714283850b1b92379c42282f30d7a08dc03a81ca838b07045f881c487df0fbc3814bd7996a2b2a0e2c0ab0382033c0e18c270a1e0714179854f0b96169c2f18197034a0a1435c8df8850b25b44b1875b12c9033e0e181c101560a7437c80cf1b92346c6f340cf984e143c08587931a62153c2f781c505ee0804103800b0ade159c35e86d700b20e2c2e585f70bea0e743608285008238cc0578853019e1b7436f8e5901de0dcc3818e111ba107166138d31000d070e0e080ab17ae378452885070a161e5408882f3046e17bc1fe80ab16a6070c0e24b538bde0ff40368b530c3137860e08bf119832f5c14e80ab038217d46f08e47082a141417f8d6b040a1b74660813915292f5e055829d1c822f5c3ca4e4190ba0a7405581c10bc62d8c28282f890bb17bc0e0ce41015621740e04e418df2370242ecde1082a21726f0c50f05e6187242ecd671b81170e72c87028383170c05585cb0b4e21740e085f11b821bcc37c870f06320c6c53c8de71c8e143c1798197034a) (ReplayFast.packedGroup 6 0x17e40ce81a1138a350c52483f718be1bcc6f780590e9a26c409783590a16212c2a7856515b6279c0988abe81fb18dc4a680fd12d2215c35d861d13ae0fdc2968dee81fb266c50b89b106b20cb4428889912d103de0558dc1015e18dc2d8808901ee06740d08d431492317c1fb8059027229242458bca81ef02ac6e080af0c6e16c4145860301ee18dc42b861d07ee0bd46f740f78c6e0f4c11b8a4905e21bca057c089051637042e584f11cb203f414881dd1412285c4cd8a1101ee0d5c57c873f13fe063c0e785f9138a1174123884b1092213459f881b009a02bc58b84590d1a08841d283a90486066c3d387990fba06cc1f681f90c25091e57c873f0b861b1c749418f83ba370407b896915f21cfc5088a091212221c1458e590156172c301894d0d76275c2968c831912122c25284df1b7e279c631892f0b861d6c5bc850b19b2212c0d381a90aea2b6c0a0843481ef0774508808913360a2c50b8a0901fa0a4472c85cb13620cb41ac884b109221344288b3f0f1e01343af80af162e25a448488cb110e172c71c830317fe0b9c4a68247031e07d42fc81b3138a1e7422c83a901ed0a1652486f883bb03f41458e59011237040558289063a0c24424881b179614b42458e5d07c61ad44b2860d0c420a242fc828b1b820c7457c873f011203f42e58bcb0a5a02ac24286b51bfa1be41b281dd0a9e0a140d2849f10cd0c2657c80ab08ea170c193854f03ba2a3c37683088c93283c4fd8c110d0d077605586490df20c7c34b81dd0b611a5e4338afd0a15192652481a10b610c7614485f905163704055864910960c72324cb3f17961ad42968b891a761214265874c8a9b2cfc1c1c6b51a750c761458e5901121ad4725895485130a2c72c80891b8202ac2e58603051218845478533063a212440d8bcb091639741f186b50c1a259218ec5c30a9e0c265e5848b025a142a144c28910962a9c5e58c83094a137c36a82bf8d6a0afc49a42898a9a170c2a782f50df20c7c18e8bcb1a6e0a2207ec28b1cb202246e085cb0706282450b899b142628444c18339039e17e41fc89c5109621244268b43167e1e3c02680af0b722ef422c83a5075206c44cd89091196221c4b485a513622be439f89ff08ba1a34110819b0f4e1ea43b8874f0ece03f41848e448b4b38e459d8149011a294a1e9c6f91882149c3a64383851639640448dc10156172c1c185f90b4a1884547853307a62be439f86b512aa259c4a9896110fa25622d2cdc1051602241c185f91cb202ac2e582f50de60f4c39f8bcb0d6a12144aa896712c6254c6fe84a506721344420858b856a245a1e9ca2507a6212c55386d51796159e252848487a72eac1e943838c062f545e586b5190625544b3896312a6129464a414f8ad2142a044cdc101122a3c18d853302160a2c31b864d0c42172c2c585f9029e0bf417c825506961a5c66c800a829f310472c8383142e27145088567108627fc22e8687104e209440d8a750c1e1c140f8814e8acf1d34549885a8707396435a856712ca21241c1850e8acf159c2e1458b9b820224547831b02160a2c31b8e590c9a18842e586030b16282450882fd05f207c4193860f14ca163e40e884c8b1731042c5808705e30bc43a6458b97961ad41708963126a254c2a781ab0509159e2a7850a851737042a38641011219242f885f30156172c145854d1412266c4d88969142227fc74b832d0d76198438289d710a214b424284d10ebe23c4497454d97d22f2c35a852d090a25544ab8b8f094a204c1ac428b8c8216c414586f3188208dc52445478c82149c23f4435892602d448140c5818a00c2217c42f086a20a459f8b1c8a53195c531452585c2356c648450392b20aa44b944ef92b60aa44ba4131894a12a409889d68593026c48042bf857e0b2448b40ab8b4602aa274c7070e06379432b8dd288eb3964382438387c6206c306434790962cfc64e86b91a75072e0e58a1e85c3356c285425f938e0eac4f44089800e370404485b104be0a2c170829d1492317c18d805907ee34c4618429d846e38942c58c5e851717cc349827590ae186212fc3470de502266ef80891cb2370400385cb0b620e0c504825f0bf206740d089c514921bcc6dc86f90636016414e87f914a2364c2a785651981097e1c18a111412370400385b10112151c2e5860310ae097c6dc8a49046e067c6208d390e9a09d43fc425f929a215c4b485270de61be439f831b06320a2c4d88c9900b2068c1da84650322260c21383f104be0d2c1a4800a8707370400385b101120e0c0ce81a114921bcc6dc86f90636016414e8cef14a2364c5e5429d853a0fd42c785a48707370400385b10112180c1c1819f149236e4178cc97179509d642b81a3046e34e413a8265068a0d0c00640899bbe370468c864919ba17c42f985cb05e22824508894d138a26c44b4866119320ed44c186c71b7e279c0448702876b06ac44a8c1285e317cc0038dc10b62215c68c83b5033e064452486f30df21a7c34986a10636016421383f104be0bc428581610aea12742428bca889729d454c8dd714ca393a12fc2ff04be044400543b58be6370400383838b62068c11b86f905eb14b45e54265834608dc13242e187fe0e2430b844b18190a76285850702160fd402c42899ab6122c679848484eb0ed40374215801231420e3c00b001a)) (q (ReplayFast.packedGroup 6 0x2dbc5aa89b696df2dbc3608d1a9a7327ac38989e49a6f1f6c3734b8d96722eea356c6ad171a1a9a3e7cd0f0f9e33de55c8e3699df0b542738d088f9f381c63d8cef0d761f3a5fdc4e7007618045e3857502be055413947ef8012003400587ee8f9f153c4d189d514be276c1968e6117f6212c428875f0d821f3a677c6bb0d722764676c7350bde33ba20fc41f08e1337e5df8584992b19446b64c7b813e38fa563c467158d2a662f18a98822f003c08b4c558a5a3152619c161186531be3908c7a948717445214b3b8d0a2cea580cb891601210e39f8843160b2c145404c6d852a02fc05e8daa953317d470148478546211a08dc4af1531045e08b811a988f12ec66f43b38766311a351c6a314750ed615b83b498ab395c5754c3380e2366260ec71f18392de62418e18881f1c542074b3d8a2a2cf234cc4db0d312d362548abe967716d45bc4b31884a355a58ac4af1ab1113e171844e95eb0d5c64a4aeb8a5a1212569c6cb16610efe22483be94930e14676404b8476012a0d6c7670ea228d40d6874e92270b4448949498c6e16b23c0c55902d616020d6c65b035a16e232cc65914690f562ab8bb8813f38dc5758e37013e0f543c086370b5631542d6478186a238dc04f8c3318da0da41ea86370b5a1e045a688570c32194436089368f0318dc2d585ad073206845248894813f1afc360809e8efb0cb41ac877d1c7111e65068af50ba2254204fce7718da1e043878e370e721cdc1a88e59013e113c5d5884b10a22d0c3af8ad3169a25243e78853162a26944bb895d11022cec3b2847912812c5625381c892931e043878c6d1c6e1ce41a88e59175621443af884b089e027c5a687cf1292265e35d895c92931e043878e370e721cdc04f8c6d06a2113c5a68cf71cb22eac424881b0f1e212c5a1850b0a0e03d404a83e305d20c0437c8621151e22d4095894904e631ba3e7cb431346256c4ba87cf15fa2cec3b289b708f302c4548409f8d7e027a182c6bb122d027e3608e370f021cdc636809f132e267a04fcc5118da38dc3c087370e1e1ce4227809f1c12212c5a18d1b15b61aec133c961122e254c05c88d8813f36d44f589db111a234c49989b51406286c4c38173123a0ab43dd8b430f0e1dbc40487cb01b22cb41ae835f08f2027c2ac830504ce2c524cbcdb51326263c4cc891b12de265c2ab8bc10cf934c6741897c9a37272c4d18921123a25d267bc6c119ed343e35d89d099ef38dc52487810dda1ce43878c6d07aa30c41a88b4d1cb224de73b844f1756212c4288b430ebe37d43e786bb1b6d1f3e4d1895b126e1f3a618c1a10b5930462938b250de608ec6088c3106411e0671b87811c6e0f542988533151e2bb2679c6af17da11b2636ce370e6a0f546774c5398a6259a554cc6d15522eea677ca250c822bb25e1cbc31395339667285d70b9e252a672c9c30ba224f257ec6570b9e2bf2660c4210b552dbe2738b6e993b139464e4ca38d72245a64ec2d70dcd325637182ad122d323e5308acd04621aba62ace47180f39bc448861c97f7273c4e589a313b6256c490832d11e2301c55e4b15977e161a51dc74509ca2fea48ec2ad16291b8e15182a712390f5604483d514762e2429686e3090e142c242812d000e28e470c4c5392ae1ccc4b04a3b81120f545758a3a986304bc2854a3b87aa022435f8ab90bde0da42fb85f50b962d3456983510cae30c44c789391316264c4c483ab08ba09b451d88250d1930c64298bfd186231464ae86bb139530c651983ab0aae2e8419689a897fb2ff44db4c11964a149c5408a5b0a0d2ff635d8958978b301c4784aeb8e6e149c3c04847908e344a1eac0890d7e02242fa80ab15d638dc5bb86c107a9169619485a49727286432b8a20971701cc7344b799cb2194c50a4b778a4613642424b218016386a58bcb770b792bf659f8acb13952bae2f7808895bf02e467b4435974602e415884350fe11a8e3a085fb0bfa010416a818109ca03c42cf809102ba1a8a556c4a9096e2482019c19100652a661d58ade95270eac2578b7894c7396c4c64a53971e25b2528c9d30cc2276a3e8c99d138e253c4d987d11309289632585310de5206640c8824942719340cf85b0940b1aec4ab49ad888e100a4a4ca05135a25fc440894891832a3c37c85b1116308dc1904899858e245a44acc5f0a1608dc441c12f00b121f64ba88678d76254a42ec3f70c2d216e1158a408fff054c0ae80f08fbb09ec1b8437986f228223e8c3ab1102295c63447cf97e20a4c4ba414d8c6605321bcc8811305033e1688378818f0ffc0674031818e00c2216c42d11611e7672e848a8f33212c5a189068dcb1f3c53244c1898e13044e746a1956a11c422086168d3f2584263891685832554160891a8467057c2ba41e5846e08cc0f24699815232aa34bc9ab0576258a2ddc2a90529127e5c586f284ab095417c44358f7a0a621f6c52d161202143798ac3171604bc6ce43d383e2184a18ec00d0ffd063e6b5818e861305e470242f580263632178c2d103020dea145c3f719450a2633483b30b6d091e6ad879483bb002462941b388ce109a0c7c2f905ee042c1028058826300b401585ba81fb0fdc21340f7862e1bea057c73b0df502266ef8dc101121c3c57c8cdd0a8e340c68d40899b8202ac1458089015e18dc2d880f71412285c4cd865701fa) (ReplayFast.packedGroup 6 0x213c553804d101239044ac8c83094a137c2c586d49c8332944b288611c82258215ac4770a9e13c44b2886111be254c4b08c43164e212c426884f154e01344048e41056a256436a84a51b353906261845d16ae38fe3438585024e1ff215ac2a9056a140c48b84df1b351ff631286270ff9149e596892e885b1cfc293842c9837370460d8b890a5a1d342c68d9318aa38ee1ce8d9f1be2042c52e4729933a26643948988964300345904e39834229823f9c00d0012002c3f940cf82ee033a719c6450d512bf657e89749c4f0e2c23d44c18982248425e89269c4b0ec452c4e1d922607360c881cc9c3726041548966842308ac1084e19861a0d6a344c26b0c4e1a2270bc10b151d12560168029092a22ca134c62704d21a22617c5d90bb624f2515ca61034201622acc559185d0abe1578a2a9c2b27e42e989bc873f0e7c4ea4e039c0626fc2ec8a0686ef22241bb4cb989be32e2708ce8105c128b65168a2712d135ce2fc8d7296ff39b45bf89169c1b179467b40d982e60ab406c4e0982d22efa1c4c3b907112b064e38ac113d1336e44886188c7f14b431f8cda9c0f04e452e4e038b9a174c4e14df98ba62b2a6fbc3ab174537d60cf85ac94bb2a3c02c86f9046e16b2179c2f314ba1be220bc0030ded043e087841683b309ec1b881d9047937c62d1800696fb05dc5be4de782e20d72048cde1012133166628b1a9bc3061c0998137090d2aa64ce89b314022614498896b155227a23e8c7d114152d861d581ab056202e45b08c6898231cdc6084ce799ce2672238c41d08e1376e5a182949baf26cc19989849aa3354417f4dd193d625b44c38bbb12652c3e58789ca8b8f171c3544dc9935225ec68989608403080417e467f84ba19fa6e2c60d0b1e1c126dfc6bd108d36de4e589cf13462b8c4ba4db3937226f44e1867d138130ee61d8a02921f180416b890e9b631d042fe8c9c9b5700ec16b8df2908f1afc04f4311941a286c4da898712da2544188826d0356211a027ca0b144228644c2804f129e2e4c3dc85d1035629542dc4d8f92e21c844c04d8d8356195c61c4ae591c207743b9800d102223941da87f2944b1ae44f447db8fb625b23e7c10b0a15027e5128ae50d961f3c04f4bfb85aa06045fd4a2595ca37dc5124d6d840a334430e4a2595ca38dc39b8a250ded357667b85ab0832016245ec5cf117933de2d782390b55095612a82fc809f282c4b589b3129e013c4c24ced883a314635786a504a20a0a08ac9f9128a175c08a4b9f834a30e258ec6b912a52c6e1ef83dd083611c23b5c76b122d2bf64d1829512b52b9635f82669497339450389470bba26fa46cc3331871105e28884170a1522f67138b1c8e170a8c15589348c9f2d0c5cf457b8df2109c6b3429585460a521c9c3930b55099e67b826686bf0154029864e853b16c400385ac84cf099c62840218b9e0082133cafd04ce2ada142c51306b60d7c180857b15ca1be2133c6cb117a099c71b865119da0a7450d8e590c6e0a1214ecced0ca2194c32b8b3b16de0a1614286170c32391c102820d1495099e133884b0e1626a44da88d916350a1631b85f5129216ac1cc829d1ace0a12385cafd0e1607226a8ccbf04211c2e133884b11b235444b6870b19771b044a948d9911e33b41b446b788ba1ada385c5570e151ade3b0868c84cf2b6c57e86b70d0a35444b0896d094e155c46c8d49092202c44ac83a10bea32ec2e88267126932ee3428b3f19761b0457d4cbb95b625842ab8d4912b217d4253849107422364058826799761b041334cbb85ae00ec273827319760f7c0c4839900e611c21d8c3b10b6d1ade57e8d5112ce33b435b896a9aa31aec57ec9d11b1a2bf44258d511346273c6c68d5d13b52bf64e88d8d15fa354632b89da95fb2d0c4e88d8d0d0a256c4d189cf13b62bf44db85f51b1e174449f8d6d094a36d416b86c1007625d41518a9f1aa2069405881eb04e6367603881889adb155c56d8b430e6623bc438849107660ec43608d6d12e935762ab8d5c9b3324fc15b897517e22a7a6c7c9a313b62cfc5a189d112b623bc43886c112ea0a242db83b11ad931066208a25944a359a6c6c9d519da38da0b7c16f0b0135b619982a318d935766a28d578d8225d2407c65308ba23b42e7880e999f00b4014802b199d350e1518b4315b60cc468982951cea124268dc7070e060c9c3288a449a1f138c6ab4bfb89ca024204fccf7013e2552592c2ab153d027e4ab809f12da0cb44b1854f1c6e149c39b85471a1e1bcc5928bfb12ce25943108a8f0e1a04bc424881b116a0f8c2874bfb92da294c0428c44917b22f468d8968917b33dc68d89631a36255436088bc926f212c56d88d8917b346c4ae8d1b013e350c45e844f06d2153c4b6896112ae31144b389530236129c3f38959122e2fec49b4d5989ce355e2fa86e69a9f2cb459c891c917b027c67686c1111e153c6a78d5717f61adc51089b3130a253c45e8b451101355e227888f0d6e27a45008a210236271a6a7cdb50d6e27a451089b3130a1f9c49847d18fa227a26a1c95b1a371f3c71f4d0f8a4e1cdc31b86f298f70b4c30086e696df18dc50a47cf9a1e381c63d87cf0a9e371455c87370a4e1bcc37b823b064204d409c8ced0d762dba16cc6e70d820b625b7c9a31396276c4ea832d0cae1c34425885116862cfc3af8c6f127e))) (q (q (ReplayFast.packedGroup 6 0x1c0c4258b3f002d01ee296863f0f29005e35f8d8b0762155c0058009001a071c03d80170e060ecc4258adb092616e452c83df8d82208a1eec6bf1b16002c004800d042a005435e88110b9e364432b8bd6842b1afc006800b001208541f687ef0bf600bc01a84dd07b9085636088e51b16002c0068009006a00bc1f687ef042a2b643b9831d105e0f7c27387c30fa50f7e005800d001220bc01a802f07da1fbc10a831d0bf62b643b986c111ca071c1ef86bd08a2211c47c8d910a2a1c8c42a859c8f8721dc6c843ed95b21b04006800b001200bc3fc86bf07da1f4c27087c30f8a36c457247c38d7e362c35e881107561b044728ad90ee6364419981ab18d2205c3de8d1311c10fb635f8d8b1b221fe456c87730d8223940e3800d0016002405c8d2f10161cd41f688f90abe09246a78adb0f86212c68c859d06392b9616b809095b32b644704a838bfa2a0a56ccad9151a29ba56cc00b001a00246d3421589c608520e3caf90d822b640e38d9095b32f8c3e98b4716420024005800d15f21afc6c5802f19de2fec3f784af0639071e004800b001a129457c87f90d7e362c5a38b21006a00bc0e3831d095e1fbc2fd83dd87360f720e3caf915b22f8c3e988e105ae0024005800d0ff22d1c59081c70e821af457286b91016021629b808495b32f8c3e98b4716422be43fc81c7094a00340058009005e2b6435e80f101de34bc099880b030e1cec29b8db1010a2b925f1cb4716420024005800d094a2be435f8d8b006a00bc25b84b30fde085418e4b47968e1fbc57c800d0016002401786c10d7a1afc47288111b22362c1d584af096e0c743e98bfb0ee61c841998ba0968f2be41d387f9801600240068c808957157c5a342158bf6331a0e3c4a5001600340048035005e172c0e38811095608542e985cd17c512ae0e388110b961294005800d001200d40178ad9095600542e785d10fde1f141ee839b105e36ac3e984ad0d7e362a255c4ab0fde1294005800d001200d42e5802f07be11ac18e83dd038e2b641cd8847105e15cc25384a31b1512ae0e38811001a002c00485d70f8a1afc6c584af096e0c746d887d2838f002c0068009038e1af43fc41c78012002c0068035094a172c3618d8b005e071c25583dd073620ba5f1cb210fde0f741ef839b08d620bc25e831c979f28ec6314a7b89ae29ea5e3cc9704992ebe53b83d496e7014c1028d4c96a718ec6024af99a5a08520e6c1cd03dd1a964f4888f0d491a8e26d8a7c8b2f36141b841478d7e1b0451d81810d462fec0398146830734a40398bc70b2e167c09b818295e31d142718c7a954b012c09e85b108420e145a98058953b155c4c349b3981e213a3cdc6570b9e1e6a489c4850de61bdc2118a8090b7157c51947fd9be22dda3e5c15f01e11e7e2f78b5e8f3734d4565479189b232aa3a9ca210aa627d2352c93113661a944c24711953a2882352ca211bb21a92367c79915c51a963cc8ae08d3714545b94611864e0bdc227cc35089e398a2e3c9890e2e26722c5c9790666269a2aac9e90e2e2692192ca2117261c0a17cccbf064a0be220bc537082d110657083331bb6212a1d4cd6705f109ae135897a87332eac731870484d7254c48c897111e225ba10fc961135225ec1998294804702e4259802283b32b6c6fb41bd8c821f7a050c30d0c020ae41b0821f04d60a3c50d80a113b6137469b8735198505be1d283a9146d057628d816e81d31bd437983191731033e5958b671755030e4cf898f12de264c4aa8be31235028e1dc838f07b501a602c8a8f175d00ce01d82d1037a33bc1408da1122601a40bb8033047208ac11b81d906f61ffc39e8554806700ec14082d11b42244c1cc817700b2028c01983b9071e0f6c06180cf06f6057409c80e881871a6c22040a385a2028c061439980aa119c1cc8acd0b8e0f6a2aac4df1b85149e168803b1c3a07b2224cdc7142e2bc44ff427782f62f9a0dec1bd04ee07b2061c0c302ee2f3a220c5e50b550f46220844d0b3d0eb61cd889a874f17d415ac4dd1a0d094617a85ab00ea094415a86a485eb16ac5f686af056b0f4458342678af2099c3a68c4084cf15e424782670a5a31da14dc987133e25b4247830306521aec14d89db0e1e2e220dac1b50f361e7c3a980630aaa0eb4248429b92da37444998b430f961eda131c6b912bd05d609c8a8e8283216c17a40e181c2128a093c1270e22050450f8a170e3e1c844ff88431361050609387110e1e2be4681412798360ad44c18aa5143e285c2a78a11164e212c56d8a1d108627fc1ab84770a5a1b3c252858b0a4e172c2528a1f142e153c5088b27109e2024426804d1092206c4258b4313fe1954484888709e227142e7845d141215f42c281270ffa1a2c36188a313ce13b467580d102820e9c0ba826304821e443b384090c2105060a0833f017e15d414d8449034a17221d3c9c51196153c4f384ed01a201f421483a70aea10e41f187928b17129423b8a1f164e213c404884d009a212c56d86551212221c278858b08ba2714293c4cd09be149c4f346cf8a5a2bac6428c551b3e36e40968a8e8b1738fc2be42b59b76306c15a858b1086370a2c5c42d1b810ad65e58dc10a9e377435a896512a60ad459385d90d9e28bc425895915b6366c26684df12ba2cb448b42b592a611dc2a784f1056a39642e1884b109a) (ReplayFast.packedGroup 6 0x312c3c942b380e60aca1a8c619088e18721a6c6190c3e1064200429b82c20022133c34919f501463428579136a0da402841c196c6105452e40a18c0225b4182834d13b61afc36084dd1a6e1cd439c87db0d7a028401d809100e60704662848481430d344ed84dd0c021af44b68d370e7226d439a8a1b0e1e1b044c386bf13d60c1450189330142099c14d4273864e0ea2050ca0302e627ac05c84b30546234c44689f717a2008c5b687e90fe22b6c28d87af0f7a1d7c4028cbd0662028466f418989ce00ec3008df304e600440c4807307862c6a182c73709c634da0e4c7370e12273a081c6bf007336fc2a180390de21c3c25f851317a2040c6da835103ba1aec4d189cf139a072449041dd9b6a245c4b0895f12ae07260b981dd0b01040e6df854300722f4439a870f097e144c081895b12ce25844af895712ba25b425381c90b3a33e44a986c518890726425884f15b620242498cd50b0202c4548895882071af43608dbf0a8600e439a870f097e144c35d810282b30bf417b815906a507062388d2882070b5c5e889a3139a27544ba89cb13b627441518a3109561104300803b09ce069405880f11b3a07aa06cc65719f100e601c81c9007212fc35f86c101b2219c50289970d76245c43b896c81b300e46df8543097e1bac18286bf0bfa1b045ca86bd10a6281406c8c7d130e25dc73d8723085a2b6c42581c081b30d342a2859d10962b6c35d88f912c500e66df8513097e1bac18286bf0bfa1b040e782e312b6268c4e789cd12ea00e45ca86bd1cf2276c56d884b0b3900e64e582a3139e23bc4578db512422f0c59681730fce1fa43f88adb1a6e1efc3bc87bd100a13ac06c80dd16220cc465e857f078a026c01c87630f161dc4081842b09f10c16182887d0d82219a182c87d0dd612fc28986bd060a2e5435f81c90d76258c4b38c5312b2311c4ae43058d7e21f437584bf0a2636d40e48305132e295c35d8c5294af1aec5b6895690fb1af443e4a31936e27344e789cb10a633c45ad8abe90fb355c37584bf1346297c4e8887d0666276a43ec9cf12b61afc36089db139625d4220811b17862e544db46eb9b7e1bac4e789cd0e13154c4ed41c78e66071a375c6eb0699071e22e81c68dd736fc2a28553039112fe6df86eb097e151635d895e897f1bac0e486eb097e154c1a644bf8dd628c46df85130a861ce435e8229084a0c5c6be832706820b4c2a2813706f60a0425f884b152e0d3225fc4bf15b61aec43e8b2d12da259c6228cb112ba1c7c38484d5109e25644048c1e94631bac18286eb1b7e150c39c86bd0452109418b8d7d064e0b4c2a2813706f60a0455b8b950d7e214c5e88a311096295c53787ed14aa29fc54b8b6f11da286a54bc70d14da396253fc9c914fe270a537c491162a372c53f89c894af27ac53f89e494632b6c35d88f992b22d344ae48e58a5e211a470c4d91016121c53e885d814e01aa42ac31705ed0c961928a0a905f083417e4823873635ca408cad313ce24bc25b89c49017352c6c3415182a216623fcc9330caa24aa260c4c114610d161a282f68cf319e400447f3868a0022037ca1f13ce0fb44f9406d8caa285a035c06b00de01b400447ef943e24bc4f989831336279c2af8bc1115107362fe84e10d8200fc0e681ec8ceb19d433980088fa7157c4fa47c58d7228623e1c975139a26344e58b13168a00923cec4d715451e5626d8c9e8ee7009453382488c9f157c56e8024806b304c52b80348c7f356c3ce45fb8a6e1bda125c70304961c1a2c3c2d1152d14f62fc8ac8898b157c5db40e981d22a3c29e831b0ded11e62af8dcc885b18dc211c6f30b560f7e2108aec863b02a465642cd88f2286a159c07506a50a1e4e689d512ea2f0c32b83ec849b108c24242358db22baa10ac485090e108c33d41dd900620043df8a7519fd071e0b984c50b0d00d61598c00805f18dc6394017846a0a1a00ac63d10b9003651c86f880171cb456a400995f2071c006800b0012085400a86bf1b16005c35e88111b221c7c39087130cae0c743b9880b005e2bc43f785cf159620543b787b3049a10b4423402f8016003400481dd07be002c004800d042a005435e88110ba2005c6c8871310161c7c18e87210ee621a43f988e10d7e362c0178291182606ac1528bfb102e2b7c3e9401791c2005c18e80350e6e29ba01ac00b001200341ef80350ee60b340ee82b71b2200d43b9833303ba002c004800d042a005435e8d8d10210f760d58c38859b364400b831d001600240068215002a1b0447286bd1022195c16687d30bee3272166cd91006a1dcc19986bf1b16193c5dd4297970e16f201ac3dd002e0c743a286bf1b16002c004800d038e364401a8a3b0dce1f4c15082d3059a077447288e101721af44088b6103561fbc14b87bb0ede1aec1248bc7105d0fb6124855f181500d635e80350bea1fba01ac8111b22005c18e86bf1b16002c004800d042a00540e3803510b61ff4126403590221afc6c5800b0012003410a8015038e00d21eecd910d7a1afc6c5800b001a002400b831d09b2138c3f78215002a071c4088035908e216c47c4017801600240068215002a364435e88110cae1afc2bc8d910012002c006821507ba1fbc35e88111b16155c0e38035005e005c38185cb10962c6c56d84e70d821f4c59688e4802f1afc6c58d910aae)) (q (ReplayFast.packedGroup 6 0x126e2c08e090af90e7e30b8a10860b163c30742c38e7e1bea0eece5316e6111c5244103936631e2069c6bf1c6e040c0e486bb12ba0e7c48b84ad060a24d426a896109c6034c09e870f0e72255c4b6826d02e6126c3af8dbf0586217c4af832d060214540ee8954893720342c085151b7e257a069c1c90d7613544b084e3094e25941cf8305007a257448b84ad020625b438f867d0936212c42787e515b6202424883a11b7e257c28a8b3d183e16042288bfd01a6389c1ed44e396922572253c1c90d7625741cf8917095a040c34284a689ab38dc39b80e903921aec4ae896d09aa072435d895d073e245c2568305126a38dc39b80e912aa25b41f78cba894f178c2fa877a87df02e41588b2d16722fe2182c1c90d7625741cf8917095a38dc08186850bee0fbc360842d12a6129c074895512da310c19c830509ab153c2af8c1112bd129e0e486bb12ba0e7c48b83ef0d82254c05c8e370bee10b44b2810312c225b424dc9370cf90fbe0e486bb12ba0e7c48b84ad1c6e040c342870f0e721cdc4ab896112da05cc43b855712a61b144238c4512be1a6c381439f9c6e072435d839f126a17dc226896112da1af41f7444d8e6e32721f7c1c90d762574423895f0abe040c3428c4512c60b5c71b8579094e1c7c1f68a3301622ff40c4873917290e7e0e486bb073e32ea09ec3ef02790e7e0e486bb12da040c0e486bb12ba0e7c5fe85dd0d0a1af44b18847188a13144af439f83921aec2fa896d0d7a073c08181c90d76258c2e881c90d76211c4af89630522040c3428c450abe2bec52a884d0e06351438f8957147625821a7c77709ed0c165348b2c859305842ba42878e420d62081c1c90d76259c71b81c90d761acc4b485ef0e6a190437986f50206330454041038c821cd437a86f30bde0a1c68c83191ace040c67642878c821cd42f78b9715d90a0e12882310505078e31381f50c1d07265e580388307154c59341698dea1bdc3268b988073275c35e803881bb19f45b38c1c8073275c0f189db007227440e489d3030624fc4ea8287139e1c7c2e88847139a154c3ad86c117e1036e15e80dd01b605a41644287908638da0f1c9d7039227540c1893f13a200e44e989a3050e25d452188170f7a078c4ed42878d82275a114c44d0ae907260c18847139a274401c89d303921c3c3a1874113b6268c4e785531772212c5a186c103c724fc4ba8bf11649072671b81c90d820a1c0c189d117e225d435f89cb127e211c4e6803912b617bc32082a51a6e2d7c1148b0f14c6078a143c9a30d7e272c0e48183108e27344e8803912ea256c2f78d371b320ccc0f1cb431096276c528855f0e19072635f803913a6211c4e684a51396060c49f89d1039226dc2eb83ab08f2276a0e4c183108e27344e884e309ce13544e786c112420e7c49f41838d8217dc71b834f0392190439a818305020b4c6848af705e9060e1a78e3703921cd45ca86bf0c8225d42fb8847139a268c14384e308d6343c35781e303050a1e49089cb0936273a0e4ce3712b60d3c4ea8287134607244ba82a30bee1cdc18280e9193a0ccc3908544839338dc1a782871346256c4ba8847139a297c30082d71ab21afc0c481c9016211044ed46019c6e0d3c14389cf12ea268c42389cd12422ed424dcd7713b50a1e4ea89d1108e0b4c39c8af70d7e35644e78db513b6272c38f8286869f256c71b8975136e180449082a7124226dc4ba8847139a274401c86bf13b6272c2af83ab155a126c1a787e70c82298c11489a28c0338dc2fb8847139a274401c82d70d7e272c4ed8a510c021b9c387873509d6173c4ea46018bee1afc4e58847139a274471b83ab13b6157c01c89d3094a1b64272849108f22b6c2e7884b13aa36dc320828105e900e601c8e368aff1e64382454592ea1afc35e8bc3108e1f0a1cfcbf112ea0ac44ba892113962c3c59c8022871f18bc6014039871e00e409ec63714da1bcc09e8059046e2a9459b438f8e6a276c4ea8bdb0c6e36fc2a285cb073e1cdc01c89490b5615fc1c78a490c0201d42238cda8a8b1cdc4e7873513aa151422a839f0e72268c4ed870f007221c447785f5129216ac1c78601131a0cb41ac884b0d7e1af43608b43167e272c4e8897515fa38942dc46018afe36fc6b3840118be111c08182748a8b256c35e85448aff187460388571ace040c62f4545873e1cdc4e7873913461cd44ea89db0e1e00e442389d1139a0724381884b109a213c4288b3f009a20243af85b90d1a0694130826d127e243c49088f1118a263428984f99ace317a1cfc6bd0e6a26dc4ea89db0e1e211c4e889cd0cae173c2758bb480731af442389d1139a38dc27c89b70d7e276c4e580390e1e1cd439b89d510a6216a01cc39f13b61af442389cd0d7e272c2af86c109f238dc31e80570de6296c37a8b99007218741808e79131a298c0f887e90f1e0b9a1cfc9db09f238dc35e8847139a274449f839f07df18f43798a5b084200ba1cfc9b70bae1c3c39a87390e6e07244ea839f134609b432b83ee8a8732340e344f99c6e015c02a85f500d113ae5658b4119f111c6302847109d616ac1ce86b9144212fc2968c851c0e317a275c4eb0b5616b41ce83950342067402c806b014e121c2a08cc289d7181423844bf8b5616b4603885709572924223861888e31ae45b78a20878719bc338800886a7) (ReplayFast.packedGroup 6 0x1cd62708ab910c626744cc85f7074e1afc51d8416856f0adc39a48b18aa6214a0c4c98d0af21afc16b898f031233344cf488d8b1a327a442c52d1a022bac6c984db1a5520be2968e728cbf197c19a87048b8f0d5c2e38d1f0e4213544cc476b92d2260c22089b08ea7133468346b7993e14dc0548a7d151e202c6fa80a4835b04c40d644d3895e134a31dc7330d6d0a163998284819f1c8406745d58e421daa081c72302050ab639982ac806b175401a41078e462a22005c4c3001501ae083806a821b043403540a5814a01aa089c11300d5024e049806a8117022c035463996ce2c622fdc0a90a720e6c2464325950a2e8a18ec9f113ea1c4c4fb41c38156034a0bfc753064902ae35f87c5056a17dc31d8cd10c6e18bc0bf80ab09c202a416b8d830dce1d2c65886b91442070c505417f8f8a0ad42fb80a70c76334431c86370c5e22140bf853909b2147c24382150d8204e44178d0d10ee17ec18e48858d822212444c6b913e9221644284a50f8a0ad405386370c5e1c9c44489fd13da27e44de89df10b6280a444c62f0c6e029c3e282b50e4e21dc44284a5111227c44fb89ef13761e6c4ee48898d72259c4b6896312b2216c4ae48858f8a0ad405386370c5e221465887270d7221da442c62f0c6e029c5d887c5056a17dc352874b0dce17ec3ed48678d72255a2fdc20910ce13a44258adb0bf6328c25b887d8d72256243bca191442282c4fa89c7126227a4438c4b710b50ad62fb82b490cf157c13148538e06398471047c58d821f12406c0ab12591f1606983a70c5e18e4668831102fe029c31b86210f8905fe3a2853909b205fc65347c594961c9c4068a191442282c4fa8b93138e1f14500480d8e4e292c65486b912ce257c622895912c21f162a98b6a862318dc31783110f721ae43c543119a1a013c18887c5110a26ac4ab893b12e20a941ee47c5963a1c2c35c876312c51ee66eb8a208f171e2c4a946998152138407545fb9a6239ec2498abf0172247a28fc53911c111e62af897706662692238c657169d029e31b8dc10d7a18dc317851f014e034a1a9c4a11c79070e32b83531401029e31d8d5b0c6e18bc0e18dc118ee1afc0538a211402282c5c9835393d2271c65a8b54814f3a4431d80a71ab631dc31b862f03861c9c310841706a632a220bc99f1316264c3cd898e86a7195c63b8353109a013435c8e651a6625621a9c70307f21afc360810e8387003c23c41b783860d4a084c10900d502b60ce81b6801f18ec0e180ad001e23846df40ad815a18ec31c867b0f2236fa056c63b03863344285854f0aca1b0435e88470d321e4466881330c76070c74480a70c7218dc31780ad18ee13643fe846f0b421af43878745063a113c6858e6b089e212c35c8b431c790c76238896c814f18ec668810b08f236fc6ad831d0d321e4447080a71a2220ba18ec31d19a2042c31d841688f318dc6e044179ab6143c66c861505fe0bf46d68161152a12742ba431d99a2042c31d82e101a5070626f8d068157034c35e87b9063a27c405589670f8a138418e89f10fea1ee435e82350a5a28e40e0431d92ce1b044c08479135e0a8c3dc86bd10ce20344fe8a1b0d7e27942af831d10a6252c22687c4863b13843878d0d0a6e105c24385fb063a1bca406c6c1130211e44d7885f13861af45038871162a2032438cadb1096167450d4867943611e44d789670d82260435e88670e1e34342fb85cb140e252c1da8b01141d219e4d7898112ce0a8c35f89e50abe214c2fb894a88f3259c23c87c48feb02a42978486828f1afc16a814688f3286c16a84e110be270c35e8a070e721afc5f78b890dce279450789f10b960eac23c84af108627f23dcc4e110be270c35e8a0710ce33943fa8a1915d627c43dc87390d7e2fbc50d89e5141e12141d584790a6e12bc4fe47b990ce252c4b386c11302217c4e186bd140e21c43dc8a5518d2372c4064871935e26044a58a07035621c23e5c3010019051e0c08bfb0f96051a438cd551a25219e2708485113617dc67b8d890b55217e1d380d290a7286c50389811bca13a4407cb451499203635f89e48fe31fc418c8a4717361bca3f8c6f70a822e9a3f3c0a909191f0e27082350a5a3214054800c8f5f3a44505479993f230f450146ad8bfa0b4c4318743050213740e680750d591e360b885848ef728543bd8a1a8dc71b8c48c8953057225c23c5c957066625b2087c97b153a25da008c0110a2238bc6ca4011802201cc087415386f60dcc0a98888846b08d4069477b9392203c5064779827222c211ac779171208d45bc86d9190908d611a8b888ef314b43bc8e3b09091de636c8b891b7d1dde6b18b9b0c9a1e32074c73701d11dae32b88d88ec716d44ab893512da311439ac33307b91c26381896c8dd7383c50546e395ea1b8c4ab46af8aa62ee234dc3e91ac119be1d58aef157d18f64a1855f12a1187e54680d28c032d844ae45e388ee034a29dc53b1501127e5848537093e327a2c7c93512ba254c4aa83ef122d151603980710d05150e4b089550ed6255a04bc09700d509ae13589868a2b0ce471844e793c2157c4f744d58c8217bc39a842287bf0f7c37944ad92da245c4ab895f12aa25744a9855f1a9d0a0e17a82830b5907260c0874706f502be29b80ae81a7072435d86b301a625a2253c65517490ab60b982ad0a85))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c42e87d9090e201c2978b9b0e2101ee35e80d309c225b43608a0d1266261c2528a0308ee133c26e8af313920c9440087c7139e26d41b481730d721d94510899f09aa02844c8854f00f62f42388ca0313ee1c4467a49cf99961ae451084d51ae20282192c3ab0649273656686451d1d272e4658887146d26de1538b7093671c4c48849a391f61c54488499d8e7e2fba2a5c05700a6152a4cbc11305f914be4d9899d0a5e265c510499d8112268c028452f8a5e26cc4ce8ded108e02846ad80a703420a724cec6e9133914be37489b31bc60144297884693671af44cb8de28a5f356c2978e38934717dc044499d80a2378a4cbc52d01a526562f08088816b057405a81ac931700c404b418f868639bc1fb818e92a311e414e492d8bca02223d0c0d31b82136c29b8a7c8e97148c088814e8cc733e41fc858b92ba1b1c4a944ff814a1222269c013127512ae29686f8828313fc2558141046a3802255c05101862ae436083c98f0621e2185c237027201620a0c29d0d820504185874b0a5a32143bc86f886170a7460386c102821af435f83f717120c2c6ad8487079219ec170430b83420c2a0a0c4cf0db22e2414e8c07028213841fb86a5079211e435c827488f306740d0805902120b821e4c29d180e0ff4451889116461862188c10910ba367c68041ff8ce218640ff8da484d31c0c1348704854b24b44d78981123a2792134c4790b15088e2e8884b109a2cfc026866304d2088a0e9c9490c6e215c2d584ab0c39014642f898d13161b044c3896d12a20a9435f8a03139227ac2578a1b0142177422e89950d7a28340d583ab062201442d8829d07162f4426983c880a325444da826d0bba066442b81d30c321e84328882900a10e462438485015228e41c849958142034c6b88e4886d3223c26a83689323280c50d836915a9263626a8e48931725b409e8a1b09aa330a4c4c1c50d0104f634280a1027a39224bec4d916a6147c405413d8e6e2c0409e493f8d7221e249dc6190c3a111c20048d5874e211a407c8d50d0119d633a868c8ef72e24423434985ee0d2c1a48008884b015c2128c50859b0a444ab896312ba257c3c589350e2e203c01240a18d82178c4ed80a109b2392439b896d1a6e17dc07486bd0e520b32050c5e301421c9c5108a0313b60e9c50a86bd1436188c3bd893a8143280c4ed8a1b122608d435e8a0d127e254405086bf139227ac5e8896f8b9e2a4a49fca0d046a280c50d89130ba21afc4f58bd1074e2a4c4e4493b8d7e27aa490c0b7016a28da487c93b1242243a49dc921143524e605880f5012d24de5e281069227244c490c6bd1cb1246e40689f113fa27944b38981171a008a48cc4e11bc20294075491394361af4487cb3b141923165c98a0a905726044bf8b5912f91ece4bd8a0318760fe23b1c4b70f651c2e35a8956898f1b1c51344b9896a1c6451943dd875612dc5d4406580ae192c032427592da034c13a895f0ec625ac25c87a512d2245c4a989570e1624d41ee84c7188a2e3c042896084eb1d8c4b584b90f4a25a44a989570e1624d4044896d07ba31145c786510c6209d44a447638f4a36ba25cc7630f4a25a448b895712a61b0c4ae84b9017225b43c5871d0ee5131e4ab871d126a131c359859d12b6212c55387a99bd2176c62c864112cd1d8e3d28969122e254c4ab870b126a257c4b6871d0ec612e436789610f521ef441e86b316ea256c64b89588f53254c48b896d120e255a3d2c0d30d7a258c1d386bf0c010f7648b878b12ae254c38e83dd12c61c144258b43149e1d8e361895c8e6b255c4b3872112ae258c4a9870b0ec5196e5a18a4c8cb3196c32c460192a6256448b860112691a0e595867596ce33e2334c7a50f51171e3a084d90dcd161e19b882a8adb001c5bb456b8ad615b400444318cea10c42e4457f8d4e2fb4341446d89c2034a20ec41d08d90f362be8581081a0f32042c73b0109158e4aa80c30d6a266a2b0c66914e111362b083370e0d105e0c087470b0d06460c881a281871af406143078ac62a6a061c0d30d82030a0c4c41f1591030e4ca80c3127225bc183899912aa267c15b8989082e246c1d3898b16c2062220bc0c309c2171c1d3873513250ade32b8721056d0c1e183895483b313845af40c38186062635f898e81871b04061895505ae246c1698989132a25bc1838999133e113c39086570afd030e3608995074e262c061870f0d7e263c0c487430e82267c227811b1325062635f898f01861c3c1d3898b132a1b044b789990312264c3a2844d133e246c32b839903b2212a0c4c3a70d8225bc2478999132a267c20b898903121b3c48d40c3874e262c360896f0bee265437386bf094a1364270898f133e264c48d803f07561b3c0618989034a105c5418998860f135418348b189b2218c67787358082051a394c7370a6e136448945c78b8e13542f7899d16be138471a45c79cee26644ca83a70d7e105e4cf871f131615e44c78417095e267442d8ab9132106260c4844d05ae23142708e76831326244cf85c7089a264c39a8991132a1354458884b15b61afc4c78b1513160e9c0c4444d8e6a26444ca8729133a17dc22647298dd2034c6d887291332267c32b83a70d7e262c4c788f98b9e13aa39ac995108e1cd467388d989c21fd411a87c315d6321451c8779000e2522462c74b19c5) (ReplayFast.packedGroup 6 0x5840aa830b002635441ba844f15520bbc371850d10a21ae43af8542808f1d242d5401f8d7e1af404f80a700e6356c00f8d7f07ee031c14e81370082016402886c110ae068c30c80eb0186011c1708e11112a025409583c30d320f22023c0510ca2010445285750466055426a8699008e18044b140eb848e042c1648da880e71afc35e809f014e0a7407486c1034208c4115819f046e186430e8a41095619445b4899700a2030c19c807314e624fc68540738fa203ac35c80730556255a074c0510d7e1b0435e8c7d01e2261426a89810cae03a40618179013e2ae4254828b175621443af8ab911b209aa0bcc0510d8203c44c284d5130205e46c7871f108625ea0bcc6c10d7e25dc02889790abe03a463e80f1130a13544c086bd1cd6212c56d8b3f02f225ec39b885f12e60eac2e78b4d10562c044ba41798d8225e435f897701e2261426a80510abe1af40748e6b10962b6c63e8b1510be25ca074c6c101e2261402884d5130203a43878d8f0e3e0c5c0b4897a81d31b04078898509aa260435f897718fa014406983a701d225cc4bd810f041d056e356886305a60a0433884dd039904de4a881a1033a08cc282805910ba025a050c6bf0d7a24ec30c815f078602846fa81b681e31b0458e407380a2113c0758b1d00e621f2075c6b9126901ce74885d703562e1461c83ab0aa9019e3a085ef05b201cc35f80eb07a215dc03340eb8b2204dc2128c8f00b1019e3a085ef05b201cc37384d507a2167c004869104ae16ac2d680eb0a96019c57f40eb80a2056c06882a10d7e19446a582370c2203ac4a789851416097c2eb8b8481d70a8435c82cd059d01ce27280410e821afc26a80730a8a05e407886df01d6167c2cd869102be0e3c2d58857149218720afc523013d056e4ac86b9138d03ae36484e50082051c0bc856902c2057c0ad80eb05f21f1425f40f182f21d0427280f10dce1a540af859e8693352c66942b586d23372114c15b04510a2e4bd89710e661cac4c084d5130904f60bb80c901d904c603a88370b2d00b667986fb04fe2e6a015c5d91631009e44e802b004e1af445f4027913a009c015c6b51195009e01386bf1165009e01388d2805316cc0d08b9a804f04c401388b7005600a4016855f09321fb452a8aaf118604f446585cd0ba6231c455862f0fbe034a09ec027116e00a4016855f09321fb452a834906a6231a098c027116e00a401682b50261009e01388cb027a22ec2588ccf004e232c09e88bb0962234c01680290aae125c01587ed14aa2abc46185d3115601ec069413d804e232c09e88cf05160f2c45584b5199d0f2e01388cb0d66325c457428b8b9a151c463413d804e1ac4465402791a616d40158027005a211c14584d916ee148c1c58353118e195c09e8897092a16f440a875d154622ac25b83ca89531cdc3bd44958b9e2a8c455413d827a00ac3608a3b113a228445382a30ba90d4e26a88cf0d722272145c5b5108e234c09e88bb0aae0a2c3f68adb14aa212c1a488c706a6225c25984950d82228224ac02b005a2f6444e435389c21b044508b5f15c6229a1a4c02b005a16fa145c8d31176155c014802d093104f614588cb0b9600ac01685ef0bea231c09e88bb0faa0d4a09ec28b119617d445585ef118e17dc2e5802b005200b409e86570b7a20543b78349115e1ff445b855f09310d4e45584af17e50d2624784a909290ad640a876f0932157c469428b8d6a2272040c4e312c101fe03880730692056202fc73d17de034a02ec5ff1a4d011e061804710962d0c35c835280b71f4c4f4404787f2043c38140458aa212cc5ec404391be1f6c15a890901a6010c47b8ab9046a14b45c4804511ae1f0c27088d91ace1bbc642839105160292022c4cf11e60ad4484804311ee034c5c4873711f62ae447389110d9e201a021c0d3056a242426a890500b60174022805f0086011c36b88fd122201fc2e783a711d501fe26788f3098a016c02e804500be010c02386d711fa01fc0408858899f0ad435f8908898b0ad4484851f00b60174022805f0086011c36b88fd056a24242fe890d09aa241429788e712221c7c47d84cf11b62bc447585cf0cae2ae447b84c50e5223ba2fec9a3056a242426788db0e2e239c4d989050bfa0b4c2e380d29323190454080ae875b13341d646b789b61ada4c6c28105a22e0a496c4cd0bf2341a470c4db1b0602a440547d98be62b12267c8df099e034c3ec890d11c223ec39487d9121a238447d87370dae1dec47b805b00ba011402f8043008e23f426a89051222195c2e8807f0102239c29786750a3d23863ec890d09aa2414488871f11c1238e2a985c291c3016c02e804500be010c02386d711fa1f6448684d5120a195c2e88ca510522cfc5a7880690b3195c33a47d595d21f52403c6c111c51c5e38b89108fb71ae448647d98d72237a390c62f0e2319b430c46d78d7a0ad4484452f8e42244228fc6bf11e5133e35a8908856b1ad446f414f848a066a050ce67029d01ee053892d15910146069807b00a2028415a86d7064b16ac2d6839d033a068428f8058856b01ec26c80510fb6338a050c2b501421af40e142b580a217dc03d87db0b8d02ae0ce81a111c101ee35e80d3131a028450d807b1406014450686bf13d617dc05582b50b5a16ac4b689c9033a06841c58395073a34dc2e7805910b2)) (q (ReplayFast.packedGroup 6 0x4400f8208808f014418e86eb008e045201bc05b18ad003e26c87450dce172c394800701d2014435f86c10d7a003c0e78037063a1bac0d583a70082051c02389e900b623144e3825f126212dc14b40478356014469c87130abe20344e18dcb096e10d437e8296806f003c0e780070e8a136407480510d7e1b0435e83a7038601040a38037137e27844f784e7125202e425b824907de0fb456d80c30ca2212c68d897c806f0e9c37385cb000e03a402886bf0356004400f89e51372248c32b82b1006e16e40748051102e29543d187bd109a07540eb80790e0a066413080c3064e16c41b9839d1ad5007e2af8d5f137627c44928ba30cae2c5a008c3a7039e03a402886bf0d821af400886570e4900460d58d46801f1ca426c800701d2014435f86c10d7a003c4a58941022a250c4a3863d01b2212c1d38adb008224f41ee81471229003e26c874519c5001e02886bf0d7a027c007870f00222e2400384d9003e3434023811505a601cc373411592961c4c4a740738d7e1af404f87fd000d011e00386bf0d7a027c3fe8011000e007c007870f0d7e1af404f8b890dd6073c0398ce51a1a045426c879101d2014436086e7179e0a84543854f03861c9402387130cae128412f8b84822b1ff451d4007801e1c3c35f86bd013e00445c480510e4e0da40ad8153022a138416a81d919de1fd4020814d0c6607fc0038009090a05dc3ff8c4f1ab5054e4a787151289045635e86bf013e003c02881150e2a249c12c80e90d7e277c35e8b6113f10456007870f0d7e1af404f8b8901d2282c4f48dd9126206ac03989c70bae0f743f68a55158101ce35e88d48023003c35f86bd013e03a402882350022057c393836902a6218c08a89e9140237644a7827f126212cc1d38a0b138e175c0394115846a003c35e86bf0022057c393836902a6218c04f80e900a21b0438a89df128a354c08a88170f7a061437f826b124e09fe2f781d884d702e41588298830b045452a884d0d7a1afc008815f001e014438a89fb0f3227e411a8727013e356c1b4827f0a56239438780e90e1a145419380c31a4604441898184822b003c02887150d7a1afc008815f046a1c9c1b4815310c6027c360811504b30e9c4de4153846a003c35e86bf0022057c393809f1ab60da413f852b0e1e1b7437084e109ba33cc02581528087010c4e540b5808602d2111c0430ead009e01380430445095e01380431241094601380430799093e01380430cb1091e02180270d35036e02180da8473009c24d416f804e010c0b741b5804e010c0da4233808631b2117c0431a85084e01380430c7506b602181ac841f010c3aa420b804e010c3b041cd808616920e2c027008628fa0c7c027008634120a5c0270086052a0bcc043120505560218027067501f6013807c8283009c5df4001804e000209bc0270e9d04ae01380431469041602180270ee103c601380430eb1018e013804300c503ae021876c8093010c02440cd80861da2063c0430ecd02860218750812b010c4804093804e010c585409180862962039ca0b13d2271c70f893101721622008c235001e1c3c35f86bd013e1b041d380110e4e0da42f781d900e61b84048848b1b3e0e745b28093159a298402c823119e5024e097810b020a2f941bd824f06a9024603986e1046a003c00887270bde1afc35e809f06d2076438784810b5633dc2d78643159a0c2c33d81331a823364164837480e708d400780110e4e17bc35f86bd013e0da40ec8485090e318c6cf4011846a003c35f86bd013e1e445bb84d90ffa367c5e78073025a2b34686400f8d7e1af404f86c10022057c3c88b7709b2003c6cf8b790222024410a823b047208bc17b87fd14fa2f3c0498259032d024635f86bd013e00445bb815f001e367c26c87910ada01ce0968a7d101637d404940478d7a1afc0af8e89013e1d2c004820b003e1e4425480c716c637ac0e2818f0c320fdc17c830b101e024a007c011003e1af435f815f1d12027c26c8b770f2212a402886c1074e003c3fe839d064a0a7402088570616186434081c5018621e435c83c9028e1cd200fc6bf0d7a027c26c8b7702be003c3fe8a7d073a0e3c19288570141004635e86bf013e0e9c35f86bd003e08d403980110c8a373c35f86bd1bfd004600f82350d7e004454c85aa8023011c039829d0342010411b819f045608c402b801f046a1afc35e809f00a21b046f8839508fa120c04a82fd012e03ac67986db0122232400880cc81231afc3608b5d03b20242075c93f1bf9025602386bf0d7a027c241847d072a37c4039829d034201040cf823100ae007c11a86c1012a399c08980eb12320b5407740eb828233cc3a186a50d721e92023c073053a067c11881a1003e08d435f86bd013e014436080471be2367c1ca80930226121c06186d909c20bd41e44073803e08d435f86bd013e01443608d5b00e60a740238df11b3e0e741ca80590cf604240858105090e067406186d90dc213841e4825105060d545f24073803e1afc35e809f1ab608d40398d9f073a0e542d4821500b21b6437084e10212042c07588451afd03ae074805101860ce436086bf0d7a01d441b821317ca065c35286e3034a1ae45298c3880e7007c35f86bd013e356c11a80510d82122c24286d90dba1b8427085af1a82318c2a788a30a1e336400484190806) (ReplayFast.packedGroup 6 0x5963988805014e154435a83e30b0215f40b984070856059448b4171873a192c21341658e6220142a8857d08a21fdc27d80f506ae212c35a816502e206140e1ca8f06363a720c2c0d317360d5c425896d1d36359c1ce857a82e30d5c42583191d39059635a88050e6216040b288610afa11440b887811096034c0c28217018e04ac125896c830b2e6c0c28a8f00b20e742134185815204fa0aec831107629d4404824b02ba08e20bfc84d009a00aa0bcc16b041502ee050815505da07dc0fc8105017604da0bac2e709e6024a0afc173058e328459440a78d6a0f8c0af80a702ea034c296850f01ea141c2a787930de605e41ce84271a022bac6c9843f18c613442ba417992da034c29686f30e1e12ac1808def1ace255c74d8955065a30920bac6b512bd029e0af86b5014e257a0b4c5a90915029e35a86b10d960f8c069852d0a0e143c547864d014e19045c4812d042a049c245858d07361b143638dfc82bf1b2c6e0415b8cae10bc381884b10922cfc40d85b7086622d2036c91300d9054e3628e58829b17e401480ca828f28444b282a912fd01b60368a10824b310437780d301d2265462086ef022b359c1ce85aa81e3266c62080d301e2359c377839d01d226542d540f181a614b437480ab18be2a3c32081270f9d03a60698dc1015614b46208db90636359c18c880b073a163426d85248157034c2558dc0813f0bac176812502a901ce4f38887125e020c12b806e809f2f544a68cb3130500de3d6828e801f24bc36189e701722eec3dd876f004609244ff8c151021001e069804f000e1af4505800f140201cc0288037111e1b043dc811b074e271a003c00f1cca00dc433807301d2014435e8ae310962b6c06980070d72258c58a83a712b1001e003826280e71afc027820913d100de35f803712ba00dc35f804f1449011632b8abb183d00de003804f0d7e003c07486bd00e6027c0558a0b140203c42368931022a097c01f8037008a0694541872710ed03c6007804f0156027c00386bf01d21af4078885f138d045602786bb074e2762078ca0114160f1458a8adb1096045401b82d310c603c40bf411594020b54078879f02fd03c638787270bde1b9a055c6b900e5027e0398007009e2222039c00712be001c02786bf001e2f4407480510d7a25ac4b089631bf61464039809f12b2352408d87e915b60ce43df884b018613dc357883f19fe0f8c4b28651062a233204fc6850a320f1467789170172008c25987e915b60fb43b983b30f7e2014335833f01e213dc20787e308bd01ce007804f12d61af44b1896100a2259c3cd8959074e3472027c0d30d82135402786bf000e003c5e880510d7a0da4274884b15b603a404f80ab0666374c4d48d4900e502ae027809f0d82135435f8007001e2f4402886bd06d213a44258b4301d2246c055887b13f225844d4821f1b920cc405e81af036205e41d38ba1137902ae027809f0d82135435f8007001e2f4402886bd06d213a44258adb0156269c4d58b1500e502ae36086bf000e003c26a891b009e027c5e880510d7a0da427488510ebe213c404884d009a212c5a180e9120e02ac43f89ef12c624a419882a309c2016c1d389bf095e33c43f584570a26082c243828506b602a43e5891281571b0435f8007001e135448d80510cae2f4402786bd06d213a44258adb013e35240748b43120e21443af884f109a0e9c48f89bb1a1621b42708b8106620a5415182b7035e06c405e805b127a05e42fb82d70dce2b9c1c580ab046604141c083e50142082c70c40ab800e26ec35f800f17a21af42148455087229241f489c10386303204fc6c109aa1afc003800f17a2014435e836909d2213402688490f1e212c59f8b4301d221d44ef89e1134a27944ae8657074e0ccc5c082b7137225042e78ba10bee158458c83a5039a188406185ab0b5a0e740d08d6717361be2039c3a71341019e6a4895880b70c3c6f3404f8e72034c023c0470a7e2e6c540864d0de9011e6cb86f2801f003c069401f826e0282007c0070d821af426c800f0e820e9c2f78047003e36c44e688e10b5616b46fa8395046202943538067090d007e023801f001e17bc2e382a1074e1d0426a84d9000e03a402886bf0d821af401f82d9064a070c5668539090e02ac09c81330b4230dc231869d0a9e15dc0f48bdf034a113c1498e2b0f761ae43b7804e808f007c1d3800f09aa136407486bf0d8222c44318047006f00dc4a7404f92ba257c48b876312b1011e26c800f10c61b04458801f074e1afc35c8600803f003c26a86bd0f5d00466a5824d00b1003e26c800f193e1cdc29b816902ea1bca007c3a7001e001c02886bf0d821af468680110bee0c940e18913068e09a2008c00f0d7a014436087350d72013a007c00701d2014435f86c10d7a1ca400782d305aa0e9c00886eb141627844f7892900b626fc3c180b90ca2243c25b80c30ee625f41938a4480231af435f8051000e0e9c00f8a4b01d2004401bc9e9138e2d84498401f928204544a1894712962454438893c801f003c48984d90e8a1b9c2e580070e5203a402886bf0d821af41d385f70082051c01b804700b6007c49e894b1282250c438891480b726fc4f089ef125202e425b83ec803f1af435f80e9000e1ca426c87450dce172c1d385f70d8201440078041028e00dc008c0470356))) (q (q (ReplayFast.packedGroup 6 0x391206ac53f0c8e0e5c0d940bb93fe153c2a98b1f13e5024604880af800e36ba053c80510062b6c3df8493127213ea049c59d168a2a7a048c00b0057001c50e400b8d96002c6e0401f873a0e5402c808b023a007a005c6b501a6002c0158a7b12c100ae00586b501a6258429b80910df21ad4069800b12c214dc0488c5f12ca25b4049891712b221840158a8f0c8204744b38c430bb2029c421870a814f1c6405382c70daa20e4418804d14ea1a2432f844d048d024635a8093122e002c4b089590056029c0698091151e18dc320831f027225944b3895711d2176439782c712ba1b544188a750309024635a80d3001625844b689170a6e029c36583e31086326c379895712ce359416385d90daa20cc418878f14ea02bc6b3895501223a6a057c0d3073a109c2c980d300ab015c02a880a812313d404840938d6a002c4b080d309b614dc35b84850b461be406986b50016258429b84db090a1adc2d1839d0f2a25b405d80a900b21b2c3d0802b014e0f8c5408d67045a024c27a861d015d02ee387871d0df62a0438540af9d3e1ad406986b7017625b429b84db090a0e742d185cb0cc6212c4248b3f154e1e3c36a80910df61cfc6f484c70bce02bc69d409186022a045a882e88057002c35a80d3094a1b34369895912c212d4264853712ba245c53e8485090e1adc052839d0152168c2d3805912da1be436386c31936210c11689530f1631145cf819680171ad41f18579001612c4261895901a6129435a839b154612245cd8a130d3e257406a80a48017029c35a83e301a600ac4ae809100160e6c2668c8b1b3612245cd8963142603540a289670be2341a0a2c6b501a6029448b8b9b042e144c38788610b9a25b42a9815d0daa1b1c5bf40d5876e2fd2005c6b5014e052435a83e3014e00ac4ac814501221c3c4ae800b12ca185c32880d512ce1cf4263866d12da258c38185d31025035635a89590e1e21843588709013f11742ec884d109e0134404868704422d5c22b862b0a360124410400b8d6a029c0158959028a0244387895d10c215e4365860507d20f9c4b681650e7a259c06a8b270c4e1824424884f0f1e20245ab800b0a2613cc6dc809f12a9059635a896d12b21c3c26381650d86258a0b2c5d310262ee20a2c6b5014e188431b86410289024635a802b014e25740698b010122188454786410a82322c4ac8145828a05262a9896c828b1ad406ac9670e5a25944b68c4302fe2c9a048c0910de902ee4b68c430bc22e3a048c6b5014e034c048839d072a2a044ab873112da154c049409181a61bcc5cd82370b61019e3bc85b080570f8c06980a70aa2059456d849106fe10cc2498aa7167e1ad4430802b12da1c6c033896701760d5c0a48091106a05ac4ac84090a36176436a80d50ca2185c62140d588ba176438d8703109a213c02688090442002c0a280d50445024635a88610162034c4b18a2f188a1b542dc82a1034a02444a9829f0df20d9402341498d6a019c4b380a70aa2059456d802b12da1c6c43083e301a612441d08bf506fe10cc2498b3f0a262e6c10b816b12c628bc6a480d912b22124427839b0f7e202450984fb0b0215f40458149023e101c0d6416b8aa2034c41a895919ea200453a8b270e062594328861680cf034c54686b5014e15440b28adb154e00ac4b6871b07c6034c24883a117ea019c37c8b9b02d6258c6a489590be200a43d4893482d71ad40698c2902d6068462c893480cf1ad44b6871b014e15441f180d303fe024c1ce842711ea119c033896281270c0435a895712da218405384f11ace255474e832d10921e3c3df82e905ce13cc0f88093127625920ffc30112ae25b443080d30a2614fc3788d671602255474e8965065a21240f4c78f0f7e076604982e683af17c42d941d58a7e2a0205dc72d0d6a034c05d883502d6070e2ec895881771ad44ab872d0d0a12441d080d312c628bc6a48de90bd2070c4ac402b814e15440b28adb0922124c1bf84330d6a2a3c32586370c8204744b3872d00560c04540831b0d6a25544ab896712ca2184053896d18863a7419688490f1e1efc40d80bb05cd00ae35a864112ce1cb431b896501a62a3c2a0811d0c9a192c3108861014e15440b28adb09220dfc21984930af21b2c4b68c430fc22124426878f0f7e206c026860f005607c44ac839b017625546b182f70e9a0bf41a0867b12a6123405c84df122d02ee1f381e3012613cc05d41c3873617e465c891682d71b2c36a86c51459059605385510d6a212c0b286370c8225944b3872d164e25b20b2c3e3014e154442580d302ca1c2c40287c10d6a05ac1808317150225541ce853f084e11444b6871b10d61c0c279865105d607c4305861b12c905ae053884b01a6059438588050d6a187c4b3816b0e5a075a0b5c5510d6a259c3968cf50a26317c4b68c430e0505960ea80a70e620d5c42585510d6a0f8c06981c302ca3a744b68d670e0623d4328861714a505960b28409014e146c0ea81c30e62212c35a80d312ce05ac0ebc959106a258c06c896c82f30e6c29e802e82d7212c05385510d6a05ac32e896c82d72014005816b0bb2218441483e302f2084c32886070c2e25920e1c6b50e620d5c42580a70aa2070a0eac0a702ca144c398884b0d6a317c37c8641039b25944b381858fc225b20bcc829100a176400581790d1d) (ReplayFast.packedGroup 6 0x34c07880b30016001c00785e1142e179c4a689691b82007c1f18a1f00da03cc421810d136209b436189e70cea1a0c228862102e2024437c40f38016003c00385e10166287c03680d301e228441f383e9142e179c4a685e5138a3704443801f07c627fc05d845d0e3e2c9c424884d0f1e013460e82210c4203cc37c8db90a3613cc180899b02aa3912086c8431ac903c6003800b001e17942f08a170a26034c6e085370bce03c438789c513fe11745cd82170166253450f80f3801627fc5088a17110e007c1f180d300da02ec6c08703109221343df804d09f60cf40a1811f048d03c60698dc10a6e27fc2a08a8f1736144c50b8041138a1ddc03b86f5133626c418082370b6211f424186c513060b6c1948ce1055a24ba059c007001e37041f186370b82185a048ca811ace26c44cd832d11ba2ffa03bc0d30dea0754379406b8dda227c51c40478e3e2e92007c0071b8201dc00580070d8a260c50f86c307c6034c4b4800f00d62a340238843142e1c3c4ff80bb012207044e2845d016616ac06ec6f9019f0e7454040b38e1e007c00580d30c422a3c31b86ef015205ec508813f094e02cc4cd409193fe285c4f38a1f125e020c05c8b2d136e2b6c4cd884b1b7219f4633406b801e002c00386c513061b0c4f38a1f01a626c4035892f0d9e02444ff80a78c82326a035c00b000e26c400783e300ee25a436289830d86279c50f80d303821adc51489ff01763374571876b109602c45a18adb170212440d283a117ea172405280970ca2122c07a839d0efa2974035899a801f002c00383e300ee25a436289830d86279c50f80d30a2614fc2968541173614dc4f98a8f19ee27fc05d88350b5a2bb41ca847d0906271451481a10e1e029c5a58041142e2a340e582db19c2003a048c00b1306287c1f189b10396241c5a1884b1aca2b84012854f0a0e27ca03bc08f0016001c03b894d0d8a260c36189e7143e0f8c06980910c422a3c31b86410a82284450b806d01e624bc05c80cf0736341c53d848b094a27fc096871f0a1e01ba067c00b13ce260c49780b9142e287c00f89c5102203744ff88431362359406780f100dd03ce00381c10d6e271406e89fe81230f8c0478077000e002c36189e7143e1b1406988350b5637d4020839d07be2e6c02c870f0df2359c5408139025e04d454a81cb05b6143c25289f30fde0f1c3b9408f800e370203bc007001637040dd80070d86279c50f86c501a606744a48c710b5e16b40cb8a11142e01b41cd862103e2183c40e884d0cfa27fc42186b700ee3a1200fc00b01a6024400380f30c4218dc3208a11142e0434387801f011e28240ae839b0b5227142ee894d037605944cd86c5032e287c4c181f100da0c1461141658016001c04880f30c82285c54780d30a82007c0478a0902ba0e6c4e285dd129a06ec2d4819703e204343878637142218841f186c31992287c4f389f300da0c1467c415d812203cc54780d30a82007c08686ef0b9616bc0c9815d05fa04b4245415d8016024407986370c82001c54780d30a82172c2d78a1f00da285c00f819d129a17744e28c8b13ce062c086870f14221934310896907c6266c31f89f307d60fa41f38cf9022a212439f881b0c1e07dc03984df113d023e06985cf0ba22714411894c803f034c0058091000e03cc5478637011e04343878641142e28442a08969110e0f8c50f806d003e26c40ae899b06060cb43be828701ea2124287878f103627cc17381e307ce07e40e2415d8016001c04880f30c82285c069810d0e9a29ec4e285cf141225a42e586b7143e2a3c2a083e319921b144f98983028b072c007401f8016024407986370c8201b4069810d0dde1c3c0038a1714222a3c2a0862107c61cfc4ff80bb164e212c424884f1036202430781f1003e266c17e80b381a604b461f806a803f002c003809101e618dc50886210c1e034c547808f021a1c3c3208a170a820f8c17181e3003e10241f3840713e615f425282c4811f28442a0837d07d60c444f9401f812203cc547811d0016001c44380cd0c6e28440fc81f705c6034c2a0864d07c6007c000863f091627cc04c80a9048e071404780b3125d04360798091151e034c2a0800b000e190450b8637142219343258621110e2e246b189f313360fac1f3810d028a007c50f806d0c1e207442682871362052654086f6828b358c4cd80d3171227cc4b4818b0dee2a0408ac9b1142e28444438a1f1aca01b41ac877d1092071440d81e2821b024406980f3151e150408681390ded04360798091151e034c2a0848a81e702442e584230016001c079899b01a6024408a853713fe14b44f98b9b12d2172c1f18ac90b5a271460381a1142225342ee8a17151a26c450f8303028903ce06985cb012204545cd8df50016001c29689f30de214dc2a08969159216b42d589c5034208ac1ca847d0906253402082fd05ee175c2ee810d064e282450b8a1f0d8a2a344c182db030e03cc00741158122172c0698149022a1be20a4c0910b960f8c0a48c071291052606980910016001c50886f90602266c3878969110e172c2d685ab073a2974540830b025e26c46cf89f3029227fc474873b143e279c50b806d065a157c3f0877d109213cc0f441498016001c4d88145143d007e0fa81f9003d051600580071336221c19681070aa621243c787bf02ea)) (q (ReplayFast.packedGroup 6 0x1b1435b8c9f069212942c68479095902566e08637106a2c043a685e118e219b4390861710ae08ac5b48b9b0436025444840158d6a1b2c6e08637106a25644a9802d10d2259c4b085d9098600544258aa71c16179c4a485ab03420e745cd80b59502317a00ac6b50d963704434896112ce25b431b801512aa36e40748b9b12be2dcc2a986511a490056434896106720fe4545865112be14b400a8dee81671ad4621896d12ca1ac4365839b106a38340598b3112be049c6a040b3801620d431086c30c1a257440e884d19f100b60de802c801f317c2788637001e034c05589e70abe024450480b30f3a2712059c65711f102ae0698cd3099604e42428a7d10160e74116893a812b034c37c8d6706320c6c1ce88f5090a16ac2d8848b1b72179c0d184db1a7d0246278800b01a602444cd8dc10c6e003c3628983067222a442588490f621e3c3df84f70a26317c18082e703e2186430e8447149216ac2d8848b12d2179c0cc8099009e0a3a048c091125e370400580d30c6e003c04a8513173613dc5b987bf0ca22fda04ac0d318be02cc18c831b09b6202a048c4f101a236bc50e89690c6e003c00580d30d8a025405589ff0166144c2a08b9b09ee35b40ee87bf1aba200c04840b38c6e034c6dc8c5f11ea359a055c98310d2051204acdaf143a18dc00780d10d8a260c4b480d3106a266c04a89b71152224c06b885110d21d7c3b289b0812b13c40688daf143a18dc00786c30fdd02462f085e5142e307c4e2408b9a7e122a03bca81058500b6320873d11ea17845408991005901ce0fb81f5048d01be2a7850917a1002e003800a80c303ac40f862a804f1efc63240219d0e277a00fcce90ae5002e6e080d300161c3c0078a8f0c9619042a081491ac9003e38780d30de601dc29b8cdc8017002c50f89691b8202ac4f9800f1412007c1f180d30042253401389c500c204fc27589e700de01cc52a884d0e0602ec29b8c9b0996285c242839d012101ce005894d001e282400f8b4f1a2901be069800b001e282401389c5143e007c05589f307c600844a68061027e13ac4f389691b821bd437c85130a6e27fc0968a8d136232640498d1480c3002c4b48dc1015627cc0078a09003e188431b86411422285c72c810d09d627fc4f3884313620ed468a4027801600844a68a1f1b8202ac4f9800f1412221c00f83e301a60e6c0178a1107d60fa41f3866100de022c37c8c8b0c422a3c32089e7023a285c2af80d90166009c3ad89b100c2069c421807309be1f9a045c66107ce0fa41f5800b110e007c1f180d30a262e6c29b8217142627fc2a986af0eb6212c42481a7167e1efc2db84fb07422fd40458095026e03e4050406f9b82034c0de800b001e37044b48a1f14120f8c01080d3073600bc5088661129a285c048853f02e21184232818907ae2a8a010c00b143e25a46e080ab13e6003c5048887003e0f8c06980f301ce04fc010839b0bf203c4014814d02f2121453d80bb0b66279c50884a509be27fc381830b07d60fa41f3806f125e212c426884f02e2035405b8b3f009a20242288a17044202d2073c8870c422a3c31b8641023a0c6c18f8a111cb2285c4cd89b107d20f9c3be80ff041613d45e44021801627140798a1f12d2370405589f3001e2824443801f07c6034c09f84eb13ce00844218c9b11d2132c4d88a170272202c10b831913360cb4143877d01fe040407d8ba110962134219837f167e01340d6840b080e1a1a010c3e30016003c5048a1f027e03cc1808dc1015627cc44380d313fe154c38188490f1e1efc01085130a7e1bc45408d67160226c44cd8a11065a0762010c3e30016003c5048a1f027e007c05589f313fe154c381884b167e16e4426804d138a03cc0e78dc1110e1bcc07385f3142e1d34096845d00420d5c204851b0442090c10740e7803e002c0078a09015627cc2a9870310962cfc2dc81a501a6370408a89b115020db41b7839d03da121424580e7007d04fe3288661073d045600580ab13e6154c4e289691b82003c504801f07c6034c275870313ce213c4048115027e0e740b8848508a21294268858502e624ba09fc0d31ace01644cd8139126e2a54268892e822b015c0298a5c81e7002c6e080ab13e6003c50480d301e6271408a85130a822e6c29b8a8f03421bd409685f314c104b600f800b143e27fc2a98ad1142e1d3432b845d008a0d5c3818d81109621244268b3f0f7e01342dc84fb0042050c08f824300f9045600580f3138a287c4b48dc1015627cc0078a09003e034c37c8c5f0c422a3c3208a111cb2285c1f583e709d6279c08689ff108623a426580a918c629f444d803f10ba168c0c5811513361b1c17e820705ba06540f5410d8c721aba079c1cf0016287c6e080ab13e6003c5048887003e0f8c0698a7b017600a437c8c5f0dee18845478641142239642e1874d023a285c1f3875b179221241ab82431036083c10c860e805317e42a0802881e317e464583ad00532a3c01440b38cae1a0a049c1ab012502ae6e083e301a614b4283854f0a1e002c50f800f0112007c5c4870f0166121c245858d07360e744ff89c50156188431b86410b8601b431c8a168157034c29680ab025e2972059c52d0a1e39740968125151e12aa007c00b07c6034c00780071b8236bc2f385e1016627cc2968df10a0e00bc36281268167) (ReplayFast.packedGroup 6 0xe5406241b391fe1b144b141b18d8e062a0d6c48f010202145f4818b034a06fc34b81ad12b2174c33741ad97d2255c1638917033b034c014c08f09be00a20cac5110079064e4ad81918fbe25620c6c6b9022d001e0038c4c828f001c0a3418b800e28b2027c007009d06260038e928087001c0214187800e35920c2c007102105fe00384c082f7001c1bc4175800e0f3a0b8c007039505ae0038e4482cb001c2244161800e28a20aec0071b71055600381b88037001c00d414d800e224a041c00701050526003894c828b001c4ff4143800e221a09fc007136104f6003874c8277001c5084137800e0b72099c00705b504c60038982825b001c50b4127800e2712092c00709d9046600389e6822f001c4b44115800e24ba07ec0070c0503e60038a0881e7001c38589b0818b067406240ef8d6a22644ab40ed9bba0142075c8190c19014e32b8052805300a455140e995b608bc0da40e7865a3022072c1c509f901ce30780730c19038e0c9821081c31c0c06fc8490f7e0322020c04119c1035e1f184f6819701442a9803d000e153c09286f91c2e142a061c0c3133501460288a1e80f701ec24340b384fa08f2055c4cd18fd028e37c82f7040a2e6a045c541015501ee1c880a4807b00f44af406f8e8e2ac403b406985021f6202bc3430fe5004629a8057002220b4242404b8502072201ec0070d6a27ca009c5e51592004c31b80df1a0d004e00988230736179468384dd1c1a2b240258b31019601a403785e51a0e137c1cd8013159238340258b310196318c4118389166a01ec01e8b9d088e19fc17d406f80de004c1cd88230bca2b24706804b1662032c68384dd0d8a348403d806990ba01a203dc0130bca0e6c2d783b900f6076c2e4406f8bca341c1cd8e0d09ba01bc034c0691b8101be00985e515920e6c706804b1662032c4118d0709ba30542d7835f007a217409986f700f61d340f081df06e1012e2f280d6807b04e402580ca8027179468384dd1592004c3208dc080271b142f287531a0e13745648013151e0e6c7068b9b091618dc32584df007a01ec2528c150b5e1124037874d1ac62e2405987ee80df0b7c42b81330616318c5cd82fd0262377c22484031afe01bc2c786b50fdd01ee60a839b0bca2b2405183890876107a009c5e51a0e137c01e839b1c1a16bc5648191182e215c009807b16620d7c045407b8bca341c26e8c1507362b2403d80e10b920eec1a640e18cee107c2e283da81bf13746e040d79592190435e8dc081ab187430c8b8b088e242a067c487090a02a41ce8a5c8193002c27b409f83620cbc1494095819a06343cb409180161832031c0630f5502262f8839b09ae11ac03e83e1034200f203ec4d71a962a8a035c07d0b0901161c285aa80770cb4018c00b1b89007e035803b17de1c3c6b8801f133a2a34374860501120114048803112cd02463028a8d1ae22fbc4ce801f007601ac04486b5008b1c3c374888713fe285c4e28a09125e27cc2a9845d0cae0114381851b0a2e21340268b1904420182044cd71151a022405d406b9ae2377a01dcd71151a36f46ef8a8d002a26746b8803b12d225844ac896312ba138c25c403b951a005401d8d7100d6024435a89c481232fbc3878d71151a1ad44f3885b017602244f9406b9ae21ad4504403b933a35c45468893002a28a2018c6b510c225844ac895f188a130c2a9809f0e05007e54685cb017500565f784d100d6007c0488b9b0a7e14b43788031002a0322018c2051ca62dcc49d83fb0d86262200fcbef09a201ac4ce8d71007636e418b8b9b0a7e14b404a8205003e029401882f706d60d9c076401f89a20e341db80d719fa1a8400f80e107b100ee268803a819335c40078603017502465f7806b0121005600a80918df2033c242401585a203544ce8bef0a822e6c29f80950de209ec0488483014a035c00a80090ae637ac73787dd0886037c251401581922df40b084a30d86005206bc3bd176502461688cfd027a04641ca898a807703544ce80d705a200ec0488a3901c6003465b8a8081c714fc04a86a101c633f4077838d0061038e05283b70275035e5f7899d191618dc0bc839b1b3615045cd80950de216c455a848909fe0054118885707f60f646a680e501c61a046f58370812302a404840d58a5a1fd4162800d07ee2a0205dc99d1ae218dc4a485ab073a0e54540882f1276317c1158b9a816f311467c40ab8a7e2e6c2968d67022e080204ac53f173614b410184d281230b4413b40858d961ad44454015870e0052029cb3f16a900561de8c0c801f0054434800e802b014c580870f001e1ce404286c50029021650f89ff13e6154c04840538c6e20d42968beb001e00b46f78473073a03f2007c00f000e0252007c6370a6e317c007805700a60c6411b822d11820a741ca893a801f14dc62f8085000e2c0431b80ab0bce02dc4a485ab0d6a0e741ca800f0616223423c40ab8a6e317c042800716021c3c31b88350176172c06b85b1053a0e740558d67001e1ad4385896d12b2257c4ae89550abe12d406a8c7881af172c29b8c5f010a001c580870f0c6e169c42b88850c3202ac32880d70d6a003e4f98a17001e287a06bc96912da257c4ae856719f2035653b8de8817718dc4a481d310ae18645f581b70cf102de29b8c5f0c6e2c042f389490b560e741ca8d670616)))) (q (q (q (ReplayFast.packedGroup 6 0x206c05780bd041e07fc3788059034207f405940bd8df200f46b383e30826184c35481f104ba0bfa057c20902261be41c98d66808b17cc5c880af0216044c02285ab03a6108410940af8be608440ca820f03fe011420189ad00b210ec13e8e328137052409881710356026a04fcd630dea07fc6b3409b826204fc15a821918710016002808d815e00aa032c6c70261006e1ca85aa800b0014310801b062e1ddc37c873d0a26081c03681450aa61ddc38780e08037001409d86210036019407c802d02ca01c201bc1450aa600b40b286f906022a0408b839d0b5616c42f3819909161b1404c8703009e00da038c02d025a030c37c83011502045c1ce848b0b5616c404c85e703321b14098804f006e308a032c13b0036030c3748005028a050c3108065011a01c4024408d828a092438786f915020e7411c8c19024e022608c818904ad019609d801b01861ba400281450286188403880490df22a0418f839d091612146318d3f0422019429e849d0249012602488490d5d01c638786f28093154c00586610f7e206c06484fd18ca184c20880ff03ee08740fc82e50092031c0a080e50e1a04ac42783af0871006e002801b0275016e2f38c308037051410385530a262a34096816501be2c9a002c13b015e026c00280f9000e051409f82b504d221443af884f1012212440d87bf0f1e212c56d8b43022a00ac310805b0522006c03880c30eee04f43ef812701121be46b3839d1832095c08c4089824e081c58a826280e300ac03885130192081a038c13f065a00ac15a81450286188437c86f3060204f417482e70d0a1f7c0fb821d024e01c4363816080e301c420684530092048c12840718f1a040c208804880b700ac15a813f028a050c310813102e201c40618881022e062c3be8d13052a016c181809f1a7a0cac04681af06b60b9c30480890de604f434287df009209c4093840d0f4e05bc082855b0871022628982070aa60322038c171026200ac15a813f028a050c3108777022e062c09e805b1a7a29343428049029210146158d6703e21be40448b9a800b026c08a80af005604ec3108013000a1ddc362813d18e223d42f08d670b561be41ca8b9b0d8608c4115815900e20bdc21e80750861001608b813f028a050c0618303000a144c103855303d1001609f80c3022e0c0c1968013056a05140a186210de61be409e8b9718e217841858a5d190e04d408c818902c21b1455e81310316212c4248851088202fc05e8b430f1e1d7c0588d1305ce05d400281f9039e03a204ec127028a050c08c81610746115c0e2409b822e026c09f814502e602bc01582b50276050c15c811d031e030c0a58b3303921edc1938171038e1b144248851000e206c0ed8049013a04a407a800b07a60bfa0edc405049a30aa0e4c0af0056063c061813b0136047409f814502e60ad40a1822704b1052e09d80af0056026c08e813f028a05cc06882b502861f1c3e68a751012071c532814b01f20964009814d1619071e15a823502e1052e15c817303b6052a0c7c13b027e0ae40a28173056a0cb418180e702971b9408c86c301f1047609f82b9028a05cc15a8685027a1ddc06188f1065a0c0c3e686e5101203e40e38013024d026e057802b0c42144c04d813d0de5026e09f813b015e045c15c8411028a05cc01582b508ee050c310868504b20474024821d166608943e487c701361efc40d8a750016072430986670cca063c3fd85210aa6041c0a58706823b04fc08b82b90a2605140b980d1056a04ec08e81230a361be411e8d67073a23d424580f918c634fc3728211007a05c461984451c4508f608b80c311e20cb411e87c884d329945dc83330035098e363811884bf049c00980f884b30c341878048844f1884202840d0822102c314802b1ace1be410385530b061e2427b4225844a089c5998ab3051d095e1ea8a671a9109360f88d6705ed028631386250141012602488210c5905fe252817f15460532125cc630916121c0f6c39b01c71b1c092407180e2038c03f40f78e7a03da0f0c1ed03c20022124c6f50de607fc5404247842630b401e4243984e21147098210847b1e3c0b5423989be2aaa11ac6c7028a04ec08c83d504671b1407c41e9865a07a44248106845f30bc4a585df1385070609d8623025902260d080b280fb01f40e08acd0fbd01f6044807d0c8a075a10fc5ab0b6217e442b419392c2045c25e84c3032508661578131055605220eac4db03a9053e0a7826e821b1c7c086421789e2100201ec50f0079084e283803c8423142c01e4113822600f2084c1090079083e299803c8413140401e410b821600f2088c1110079081e296803c84030fd401e41ff8a6200f20f6c571007907ae2b2803c83c70ff401e41e18ade00f20efc3f1007907761ff803c83770fdc01e410d8ca60432010c1bb0041076e3918c0881270aac049415f8e62057a0ecc1650f65075639d849e83a717cc515407f868a01fa0e5c86504ad07263918586806717b4019400f801e034a0e0c4df0bf506fe29f8cb6837738540a241b98582030a0dbc69f022d06d62818126836713bc01c41b19c5201420d6ca2f022d031635a8be912ae0b1c48b80c5033a2562062c1b112ba06b4040896101a6023c4b68957058e245c3988be903160a840d986c50d2e31145c7811b0be60c9c63a8949053e) (ReplayFast.packedGroup 6 0x155c023804b1446013e36184748097375443789e2808f081c62f4037840e288c09e8acf0de61bdc11d82130422296c441402b83761872013c10b00c223440894001809e062c0008077016601f4150803700561cf401980270302011c025402780ee062c0278001006e00ac02f8281054201bc31a802680df01dc0c5804f0166000401b802b0e7a0a042f58d7b19e6106c2a4406183ba185a013c00100ee02cc03e804f031600ac013818101ba011e0378416804f00040c5807700561cf4061804f050202cc03e82a1004e0dec1b98177008d009e03b81450002062c015873d028e03e40d88007012a036c0a180b3060209242a9851510921e3c40d8027175a03fc03940478e7a0d8c41b83550df61074355403780ee0632000c04f00fa067403b80b300fa013c0c5808f0002051439f8b0501b9000600081b1011e01dc09680b300fa062c2bc871f008e00e4030815d006e1be45408071027600540dd8617007a08a41094037836201dc2bc808f0166011c01c806102ba030c00080db00fa062c05e806d006d02f6096871f0aa622a4427880910921e3c4258adb0672049c22e8579028603441ab80150df204640b0830118d61564439858508ae0b9c03581f3044501860478077008e00e400080b3009e016c5cd404780ee02f2000c1b1011e01dc096818b00021c3c39f8145008e030c18b80d300ee049c07c85cf0166062c00f86f9028e00140868206808f01dc093845d01f2195c2e786e901b6045c0a1804f039e062c1ab83391842011c4258849109a00143f28b3f0f1e0134302801f177a088406681b305da0b9c25d8121051a018428e845b08f5000603b80f90362023c09380db022e02cc03e818b018e0c045408317018600040c0853b0d7600e426d8da3090903365d2868d04420014120819b0c0a19a40fd4001880a04b432b85cf028605140b2845d1842212c424884d167e1e3c0268bad0442000412440c781661bd404740018b9e03fc07d8101018e03341278bbd00020e942db40dd8e7e0bc437d827b173101de03b804f01b60aa44b680dd0be6179c62240dd81a601dc06d82a90316037462180bb011d0376059804f00ee19440c582810d4e1cf404740778da2034c047818b151a01da019c03300b901de06d82a9016601f4027818b1c36039400a814712da1c64005807712c203a44b180dd0a26081c2a9834f0d5d037606e8c1881d3134402d85e71736033a072c0e9036a036c154896d1c361c6443080b300fa03440c5835712ba12d403b8961010211744b7870312c6212c426884f001e2b6c0268809028e1564110858518d6116411140778a6e136c242839d00ed01f606d8b7f00fa045a065cc230e06032c06140b3816618dc04740b381660394075812d01b615e40b281b1028e01b407b406b8af204640b0855900d503de31080d30016023c018860d0c9a0ce440e8b9b018621340658b2681d70394059857902ca188406d82a91c3603a40da85d908ba023c31b814718861a1c00580ea81d32dfc0ce804e8167036c0c580e9055202cc4b040e9828a02cc0c540e58c82023a070cc5f042606ec54040df901602a41a440638aba156c380868d04420914031814e80df1d1c540831f062e2b0c29d8469106e1aac14d806e81b704c435a8952806726342ff828104b6149c33980328193042c01e40838d6a004c05f81430276001407c812d022a04640a480510ca617440478a7b010605940a2818902b60f543ad8bc91096069c0d481d10f0a2cfc1d881cb01b502b60b280ac817f004c496808f0a7a188453d80c902ca1ad4529896312ca25b44ae80bf12c10326009892d011e14f43108a7b027603e40968119028a194c0b28051017f0f54057c84910360242056c1ad12c625944b6895d12c22ebc36a408d8d6a03242a9896080ab15ac1e0846f0012054425140058c42001402a808d038200ac2f180390a6e014442186f9030e1b1405786c701f2210c09f806d027614dc096811914f6049c2e78acb0756295445e884d065a170c67c80c30a9e359c18d82130422077c100811105e6044c0568008815f18840028055011a070401585e3007204ec36285370df20c044218187027e014403686c7023204b40a4826d01f21744028814314f6049c07e8acb07561adc40b8a55117a04543af884d066a0cdc0578361060e04140b680a0815f0af408b408d8c420014057847f011902be06980050a6e023204ac5e30072001404a8537011d02560028621015e02f401c8005022e025429b80be812b045c01c80950c42001406f8077017d037e64d8322812b00146b58535012902fe35c802a817b1aec08b40b39086023a057c7470df6023204ac62101ee023a03ec2a70229015602a80d280d307ac07a821080ab188400280551936023202ac62100aa070401580050a6e04ec028812d02e2061c437884b0f6204c409f8b4300d212141ce88510ebe21243c786250c4e045c0c58b81193e026437c811702860c046b3835d06b605ac147826d023e0252034c4cb09b6046408a8bbb022d015600280550382210c0154055800a01a402a80051322023a034c07d024e04c400284db022a132c08c8747015e23d407c8b6100d20522057c991011901f6002807d038229ec015409f8ef2122a002c051000a034a022c09f027a17cc5c880450a9e07845dc82791092)) (q (ReplayFast.packedGroup 6 0x13e2f08641003631c447a80130d8a359c37c8b9b0116016c118822b0d86099403f843d056610c201fc013007a19042a488f5000603144b6895912c2064c01f8955065a01042a98a8b109621245a18aa70f7e2dd4005893509fa03d436285e10c822e4400d88f503a621744aa896d12a62fe4058809680831784320801b18e223d400982070df2297411b8075025e0184388866d04220efc12985c8807f004c00186c51ace1be45cd854108fa120c02d82750266010201ec00301da04f43bb8e9f065a1ad400180c512b22584261807701b500d638383270145009e10387f1027a18c437c8d67037600f40138111078500a60928c63017a121200bc10b017a122c24280a90249004663182fc8007029c00140098d6a25944ac895d12c6157c6bc400380221b1c53d800900a204fc0088003018604640968127002e212c362805301f1005e09682870cae08ca001c119025a014409385370d8a03e403d818510b6000a004c0110a6e002426d86a30f2a033c24280a50152168c2d381551016065c11686f8801300240c28017106229d400886c50d6a00a2004c185002e20c453a80091bb9005e07780fa8013004400b853700122c04362807318be18dc01f818510a6153c108812f14ba01642e580fd045a035430c81e50ca20a8438280fb1c5a3a5401a89a50a5226ba01ac35901ee14a44c74017830a002400886c51bba005c4258b3f154e1f5c69d82bb01f5005e0c28e59002e03ec41c8a550705005e07983590371002629b807b00221b1429b8003002e18dc62f83191ace0c6c1ce880b0012122a00bc0170a9a212a00bc6b5002d000e3bb85370006317c37c81050063042c54740098fe214dc2ca85930b1a1be418d8d6718c6120465782670af60fcc004834b02c500a64b680b712b9005e0e6895c802314dc00b84db002200a439d846b0b4205f401840298022005c01a813f026201440968117002600a407c82b7029100d66ee8011002e004c01486b50e69004600b81d5002100c65618c9a803b158c49a896312ca00d44a94011802e14dc008813f02e2014408b8031009e030c00e8119190e02a40068a3906422e5c11686a30c320d4430e8651042e01a43be401d8022045c09f801702e201440988031009e030c09681270a6e317c5cb86370d460c0c26d80010f2a033c0308099014a172c10186190ca20e6461c884b109221443d88b3f0f1e1d7c14782e718de2b2c00e404f89b614dc00c4011802e136c29b8055190e02a4027800d147200445cb8321045a1a8c30e8351042e11bc0f5859906120842027cddd002e136c29b80b3089e015464380010d46037c052819f009e212c4248b431036002c35a80f312ca310c4a98a9f0c2606940f88196816714dc00b807b89b6006202acddd0a6e005c26d8055003214dc62f8b970c6e1a8c26d80010f2a018405282030d6a18644ac895d0ca212d41cc807794ee03ea008c537001a359c26d807b041a004202ac01709b614dc6ee80010032035c059884b154e03ec35a8b7a808f1ad44ac4019890a033c1ce85a31ad1005e53d853714d614dc00b817100a200642658103090a29f41ce803118be18dc02a80608033045c098812d022a04fc29b818502322eec05c87b516861dcc3c7884b10de04ec62f86370602000c06182e7192a0d6200bc537002e011c00c88e90996121462f863714fa0e7409c805900ab08b430e802586a2085a00cc047002e14dc62f8ddd060218dc000818501f620c453a88330f1e00642278399004a19446b7898e80330c04000818501f620ec3c38019107a1d7c4188a751ace101435a878b01d600940748aa100ee2692023c0170a6e011c47484cb090a0e7402a81391ace113c52e85cb021a1ad4418896d14ea013a02ac537002e011c4748c6300aa039437c410d80021ad44ac8b29122d03962278017008e1884072804f1bb90396424881b018f002c35a89651886183202ac537099612141ce8a7d07520acc361825500a9011e000818501f620c453a80b301d9005e00085370206061407d883114ea28f400b8c5f0c6e000c07288ad0732153c32882110c3204bc1168320802f0004081818501f620cc3c788310a6e005c1808003089e01d454786f3020a03d4063804681f71ad436a81c312cd031e2278a75147a0394063886f01f501d609c812f017a122a00bc03f026e14dc37b86f900e619340828c63042a122c2c683950b4616a4109840300ea005c0f786b504e9041610880bd1b25000e29b8d6700e6296c0018c910079040e29b88e903d6318c10840fb92ca24ac4bf8a150172335c2dd40f794360cb44cc407786b601dc1ae40eb92460094499407782ce01da074ca1b004a2792072c9b5126603944c340d781ae121a072c99f123a27aa06eccf90e06154c4ef40bd807a309c10840b3817a02cc4d240db806e03b206bc24704861212066c7bf01ad031e1528998817b157c56b40b393c625dc4f2833310dd0256545802513bd019e033848a807700ec061403182760014036803080fb001c018407782da082a039c07318c600f410884151b2501ce243848b0b1a105410940718d6a0012037c77500b60e745cd8dee80c301645cd848702721be2025c5cf0219011e174898e806f288c5458207006e011c54087070e0a2af42a7821303763964361804a808f288c3838a8b1446) (ReplayFast.packedGroup 6 0x1440a280090aa6004406183391152003c425865b01f100460038051028a00242a98003002a045431b8165025a0c5c0ae80350a262e6c42782051012004460f80ab024d006635d80388027011c05f40079bba034c0098007040e316c00c86c70036002436286b51bf9006600382070012006c009801901ae12940b2800100ee00fa00cc20702ba006454784d1002d00261038003008e317c540839d037600ba003c0d31b76004c068801b02ca000c0108291001201142a9800b0d6a21844b28c43000e212c4248adb0f7e206c04684fd018e146c07a80a10d8e021c3bf808512ba25541f68c4901fe0302004c00300260084004801b02ca18dc01188570c32194401288490f7e0234007851318b6007a010c0090036059401086b512a624d462180070bb6212c59f8aa7169e382c4b186c3010900860048013003605940018637002a02ec04285cb1c1620c453a80dd0ca2186442b8c5d0736003c00f40098042011c05f86c50d8e0022012c6c701b900860008047017e006c0b2804f0d6a001c4ac884b09862a9c07d40139b76034c01280210036059400982070056035c01382bf0062396401d854f0e06212c553803707363224014403b840e084463181ed091500c63628020804f006c0108013004e00ae10380030496021a013c0130036009405f8021040e038c06b4013804a006c0b2804f004e0afc0158013073600a464488e30a2621243df808c8057009c15f8025003605940a680fb106229d402a4027809e154c01280210036059437480bf02a61c0c4258849109a2a9c40d804d006e009c0dc86c50d6a031c43089650092258a013c025017e008400d8003010e1b145b28e030081009601080030c6e011c0118857004a00ac10380b4804b18dc02380210046215c30c8651000602ec2e582bf0036059402785530e061ad442581b7165d008e0018c5d07361b1400f40219b76034c0108b03003605940128027010a00a407d8a77004500a60428013010602b2011c027004a006c04280211606059407d812510622a1401182070052121a011c16501ba30ec32a87f912fe008c4f14027804a0084581801b02ca1b0c72c803b040e05fc645822f01f620e4418804d14aa29d402b8b270a9e00c463086b5004d00ee01280211606006c0b280551096212455387bf006e322c289808c806f053407d40258042006c0b280030c6e02ec2e58025010a382c4188a75001e007c1cd821f0c32194445280dd040e0382012c6370006003c00f8c8b073602ac0df8179040e150410f8b35004900860698053003600dc0428001039e05940018357017e049407d88391062013452a8a75007636cc2ec80591cb2112c02b8021007a2c9a02cc0bf00360594001806f0c9a2a3c3258b31042a005c139809480a7034c023c637000614f4037801e806f00dc069403180060c5c10880310df100de02986c31cb2013c00081cf00360594001835701e2053470180fb107220c40268a75006e015c593806308ba011a02bc96500e2192202ac6b5000d014e00780d3000603c400f404f8036011635a89608083000c1a0831702ca0b2c36287dd06e239645cd826117ba057201fc03b040e134406b403d88ba018a006c20700060c5c37c800d0192078c30a805710a900ee00d8165117200ec0878e8d067200da01dc1d91325009e61189528037210c001c00301a5001e4b2818312c1000e0018187014e0ad2001c0030036001c31b8b010fbe04f2003c03d0036004c028813f000a04ec003803b0036000c3bb81bd0279006e01e80510006051408b813f007e18dc580813d004e030c181832d0082041c424878f05ce07c430e861906a21a4c00d85ab073a085a020c03d022e04fc01380c30606000c01f8b01027a18dc02882070082317c07c8b9700ce0e54022804f0d8e052407c813f065a05ec04d87b50ca21e3c6b7404f8c6e17cc0e9894917220424603821116d2086c0f0404580a2030c1968127028a046c08c4027800600fc580813d0c6e00f40288145027e013c07c8027008a1b1c0988093029217cc4a485ab03420e745cd84f8808b000c01e814500a200fc0138553160204f402780f90c6e049c08c816107562c543278adb064e212c06e80351a3635d43288d67063629e40d185f317c100fe01e8051027e001409d803f01860cb403e86c3007a014409f803f01860cb408b83030276000c0a2811903122af4073884b1092213c08a8adb0f1e20240b582e701ea07d40fc809d040e02f424580a9118100fe01e805100061ddc09e804f000e001409d80f9028a049c320803f015e1aba01fc003007a03e4003803f0276045c09f80450292175c1da8064807f04ec0448144807b03cc35a803d0c8200fc00180c512da25844b1819300a6255402a810710962a9c36a85d3032101560298003007a19040c9803f040e1be418080550736027c0eb405592da2554196896312c203144ac85d30daa057c418891714ea3a742a780810422084c2688c871c0a055c21b84a280a7000c01e86410326258401f80c500a606444b689630ba61b544188a75150a167458a858a80a7000c01e8641032600fc4b180c5004e294c0c8896d0ba61b5441c883114aa29d46fc870512ba1b1c3c5403d807e000c076813d007a2c043bb80bf0d6a03144b389630e6a255419688410d8e021201fc6b5007d))) (q (q (ReplayFast.packedGroup 4 0x2bc5934015800e014409d800500da00040a4812d01a60244103881b1916209c60e81268023001c028800b027600140368145025a02bc33e400b800e01440b281170002052409680030c6e004408c8189002a005c06180d30016003c05d802301f2172c42b865701b218641a8884b10921a0459f87bf047e324c1d8828909fa040407f8042802f001c31b8003062e0d046ba86f91736006200ac00901a50006069800100272a340014001800e01440698015000e04640018357008e004c002813b00da049c00f80210262000400b801b0232157c093812d028a05940b0867d08ba0fb43f5884b109a213c05c8b4315b60134404868b18d62f340354017802a001c08c80470276004c093801f004203e400081310bce01b4002812d0006006c103806f028a05940658a8f08ba212c42680171686013406180d700f21a2c09281a504c20b44054816903cd00860038232803f001c09688ed196a006c0a240158006005439e82810c8217cc2168d170036009401086c3003d0096001873d0c822fb458340218d8e00ca00fc003050217fc39e8ac7150201742bf86fb0a8a09741bb401580361b1c069800702620144008806d027600140b28145025a004c09386c301f2173c0258b19040e209453a80ca80231b1c069800702620004029814902ca) (ReplayFast.packedGroup 2 0x5940368011164e032c2a982068023212c4268b3f009a290c60e825e801b003400183170df200d42898b9b1092033472940078016000400180070e7a190400a801101a600b435a801d12d9002e005861f0005005602f800280232f4c001400b800e0514096816500a2002c03680050276004408c80150aa6)) (q (ReplayFast.packedGroup 1 0xc028800500be18dc05d8009025a05942e58553001a030c454800f109603e459f8470800b001c02880d3028a00040a4800b0262001409d8013025a) (ReplayFast.packedGroup 0 0x8f0006210c0698007028a00040a4800b0262))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h114 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1035,Z4145,Z1035,Z1035⟩,(R Z1900 u69 69),Z2693⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3928,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1207,Z2158,(R Z2857 u127 127)⟩,⟨⟨Z599,Z4004,Z599,Z599⟩,Z1481,Z2306,Z3231⟩,⟨⟨Z784,Z4073,Z784,Z784⟩,(R (R Z1661 u41 41) u49 49),Z2458,Z3427⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3817,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1073 6),(R Z4167 u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1949 70),Z2753⟩,⟨⟨Z437,Z3949,Z437,Z437⟩,Z1375,(R u123 Z2206 123),Z2903⟩,⟨⟨(R u6 Z641 6),Z4021,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1528 u90 90),Z2354,Z3273⟩,⟨⟨(R u114 Z884 114),Z4090,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1746,Z2487,Z3510⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,(R u7 Z1113 7),(R u71 Z1994 71),(R u114 Z2790 114)⟩,⟨⟨Z495,Z3968,Z495,Z495⟩,Z1391,Z2239,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z686,Z4038,Z686,Z686⟩,Z1561,Z2374,Z3307⟩,⟨⟨Z935,Z4108,Z935,Z935⟩,Z1795,(R u123 Z2625 123),Z3593⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3907 u90 90),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1163,Z2038,Z2817⟩,⟨⟨Z555,(R Z3984 u90 90),Z555,Z555⟩,(R Z1427 u90 90),Z2265,(R u123 Z3088 123)⟩,⟨⟨(R u71 Z732 71),(R Z4055 u90 90),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1613,Z2398,Z3341⟩,⟨⟨Z991,Z4126,Z991,Z991⟩,Z1851,(R u114 Z2674 114),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1043,Z4155,Z1043,Z1043⟩,(R u6 Z1914 6),Z2710⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3934,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1214,(R (R Z2167 u105 105) u122 122),Z2881⟩,⟨⟨Z613,Z4009,Z613,Z613⟩,Z1487,(R Z2324 u105 105),(R Z3235 u61 61)⟩,⟨⟨Z790,Z4077,Z790,Z790⟩,(R (R Z1687 u105 105) u113 113),Z2464,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),Z1958,Z2761⟩,⟨⟨Z460,Z3954,Z460,Z460⟩,Z1379,Z2225,Z2908⟩,⟨⟨Z656,Z4026,Z656,Z656⟩,Z1535,Z2359,Z3279⟩,⟨⟨Z905,Z4094,Z905,Z905⟩,Z1752,(R u114 Z2586 114),Z3546⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3882,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1127 7),(R u71 Z2002 71),Z2794⟩,⟨⟨Z507,Z3972,Z507,Z507⟩,Z1395,Z2243,(R (R u123 Z3050 123) u127 127)⟩,⟨⟨(R u7 Z697 7),Z4043,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1571,Z2379,(R Z3312 u127 127)⟩,⟨⟨Z948,(R Z4112 u127 127),Z948,Z948⟩,Z1820,(R Z2643 u113 113),Z3615⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3912,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1176,Z2051,Z2823⟩,⟨⟨Z574,Z3990,Z574,Z574⟩,(R (R Z1451 u25 25) u61 61),Z2270,Z3158⟩,⟨⟨Z746,(R Z4060 u90 90),Z746,Z746⟩,Z1622,Z2412,Z3375⟩,⟨⟨Z1000,Z4130,Z1000,Z1000⟩,Z1866,Z2678,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1053 u69 69),Z4159,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1925 6),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3940,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1322,(R (R Z2191 u41 41) u59 59),Z2888⟩,⟨⟨Z622,(R Z4013 u127 127),Z622,Z622⟩,Z1494,(R (R Z2328 u105 105) u125 125),Z3265⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1724,Z2476,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),(R u7 Z1968 7),Z2781⟩,⟨⟨Z474,Z3958,Z474,Z474⟩,Z1383,Z2229,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u70 Z668 70),Z4030,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1540,Z2363,Z3283⟩,⟨⟨Z916,Z4099,Z916,Z916⟩,Z1760,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3566⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3886,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),Z2011,Z2806⟩,⟨⟨Z527,Z3976,Z527,Z527⟩,Z1418,Z2253,(R u58 Z3067 58)⟩,⟨⟨(R u71 Z717 71),(R Z4047 u127 127),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1584 u127 127),Z2383,Z3318⟩,⟨⟨Z957,Z4117,Z957,Z957⟩,Z1836,Z2654,Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3917,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1186,Z2061,Z2836⟩,⟨⟨Z578,Z3994,Z578,Z578⟩,Z1457,Z2276,Z3200⟩,⟨⟨Z755,Z4064,Z755,Z755⟩,Z1634,Z2421,Z3382⟩,⟨⟨Z1004,Z4136,Z1004,Z1004⟩,Z1880,(R u114 Z2685 114),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3801,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1060 6),Z4163,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z421,Z3944,Z421,Z421⟩,(R Z1347 u59 59),(R (R Z2196 u41 41) u59 59),Z2896⟩,⟨⟨(R Z630 u69 69),Z4017,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1516,Z2332,Z3269⟩,⟨⟨Z845,Z4086,Z845,Z845⟩,(R u114 Z1731 114),Z2483,Z3498⟩⟩,⟨⟨⟨Z164,Z3862,Z164,Z164⟩,(R u70 Z1102 70),Z1979,(R u114 Z2785 114)⟩,⟨⟨Z484,Z3962,Z484,Z484⟩,Z1387,Z2233,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u70 Z676 70),Z4034,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1547,Z2368,Z3303⟩,⟨⟨Z926,Z4103,Z926,Z926⟩,Z1775,(R (R Z2616 u49 49) u59 59),Z3577⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3902,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),Z2023,Z2812⟩,⟨⟨Z550,Z3980,Z550,Z550⟩,(R Z1422 u90 90),Z2261,(R u123 Z3084 123)⟩,⟨⟨(R u71 Z726 71),(R Z4051 u90 90),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1593,Z2389,Z3328⟩,⟨⟨Z979,Z4121,Z979,Z979⟩,Z1847,Z2664,Z3656⟩⟩,⟨⟨⟨Z315,Z3922,Z315,Z315⟩,Z1196,(R u58 Z2136 58),Z2845⟩,⟨⟨Z584,Z3998,Z584,Z584⟩,(R (R Z1477 u89 89) u125 125),(R Z2298 u41 41),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z772,Z4068,Z772,Z772⟩,Z1638,Z2435,Z3388⟩,⟨⟨Z1022,Z4141,Z1022,Z1022⟩,Z1889,(R u114 Z2689 114),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,(R Z4146 u127 127),Z1037,Z1037⟩,(R Z1901 u69 69),Z2698⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3930,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1210,Z2161,(R Z2858 u127 127)⟩,⟨⟨(R Z601 u5 5),Z4006,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1482,Z2311,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z786,Z4074,Z786,Z786⟩,(R u65 Z1670 65),Z2459,Z3432⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1074 6),(R u70 Z1950 70),Z2755⟩,⟨⟨Z448,Z3950,Z448,Z448⟩,Z1376,(R Z2218 u105 105),Z2904⟩,⟨⟨(R u6 Z642 6),Z4022,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1532 u90 90),Z2356,Z3274⟩,⟨⟨(R Z892 u90 90),Z4091,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1748,(R u114 Z2579 114),Z3515⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3875,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1116 7),(R u71 Z1997 71),(R u114 Z2791 114)⟩,⟨⟨Z501,Z3969,Z501,Z501⟩,Z1392,Z2240,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z688 7),Z4039,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1562,Z2376,Z3308⟩,⟨⟨Z937,Z4109,Z937,Z937⟩,Z1798,(R u123 Z2629 123),Z3596⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3908 u90 90),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1167,Z2045,Z2819⟩,⟨⟨Z564,Z3985,Z564,Z564⟩,Z1428,Z2266,Z3095⟩,⟨⟨Z735,(R Z4057 u90 90),Z735,Z735⟩,Z1616,Z2399,Z3351⟩,⟨⟨Z994,Z4127,Z994,Z994⟩,Z1852,(R u114 Z2675 114),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1045,Z4156,Z1045,Z1045⟩,(R u6 Z1915 6),Z2716⟩,⟨⟨Z368,Z3936,Z368,Z368⟩,Z1215,(R (R Z2168 u105 105) u122 122),Z2883⟩,⟨⟨Z616,Z4010,Z616,Z616⟩,Z1488,(R (R Z2325 u105 105) u125 125),(R Z3236 u59 59)⟩,⟨⟨Z792,Z4078,Z792,Z792⟩,Z1693,Z2465,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),(R u7 Z1962 7),(R Z2778 u50 50)⟩,⟨⟨(R Z468 u90 90),Z3955,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1380,Z2226,Z2909⟩,⟨⟨(R u70 Z661 70),Z4027,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1537,Z2360,Z3280⟩,⟨⟨Z907,Z4096,Z907,Z907⟩,Z1754,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3550⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3883,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R u71 Z2003 71),(R u114 Z2796 114)⟩,⟨⟨Z510,Z3973,Z510,Z510⟩,Z1406,Z2250,Z3052⟩,⟨⟨(R u7 Z700 7),Z4044,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1572,Z2380,(R Z3314 u127 127)⟩,⟨⟨Z949,Z4113,Z949,Z949⟩,Z1823,Z2647,Z3616⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3914,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1178,Z2054,Z2824⟩,⟨⟨Z575,Z3991,Z575,Z575⟩,(R (R Z1453 u25 25) u61 61),Z2271,(R u58 Z3175 58)⟩,⟨⟨Z749,(R Z4061 u90 90),Z749,Z749⟩,Z1623,Z2413,Z3376⟩,⟨⟨Z1001,(R Z4131 u127 127),Z1001,Z1001⟩,Z1869,Z2680,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1054 u69 69),Z4160,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u70 Z1935 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u65 Z399 65),Z3941,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),Z2890⟩,⟨⟨Z625,(R Z4014 u127 127),Z625,Z625⟩,Z1509,Z2329,Z3266⟩,⟨⟨(R u65 Z824 65),Z4082,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u114 Z1725 114),Z2478,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),(R u7 Z1971 7),Z2782⟩,⟨⟨Z475,Z3959,Z475,Z475⟩,Z1384,Z2230,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u70 Z670 70),(R Z4031 u127 127),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1541,Z2365,Z3284⟩,⟨⟨Z919,Z4100,Z919,Z919⟩,Z1763,(R (R u114 Z2593 114) u122 122),Z3572⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3896,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),Z2016,Z2807⟩,⟨⟨Z528,(R Z3977 u127 127),Z528,Z528⟩,Z1419,Z2255,(R u58 Z3068 58)⟩,⟨⟨(R u71 Z720 71),(R Z4048 u90 90),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1585 u127 127),Z2385,Z3319⟩,⟨⟨Z973,Z4118,Z973,Z973⟩,Z1837,Z2655,Z3627⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3918,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1189,Z2062,Z2838⟩,⟨⟨Z579,Z3995,Z579,Z579⟩,Z1462,Z2285,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z758,Z4065,Z758,Z758⟩,Z1635,(R Z2432 u127 127),Z3384⟩,⟨⟨Z1006,Z4137,Z1006,Z1006⟩,Z1881,(R u114 Z2686 114),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3803,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1063 6),(R Z4164 u127 127),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z424,Z3946,Z424,Z424⟩,(R (R Z1348 u25 25) u59 59),Z2201,Z2899⟩,⟨⟨(R Z631 u69 69),Z4018,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1517,Z2333,Z3270⟩,⟨⟨(R Z868 u50 50),Z4087,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u114 Z1733 114),Z2484,Z3500⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,(R u70 Z1103 70),(R u71 Z1988 71),(R u114 Z2786 114)⟩,⟨⟨Z487,Z3963,Z487,Z487⟩,Z1388,Z2234,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u70 Z677 70),Z4035,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1549,Z2369,Z3304⟩,⟨⟨Z928,Z4104,Z928,Z928⟩,Z1778,(R (R Z2618 u49 49) u59 59),Z3578⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3903,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),Z2025,Z2813⟩,⟨⟨Z551,Z3981,Z551,Z551⟩,(R Z1423 u90 90),Z2262,(R u123 Z3085 123)⟩,⟨⟨(R u71 Z727 71),(R Z4052 u90 90),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1609,Z2390,Z3333⟩,⟨⟨Z980,(R Z4122 u127 127),Z980,Z980⟩,Z1848,Z2665,Z3658⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3923,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1200,(R Z2139 u41 41),(R Z2853 u127 127)⟩,⟨⟨Z590,Z3999,Z590,Z590⟩,(R Z1478 u125 125),(R (R Z2299 u41 41) u61 61),(R Z3210 u122 122)⟩,⟨⟨Z777,Z4069,Z777,Z777⟩,Z1639,Z2450,Z3390⟩,⟨⟨(R Z1027 u5 5),Z4142,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1890,Z2690,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,Z4153,Z1039,Z1039⟩,Z1905,Z2700⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3932,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1212,(R (R Z2164 u105 105) u122 122),Z2859⟩,⟨⟨Z610,Z4007,Z610,Z610⟩,Z1483,Z2317,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z787,Z4075,Z787,Z787⟩,(R u65 Z1673 65),Z2460,Z3434⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3826,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1076 6),(R u70 Z1951 70),Z2756⟩,⟨⟨Z451,Z3952,Z451,Z451⟩,Z1377,Z2223,Z2906⟩,⟨⟨(R u6 Z647 6),Z4023,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1533 u90 90),Z2357,Z3275⟩,⟨⟨Z898,Z4092,Z898,Z898⟩,Z1749,(R u114 Z2580 114),Z3519⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3880,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),(R u71 Z1999 71),(R u114 Z2792 114)⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,Z1393,Z2241,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u7 Z691 7),Z4040,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1563,Z2377,Z3309⟩,⟨⟨Z939,Z4110,Z939,Z939⟩,Z1799,(R u123 Z2637 123),Z3613⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3909,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1170,Z2048,Z2820⟩,⟨⟨Z567,Z3986,Z567,Z567⟩,Z1442,Z2268,Z3098⟩,⟨⟨Z739,(R Z4058 u90 90),Z739,Z739⟩,Z1617,Z2409,Z3372⟩,⟨⟨Z998,Z4128,Z998,Z998⟩,Z1857,(R u114 Z2676 114),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,(R Z4157 u127 127),Z1048,Z1048⟩,(R u6 Z1921 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u1 Z379 1),(R Z3937 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1281,(R Z2169 u122 122),Z2884⟩,⟨⟨Z618,Z4011,Z618,Z618⟩,Z1492,(R Z2326 u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z795 1),Z4079,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1721,Z2467,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),(R u7 Z1965 7),(R Z2779 u50 50)⟩,⟨⟨(R Z471 u90 90),Z3956,(R Z471 u90 90),(R Z471 u90 90)⟩,Z1381,Z2227,Z2910⟩,⟨⟨(R u70 Z664 70),Z4028,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1538,Z2361,Z3281⟩,⟨⟨Z911,Z4097,Z911,Z911⟩,Z1757,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3563⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3884,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),(R u71 Z2004 71),(R u114 Z2797 114)⟩,⟨⟨Z525,Z3974,Z525,Z525⟩,Z1408,Z2251,(R u58 Z3064 58)⟩,⟨⟨(R u7 Z703 7),Z4045,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1582 u127 127),Z2381,(R Z3315 u127 127)⟩,⟨⟨Z950,Z4114,Z950,Z950⟩,Z1824,Z2652,Z3618⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3915,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1181,Z2059,Z2833⟩,⟨⟨Z576,Z3992,Z576,Z576⟩,(R (R Z1454 u25 25) u61 61),Z2274,Z3198⟩,⟨⟨Z751,(R (R Z4062 u90 90) u127 127),Z751,Z751⟩,Z1626,Z2415,Z3378⟩,⟨⟨Z1002,Z4132,Z1002,Z1002⟩,(R Z1874 u5 5),Z2683,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3791,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1056 u69 69),(R Z4161 u127 127),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u70 Z1938 70),Z2736⟩,⟨⟨(R u65 Z405 65),Z3942,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2194 u41 41) u59 59),Z2891⟩,⟨⟨(R Z627 u69 69),Z4015,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1510,Z2330,Z3267⟩,⟨⟨(R u65 Z830 65),Z4084,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u114 Z1727 114),Z2480,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),(R u7 Z1976 7),Z2783⟩,⟨⟨Z478,Z3960,Z478,Z478⟩,Z1385,Z2231,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u70 Z673 70),(R Z4032 u90 90),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1543,Z2366,Z3301⟩,⟨⟨Z921,(R Z4101 u127 127),Z921,Z921⟩,Z1773,Z2594,Z3574⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3900,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z2019,Z2808⟩,⟨⟨Z533,(R Z3978 u127 127),Z533,Z533⟩,Z1420,Z2257,(R Z3077 u59 59)⟩,⟨⟨(R u71 Z721 71),(R Z4049 u90 90),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1586 u127 127),Z2387,Z3320⟩,⟨⟨Z975,Z4119,Z975,Z975⟩,Z1839,Z2656,Z3652⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3919,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1191,Z2063,Z2839⟩,⟨⟨Z580,Z3996,Z580,Z580⟩,Z1468,Z2291,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z760,Z4066,Z760,Z760⟩,Z1636,(R Z2433 u127 127),Z3385⟩,⟨⟨Z1013,Z4138,Z1013,Z1013⟩,Z1883,(R u114 Z2687 114),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1067 6),Z4165,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z433,(R Z3947 u90 90),Z433,Z433⟩,(R u123 Z1366 123),(R u123 Z2202 123),Z2901⟩,⟨⟨Z633,Z4019,Z633,Z633⟩,Z1522,Z2340,Z3271⟩,⟨⟨(R u114 Z875 114),Z4088,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u114 Z1736 114),Z2485,Z3501⟩⟩,⟨⟨⟨Z188,Z3864,Z188,Z188⟩,Z1105,(R u71 Z1991 71),Z2787⟩,⟨⟨Z490,Z3964,Z490,Z490⟩,Z1389,Z2235,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u70 Z679 70),Z4036,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1550,Z2371,Z3305⟩,⟨⟨Z931,Z4105,Z931,Z931⟩,Z1783,(R Z2619 u59 59),Z3579⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3904,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),Z2028,Z2814⟩,⟨⟨Z552,Z3982,Z552,Z552⟩,(R Z1424 u90 90),Z2263,(R u123 Z3086 123)⟩,⟨⟨(R u71 Z729 71),(R Z4053 u90 90),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1610,Z2392,Z3337⟩,⟨⟨Z981,Z4123,Z981,Z981⟩,Z1849,Z2666,Z3661⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3924,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1202,Z2154,(R Z2854 u127 127)⟩,⟨⟨Z592,Z4000,Z592,Z592⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),Z3220⟩,⟨⟨Z778,Z4071,Z778,Z778⟩,Z1640,Z2456,Z3405⟩,⟨⟨Z1032,Z4143,Z1032,Z1032⟩,Z1892,Z2691,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1041,Z4154,Z1041,Z1041⟩,(R u6 Z1909 6),Z2703⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3933,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1213,(R (R Z2166 u105 105) u122 122),Z2880⟩,⟨⟨Z612,Z4008,Z612,Z612⟩,Z1485,(R (R Z2323 u105 105) u125 125),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z789,(R Z4076 u127 127),Z789,Z789⟩,(R u65 Z1679 65),Z2461,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1077 6),Z1952,Z2757⟩,⟨⟨Z454,Z3953,Z454,Z454⟩,Z1378,Z2224,Z2907⟩,⟨⟨(R u6 Z648 6),Z4024,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1534,Z2358,Z3278⟩,⟨⟨Z902,Z4093,Z902,Z902⟩,Z1751,(R u114 Z2583 114),Z3545⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3881,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1122 7),(R u71 Z2000 71),Z2793⟩,⟨⟨Z504,Z3971,Z504,Z504⟩,Z1394,Z2242,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u7 Z694 7),Z4042,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1565,Z2378,Z3310⟩,⟨⟨Z947,Z4111,Z947,Z947⟩,Z1805,Z2639,Z3614⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3910,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1172,Z2049,Z2821⟩,⟨⟨Z568,Z3989,Z568,Z568⟩,(R (R Z1450 u25 25) u61 61),Z2269,(R Z3104 u122 122)⟩,⟨⟨Z745,(R Z4059 u90 90),Z745,Z745⟩,Z1620,Z2410,Z3373⟩,⟨⟨Z999,Z4129,Z999,Z999⟩,Z1860,(R u114 Z2677 114),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),Z4158,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1924 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3938 u127 127),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1290 u25 25),Z2170,Z2885⟩,⟨⟨Z619,Z4012,Z619,Z619⟩,Z1493,(R (R Z2327 u105 105) u125 125),Z3264⟩,⟨⟨(R u1 Z804 1),Z4080,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u114 Z1722 114),Z2469,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),(R u7 Z1967 7),(R u114 Z2780 114)⟩,⟨⟨(R Z472 u90 90),Z3957,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1382,Z2228,Z2911⟩,⟨⟨(R u70 Z667 70),Z4029,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1539,Z2362,Z3282⟩,⟨⟨Z913,Z4098,Z913,Z913⟩,Z1758,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3564⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3885,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),Z2005,Z2803⟩,⟨⟨Z526,Z3975,Z526,Z526⟩,Z1411,Z2252,(R u58 Z3066 58)⟩,⟨⟨(R u71 Z714 71),Z4046,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1583 u127 127),Z2382,Z3317⟩,⟨⟨Z951,Z4115,Z951,Z951⟩,Z1828,Z2653,Z3619⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3916,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1184,Z2060,Z2835⟩,⟨⟨Z577,Z3993,Z577,Z577⟩,Z1456,Z2275,Z3199⟩,⟨⟨Z752,Z4063,Z752,Z752⟩,Z1628,Z2419,Z3380⟩,⟨⟨Z1003,Z4134,Z1003,Z1003⟩,(R Z1875 u5 5),(R u114 Z2684 114),Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3792,Z35,Z35⟩,⟨Z1057,Z4162,Z1057,Z1057⟩,(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3943,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1346 u25 25) u59 59),(R Z2195 u59 59),Z2892⟩,⟨⟨(R Z628 u69 69),(R Z4016 u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1511,Z2331,Z3268⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4085,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1730,Z2482,Z3491⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,(R u70 Z1100 70),(R u7 Z1978 7),(R u114 Z2784 114)⟩,⟨⟨Z481,Z3961,Z481,Z481⟩,Z1386,Z2232,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z674 70),Z4033,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1544,Z2367,Z3302⟩,⟨⟨Z925,Z4102,Z925,Z925⟩,Z1774,(R (R Z2615 u49 49) u59 59),Z3575⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3901,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z2022,Z2811⟩,⟨⟨Z534,Z3979,Z534,Z534⟩,Z1421,Z2260,(R u123 Z3083 123)⟩,⟨⟨(R u71 Z723 71),(R Z4050 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1587,Z2388,Z3321⟩,⟨⟨Z976,Z4120,Z976,Z976⟩,Z1842,Z2657,Z3654⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3920,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1194,Z2117,Z2844⟩,⟨⟨Z583,Z3997,Z583,Z583⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2297 u41 41) u61 61),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z771,Z4067,Z771,Z771⟩,Z1637,(R Z2434 u127 127),Z3386⟩,⟨⟨Z1019,(R Z4139 u127 127),Z1019,Z1019⟩,Z1886,(R u114 Z2688 114),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3816,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1069 6),(R Z4166 u127 127),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z434,(R Z3948 u90 90),Z434,Z434⟩,(R Z1369 u89 89),Z2203,Z2902⟩,⟨⟨(R u6 Z635 6),Z4020,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1523,Z2341,Z3272⟩,⟨⟨(R u114 Z878 114),(R Z4089 u127 127),(R u114 Z878 114),(R u114 Z878 114)⟩,Z1741,Z2486,Z3505⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,Z1110,(R u71 Z1993 71),Z2788⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,Z1390,Z2236,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z682,Z4037,Z682,Z682⟩,Z1553,Z2372,Z3306⟩,⟨⟨Z933,Z4107,Z933,Z933⟩,Z1794,(R (R Z2620 u49 49) u59 59),Z3591⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3906,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,Z2034,Z2815⟩,⟨⟨Z554,(R Z3983 u90 90),Z554,Z554⟩,(R Z1425 u90 90),Z2264,(R u123 Z3087 123)⟩,⟨⟨(R u71 Z730 71),(R Z4054 u90 90),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1612,Z2394,Z3339⟩,⟨⟨Z989,Z4124,Z989,Z989⟩,Z1850,Z2667,Z3670⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3927,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1204,Z2156,(R Z2856 u127 127)⟩,⟨⟨Z596,Z4003,Z596,Z596⟩,(R (R Z1480 u89 89) u125 125),Z2304,Z3221⟩,⟨⟨Z781,Z4072,Z781,Z781⟩,(R u1 Z1653 1),Z2457,Z3422⟩,⟨⟨Z1034,Z4144,Z1034,Z1034⟩,Z1895,Z2692,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
