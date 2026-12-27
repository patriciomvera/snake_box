import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9150666052579048063144) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3473749) (lf 1351717) (lf 1351717)) (node (lf 35738221977645) (lf 136352327729216) (lf 35738221977645) (lf 35738221977645)) (lf 51132995510293)) (node (node (lf 1695889) (lf 132507057856721) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 3408255) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557105825) (lf 136904298930377)) (node (node (lf 87421443301523) (lf 8389599345) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783085) (lf 14630469639) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 53332690001999)) (node (node (lf 4093878293) (lf 3375401) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023607) (lf 138548666662936) (lf 66524816023607) (lf 66524816023607)) (lf 14832738507) (lf 129757943210180))) (node (node (node (lf 172037) (lf 62129722662957) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 3318163) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557138589) (lf 125358553464916) (lf 106115557138589) (lf 106115557138589)) (lf 52232641470535)) (node (node (lf 1712273) (lf 1666398938913718322) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 12214902838) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 121510733373595)) (node (node (lf 84626873552489231146975240) (lf 3293443) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691405347) (lf 10200743953) (lf 3691405347) (lf 3691405347)) (lf 99135754527523827993837576) (lf 123710025162911)) (node (node (lf 2214846491) (lf 3424565) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974313) (lf 11275321384) (lf 101717107974313) (lf 101717107974313)) (lf 6375989319) (lf 16040927463))) (node (node (node (lf 1122313) (lf 132507057823917) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 3178861) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 126458467762266) (lf 34638576148527) (lf 34638576148527)) (lf 53332287348809)) (node (node (lf 46732801122323) (lf 8389615707) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 15301910628) (lf 15906250925) (lf 15906250925)) (lf 117111478853827) (lf 68725987057749)) (node (node (lf 7969714099905612644488) (lf 3260685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447573) (lf 14362001425) (lf 103916265447573) (lf 103916265447573)) (lf 7969930299079227113608) (lf 123709890961617)) (node (node (lf 12819095703) (lf 3178813) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184553) (lf 105565330604086) (lf 136902151184553) (lf 136902151184553)) (lf 53331750412361) (lf 57731273269289))) (node (node (node (lf 1286289) (lf 16175194287) (lf 1286289) (lf 1286289)) (node (lf 57727112224777) (lf 3408249) (lf 57727112224777) (lf 57727112224777)) (node (lf 864796144299327646) (lf 131956831289446) (lf 864796144299327646) (lf 864796144299327646)) (lf 123709622509781)) (node (node (lf 6641530511650192507012) (lf 139104060407996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 11274616839) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 123709890928845)) (node (node (lf 120407060603027) (lf 3277079) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437233557518980268054) (lf 1032209) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410416439491) (lf 57731139264549)) (node (node (lf 123708011454621) (lf 3375433) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559963) (lf 119859250413626) (lf 105016045559963) (lf 105016045559963)) (lf 5704933443) (lf 132506789404873)))) (node (node (node (node (lf 1204357) (lf 16040960203) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3408215) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810909) (lf 117661166649416) (lf 68723570810909) (lf 68723570810909)) (lf 12544200348022960848916)) (node (node (lf 1433759) (lf 1085498367919587536) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 1105925) (lf 1400875) (lf 1400875)) (lf 869299194305118368) (lf 8265118743802991411352)) (node (node (lf 118208171548823) (lf 8389533761) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607919) (lf 15301640199) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489772093574) (lf 69825364451415)) (node (node (lf 10805813403) (lf 3522857) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542185) (lf 102265856147496) (lf 35737953542185) (lf 35737953542185)) (lf 15906513101) (lf 129757741613220))) (node (node (node (lf 1220741) (lf 13429788193594314162220) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 3375461) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971885) (lf 138552693194836) (lf 139100905971885) (lf 139100905971885)) (lf 12617996333166656897046)) (node (node (lf 3422724115) (lf 1892567) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 12885991488) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 999920078253801626)) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482805) (lf 12080021521) (lf 1482805) (lf 1482805)) (lf 128106595147973) (lf 1008928926440472734)) (node (node (lf 2080595991) (lf 3359031) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719513) (lf 109963242962996) (lf 106115288719513) (lf 106115288719513)) (lf 14027448523) (lf 15503777959))) (node (node (node (lf 79791760605864921497911300) (lf 139104127590573) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 3285391) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705567) (lf 14630764634) (lf 69823216705567) (lf 69823216705567)) (lf 48934106505241)) (node (node (lf 46732801187861) (lf 8255135803) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 16107217008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161560200) (lf 3211535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366442524820) (lf 15033171985) (lf 103366442524820) (lf 103366442524820)) (lf 8560262142083443753096) (lf 1013431976714764496)) (node (node (lf 1318945) (lf 3408193) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433594024) (lf 119858981978166) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085573321) (lf 66527500738633))) (node (node (node (lf 1417373) (lf 16040911023) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 3506553) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738356260913) (lf 136355548954736) (lf 35738356260913) (lf 35738356260913)) (lf 123709622509769)) (node (node (lf 7822230220957885309060) (lf 8523604031) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 12214255623) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 139103322218653)) (node (node (lf 120409073901723) (lf 3522841) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639127) (lf 100065759117336) (lf 12416639127) (lf 12416639127)) (lf 981897982156300482) (lf 59930430971941)) (node (node (lf 8265006124671624773776) (lf 3539273) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 104466222637210) (lf 131953878499386) (lf 104466222637210) (lf 104466222637210)) (lf 5839151123) (lf 128108608430249)))) (node (node (node (node (lf 1335431) (lf 15973843146) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 3539287) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 126457259802696) (lf 106115557187741) (lf 106115557187741)) (lf 120960776315076)) (node (node (lf 1187857) (lf 1085498367650955440) (lf 1187857) (lf 1187857)) (node (lf 11745468587) (lf 1187973) (lf 11745468587) (lf 11745468587)) (lf 1597507) (lf 51133398278171)) (node (node (lf 7895918115861830975622) (lf 8120967233) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 16107044871) (lf 132504104607913) (lf 132504104607913)) (lf 40136939708425) (lf 69825364418639)) (node (node (lf 10805813397) (lf 3260715) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 117659019165736) (lf 66524279119913) (lf 66524279119913)) (lf 8707854109071898132676) (lf 61029808365607))) (node (node (node (lf 73735) (lf 16175177901) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 3506533) (lf 1368103) (lf 1368103)) (node (lf 9298010295745849426076) (lf 125358687682646) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122609976533143)) (node (node (lf 10134659219) (lf 2039929) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 14228168788) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 53332555817045)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834773) (lf 12482723857) (lf 33538661834773) (lf 33538661834773)) (lf 119311039013061) (lf 53332555735073)) (node (node (lf 6375858207) (lf 3506487) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297241) (lf 123157382692916) (lf 136901614297241) (lf 136901614297241)) (lf 13893198023) (lf 66527500755045))) (node (node (node (lf 7379454313395251101828) (lf 62129856897103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6715398561535624495238) (lf 3359091) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405495) (lf 136354475212896) (lf 106115691405495) (lf 106115691405495)) (lf 53332287332377)) (node (node (lf 117108257235091) (lf 8389369917) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 16912523388) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 123709890977997)) (node (node (lf 50031738724379) (lf 3326223) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 15435874321) (lf 1499191) (lf 1499191)) (lf 1486230763086635074) (lf 1013431976446263456)) (node (node (lf 87046200935750735069642768) (lf 3490115) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1531963) (lf 131953610063926) (lf 1531963) (lf 1531963)) (lf 132505178579145) (lf 66528037642281))) (node (node (node (lf 253969) (lf 62129856946225) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 3375485) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691421881) (lf 16644030584) (lf 106115691421881) (lf 106115691421881)) (lf 119311441666201)) (node (node (lf 30238650343447) (lf 8523849825) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 12885426183) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 8265136760400524181660)) (node (node (lf 1286173) (lf 3440925) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 116558433779736) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448837) (lf 13134568226422340206628)) (node (node (lf 6644080675) (lf 3359055) (lf 6644080675) (lf 6644080675)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (lf 51133264076883) (lf 136904835899593)))) (node (node (node (node (lf 1597603) (lf 15973564586) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 3490139) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021045) (lf 13422805064) (lf 139100906021045) (lf 139100906021045)) (lf 120960574849172)) (node (node (lf 663569) (lf 1007667) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 11275378728) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 104576584816600607743361050)) (node (node (lf 13745439023113) (lf 3195139) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 57729259970569) (lf 123710025195735)) (node (node (lf 14832345237) (lf 3244337) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023577) (lf 126455112319016) (lf 66524816023577) (lf 66524816023577)) (lf 7449747535) (lf 13208364209916567371814))) (node (node (node (lf 1122439) (lf 16980484301) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 3424615) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823350956091) (lf 138552827412566) (lf 69823350956091) (lf 69823350956091)) (lf 53332287348821)) (node (node (lf 1220629) (lf 16711884985) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 14630821978) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 51133398294557)) (node (node (lf 101715094446217) (lf 3326217) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608782356) (lf 13422362641) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107668971721) (lf 123710025212065)) (node (node (lf 14966595743) (lf 3359035) (lf 14966595743) (lf 14966595743)) (node (lf 101716973658265) (lf 136351522422836) (lf 101716973658265) (lf 101716973658265)) (lf 16040714439) (lf 62129454243913))) (node (node (node (lf 630789) (lf 13503521126143398363182) (lf 630789) (lf 630789)) (node (lf 8486322024707295297670) (lf 3506547) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372703) (lf 131956697071716) (lf 106115691372703) (lf 106115691372703)) (lf 66526963769417)) (node (node (lf 99516339658901) (lf 16980476124) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 1105937) (lf 7449468971) (lf 7449468971)) (lf 8412670172895966150788) (lf 139103053766869)) (node (node (lf 10404368998033204142098) (lf 3277077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 30239992635415) (lf 16643981329) (lf 30239992635415) (lf 30239992635415)) (lf 13893214411) (lf 6778806307)) (node (node (lf 123705863954585) (lf 3162439) (lf 123705863954585) (lf 123705863954585)) (node (lf 94905178124558541550600218) (lf 105565599039546) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8855378520966094717072) (lf 136904835916005))) (node (node (node (lf 647199) (lf 132507192107185) (lf 647199) (lf 647199)) (node (lf 101716705222793) (lf 3473789) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 123709622493337)) (node (node (lf 47832447049751) (lf 8523817025) (lf 47832447049751) (lf 47832447049751)) (node (lf 26941189365801) (lf 14227767303) (lf 26941189365801) (lf 26941189365801)) (lf 127007486189767) (lf 9298167940976408625308)) (node (node (lf 6241361947) (lf 3178789) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813337) (lf 125354526933016) (lf 31339772813337) (lf 31339772813337)) (lf 7315497029) (lf 130307766132933)) (node (node (lf 11208532131) (lf 3342673) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504349) (lf 123158187999296) (lf 33539064504349) (lf 33539064504349)) (lf 51132995624981) (lf 136905372803241))))) (node (node (node (node (node (lf 548883) (lf 8855486620552901755048) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 3490133) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221977629) (lf 138551351017536) (lf 35738221977629) (lf 35738221977629)) (lf 12544200349672429731908)) (node (node (lf 1302663) (lf 132507057856689) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 3441023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115288670369) (lf 123709622395033)) (node (node (lf 100615582834835) (lf 8389599329) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 14630838362) (lf 132503030849709) (lf 132503030849709)) (lf 7896134315035445444742) (lf 69825498701911)) (node (node (lf 6241361941) (lf 3408169) (lf 6241361941) (lf 6241361941)) (node (lf 31339772715033) (lf 10201579544) (lf 31339772715033) (lf 31339772715033)) (lf 15906480331) (lf 129757943210148))) (node (node (node (lf 303109) (lf 68726792429645) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 3342687) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472885) (lf 126458065109076) (lf 139101174472885) (lf 139101174472885)) (lf 47834326425623)) (node (node (lf 1204243) (lf 2040039) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 12482723845) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 122610245001371)) (node (node (lf 84628054144109948558278664) (lf 3326211) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3691405331) (lf 10201735192) (lf 3691405331) (lf 3691405331)) (lf 99135754527527676485877768) (lf 122610245099727)) (node (node (lf 2214846487) (lf 3473717) (lf 2214846487) (lf 2214846487)) (node (lf 101717107974297) (lf 100067638165556) (lf 101717107974297) (lf 101717107974297)) (lf 7449731143) (lf 15638257863))) (node (node (node (lf 40134926082057) (lf 139104396091597) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 3309933) (lf 96218610196643) (lf 96218610196643)) (node (lf 34638576148511) (lf 131956025983066) (lf 34638576148511) (lf 34638576148511)) (lf 66526963769431)) (node (node (lf 29139004497941) (lf 8389615675) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 15435874309) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 53332555767837)) (node (node (lf 7969822190145161576596) (lf 3293453) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973625493) (lf 14362484822) (lf 101716973625493) (lf 101716973625493)) (lf 8560226109437932765320) (lf 123709890961569)) (node (node (lf 14966579351) (lf 3277117) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184537) (lf 109963377180726) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192777) (lf 66528037642341))) (node (node (node (lf 1417361) (lf 132507192058063) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 3424633) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 864796144030826654) (lf 136354877866086) (lf 864796144030826654) (lf 864796144030826654)) (lf 119311441764553)) (node (node (lf 7822122132367603810436) (lf 139104060407996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 11275395112) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 139103322218709)) (node (node (lf 120409073885339) (lf 3375385) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835849238) (lf 1187966) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198019) (lf 59930162520133)) (node (node (lf 123708011454617) (lf 3408201) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399583387) (lf 123157785346106) (lf 103916399583387) (lf 103916399583387)) (lf 5704933395) (lf 132506789404841)))) (node (node (node (node (lf 1335429) (lf 16040960171) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 3424599) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899919622172) (lf 119860189937736) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 12544200349672429617172)) (node (node (lf 1695903) (lf 1085498367919587504) (lf 1695903) (lf 1695903)) (node (lf 1342097980676988962) (lf 1089543) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 869299194305052832) (lf 9150562459341049888920)) (node (node (lf 118209782161559) (lf 8389402689) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766697) (lf 15301927012) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489704943750) (lf 52232909938719)) (node (node (lf 10537361557) (lf 3162411) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542169) (lf 105564391079976) (lf 35737953542169) (lf 35737953542169)) (lf 14832738501) (lf 1892455))) (node (node (node (lf 1351813) (lf 16175177957) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 3391845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971869) (lf 14228111444) (lf 139100905971869) (lf 139100905971869)) (lf 12617969311018801217558)) (node (node (lf 1812127763) (lf 1892535) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 13422362629) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 120960977551514)) (node (node (lf 84628054252200188107194376) (lf 3482023) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538930286643) (lf 12080783412) (lf 33538930286643) (lf 33538930286643)) (lf 128107132035271) (lf 1004422578034032798)) (node (node (lf 6375596059) (lf 3408183) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184567) (lf 116560312827956) (lf 136902151184567) (lf 136902151184567)) (lf 14027448519) (lf 1071984270166769830))) (node (node (node (lf 110512261243017) (lf 9298240007367613317292) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 3309935) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672815) (lf 125359358771296) (lf 69823216672815) (lf 69823216672815)) (lf 66526426882073)) (node (node (lf 83417800140907063963435012) (lf 2072701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 16643981317) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 105181121531399715726917660)) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 101167217803412) (lf 15033573472) (lf 101167217803412) (lf 101167217803412)) (lf 1663051) (lf 8302034753247350751392)) (node (node (lf 35736342732825) (lf 3547567) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150449853405433594008) (lf 123157516910646) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 132505178595529) (lf 66527500738601))) (node (node (node (lf 1679517) (lf 1080995317645164718) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 3539321) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356260897) (lf 138554572243056) (lf 35738356260897) (lf 35738356260897)) (lf 136904298930391)) (node (node (lf 1237015) (lf 14093884496544365527102) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 12214919222) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 139103053717709)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 102264782405656) (lf 105015642742935) (lf 105015642742935)) (lf 1679437) (lf 57731139018789)) (node (node (lf 8265006124671624741008) (lf 3162443) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844155546) (lf 136351925076026) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107586627) (lf 136905372803301)))) (node (node (node (node (lf 1597575) (lf 15973843114) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3359067) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472891) (lf 131954818023496) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573102740)) (node (node (lf 139273) (lf 1085497268139327664) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 10200743941) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 52232909905947)) (node (node (lf 7896026205551489900678) (lf 7584096321) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7084346957107568115856) (lf 16107233392) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 48933166964745) (lf 69825364418591)) (node (node (lf 12684894365) (lf 3309867) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 119858042454056) (lf 66524279119897) (lf 66524279119897)) (lf 1695823) (lf 56631493189671))) (node (node (node (lf 188423) (lf 16980484325) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 3539301) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298023808193998979228) (lf 126458199326806) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14430036119)) (node (node (lf 10403094675) (lf 1693419987324829752) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 14362001413) (lf 7315365933) (lf 7315365933)) (lf 46734412161093) (lf 68725987057755)) (node (node (lf 101715094462601) (lf 3178761) (lf 101715094462601) (lf 101715094462601)) (node (lf 29140480991253) (lf 12483436602) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035269) (lf 106389051217826615441096736)) (node (node (lf 10805829787) (lf 3522871) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703145) (lf 125356405981236) (lf 106115288703145) (lf 106115288703145)) (lf 14966972619) (lf 57731273498697))) (node (node (node (lf 237585) (lf 62129856897071) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 3391859) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405487) (lf 138553498501216) (lf 106115691405487) (lf 106115691405487)) (lf 66526426865737)) (node (node (lf 99516339626131) (lf 68726792364093) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 1032197) (lf 7449485359) (lf 7449485359)) (lf 7822338331541218279556) (lf 139103322218715)) (node (node (lf 50031738740763) (lf 3178773) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772796951) (lf 15436226662) (lf 31339772796951) (lf 31339772796951)) (lf 1486237360290627659) (lf 1013430876934635680)) (node (node (lf 87046201075363972919820304) (lf 3178821) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 94902964506261946789871642) (lf 136351656640566) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 132506252353741) (lf 62129453998121))) (node (node (node (lf 385041) (lf 7584211025) (lf 385041) (lf 385041)) (node (lf 128104447402121) (lf 3391869) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421873) (lf 16912466044) (lf 106115691421873) (lf 106115691421873)) (lf 136903762043033)) (node (node (lf 47830836387863) (lf 8523849793) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 12886007872) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 9298167940976811344028)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 117657945423896) (lf 1515577) (lf 1515577)) (lf 6241787981) (lf 13134550210374361710628)) (node (node (lf 2886000675) (lf 3178833) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026805) (lf 116561118134336) (lf 35738222026805) (lf 35738222026805)) (lf 48933972369477) (lf 136904835899561)))) (node (node (node (node (lf 873787397950718084) (lf 1941613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 3277149) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021037) (lf 117661971955796) (lf 139100906021037) (lf 139100906021037)) (lf 990910679573102740)) (node (node (lf 1187977) (lf 811091) (lf 1187977) (lf 1187977)) (node (lf 11745452195) (lf 12080021509) (lf 11745452195) (lf 11745452195)) (lf 5033746499) (lf 104576584825607806998102042)) (node (node (lf 31337759301653) (lf 3219847) (lf 31337759301653) (lf 31337759301653)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 99135754527527676485877828) (lf 123710025195727)) (node (node (lf 14832607389) (lf 3309873) (lf 14832607389) (lf 14832607389)) (node (lf 66524279021593) (lf 131952670539816) (lf 66524279021593) (lf 66524279021593)) (lf 5302214727) (lf 13208337187768711561254))) (node (node (node (lf 1237127) (lf 16980484269) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 3457383) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356211759) (lf 14362329174) (lf 35738356211759) (lf 35738356211759)) (lf 48934106603593)) (node (node (lf 29138736029715) (lf 136904835801273) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 15033171973) (lf 15906218155) (lf 15906218155)) (lf 97926090784102505085681668) (lf 68725718605901)) (node (node (lf 119309428007061) (lf 3178765) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363446580124630417428) (lf 13422960712) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 119311039013001) (lf 123710025179345)) (node (node (lf 10671579287) (lf 3391803) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280873) (lf 138550545711156) (lf 136901614280873) (lf 136901614280873)) (lf 16040845519) (lf 62129454243881))) (node (node (node (lf 368669) (lf 13503584177088541343790) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 3539315) (lf 1384489) (lf 1384489)) (node (lf 105015911309487) (lf 136354743648356) (lf 105015911309487) (lf 105015911309487)) (lf 53332287234073)) (node (node (lf 117108525703317) (lf 16980476092) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 1187975) (lf 4228243495) (lf 4228243495)) (lf 8412670172896167501956) (lf 121510733455517)) (node (node (lf 102815008792731) (lf 3162391) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 16644186232) (lf 34638307581975) (lf 34638307581975)) (lf 120410282221763) (lf 6913024067)) (node (node (lf 123708011454623) (lf 3211591) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178115550791936065562) (lf 109963645616186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8855446076609906966672) (lf 128108608659657))) (node (node (node (lf 9961593105864873607174) (lf 132507192074449) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289417) (lf 3506557) (lf 128104984289417) (lf 128104984289417)) (lf 106115691323553) (lf 136903762026697)) (node (node (lf 84022336846697872777953286) (lf 8523751521) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416605737) (lf 14228185172) (lf 35737416605737) (lf 35737416605737)) (lf 127008023060679) (lf 1826911)) (node (node (lf 2214830101) (lf 3227941) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136309) (lf 126454038577176) (lf 66524279136309) (lf 66524279136309)) (lf 7315628109) (lf 130307766132901)) (node (node (lf 11476967587) (lf 3375445) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 125357211287616) (lf 68723570860085) (lf 68723570860085)) (lf 46734814781461) (lf 132506789159081))))) (node (node (node (node (node (lf 548899) (lf 9150634525732254580904) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 3539285) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311925) (lf 12885934144) (lf 68723839311925) (lf 68723839311925)) (lf 12544200349672429731860)) (node (node (lf 1433735) (lf 132507057660081) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 3473791) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 136904298930329)) (node (node (lf 118207768879251) (lf 8389599297) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 15033171975) (lf 106114751783081) (lf 106114751783081)) (lf 8486430125394151096454) (lf 53332690001951)) (node (node (lf 6241624093) (lf 3457321) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136297) (lf 98967321215016) (lf 66524279136297) (lf 66524279136297)) (lf 14027432133) (lf 1062977070777794724))) (node (node (node (lf 565253) (lf 68726792429613) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 3440993) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472877) (lf 131955623329876) (lf 139101174472877) (lf 139101174472877)) (lf 52232641372183)) (node (node (lf 1543675923) (lf 2040023) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 12483338298) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 122060556427466)) (node (node (lf 84628054252200188107210772) (lf 3350935) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959840803) (lf 11274616849) (lf 3959840803) (lf 3959840803)) (lf 99135754527527676485861384) (lf 122610245099679)) (node (node (lf 4228128799) (lf 3506485) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297269) (lf 102266661453876) (lf 136901614297269) (lf 136901614297269)) (lf 7449862223) (lf 16040911015))) (node (node (node (lf 79790579942186610048679940) (lf 139104396091565) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 3342701) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216705591) (lf 136354072559706) (lf 69823216705591) (lf 69823216705591)) (lf 53332287348761)) (node (node (lf 46731190542357) (lf 8523833435) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 15436128358) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 68725718556749)) (node (node (lf 7969822186296669536392) (lf 3326221) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996881045) (lf 14630469649) (lf 103915996881045) (lf 103915996881045)) (lf 8560262138234951729288) (lf 123709890896033)) (node (node (lf 14966841503) (lf 3277119) (lf 14966841503) (lf 14966841503)) (node (lf 136901614182553) (lf 116560447045686) (lf 136901614182553) (lf 136901614182553)) (lf 101553901350691461298487312) (lf 62129454227529))) (node (node (node (lf 1679505) (lf 132507192058031) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 3449251) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 860289795624386718) (lf 138553901154406) (lf 860289795624386718) (lf 860289795624386718)) (lf 136903762043093)) (node (node (lf 7822230218758660702340) (lf 8523735135) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 12080021511) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 123709890928797)) (node (node (lf 102815008776339) (lf 3408153) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579116744491030) (lf 92369177608216) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14698537163) (lf 59930162520101)) (node (node (lf 7084274890716363292816) (lf 3457353) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (lf 6107619411) (lf 136904835915977)))) (node (node (node (node (lf 1597573) (lf 15906463915) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 3473751) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187765) (lf 123158724870216) (lf 106115557187765) (lf 106115557187765)) (lf 119311307415701)) (node (node (lf 1695919) (lf 8892402629997261095088) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 1187845) (lf 96218878664867) (lf 96218878664867)) (lf 869299194036617376) (lf 9150593986187843141784)) (node (node (lf 100615985488019) (lf 8121098337) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833321) (lf 15435874311) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 69825364451407)) (node (node (lf 12684861595) (lf 3195179) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023605) (lf 109962437656616) (lf 66524816023605) (lf 66524816023605)) (lf 15906480325) (lf 61029942616103))) (node (node (node (lf 1613957) (lf 16980517101) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 3424613) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7084401006900703232156) (lf 119861129461846) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12617996333166656798742)) (node (node (lf 3422740499) (lf 1761463) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 13422862408) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 122060489179290)) (node (node (lf 88520954929301) (lf 3514795) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638579237) (lf 12214255633) (lf 31339638579237) (lf 31339638579237)) (lf 119310502125705) (lf 1843297)) (node (node (lf 4228112407) (lf 3424567) (lf 4228112407) (lf 4228112407)) (node (lf 101717107875993) (lf 117659824472116) (lf 101717107875993) (lf 101717107875993)) (lf 14966989007) (lf 1908841))) (node (node (node (lf 6198790635083801870468) (lf 1957999) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 3342703) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672799) (lf 126458870415456) (lf 69823216672799) (lf 69823216672799)) (lf 53332287332425)) (node (node (lf 83418980732527781374738436) (lf 8389501021) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 16644087928) (lf 3288719403) (lf 3288719403)) (lf 125907840344261) (lf 105181121531399715324264476)) (node (node (lf 32437673631771) (lf 3260687) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366241058964) (lf 15301640209) (lf 103366241058964) (lf 103366241058964)) (lf 50032947060803) (lf 1013431976714764448)) (node (node (lf 53330676293657) (lf 3359043) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150418326558640242840) (lf 125356540198966) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132506252353743) (lf 57731139051561))) (node (node (node (lf 1679533) (lf 1974385) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3187075) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356162593) (lf 16107159664) (lf 35738356162593) (lf 35738356162593)) (lf 123709622509721)) (node (node (lf 30238247673875) (lf 8523849849) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 12482723847) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 139103053717661)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292311) (lf 105563317338136) (lf 12819292311) (lf 12819292311)) (lf 5167996997) (lf 59930162274341)) (node (node (lf 2617548835) (lf 3244363) (lf 2617548835) (lf 2617548835)) (node (lf 103366643761306) (lf 138550948364346) (lf 103366643761306) (lf 103366643761306)) (lf 6107586579) (lf 132506789388489)))) (node (node (node (node (lf 1335443) (lf 130857723052202) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 3391835) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665325) (lf 136352864600136) (lf 103916399665325) (lf 103916399665325)) (lf 120960776315028)) (node (node (lf 270353) (lf 1007715) (lf 270353) (lf 270353)) (node (lf 11611234467) (lf 10201636888) (lf 11611234467) (lf 11611234467)) (lf 5033730115) (lf 104576584825608357357961290)) (node (node (lf 7896026205551422750854) (lf 3162371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855234388183685070992) (lf 16643981319) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 57729259986953) (lf 105784551419033653416149022)) (node (node (lf 14832378013) (lf 3178801) (lf 14832378013) (lf 14832378013)) (node (lf 35737953443865) (lf 123156577386536) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 61029808136231))) (node (node (node (lf 319495) (lf 15906676941) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3359079) (lf 56627600613411) (lf 56627600613411)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (lf 999917878962077846)) (node (node (lf 10403111059) (lf 16712016089) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 14362386518) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 51133398294605)) (node (node (lf 101715631349909) (lf 3211529) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638464533) (lf 12885426193) (lf 31339638464533) (lf 31339638464533)) (lf 114912455598217) (lf 123710025212121)) (node (node (lf 10805829783) (lf 3178809) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703129) (lf 126455917625396) (lf 106115288703129) (lf 106115288703129)) (lf 16040714443) (lf 57731273498665))) (node (node (node (lf 368657) (lf 69826438291535) (lf 368657) (lf 368657)) (node (lf 8486322021408760414342) (lf 3424627) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405471) (lf 15033417824) (lf 106115691405471) (lf 106115691405471)) (lf 48933972287513)) (node (node (lf 117108525670547) (lf 14020088513050138345532) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 1089662) (lf 3154468903) (lf 3154468903)) (lf 8412634141899923931268) (lf 123709890977949)) (node (node (lf 50031738707987) (lf 3195157) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 16107044881) (lf 31339772698647) (lf 31339772698647)) (lf 113813212455107) (lf 6913040483)) (node (node (lf 106113677910173) (lf 3195205) (lf 106113677910173) (lf 106113677910173)) (node (lf 94905178124558541550665770) (lf 138550679928886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506252353737) (lf 66527500509225))) (node (node (node (lf 647185) (lf 132507192107241) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 3416479) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421857) (lf 123709622493385)) (node (node (lf 47832447000599) (lf 8523817073) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 13422362631) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 9298167940976811278492)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 35737953558581) (lf 119856968712216) (lf 35737953558581) (lf 35737953558581)) (lf 7315529805) (lf 13134568224772871192612)) (node (node (lf 3422871587) (lf 3211601) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311931) (lf 117660629778496) (lf 68723839311931) (lf 68723839311931)) (lf 48933972369429) (lf 128108474212521)))) (node (node (node (node (lf 1089541) (lf 68727060930661) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 3342685) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021021) (lf 119860995244116) (lf 139100906021021) (lf 139100906021021)) (lf 1761367)) (node (node (lf 1319057) (lf 811059) (lf 1319057) (lf 1319057)) (node (lf 12550791339) (lf 12080685108) (lf 12550791339) (lf 12550791339)) (lf 6644392003) (lf 122610379350219)) (node (node (lf 31337759301641) (lf 3227907) (lf 31337759301641) (lf 31337759301641)) (node (lf 3557187603) (lf 1032199) (lf 3557187603) (lf 3557187603)) (lf 99135164195684672269221896) (lf 123710025195679)) (node (node (lf 8117414157133615939732) (lf 3375413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 94300641436780481776779288) (lf 136350717116456) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 6375989323) (lf 13208364209916567142438))) (node (node (node (lf 1368199) (lf 139104396091621) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 3506535) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356211743) (lf 123159932829786) (lf 35738356211743) (lf 35738356211743)) (lf 66526426882133)) (node (node (lf 46730922074131) (lf 136904768684216) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 15033475168) (lf 11879686309) (lf 11879686309)) (lf 97926681079912863791333380) (lf 68725718605853)) (node (node (lf 101715631349897) (lf 3195149) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464594523139899412) (lf 14227767313) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128107132035209) (lf 123710025179297)) (node (node (lf 12819095707) (lf 3440955) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280857) (lf 12080627764) (lf 136901614280857) (lf 136901614280857)) (lf 8781650092566125297862) (lf 66527500755017))) (node (node (node (lf 630829) (lf 16175194343) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 3252619) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015911309471) (lf 138553766936676) (lf 105015911309471) (lf 105015911309471)) (lf 66526963769369)) (node (node (lf 117110136316053) (lf 16980345020) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 10200743943) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 139103053766861)) (node (node (lf 120407194837147) (lf 3211543) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835947558) (lf 16912449553) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13758980291) (lf 6913024035)) (node (node (lf 106113677893785) (lf 3227975) (lf 106113677893785) (lf 106113677893785)) (node (lf 94905178124557991190806554) (lf 116560715481146) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5839167571) (lf 128108608659625))) (node (node (node (lf 1302673) (lf 132507192074417) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171377) (lf 119311307448473)) (node (node (lf 84023517438318590189256710) (lf 8523751489) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446953) (lf 14362001415) (lf 62126769446953) (lf 62126769446953)) (lf 118211393151171) (lf 53332690034775)) (node (node (lf 4093911069) (lf 3309861) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558569) (lf 131951596797976) (lf 35737953558569) (lf 35737953558569)) (lf 14027432139) (lf 128108474179749)) (node (node (lf 11476983971) (lf 3391829) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860077) (lf 126456722931776) (lf 68723570860077) (lf 68723570860077)) (lf 51133264076821) (lf 136904835670185))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9150666052578913616040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3359063) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810925) (lf 116561655005256) (lf 68723570810925) (lf 68723570810925)) (lf 12544182333624451366932)) (node (node (lf 1695879) (lf 132506789224625) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 3506559) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305118384) (lf 136903761928345)) (node (node (lf 100615985504407) (lf 8389533793) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849705) (lf 15033491552) (lf 132503030849705) (lf 132503030849705)) (lf 8486466154191170060422) (lf 52232909938767)) (node (node (lf 85837127663781805736280084) (lf 3506473) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136281) (lf 100066832859176) (lf 66524279136281) (lf 66524279136281)) (lf 14832771277) (lf 127558718357668))) (node (node (node (lf 1122437) (lf 13429734148748914294828) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 3514795) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472861) (lf 136353669906516) (lf 139101174472861) (lf 139101174472861)) (lf 12617996333166656897094)) (node (node (lf 1812111379) (lf 2039991) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 12885426181) (lf 7315234859) (lf 7315234859)) (lf 111063963566275) (lf 122060556427418)) (node (node (lf 84628054252196339615170568) (lf 3416479) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959840787) (lf 11275477032) (lf 3959840787) (lf 3959840787)) (lf 114912455614661) (lf 1008928926708908190)) (node (node (lf 6375612447) (lf 3522869) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719529) (lf 105565196386356) (lf 106115288719529) (lf 106115288719529)) (lf 100949364644900102929465414) (lf 131407143297191))) (node (node (node (lf 79791760533807327459983364) (lf 139104127590605) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 3211631) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705583) (lf 138553095848026) (lf 69823216705583) (lf 69823216705583)) (lf 66526426882121)) (node (node (lf 46732801155093) (lf 8523833403) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 16107044869) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 68725718556701)) (node (node (lf 7969822190145161576584) (lf 3162383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442524836) (lf 14630920282) (lf 103366442524836) (lf 103366442524836)) (lf 8560262142083443769480) (lf 123709622460577)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7084382990303170461848) (lf 117659958689846) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 114912858317001) (lf 62129454227497))) (node (node (node (lf 1679493) (lf 16040911055) (lf 1679493) (lf 1679493)) (node (lf 89464347790445215167578120) (lf 3473785) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1581121) (lf 15436071014) (lf 1581121) (lf 1581121)) (lf 119311441764505)) (node (node (lf 7822230220957683957892) (lf 8523735103) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 12080701492) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 139103322218701)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819308727) (lf 98966247473176) (lf 12819308727) (lf 12819308727)) (lf 14698504387) (lf 55531981545509)) (node (node (lf 8264866511433774596240) (lf 3490121) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 104466222637226) (lf 126456320278586) (lf 104466222637226) (lf 104466222637226)) (lf 5839151171) (lf 136904835915945)))) (node (node (node (node (lf 1204359) (lf 16040681643) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 3490135) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187757) (lf 125357748158536) (lf 106115557187757) (lf 106115557187757)) (lf 121510330671253)) (node (node (lf 927837191354318982) (lf 1085498367919390896) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 1089553) (lf 102816082665643) (lf 102816082665643)) (lf 869298094524989600) (lf 1794139)) (node (node (lf 6715326495144419672198) (lf 8121098305) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 15436144742) (lf 132504104607917) (lf 132504104607917)) (lf 48933166964805) (lf 69825364451359)) (node (node (lf 14832345243) (lf 3244331) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 116559507521576) (lf 31339638497305) (lf 31339638497305)) (lf 15906611405) (lf 57731273252903))) (node (node (node (lf 1105927) (lf 16175177933) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 3457381) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401632412) (lf 123159664394326) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12617996332616565440534)) (node (node (lf 5570256915) (lf 136354878636214) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 14227767301) (lf 4094009381) (lf 4094009381)) (lf 55530505150531) (lf 1810525)) (node (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638579221) (lf 12215001142) (lf 31339638579221) (lf 31339638579221)) (lf 128106595147913) (lf 53332690051153)) (node (node (lf 6375596055) (lf 3473719) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297257) (lf 119858847760436) (lf 136901614297257) (lf 136901614297257)) (lf 16040730831) (lf 62129454243941))) (node (node (node (lf 7379382255801213173892) (lf 69826572574823) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 3482023) (lf 127005338427555) (lf 127005338427555)) (node (lf 96114251527134608856825886) (lf 131956428636256) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 66526963769429)) (node (node (lf 99516071190675) (lf 8389500989) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 16912449541) (lf 3288719399) (lf 3288719399)) (lf 125908377215173) (lf 123709890978005)) (node (node (lf 32437539397651) (lf 3293455) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163456660) (lf 15302008932) (lf 846777897163456660) (lf 846777897163456660)) (lf 50033081278531) (lf 1013431976714698912)) (node (node (lf 87045020344130017658339344) (lf 3457347) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9150449853405433495704) (lf 126456051843126) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 123709085556937) (lf 66528037642313))) (node (node (node (lf 918828892453732484) (lf 62129856946257) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 3219847) (lf 97318121824421) (lf 97318121824421)) (node (lf 96716463925156082222497824) (lf 138555109113976) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 136903762043081)) (node (node (lf 47830433718291) (lf 8523849841) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 12483354682) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 9298167940976811344076)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282290327) (lf 109961363914776) (lf 12282290327) (lf 12282290327)) (lf 7315497035) (lf 13134568226422340206660)) (node (node (lf 2885984291) (lf 3342667) (lf 2885984291) (lf 2885984291)) (node (lf 104466155389082) (lf 12483280954) (lf 104466155389082) (lf 104466155389082)) (lf 1744981) (lf 132506789388457)))) (node (node (node (node (lf 1597587) (lf 15839346858) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 3440987) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665309) (lf 138551887888456) (lf 103916399665309) (lf 103916399665309)) (lf 118761551593620)) (node (node (lf 401425) (lf 1007699) (lf 401425) (lf 401425)) (node (lf 12550774955) (lf 11274616837) (lf 12550774955) (lf 12550774955)) (lf 5570601027) (lf 104576584825608357357961242)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 16644104312) (lf 3691421747) (lf 3691421747)) (lf 48933166948361) (lf 105785658228184424664121374)) (node (node (lf 12684861589) (lf 3211569) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023593) (lf 125355600674856) (lf 66524816023593) (lf 66524816023593)) (lf 5436465223) (lf 13208364209916567371846))) (node (node (node (lf 581639) (lf 15906676909) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 3408231) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244535) (lf 136353804124246) (lf 35738356244535) (lf 35738356244535)) (lf 1777753)) (node (node (lf 84672462880915) (lf 16712016057) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 14630469637) (lf 11611234469) (lf 11611234469)) (lf 55531042054213) (lf 68725718605909)) (node (node (lf 119307817394325) (lf 3227913) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608782372) (lf 12886089792) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128107668906181) (lf 123710025212113)) (node (node (lf 12819112095) (lf 3211577) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 131953475846196) (lf 136902151184565) (lf 136902151184565)) (lf 14966972615) (lf 66528037642343))) (node (node (node (lf 630801) (lf 69826438291503) (lf 630801) (lf 630801)) (node (lf 8486322024707362447494) (lf 3473779) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115691372719) (lf 126459138850916) (lf 106115691372719) (lf 106115691372719)) (lf 66526426865689)) (node (node (lf 117110136283283) (lf 139104127525053) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 1187847) (lf 4228243499) (lf 4228243499)) (lf 8412670170696942895236) (lf 121510733455565)) (node (node (lf 10404224882845128286226) (lf 3227925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307680279) (lf 16107315312) (lf 34638307680279) (lf 34638307680279)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 106113677910169) (lf 3342661) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665754) (lf 12214845494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8265082710607389065360) (lf 132506789404901))) (node (node (node (lf 385055) (lf 132507192107217) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 3441021) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 136904298930389)) (node (node (lf 47832446984211) (lf 8523817057) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 13422878792) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 9298154428528259072156)) (node (node (lf 4093878299) (lf 3244321) (lf 4093878299) (lf 4093878299)) (node (lf 31339772813353) (lf 123155503644696) (lf 31339772813353) (lf 31339772813353)) (lf 6241755205) (lf 13134568226422339960868)) (node (node (lf 6644129827) (lf 3244369) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504365) (lf 119859653066816) (lf 33539064504365) (lf 33539064504365)) (lf 51132995625029) (lf 136905372803273)))) (node (node (node (node (lf 73733) (lf 62129722662989) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 3277151) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557138605) (lf 123159530176596) (lf 106115557138605) (lf 106115557138605)) (lf 48934106488855)) (node (node (lf 1450129) (lf 679987) (lf 1450129) (lf 1450129)) (node (lf 12550758563) (lf 12214255621) (lf 12550758563) (lf 12550758563)) (lf 97322144410151951708749891) (lf 122610379350171)) (node (node (lf 48929945346057) (lf 3260675) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959873587) (lf 1106046) (lf 3959873587) (lf 3959873587)) (lf 99135754491495030974873608) (lf 123710025162959)) (node (node (lf 1302559) (lf 3391797) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 138549740404776) (lf 106115288719541) (lf 106115288719541)) (lf 7449731147) (lf 13208364209366475784230))) (node (node (node (lf 1630343) (lf 132507057823949) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 3539303) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956087) (lf 125358956118106) (lf 69823350956087) (lf 69823350956087)) (lf 48934106603545)) (node (node (lf 29139004465171) (lf 8523849851) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 15301640197) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 53332555767885)) (node (node (lf 6789122479188201341064) (lf 3244301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608667668) (lf 14228267092) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262142083443769540) (lf 123710025113761)) (node (node (lf 14966579355) (lf 3522875) (lf 14966579355) (lf 14966579355)) (node (lf 106115288604825) (lf 102266795671606) (lf 106115288604825) (lf 106115288604825)) (lf 1712209) (lf 66527500754985))) (node (node (node (lf 9887797121271134814212) (lf 16175194319) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174537) (lf 3375481) (lf 31338833174537) (lf 31338833174537)) (node (lf 864796144299327662) (lf 15301853284) (lf 864796144299327662) (lf 864796144299327662)) (lf 66526426767385)) (node (node (lf 117110136348821) (lf 139104060407996) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 10201653272) (lf 7449600047) (lf 7449600047)) (lf 47833655337027) (lf 139103053766813)) (node (node (lf 102814874558611) (lf 3227927) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835947542) (lf 16912621692) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14698520779) (lf 1876069)) (node (node (lf 123705863938201) (lf 3342663) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559979) (lf 117660227125306) (lf 105016045559979) (lf 105016045559979)) (lf 6107603027) (lf 136905372803303))) (node (node (node (lf 1433745) (lf 132507191877809) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 3383707) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171361) (lf 136903762026649)) (node (node (lf 84023517546408279781031942) (lf 8523620417) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91882494649641645491191824) (lf 14362402902) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127007486173379) (lf 69825498701915)) (node (node (lf 6241394717) (lf 3227943) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558553) (lf 136349643374616) (lf 35737953558553) (lf 35737953558553)) (lf 13758980293) (lf 130307497435301)) (node (node (lf 93469629776035) (lf 3424597) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570860061) (lf 131954281152576) (lf 68723570860061) (lf 68723570860061)) (lf 48933972254741) (lf 9150666052579048063176))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x36963718d47905a236268eca8d003a347437386e900de34be422842911b53476546801d11ba236421584291b492a5e273879692a32acc6978d1d1b322b2c1c98d0d0046008400f83170676267c493896514c204ac45981c90f5a22a45618ad312a21ec43de87b711f223dc54b8abf15562b1c5538abb0622351a6dfc2250fde36f641587829a5f2acc6978d1c9b6f183c1a64d2f9a1a36645658a9b1a5e2a9c1c38ab3151a008400f801d11522b0c56989511b6e2a5c09583b3039236f4567842311b6237424783490b1e0c2c0cc806e9b7b36644768aca9b770ecc6ac4db98766354a6dbc0250042259449389fd11ea23b447b8ac7159e2aec2118db7155e182c35788dc9b6f2a3400e86610dc6185447180df1b353696421806e9aaf10341a349518476355a492c07b124a25426cccd991b4936d61fd83d699cf2a340128023003a339c46d88dd031e206c2c7806f0eea212455f4db389421412690c317067534366868d209b6310644704d8782d60fba690cab31a42361c5534daf882623726d6c83f00dd262621188dc925f24bc4c44dab933a0cea6d4ca290ee5369e69f8cf29b4b22945594d25804a008c6924da3899e1e026d0c8431125367e41f88929b3b11441f44d9b90863602647cc8f1341366607a88a7153d365e64789fe9b2b1d543cb4d9389ce36463aa879a9a1b03d454f864b1a19363e177808e9b1b27042054d8b94ea267a6c4c7bd1165361e5698637151a00744528acb0cae197432f8aaf15762aac47688f5159e2b1c37185d50ea6184446e81e1099635226c2c5d50ff60c444484d8393c628ae53a8a2a9b0321140374d7f993e26026beca691af7289c4b34d798dc235de26586109a4334845594a639252298a4b5ca6d12d5348656988f91a4135d640e87af19e135ce20c83e89ae300940108d6c99cf2a3400e8ce69adf13440374d6d8bba181a6b5c9a304d2261649589849ad322844ce8a7f14a1359e39185650d59359626286109ac721240374d61925e28126afc6eb11b129ce53a8a729abb327c4ce4d5b924e28da6acc3110919355e3df8023003e344e68982689aab106446d4d538622123a6a8c5670d59353e36786a6934f24bc4d34d4d87820c441424d4b907a224a6a4c42500dd351e5468a89003a19a42ea88910ea21d4c449871f0e4220fc420808f00de0bcc0cd848a9a8b181c6a1c92d140535063b98d3f8c0e34f65178a4f140134ee19d8d39940634de51389a49a6b278c699ca7513f934c666689a29a5f23e45694d2d94fe29f2695ccf714bd34a667088b29a4f13943cb4d258eaa1dca691c9e5149e299a673c8dd07da236c374858f19cd25fe52e897e9a43229456549b9926226e268fc93114be22ca68ec8ad153d346e18c8d198046008419d4d139a26261268bc92d13cd34564f28d139256344653388b29a1f20cc46d4d0d914e2b2a685c4eb0c4e16943cb4d0991d6282c683ca651505277652e89dc9a0b179438384eb0c4d340e1cf8cfe9a031abc34a4cdf99be267a67fc423091d33f621188da932329244c84cfb86320fec19b4cf9862e0ddc11d833b0f36267467bca7f146933d62c5806e99e712dc3b94cf18eaa1dc2671c58119c533be3c387830b1a21040374ced8f0e1e0c2c684d299d70a7c40c4ce990ba2062673c2bb00dd339653f898099c7160c46c4ce19456337e53a8a6099bb03e407b8c9499b72ddc0638bb099b30d743cc8cd7935e33565278a3a995b02e4302494999a6314c4a48cad101a0a5c5a58abd19aa1074037858111b133566698c53129232b440688da99a722fc62a4cd187d207143534ccf82d61a9a666c92b145d332e07a835e9993225c25b863b0c05331e1b98cc584760d72661cb770d0e3032660c6290c0a32ee65d8a06995b252414e829716962c1c55e8cad18aa22fc4628c53187a05a40b1808f193601bc40886dd0b761a9265fc58f102132de64d88da995b252414b8cad16962af43558c55117e314c65b86df00dd32f6493899f067132ee49889fa99731e243c087f304513286003820f194132de36e86aa99671b74037494992923152657c41d193525266578b4b157a22fc6298cb307da22fc629841d129132ce40b8c9b083a0fb2657cb4b157a32bc0c68c55117e25246298c9b102d32c64098819058e160c0374caf96962af4658816b02be30f41f388c1195e314c64d881299632af45838b4b07ce06f465788131032160c658801b1966058c2b2806f011e0b1465ac2ef03fd32ce61e816f1182063c46e8c529963159c6564caf837a2d2c5838abd05e6023c2da8c55102e22fc4628c53187a058c64d4cad987a32ae4628c5492932d2c55e88bf118a314c61e841b0abe01ba49ec9491237017c48d893c995324540034ca78ace205a652c0c91947001c650c05f122a29b449d4c9f94fe26a264eca350f2d326e41d883900dd326620683e8992f12dc6064c95847a08fc649c00700f6246453789489923252403d4c8f925229da646ca5114fe297a645c4a31021322606b8616990f085c1a54c8581ba185a641c38d1781320661187b7184931fe63f8c2f0cb2302263fc6430c8e303263ecc7b17820e345d14c7b86f60e045d34c7998f2316c63187af18d131e663c8c570f6e316263cc7b10f86318263acc7518ee306c3218c1e98ef193c31e8c2e98eb309c61b863918a1) (ReplayFast.packedGroup 6 0x1eb447a8b571126235c41e848f169e0efc72847618142027c32b80c71c3a18143d689fb140624c44968a51134a228419d88f50ec22d5c6a58b4e9d1b1abc050809f013a3a3474c8b230cae031c70e86050f5a27ec4988a7d11ea2d5c449889111ae2134245843511d53a6604e809b1d2f042c1d481469c3b195c0638e1d11653a3604e809b06e60e4c7464e959d162d8c47c88f5166e2d5c749c4231d2320b446d4e8f91f22cda746cb230216051a681c09f013a340a745ccc100ca018437c87190ded3306040807d16c61ca439587350da633045af88ed16b53a264868b569d0f2d3c7148b529d0b283c741ca2713613a065048a7514a539c606383a5165538a62ee84e7096e189c65d8602924f18f42ee809f013a297c5308931124e281c4fe8e6f1cc22cbc0638b2b073e123c5b184231ac323b45af4cc1967e026c660809d1ac2051c5918b430c7e177437d86af013e0274040807f00fa229c5978b630e521cac73786d3140e2d7c49889fb1cc2031c7388b2b11e62cdc246840d08c935866608b43167e1bec35780a1013a026c0408adb00c22a441b98e2916563a04591814107620f141e180b901ce2cbc5938b37002e0c5c74188a316a6142c5b1823b0a8e10fc59d835d0c7626cc6b08e609d072cfc5a180a10136020456d806515223a0c5a784d9041a0cec4d2892d1406398431d8b3b0fca142c2a04e838bba1fc43ec8b3b16a618ec2738d1d9a3a3982740ce291656177431f8e7d818e39844fd8e7b9262281c73788a7165d39e6106833e9c530dcc2ee88a7077a0eec1db8b2f16462c9c59b80f50c7e18a4507892d1362228c5a98b63047610fc1b14cc181d62cfc5a185dd0df61abc050809d013638a45958e7916b618f43148cc1140e02e40638931164627ec52f81490c060dcc25488b30f5a152459d87d5164e0efc59b88f916c539e659f86af0df638a403e8adb1cf2229c0894e799656027404d8061152239e408183b101ce052273cc0eb167e2d0c2ee80a1013a026c03e8adb00ca2a445978115062e005c058814906e60f145938e79136224b450786290c5e18ec26e8b3b0a8e1fc426c85409cf30d8411d8e7791462d4a714c09d013601f456d8e771c522d6c4538113077a0522714c0eb16861774050809d013601f456d863d0c52281c49889fb14be180c2548e29022605241b983b91cf538a62548b430c7a39e400b8103164639f47148b3b096e2d3c1a58225164e39fe1cd8e729c53028404d808115b615242a087ad0a1638a44594e7d8142026c1b983a11cf722cc59387ad0faa152459d4e79813a026c03e8adb022204541d181489cef03ac5a1807d15b602e40588115114e2d6c31e8cc18bba330273acd1b14bd39ce3ea88b29ce302e40638349165539be07a86289cdb27ec07a8931140e18a2654cca9067139ae416888e9cd312dc3014e678bba180a732c84d0f2d32a668d899c92531774050809b14fa2a0c498892913f6282c6544e6387562cba730c5dd0c09397e67087709cbb1ec4646c8a1191a22ca72dc6d311b93966395874e9caf34fc3ba4d979b2e235272ac09f013a01fc03e848d114e1192729c31f06bd39463e58b269c9f139c3cd4e4d886a111424584131665392e1cf848e9c9312d43b74e478bce245a722c43706bd390e11d879a9c8317842f18ca29c7f04a471ec9a914fe258a71dc0b9069538e63158511024d38de0e580c3024924665378918927b24f403d4e3581ea0d82719c31706bd38c606183389adb031c6b6493b9276017a717c6fb0e9d38b62ee8e2b818e1812714c7e907362c9a713c7c91c4b12dc3b74e23886a0f9a710cd3f0edd32a6313860709ba12a42a14917922e32a270fc4e70c4d38765348d430c09386e06383389c3312dc3b78d3d0c0527ae53689ea9c2f128c2bf84d89abf38546a488431abd385646e88db0dda366a709c75510ba318a6cfc5d31b3d38461d3824d050935262138d489c1f16242c287809c17382c373884711b1382e6b18e0a9c1b0784374874c9c17236446d86e91a91382667185689c0f162c2694e05989619ac6184e039c0230343358c089c0319bc3408c2e9bff1f043dd87b518b217546074dfd8b1613626fdc09d01422d0c5a5866b0ea137e64528ab5168630ec61688fb11e230d46f98c389be337b442388491be137de5ab88fb16c537d63d6802b005a2ab43e68787158137ce6f68845108637c6659806f1bdf109c46e4ded91b2236c2128cb29bd70e3c6f4c0430255379e6f28c110f9a2e626f2c7b30f6a2e326f1c1b50382122a659c6df196537862da85a91121377e1df81e3028d377634187509bb7108c1a44dd98e3e1d226a9c1e31aa536060ca858f1b01375e18884869bab224c6e9c2e711113746121828293cb293c4f24dcf9a6629826e6c2c300dd372e699860a92a31eb43f887e512a1371e4988a350f35370653f8a289b3329945054d1d9976189a68dca7f140d343617e826c99cf33dc5144aa38f5a1f7c3f5895192a22b0a495cd99159624ac1c98a9b1a3a2b4a4a8cd25157d24ae4a88d9915963434011802115a6371c54d88f511ee23b45638abb159e37045578d711402280c495892d145e269419d833f1a3622741f88ce7154537264a68a491389371e6cc8ad31596347647a88f711da2b1c55d8d1d159d37161128dc38fde1e0a6e0cacf1576)) (q (ReplayFast.packedGroup 6 0xc7c22283d69dd71b6446e84618d4e1a94163818d19c601ba22fc4610112117a774c0f50c9218aa773c6ed0dd601ba772c6e70dd201ba771c06b00da10b2770c6391ccd3b7e1a58347032e038a676cced1dbb00b43c34edb8b12175a70cc7551c313b661be831f086e0d72529ca5311413b5e10c878299b308ec66c4d839b0614826c7c03d1b1d3b56014802d0c2d39a632685df1cd13b4e18c8317177d3b461068ecd1b813b3e0c686aa928f29b44a34ecd9a620cda673c79719ce1dba765c029032e366a740c8a11d02189a746c029005a1862741c07b01f6253452489609ca30c6419b4d618c0634d669e8772950f37ec3134a3599ae0d72517c7af096e146c69a860280c3018403186d3169637dc03180610db22cfc5438b4f1ac21b4c5a5863911462d4c3578b631ca21c0c3fb8e29167501860318b5f00c21b3c4fecb4b11e22d8a032c7af0edd01865af8d61114613ec050809d00c201943578b3f0df21d4431b86850d022c8c59d89fd16ae23bc5b149fd96a6177427389fd169e028404f87eb1056224a4fec0a1013e1d5425b87b30c0627ec4fe8a0114fe29d45278a3513c628bc3cb85211d8a21340218b57164e1fe44484c9d94fe3272503ca7f140e18aa4ffca6513fd28b65328a2c9ac32d0c6b08e8c93cf3a0c4f34eab8eaa1ed47554d6196c635845b180630da63b0a4d9c9cb13653aa642e8ea89d8b1d5440e8e249d3b21344094e63896e182a1ccc3bf0909018e27d80a1013a0184032839900c63a72726c6270f2e37ee66a8a0c80c7018c5ad8dfb0dc63b12683c8f716c5018e5b18dfb0dc62d2c03188ff166d018e6fd86e3169623ec5ab88a31d4e2d1c37f88c5147223ac68380629473027c04e84351c9a398c2464063947237ec0318b4f0142027c5a98755105a224c3d687f70f2e2cec27388a516853a9e050809f1d4d393604f809d1c993b262b488109bf70e6427d80a1013a01840328dfa9d1321744464063873213ec050809d00c201940318dfb8ea21bd2031c0631d122d6a6aac4dd0c4d018e6fd807f00c62a4404080651066204c40885690032128c1508d55197137ee03f80811bf63a245ad88a310d53a261cc84fb0142027403080651d123a763a886f09d1337ec3718e8916953a3e2b488169bf70e6427d80a1013a2d8c5438b5b0ea23b0a543c83d0142027c493c7eb11250e665a384fb00c201943578a870e5a249c5a18dfb0cc219a43368b5b167e1bdc59d8b230bbe0e647648e8f169d34de11287dd0f0d280e5018d3706713a3e2ef8b631d3a0e64050809f107a224c46d87ad1c3a2cac2118e8e9d9318dc3e484b70c063a1e4fe8a751cfb29844594b3381ea0dfc737843f1d0a0d7a493c92716b601940308a870cee1bdc3428b23167e2d1c2f2863700fe01f43578b63118a1c2473e8b2b19fe2cdc4538b2f08c603d41bf8e6f087e28245078a75144e28544d8869706be052c18f8d73166533fe04f809d076e33fa681cc9f13f5249e5a389270e122d8a66ec7ed1125282e1f888da86b70d6c3ce494b86be33741ae492d929601ea494c4e70c55249e5438b470bca2d8c4628e870c6e1abc47a88f911da2d5c59b8b5f0dc62cfc4968683164624a43d68927116524a6050809f013a224c75488d7109a122c21a88eb150624a453280c714162cac7378d03165d24b659f88b10c3a18dc3578b3b0d1624b45308a5f14ea29fc4fe8a070c06189c25484b709ce2d3c5a9883d1d8f1f5c3c04e8796c62a1c31b80a1013e027435783731ac21b8c59f839916461a0c59d88f511f22d5c59b848f11ae108c4498b2b07222c9c3f787e31d0d0e661cc838707262cdc5978d0316552a1e5a3806100ca1bc454386f49d4f21347354a8796963b145ad867b0cca2cec5a185e50dfa2d8c4628df71d4e18dc050809f16a6139c3138a0f144e2a1c7358b630142027c04e884d11d620b447f843511262cdc45d848c9d4f21747534ec596c63b0e47b8b4a9d8321344474d1f9a3e26a275fc29f07dd3ace2f28e6e99cb22841348ce514a113ee75984fb010201f439486cf0e553ace5b18eb316be23b47464ebd909a206c4474ebb90d6204275cc0dd02913ade497826c9d6b23c45a54eb389f6020403e86d90dc61c9a758c317066d3abe0a586969ccb13747324ead81723ab21e4c3c901ba0f3a756c4a90c2d37061068cf0998337044d444fb99822d8c27d8b4b11ee3a32755c20d0ee53aa6050809f11213a9e050809f0fbe2242752c7d910d53a8e40d876e9d43180c67b89fa9d37031c19d4e9584761e6227dccc109f63a364528b5a9ab708ec45087991ab6294a745ca83135b29944d64a7d950624c65328a388ec3083419b8d3119e51cd647e8b3689f72d8c6608719168e231459f85df0e6a3a2c37d86af1d2a2cac47c8b371d1a2cbc18b84fb14be24c45098a5114fa1a54450854b0ec22d4c7458e9b1d3f20b474ec8f516ad3a6e40888f510ba2d5a3b0c755169e20cc46d881108262134599844511d513ee3578b3f1d162d8c6608719168e177c4628e9516561bec39a88f9166e3a34597837b062e1d84591892d0ca62cec27d88f516ae39443f087fb0fda2d4c5938b4f0eaa08344508a51126226745148e99867617fc3b94e518142027c6a5c82d112513ee050809b0f5a151c27d863116a6377c3df8b26925b028404f809d1166) (ReplayFast.packedGroup 6 0x176e05085da8bb302842ec40e180520382072c02901c9038e01480e281cf00a40734315813e0c52189c09f0625079604e81e483d702740f5404d80720132027c039009d079e04e81e6821f00ec087411180760442089c03b0225095e01e825684a300f4128411580760452269c02d09a503a601480e883d302740f44255807a095212cc03d04b1094e01e825289b300b426c44d5805a135226dc02d09b508be015822e845700ac115422d805608b2114c02b04513c3604e8f0c9e7700a479d4e17805a385a48ac7550eb61d740038213122a29b44bc4967967e2ac44b3845108a630ac7bc83111ee230a420988dd11b63dbc6cd83c10dd237246134f7186222bec59f8ab111da23c46138c1f0782228c3fc8f7111793de66158b3f1562309447788fb1852307c2098f431ef223727bdc04b028d3de641d8ee49eef15943524f758aca205a7b9c5c70a813dc63428681009e0a1414381f904b13dbe2098d81091d3db62098e5a9ed7078c3a94f698e9e1d240f1868a9e2f07742474f0b8b7616b44484f09911616bc4494ef98aca219c4084ef78096151a777c5650b7932061bc8cca92cf3bbc188830b184a259c64088a3184d320659f8ab1121a24047858c1e92cf3bbc1888967184632047b48c271e2e301a777cb3f15623bbc4518c2b184e23d447688f71e123092777c9670f5a2cfc5588c231ed2301c7778f17184e32047b683bf1df2175477b8893091610446d64ef9967e307c7b58ef89edb2cfc5588487091a104c77b8c291206307a78bc9670f5a2cfc55883c11e2e22f46148c2b0d023c3e4788c1e9ddf308c7b48c0712ce1eb47878afb167e2ac461087b1184e0f047a088bd0d023bba7b5c903082630a27b4c9670f5a2cfc55887b90f7a1ecc6128c2718420c441e084870822103c0378dad1c1e224a7b3c04b0291268653289a09ecb1c2460e4f638e063ca27b0c82b11153d7e41a88110afe1e027adc1bf07d1259e59f8ab112ce309c61588f511da23dc6128c29183e0c442098f5b09153d762f28c1a9eb7078465b4f598ba61d3a6c0c8db1b0223727abc82f106201ba7aac29707cd251e4a3807a9ea715644084efd89ce3bf27a8c2df05ba0d727a7c0c308120ce27a6c1830671250e02f8a2112853d2e3848f3d8bca189a798c89b0edd3c8e3598c1c92cf259c7878bc515f62cfc55883c1114a306c78b8c291e7a30ac7918c250622121c24683f1081a2eac4788c1f03c62dc402780f506f23cc27a4c74711253d1e445858911213c8e5588b3f07823c5c7918c289e8b06e42464f3d95622cfc1e08f1718521fe4795cf2318493ca618b80f506f20d84742862c9e4723bc6154f178826236c46e848709120b042c7819500dd3c266148c1f08263c8c46d496792ce0f046138c2b167e2ac47848c2506221fec47688f71852307c78b8f238826366c78ec1e109153c563aa8c209e13259c1e08c2711ea30aa48cc919000d3be6791848a93530a7417a499f853a0f9a4b3cf0f178a2cfc5588ef912ce1fd478c8bab062e26a45b883791e120c441858c251e2a309c32588b314c229d44cf8f1d07e2104419b806f040213343c34f1d92ce1fd4784830b167e2ac424483e903123ca278ac8bd0d0230ac47d8c1e9e13259c3fa8b3f1562121c208840f1e5126a67878bc512ce3c645d583170fea3be430e8b3f1562012c7a08c271e120dec4598a6114ea267c4d4830b1e523c1620881dd09113c0e1f88a3b81720ce24d4c4871e3a0a1a4b3cf0f178a3be459f8ab114762dc407a8f03184e192c1c388b314c2297c5348a7514fe289c4cf89a912ce3c14188830b184a3cf44808f0b9852104c77288dc93ab29bc4ea4f059e1e2f14243848d07e210340e48bab1e560c5c19b8f1306c13c0e51d8f0f15f62cfc55888a30ffa22f46158681183e3bbc1888f049ddf121c246840d0822103c78681e707de022479c8f1504fd28ee5588f41184e28ec1888c251e06012c7778f0a9e13012c5588c751dde3c227a1c41311b528ee7a08c27009630847878bc51df2187423383d1167a2be4243848d07e210340f18bab062e31d41bd8a3b11653d063fe8f3f8d0e22f2789c2011e253cf66138f03921a307a777c68303c605247818488947729845338a5f14ea293c53f899f147626a419b8201050e09f43f487fb0462308c61283611dde0d743aa80f910a21e6279dc0b30316039a79cc1fb045d3cde025813e9e6b07f41f34f3390361e0a798c317050e0a141008231066e35741b04f2f81ea2dc2796c201046209fa795c04100962dc407a838702513ca603784cd106a1e02793c04b0a913c0e0588f029e4b0adc1f34dc991ee307a429c23d0eba1e62428c85110a601ec6e4844e9e473c341f44f218abe1a9278fc29f07cd3c761f88201066d3c6e26187809e3308946ab4ef99e223be278bc5d511253c560fe82589e2708c413e4f11914a306a787c3a7114e3be66138ef918553bde2ea81e11ded3c360d9818903cd3c2e02581e30d06051a784cc27183618dc63a864b16e2012c6ef4efd9dfa1e5a783c8ef18513c1647d8c249e07103420880e69e03158c2534eff8bca307277ec89b0c553bee2ea88909df323d44768c2518520c4420984869def36b44494ef5899a1e02779c3ef07ce06346584ef19036204a6d6c8411b59276653689d89ddf1d5442787989ddb))) (q (q (ReplayFast.packedGroup 6 0x19ec2c684d500de128c767501f8eb61d74649501d90661e2280dc3911ff70c647fd5019867617ee44d85fb0ee5405e6ae8aeea02b34c419d4d3b818e34ec71550138bc2178c48b50118216050a715c6511c55403e2f6891ca01b236c46e86ed1935402e414805f148940265a88b0d1279401e1068eaca00b1f546074ead9456362c3b98ead0675400e2f58a12a00308e411a8c929fff199c3084ffd8f0e1e0416282289c1f383c2eb4ffb87ee3fe6104833693a727644e94e099066382477388d89fef17b42f581531925382642488db05860ae43c48813102e13242da8e089feb181c19d8ff3895208043c34ff19066236446d87810b163fbe0cd86f09fdb3fb460f863b18193fb631c8641180d3fae419878311b2236c1618ee69fd3139c7264fe78fd61e0a7f2c3c311793f8e1bb8cc49fc311141af4fdf9cde2f427eec449088e24f27edc15519453f662bd893a9faf170c2914fd5886e30127e9cfc10dda1bac7e8cc9b1a92236a7e4ca0f0d2e3f2434a4b47968e004c007801114413f3e25e800713ad3f364d9835c9f970c645094fc98c4e18a47e281a91426055c18d8fc7923a25b27e2c7550eb2277a7e1c8c7119231227e0c8d911ba109c64d49df806e166c277800713bd3efe35f8fbd8972180a7ddc5511f7324744f64fb78eaa284a7dac60513fe285a7d9c5e50c510e5e7d98397071a2e127d9cb8b07222e9a7d8cfb1070a0e445d14fb1970a0dec5c34aef87e62bba7d7c8c7118a2f827d6cfad1f5e30f43848c2e9f5f1bfc3818c2c9f5b315461d86fd18913eae18f835c9f530a4440a4fa78b5a16dc2a34fa5853e3bca7d1c0df08420d227d0c0f50c593e7e7cf8b8707362da27cfc387070a2d927cec39b008609b27cdcc550d6631227cccc5f0f962e827cbcdad00de13443c44f9585da0bc40ff4f93853e3d5c4094f919eae20427c7c08d0b66206457182a09f1b070c0894f8b8b6e142a7c4c439088a2f027c3c1bf02d93b760158edc9c87317c5d08c6717ae1d547214f85805600a41a54f83810e020c3944f81918622fc5f74f7f912e22643148f7d9d0a0d8232dc65b1efa196432f8b769efb303432e8b6e8cb731445bf865b18293de62658540963f13042a04b13963e2c4a028c09b00a13dc65e68aff17453ce65ba80f517912c7e58f8c2f0c962dda768c61703321842764c315058238a615a8812963f190c32e8b72963729743218a7e962f128c2628b0695f7005457d4b1398a230dc3228b7e961f2ec45d6864317712c2e035816c8c47188c1b04b0790222b8c4254b038f122b7e0fd8ade95ff083467d4afb81ae2bde1a58349058608aa579c5670abe1a7426a861095df0c641c48aeb841a0cda573c567094d2b8e40882bb10312b7e15b822895b7322c2688ec895b3082c6784ad18f6a3b42544c63b1c51006e564801a94ff2ad453f4a75956229d2537caa914dd29b65508a6c94cb2b445324a5d957a297252dcacd14b5296656a8a5894af2ab452b4a55953a2952529ca9514a529465628a50949f2b045274a4995322922513caa5144d288655c8a2094332a4450c4a15951e285201cc027007100be545802e938f00744e3408f80563ce2028c02700a10136013804c809f009c02740478126011a022c093008901260498048808f00c4023404580620112024c0310091004e009808e80230044047400f801e023a00dcb13003529fe57f801a94eb2bec00d4a6f95e6006a536caeb0035299658d801a94bb2c1c00d4a5b962e006a52ccb1f0035295e57b801a94ab2b9c00d4a5395be006a528cb0f0035293e585801a94932b8c00d4a2795de006a510cb030035286656d801a942b2b6400d4085810a006a041c083003500fe01f801a807b00f400d40398072006a017c02f0035271e544801a810f021c00d403b8076006a02fc9c700bd001e4e380069273271c49c407b944201ea490ca2112412506524894092472924491491f9492247a48eca5d123925ee52e897a92bf29744af495794ba255a49bca5d126d2636537898c92ab29bc4aa498b94da262a4adca6d12b5273653289cc942729d45294a0f94ea28524ddca75137525c653f89708b4f29fc2d3494594fe25124e5ca7f142526fe4e589be92d3272c4b4494d944e25324f8ca27143127465138a0e893f293c24f48a194b622824e7ca591141273652a88a092e32944450494f94ae22822d3c9f10b4d127e4e7849e929b274424f4945939a127a0c3c971030d01ee4a7807a9283253403d405f928a017a49fc93f00bd248e4a0805e800f248c00349219242001a48fc91f000d247648e800690a3213c42847618f9a1d82673c75519cd38663d98e18992b00d464a4d81813a3602762c7b91d8938761c98e1c922b008c48a4e37871638da7a0c3c51e8137063da8dc081fb00cc07e42ff812e0bfa0e7c095039d074e04a81d283a302540e840cd80420332108c0230421084e011821281ff00cc07f40fb806603ea120c035048113b601b84ec89df00dc27744bd804a12f225dc0250975011e00f8046808b007c02245c581321712024c01f0091032e01080ca9e730adc79c4f6f876e355a78cc3b31e313b6e0508eda9b6700fc6d94e07805a381a6fec02d1bf9142e01f850a8a0700fc2814507807e141a284c03f0a11141601f850489af00b426b4051807201422ebc0a10bad) (ReplayFast.packedGroup 6 0x10d48cf8c2b0c7e4694092846b067146c65c1919d06522d8c56a8d331b160ce41f888db11ba1abc8d88c2b236718fc71651b18c2e3b9c85d82bb07d946be18b843707e646b61af8cbd997a26aa8d5c78718bd469e45c8b83233a229461d88a717ae03d418b83291146319c45b837318e6469c4ce91a5193e30ac1b0835f0c2e3b4411d843521762e841e091a9180a10dc5f751a987d20fbc15c8432a34f229c5eb8317116e0dcc19d8339040210143c38c0518be0f041068ba0a34b18fc2ee899d134a346c6bd862b024e468e26e84e7234301042a28c18a33f185c30890bb1dce46661f482b907dd465e4538bd71146319c1b98b61163a46648cd9196a33b02e406386171855466e18b87af0eaa3704568823b1452101467b8c9f0f320d841ae81ad10a146668cc8bbd076e46528ccc8a717ae0c7c4518c6706e60fec568919797420f048cac9091809464e1128782a3230d7c16d843d128d463e51689a1231b1dc48c5c89d066d462689986cf21761a9c57986aaa30f06e40f25185874a0e8c5895183896e177c8c0d1270edd45fe5a58011001e2972650c207194145f63ac831b142545c601b891b22e145ee64f897106be0d743ad80ed01e232528bcc3fb0d6e45de19c8d390c0945d61da8d56a2e706ec08751718b4206c464842db86be0b6c1b0516f8bce137c315516d81760c7419c4d6f8c2a185c0cd8d6ea2d7012c2a251698ef61df42c851678022004c01d516583c605228b1c197086145860cd84309bb317346ec515f8cbe192461b515d867634c4850515b89a23b1a8acc709186136ae4b88daaa2af174c3a9515583c60ea40a45153861e122a8a8c5df0d2d453e3b885790ee54536187888ea29730e488c8b8091bf20b446f514999be0ce28a3c63d206d45160f88212a287031c0935141825244fe4b48a1083e707cc13250a5a14a40da86ec94321b944f60f19010a27705540a880cca0230ea480851398c0e44de6a189cea26b078c3a64e1b8716386a899c6cf0c2905fe0bf81d2a2630fc4728512f894a16c4281512d8e9a1d4c2d685d8a25734e4303512992ea074a76ece0d1066018446c4e0b8d0213ec3f88edd1c15445e7e086e9222d449e666894ea24b08341344d63908e358a891d04f041a2d32890c1910ea5447e259851a9c1b445470544fb89f6383288ec029005a2ac4371861a89f7027405084fb0ea5446e3718614a233078c3368e96a22f3f0465b84251dc94456015802d2039383604e80a10ea12ae6706800915721b4c88586a703b605b2889c037006618aa888c947221f24cc023510d84da09a416782fea2171b4c38c874ca2131a6c34a815502a21ad4651507986320fe483c51078972207c7e84e0b9a1e109c705510583b6122a85ac6b50c0502ae4c980ab2169440e1c88389180144065778c3ea1ff031c30350fd8f2e226c31342d385a60b7413550fb84763eaa87cc75d046a1e62861d0c3102543de25190f58afe1352879c7db1b4524de49b893ea1b7436c28d50f19916134a877c5df0c05437e26f90dea1db1d5463342d185a209aa875c6d90c2943a60fb828a9aab17746aa50e78afe1aaa872c7830f121fc426950e3871e386a870c8a717a1437e2f38626a1bb290c41350db9a36278286cc8a3114e2f3a86bc5dd0c4d43561c78e311ff6246a869c755139943462d585daa19f19ec84250bda17a1a92866c4cf21971fb4864c82b0f01431e3c490c595be205a861cadf0f05430614483d4a17f010c29050bd837e1aaa85dc18b016603827ebc03700623f5c57a4f4d86320fe47a650b984060cea718c31907f238c285bccd50f3942d614583dca16711242238c90a163209456c4fe1863e3f82857c57d0bad42b6595800f0026004452a50ab8c8630ea791c6c11e4542a60ca8148a14f167c24e8c92a14b06a40558158834b06b40d28128a14706c43808c90a1431d543da8772a13f0b5c145509d934226f2364c6c91246286a84dc011149142660088a5aa12f07bc152828aa12b02e419e5093814a17a43145091861e1232847c30f112542364538ae8a117133c3c2508982160512843c9a51af6049a842c4cf0c21420e7288ffb2103080c651507f8bd202ac314507d8992184283dca3b0c2941e6064833ca0ef178c0608604a0eb33544a750738eaa1d82838c5a30c4d41be4128823194541b63e0879ca0d72edc4278bb4a0d31abc833c3f111b9419646e88db109232ca831c4b70a4141863ac8757123103fe05580fe8e6326946bd8d431346279466680c70ca2010c25b904d1bd61cc4292505f83fa0a8282ec0c9018224ec49f891720b724dc11a804704d1416668788330fe223643c182c31965415e2ee8c3aa0ab301421b8bd6a0a7280c730505192e228a43b8504f8126025c136504d896e1f34301889b19e5412e16982dd04c9412624c8a12a08f180c2548788a08b12dc3bb5043909e2ff2820c8a5156940fe4528c30a07b20cc560503b9066236281cc295102540de2ee8628a06b17744e6503386320fe4818c0c9067140be0dc848aa05b004c007803ca057010c13550299056408a813c8370f1140960218524a0471f5c3c150219066317a7e8c20d0eed118646e846111b13bae7e086dd0dbe3f42767c6d911b220cc36c88dd11b20b1c7468eeb1d9e065c0378ce30d5602cc7c34ecf858e1b6474686150c32)) (q (ReplayFast.packedGroup 6 0x3014202878f030e30642678c2a8ed3048462f8c73199212a44538bd7062e229461d88b906e634cc83d8b830ed2301421e8c19099e30ac851c5dd0c7e43fa3b4c4050ed2061c615507b887631b463989e78786465221dc12118be31cc66484a9114e2f5c18b83291146319c4528c3b116e22e41b9843b1832139c21e8c050f1e0f145d0823b0f82279c51b8a3d1a661da468b89d11856177431d8e670a36189c35786c10b7e38de37d874918a9279e3ce884d1056430a3c7c40509ce0c5c1948b61163a2b4c5c180f50c92061c6158769135628241b082db06be18ac8b78fa1047a17942f489190df631248518c5522661b3c85d86a68ed310145398d8b234e41ea21ec8a51876228c63384e7199212a44538bd7062e0dcc1e183c117062e8407a864904761f04021836113ce148221dc12118be332425488a717ae0c5c4518c67114a30ec1b984cf1856177421d8c0507860f045c18ba101ea18fc063823b06c2340c303443b914a30ec664812118be133c61584c3099a31cc25488a717ae0c5c19488a318ce22dc45c837316c62b54202818717060f145d0823b087a02e40648dbd04022b7c19b89a3133a10ec4c28c9f05460bec1b0835d00de098c0758435086e01045f7814103120fba21dc5dd16c22c7456989a3133a26944d08cd5193e346c6a18a7706c20d7407c843b0ed2180c35786c50d82246c62a8c910baa13ac3a486fb0c4d1da630f85fd0c72235462a88950baa1e7c426849f9056222221ec3731876061c5c185dd067226946a186070c1218e43578c550baa1d4c3a4813d1f16151a0c3c5dd0c7e031c5018606824331cc66484a9114e2f5c18b88a318ce229461d88b711720dcc5b08b1d0eaa41741e083c5180a2e0c20280f5233a083c24f8339134626746668c9f1a360d8421e8c6d030e1dbc3d9878f183204843b48041126646442c991a30396315453dc5d50a8d061e6398373114e228c4528c3b199212a482e83c1180a2f5c1e28b8301ea0c5c20288b918ce22dc8ce849f0672267464f835f086e2fbc21a89a51af6346c4d0820f040e2d8458e8ad31046061c3b48c1909ce19247748e370bd2467a3b4c373114e228c4528c3b199212a482e825b0a1a0124090443d903a465a0e5c4a10a1504864538bd706e6228c4528c3b199212a482e83c1180a0f145c180f5062e101419c899d193e0d7c21e82db134229dc4d28d7b116e22e45b08b1d15a6072c09081270392073431f8c5518561da440d881d104631b448d91110b2632423b4c373114e228c4528c3b199212a482e83c1180a101445c9197234e31b42a6c5d50ea5127e107820701ea10143aa831716c22c7456980b9018e030c05d8c2b0c2a153453d89b1147a469c16d835f10461da421e893f1236247464885e709d21e5c2cf85a5093e2834317454d81ea1d545b08b1d15a627448cf91a714ee29e451689ad0ede0d8416d835f0f1e10f42a691a318aa44cc62488c1235717944e651a38c8a1c047d0454d93a203d48d18941192a287c2f3849f0c5e18ac2a686450e2d469e35788d51182242c62486cf18a9468e02f893f127627bc48e91910bce13a44d5894d142623042a9519f93a21d54411805f127e24ec4f7891d0bce13a4317894d0b3a46442a989ab1182284a8cecc3b01ea31cc602840504b6319c3aa84a9062e0dcc5b08b1d15a60cdc4d1899d134a26846668c9f1a3635ec3ba877306c20b6c1af881b103a209441187b30f1e08f421a8437087a31b460c8bef030e01240e5891b127632442c991110176245c2f3849f0b3a18ba888cc3b06e6048409381cd0c7e315461585d50982224c28582790a8d072e06181cb0241061e2028329126a246c0b880c3039646a40a588cd030d417663387550ebe2f5c18b8b61163a2e8411d820d0f6a42845148a3319ee327c4978e430f320d8413484e709d63d4407c80f5222133264538bd7062e0ca44518c67116e0dcc6648c73234e0f141e18ba1180a08ec8cf8405066e268c4ce898519aa327c1ae8435086e2fbc82e8c5f0eaa2b443da881b103a09943cc8c6d05ee2134445505d8f0e3ff410e8adf07ce0fbc7eac18d086533264538bd7062e228c63388a5187622dc45c8373233a2e8411d919f19922fbc82e881b1faa343c62f8ad11b820fcc5148c05193e0f0c1b080f51705468651b87989fab206c11d831716c62b541f8833715a2267462f8c9f1ac60d742138fd4a0bb2e848cf8c6717ae08ec18b88db0f020fc462f83370f6a268c4c28cd504d2468c7214cc9916e46745d0919f1146319c4538bd704760c5c19488a518760dcc5b18b61163a2b545698cc911b623647a1878107e2106c20e86af180a0f1c62f833719663b94773806f022e1ed44d189a518aa3eb4615856b130a350c31c8ee11512099473084b105f64172664d19d1742229c5eb83171146319c1b98b6315aa206c66483f1083a2b446b18c5e9993467445c88b71146229461d88a706e62d8c56a88dd199230ac7688cb6a33b228c63388a717ae229461d88b711720dcc1e083c5233a3012664c6af103617745eb83170652319c5b18ad5174208ec8cf91ab18be1d543da8dc1145228c45198cf712e2350c4978e43199209a426e91a0a3571e1c6b18adf234b063c1f6519f840208348d5519d862e0ca45b18ad5170603d48ce91af17de46c44b289ab06be) (ReplayFast.packedGroup 6 0x111418f870324053fae014802700120f0c4528149028a075c08a4edd957a47fc0058009001a47cc52a831f15aa3b7454a90410d0e17745568feb135634cc6c5860520d20ce27f5cad5157a0f0c0058009001a111418f802700560d7c1ae80eb046247e47f5848104fa2924904c23b24113fae2ee870323fe23743578e6113f6346c70f92089dbb002c004800d23e62954222831f1fd60ce41f888dd0d5e48347158edd13f54836006800b001217749094feb801600240068445063e267476ecc9f242d2ae60058009001a47cc52a8aa5118e111418f920d23de2ae476e866b0d0a3fac55a8a53144203d40638e5b06be0fc465e4edd8016002400691f314aa48348b28a531dba284c4d5921786be485607a9213914a29fa76ecedd15821d54904c8a315893fae5528445063e003400580090c6e19ac3428ab514a61c247f551658786459255cd1ef001a002c00485dd0bbe29fc510866b0e322ae28f7c00d0016002453a8677223943c65528aa1241243c454e921323de2b32909c8ed15a943c656a800d00160024878920f91da296a878d20d07f62b54222831f001a002c00490f10cd619dc3428ab51562294c07a80c7235943c69068ad5088a0c7c006800b0012483c8dd800d001600241e083c314a6483418f90f1001a002c0048a49241a0ca418f802d114a2ad407a8ffd06be2b044d592119b162bfa878c3fb005a00a4006800b001243c2907c3fb005a00a4006800b001222f490790f1a1e2476a907cad5001a002c00491baa2cb00a40139164a41b00a4013837306f20dec54a8acd24171a148b2520995aa481e4788abca40b26cc1b052038c8a3faa8fbc5df23ed480623c874ca3ff18e482051fd81f218a28fdca9906220a028fcc029004e0f0c09f51f7818e45e28f7c029005647ba8fac97114bd47ce014802b08460d328f8c6370ca6196488e8abca3df0edc1a551ed881a0f9a8f5c2e7062947a6006800b00121abc3698a210bbe18128f3c029004e078c3418140a3cb18f473051e38ae215cc73351e1830a060473051df8492115c1b851dd841e100419b51db8c2e29d28ecc29d1025475e36c8618a3ab10fc1ae46318c621d423b1cd3314261d8c30151d391ee2af28e8c83d1581473e013802b238d47362ea8548a39707140df83eaa39323e452d51c786220a1a8e2c82b0f11470e3aa823b1f5626ac4d78a2b130a279466a876f04d614943cc881b1d830bdc2df8ec0a3831d5c3ac89168e630834398833aa2bb08348ae51bf91fe2b52895c4b719e60cec44d912aa37b280c3054ecd9d9a3f42844c029004e42228ddc8ef003546e63ab8759194544fe89f8126a36f139c02187ad018e18fc2ee89a3133a26944f28d1b1a8635ec2918e1f0c0a37ac8dac5bf0df61abc0e4874ea10f421c19d50f18fd643c456051b1939e27447744ca98bba18fc0638ca91cdd46be31f8b32a34f05240a281b503d1468e4168810a1a315148688548a01b0034005800915122b143ef900ca33f2b0441990e4a33b12dc8cbc20d1ac146465448ac0a22308ec52450ff8f3603cc80050f1801a002c00487df0ff21fdc5288a4920e62ab2861c0c920bb12e42588ca2a0b318e42ee8e6f197638aa806c8fb00353fae548800d0016002407a835f1362274473790370bca29d47678a209c6f198430a4cf5906e20d40374cc984761d6c1b080f71239279e31588b99bf61e6a236c23b01ea139c3e080431dd22834508898512d226cc135812908da0d8a3b4c7f70a911cbe27484eb192510a6214842b00dd10f646d88d9085210ac67a41219146319c4538bd7114a30ec45b88b906e62d8c56a8cc90952048421e8b83078a2e8411d876920ba317c39789e71831373646d88d90f06066c6e649e7a0b220cc6878ff111b21e0c1618ee48e5f30ac254850d09ce1f04397879d109a3d7c41990f08e5f18ec2ee8a37147a34cc68b89d11cce146c31386af0b7e1cbc71b476989522d8c56a905d1fd6317a21ec1211992228c63388a717ae229461d88b706e610f460280f509520c5c3b489e71856177431f80c7030e181c235c9fb140a327c4b4835f08d604924f3cc5f0eaa2d8c56a878f189217948618bef201a106c20e89e6a18710dc7e1907b86be3f564d988a093cf3b9c037858d11b11e3e76786d911ba236420d841d0b1a01ba3b4c4a916c62b543b48feb18551da607a831716c62b542ee863f018e061c30383f107e627ec46d88dd17de327c6b1818f06be10d41f4443d914a30ec4538bd701ea048466484a9062e228c633837316c62b541e0843d1742306411d8361135634cc82e8c5f1be2382c2678c4918aa30ac21dc5df0d6238aa090ccc90952229c5eb83171146319c4528c3b116e22e41b98c730242317c21d881b0f061da45c180f50f1e0f0421e8ba1183208ec2678361185626ac2ee863f018e34cc303478f970608042548bd7062e0ca41b98b6315aa30141e384050432088c0c383371856267426784d10992346c60c806f14b2139c77480d50bca185436d8c488ed3048462f88b70876206c3c1820118e6229c5eb83170652228c6338373078a0f0c5d08adf180a08ec2028337133a327c1ae8435086e2fbc1f783e705863f5221dcc73087631b44f387691356048462f8c73199212a44538bd7062e228c63388a5187622e41b98b8301ea0d8411d8ba10782)))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc56a461b954203d432281f11552073418b8375151e007406385dd024a25944b18d331b16327c68d8e2d06720d7c16d90370c561afc361840122e111ae550831703e22aa41ba800d001600244528ab501ea186c8f780c70c7e11ac6548a03067238e437d86af134a295c6bd86811cc511ae4528ab50c3647bc31f80c7154203d418b81f115520dd454c846b23d138e62ee863f018e38e230dcaa1114a2ad407a831703e22aa41ba800d0016002453284050c3618dc33b868115622ab406385dd1c73061c19c899d134a346c6bd8e388c3707c455480090016003453284051542229455a831706ea00b4014861b0d5e476c501c0c70c7e280c716461b83e22aa42028aa1114a2ad407a831706ea00b4014861b1562031c31f8ca906721bec4d28d7b1cc704940e4874c95330034005800907e2101446e8a649387195473141f195420034005800900562b540f890a7159a3dbc52a8a9914ca104c46e86af138647bc72d91f11442294c9098ac58bbe18fc71687091cd9270e0f880090016003454c8a650826429c56688dd00563dbc52a8ad5154200b401489c31fd6294c30b8abd0d5e00340058009156241bc90949c3957a270c8204731818e1cc24e1c63708262374357800b001200340158f6f14aa270c54a867f0d0e2ac48068aac93871c0c18b800d001600241bc80f520de29d46fa8a21118a17943148a09142226cc1af8a0f13852a660058009001a429c5668ad5153229d4903802d005219dc30b4a99a14e2b3456a8a990c6e444455a86390c7e2b12888c00d0012002c8b28a5723ae294c3288abd23fe44448dd51ff801a002c00491e78fee46ea8b2c6370c9a1954562cabd22ca2a5254cc00b0012003401581f1214e2b347b78a5515420c5c54c8ac1158a294c1bc80c723ce2ab48ff87f30fb2292452880430476485471ec1271c7a0d828ffd1e70bde00340158ceca34308ec8d051fb847647e62738f28a3cf00b401587f10f0d41be3819058958b429c566906f15a92a660058009001a00ac0f890a7159a3dbc52a8ad515420c5c54c8a33134e2b145248377041a0cec0638a9520df47c49034ac5801a002c00483c123cd2a660058009001a00ac0f890a7159a3dbc52a8ad515422b1454a83c323ae2ab48378a9923cf479c8dd51f18d0a4592837c4b7062e2a3c545801d06ee08343e68cf322563f443ac87570192030483751d78786003400580090d0e46ec8e6c7f711792b16550800b0012003401581f1214e2b347b78a55062e2b541bc80c723ae2b148f88a492256295c3f2802d004e23c44778abd15921a048e6512b841a1f3489551f1801a002c00483c10fce473c8dd51d791de2b248eb8a990782479e3fc91cea3af1d540638379062e083411d87b50676268c4ce8cd5193e1e64473835ca3a7029c0ab50a795aa23b485351d1889a03c41af5111805a009c2ea86690a9143c63f78784a14f07c456a800d00160024532841311ea3a445644fd9939e22845098d43134e2984303833b0ed622ca6fac02d0052475a4e1c697086a052c1f446318816248c4e141f195422a9487881f10c612ae62bd87768c632ae454a8ad5001a002c0048a5b14ca47cc52a837b214e23dc55e81e30052009c88889b314d6474453f866d029205041df8a491fb200b4013800d001600246fa88b323e2295c2ea86310a8137d601680270f5a47346fa51d1805a00ac31e88b311ea1eb4564878715821f2c54c83bf239d44460f1800b001200348f98a5506f6231c222831f151e2a2c0148027003a0d7c1ae80eb027e479c0a083bf155a18dc3368a49156a37d411982370bba03e407b88b314c2297c5098d2d1a3623d4564911111d6189c2d1911d89be324a888ca8f15160034005801d00121c243888a2119221b4c83091d111b1429e56a91d31dbb0024006800b14ea19e488e4ab9801a002c0048a5b14ca2ae453a8a91157a1b8c7464ab995aa0024005800d14ca296c1c391f314aa111418f802d0056195c0638edd06ba429c55c8ac1107a408c3c28a510fde4442853c00d0016002452d8ad51fb323d400d4edd935634cc6c5833907e223dc55e91e911b92ae6013802b04622ae419d8d8b14c222cc3d687cb23f52ae61188a8f1516009c006800b003a002401581ed041e083454c831105021eb43fd87e311662ab45288a61096e1d545158d331b16181c305876f2066404c7ec4a9191ee2b520f8c009001600348788a65154a2b5455091f314aa2ae455e8a911dba0de48fc8a7f03e229d43328ed483e30de437f88c7088a0c7c5478a8b003a1ac42ef8e2b1a7627ec6968c9f139625c4475835f0d2a07c47a880f101da429a76ecad515420024005800d21e2299455c8abd15221bfc55288c7063e2a548208feb0bca18dc343920c95232a8456a8009001600348788a6515722af48f98a55154a231c18f8a9114423b3c55891ff1dba0de41bb8a9520822a647f587030bba3d049064edd8012002c00690f114ca2a8456a8ab9157a2a445108ecf156247fc8f98a55154a231c18f92031dba031c54a90410d0e1c0c2ee920d955a00b4006800b001200ac45188b50f0e294456084e723231d54740500d8e0600b4006800b001200ac46e88db0d5e4034451878723222942806c703201a40f2901c00b001200348788a6515422b5455c8abd1fd6294c90991f9954a) (ReplayFast.packedGroup 6 0x2401e403f801200fa6c0c0091b013b9e0048ee69b5b00246d64ee580123b9276fc0091de53b760048f569dab002476f4e15801238526cdc0091b35357e0048d5e9be300246f84d49801235226f9c0091be532ce0048cb299df00246774cb9801232e2037c00900dd32c60048cb09937002464d4caf801232ba746c19b031e0faa650c37723352b662c684d495ab19f40a04acd8afe15a2564c2b9102d2b0615b82a0957b06442454ab1832a079a50cc42314312ab60c7816e9433286446d4a5584560d1a50ccaad14b620b400d8a55001220b400d8a1910763b944868a5c955b002450c8c9b085620cc41d88dd154b066454ac349069a0eec1154a918012445a547c4b909623282545c1e50e9d253642e87aa8aa7342c274855312992956480890f14ca262453745a18c561684314402799e22b64013420b8472412c3cc41f181e618a40d3812480cf18a40f88124805b082c013c20519450076103831b067500361d38370801703d409240098012002c0068067004e2b548068a5b208223e45648a6f003a0e9c8e2401d80160024006921315aa403452d88f914de47cc52a802711ee2af48208ac90baa2a945608a8b14a21ec43aa90890c3a2a5452483911166299c52f8cd51a36007401684dd1f161e5c3a488e50dc61b4c3138ab10bbe288200ec00b001200349098ad5201a296c47c8a6f23e629545528ac1151629443d88a95072222cc5308a2b1b82083485085791b1634cc47b8abd004e4224547801d0cea1a0c5588a53018e12c419d833f236a4784159893a95172a2c4518acc9517009c8208ac90fc221749098ad511ee2af4013904115921754015c82d1111009e004800d0016009c909802b1dba40345488abc8057002c004800d201a296c458921300120034005802714ea422430e8ed51d1a1b8c3464027955a484c844861d152a2a945608067001a002c00485ef0bba12dc8068a5b0f9222ac56a8a5111f223dc5378abd23e62954015802714a61a2c1c98e1d11661abc7f5402b801600240069213201a296c0338ad511f229bc8f98a552112177454a8aa515820dcc1d483a714a6485452440299b9e181a013c00b0012003490991f314aa2af48068a5b20822b245528ac10f922a54014802703c604fc075802b14920e446948a8a8057019c013802b062209f41b5848c95172a94560800d001600248068a5b0f92422425b85dd2426232c54a8a8b003a08341c88fd1237e33cc8ff88b3112a22743ac80c10192298452f891f0ec6346c50d857b233e1b2a90ac0c723fd484e004800b001a29940338ad511da48528e7c68123994226004800d0016473c53f4a919522296a55ac7f911792a56033800d0016002431b9217152a403452d921314fe42241d48ab4a42700340058009201a296c31e921314e9485e03392131562195c90ac8a71599484e31b8ed4a41b21a48ec5209808640942cb8520a40f06ec088520390ee1d3a8ffc7cd096e34fc89551f1841e0cfa8f7c5e50dfa189a8edc0f30e1640da17dc2fb04160992016caa5005a009c8ed51e98f6a139c25b90bea3b715042a285d5100145960219164a3af0fcc18c8ad0a39f22b403351c98812030c19f51c58ff6473a8cfc5e5233d44ae106912b113a33ca8dfc4ad0eae1dca8daca8b003a0c7418d8916a33f1c2431441cd839a04928b8c933008945962708520a22b179437e8628a223177431550a79202006a840c6a520df16ec4084aa5801a002c004900d14b644545328901154a2b22820c8f515a9403645380669ff3076c3a54f8583ea07b419b4e6d86be3a143154e2f8646178c50945978b2e1712554c4ab19452a96016802b23892a863698d46953b010c4d589af136234cc4f28d7b13a2399c8128129236a40da0f8c1c91c5d019e0338a9d03e22aa4550800d00160024552831f144e39b4014802b08320d32552caa5154207c4554843f15a92a960f88aa9001a002c0048aa51cdb29944798ad4954b07c45548e6d001a002400581f115522a9400d88fd15a92a968068acd23de019c54e802900563e141a68419154a0034004800b06960eec5248aa111463fe45288ac104761d541ae89ab15aa231c509882d0bbe23643698a20a07b18fc737500d83e22ad27c2c067153a0dcc7c24ff9805a00ac3f587869f9b177c35b860480cf07c455480671cdb46fc55e440188023fe2731c8a104763f32033c1f115522b54004800d0016019c53f88a523912a6647a8a5a88d70bcc231406795aa0034005800903e22aa403388f314c9019e0f88aa9154210fc006800b001211ac54a900d0c3a1a1473183c5149239b455885dd062e0dd4033802b1532288446288a314a208ec1ae89ab14261d548cf4a99a01a07c45548aa1087e0034005800908d62a5430e86851cc60f14524831706ea2a64904835c95331b4c46c8a991356362c19b820d207940c610490808807100c81844e38e22138c313500d83e200340058009156a296a7f5ca5f1a36299c4f284e71c3e146c37d85bf0e9139b62358a950cf23b52731c029004e0024716c145029237d60da8114956b2ad4554446b8012002c00681f1155211ac52d8ab591f22b5230dc29d07dd11ae0f88aa90012002c006861b14ca11ac4858abc8c3700340058009242607c4554846b157a2a8418b800d00160024322861b14ea37d451085e50dfa)) (q (ReplayFast.packedGroup 6 0x162c37c526389523aaa0e6c0c707160732930c1970865252e2ee86391d02228427584e91366252a92fc6390bba1ebc27384b70b86436c70f4cbd997a332a92ec0610022004c0078a64a4b7142c926c5450a8e161426c524780960a1a921c04b050948f61788eb180c23ac2884c8c92211328640e8ca08e630e3c398446d8c9211b28bcc5df22f11cd61bf873499530c5c65446f380c2062c03746ef8dde01ac3794fc98bca3f22884c5df221144ae3e6912a8e631f34398402d804600b2547c023151d11b61be846c8e5f00dc3975179863245e2800c035200147de2aa923ca3b70c648fb4ca986f232a2804cac32011475e1c491d6a2b718fc8ed440187121002883c83f22b51f1e3e3910693bf126c4ef4fc5893a3f127c7c5bb1f1d3e763ea8f9ca1631ed48584eed918e3bb28efc3a723bd481e330911a81ff06a407f50e9854e43a282fc2e920bd2cee2d88b3a958307ec5605173816a45ca8f4c4a90a7d16ae2a285ab0a9146360308011001e004c5284fa580c20044007801314dd3cc605a92069d872e741268c629b1f01846c74eb180223e92683c01904512d6e4b48a04969f1b0469d4b4b840212a43c249fd94c2362c7284927863e0d82050c4451f55027e3608ee080ff005410f8ed480fb10141ba8eb080c327f4030807d169e028404f892700fd01860308b4b1a0e2d6a75ac0bb06753aa656f83e693fb01f45a789fd248535ae0218d6b1d353a9e0638379067139de06e8e7187720d2a4fec06113f9188e3118e6e9cab0c5c729d205147d37de3f588bc9aff0ddc1068fd11a62394267fc1fb0455320614f8812964f34cc5158b2696c700540734b5f886e394a5a1c3b90cfa03747b34b379456362c8c6407d80fa2d8a597c01503f23b52593cf310c0528e618b836080fb01f45ad80611d8528d61b08d7f04d1027618b8c808103135400b80e080fb39dc03e807f80c237dc5a5407d810201fc03e8e71166e3a9c5af8cff215a28e45a1809f013a28d424784131ca928d61b983ab07822cbc5939247062e1ed451a8b569d4f018475a4b4380c22d2c5a188f116bd39c603088ff169538963b481cb0a8d2d5e3aa879896a708041a34b43909e3a9c5ab4b3f850e0a140fc822e967712942824b238e0619146658b179d0a3e8256bc405062e0ce227dc2dd192102462f287091c3d018e2648b1680c3018459f806316be13ec33b809080c3018c5af806116c623b427d868516b52a3636284b30c0501860318b5f00c202467388b5a80c313ec5a185dd164618fc0318b5f0142027c04e80610d021d3c59d86fb16c623bc5ab80911126206c7548b531c3e20ac5048b4f14561d543d98e2481231eb45a18b230c7e2b5c0488a8d0d021fac3fc87df16762d3c5938b5323d2139c87f89e094470dfc0638405062e32f439a4717924a288c38b507181e61c4c3144e7b8b4a41c2686c21f06990e563e98043072a34325a1cb431cf649345ad4e9f840209a273dc06316be39c64768b629657038c1a64735887e332a1d2c5670d49018e5b1806316b63a7c92d409b9cea22ca031c4fb0cee2cfc3358b430d0a2c8c3408b3b24b6206c050809d00c61d3c37d8637013e026c03e808116c61cac72d83f110662d3c25b882d16ae1f141d28b2b0ede1ddc3aa873504022d4c59387e7050d2cae2ee8e7b14511cd61f8807f00fa020444e8735215a0e3c0c3473599fe1cd21d2c5dd06e639c43b7889d030e2cac67f83a5166e2ccc5974e718bba28a45188d1b1a8639bc3038e71165d496e46c80638da6018a92cc16b07d9495e11a891c9fd317747f4525582d61aaa929c6fb1a36387a928c37715a1493e5158a08a49b19ac27d524b863e492650989ab1995491e04f809b046208ec59383c10ff20a1285cc31b217149160a4814701620452921c83316bd490606e8614a47f151c0e58548a47b20d426388110b72129a91dc39f069148e6188888aa46f10641f34623913e188a87acc8b21e948d600b80e2a4670a7c40b522b86960d1c0cb922aa4630d1c917c415082e01ba916c34b068e1e0c3c381970b1a48ae163806e996b20241628cb51dbd48a61f483ef03360ae403750ff99ee346c87e86270c5a215444d85e70bd243fa87eccf71a3643f2913c3bb077a0132912c6491fd1488e2c7819b00dd403e2f5900ea44306240b6521fa4361ba47728d9b243b106c46d521b91ba236420e8d9aa433177c3298c8ca42f326c21588dca42728b44d091f3a3161dca8f0c5d50cea1d22724c8231c9107568f0848903aa01ba8f0c30f090d29b65978011001e004c53650658336419415c8cb0a38b0c4444951b5a336300c47c8c72a33723b44828c04a32303741a45167804a008c3bb4a9395262c844a1511781ae037c0b74a5396460044009800f14a543ee18b9190a1130c5c1ba835ca0cb01847735041a01a0d741af823b01ea2dea816cbb7174e244c5d8500d986643ec5ef443d896e3882004c00908791e3e004878e885300242144feb8012459a6b1c0091ac533d60048cf4996f002465b4fd380123f4a6e6c0091b9935be0048d6e88c300242304fc180124192775c0091dd537b60048dec9f4b00248164f9780123e5a7c9c0091f8138260048e089f2300247c94f8380123e92042c00901093d5e0048f829de700247c840838012020a01dc0090075021e0048086807b) (ReplayFast.packedGroup 6 0x5447ed53899c2e150a9c3c7db259d4e1646c88dd084e358a9c1c3a906e14e06182827c8a03140401f537f8cae194c5b7537d8bb21d4a9bdcfd318e54de66a488e2a6ef2404636537585ca223a9a6d34d18094dce2a58694a6e3003c0098a58a6df16ec0e282f300214db6602936b921e31b29b4c89111120b04189536792f624fa9b2c56725d14d8e009800f002229fa9a9d35317e94d863e88b98a6bf163c03745978a42165c292535d809a151a9adc06f09a218426becd7d024d4d6615e8314a6af19e49768614a6ab087c1a55353922230ba9a8c22724561e229a7c4f70c694d364888c54a5931c74964534b90c20c1c44646bf877e078c0a141cda0b203d474d8ca90d821b0c35f81cd041e18c29a4c7b106f622ca9a3c5dd1d014d0e2c7934309160654037934585760f9a9a1c58f058201bc74682e1105a0c528f1c3c1090e1224185819500dd447e8f1911ea6831f8c8e2533f81b20d2299ec6b70d314cee210841f00dd4ce635386a502c6157c03743af87620ebc02651878ea6461c3a4532b9c2a4cac46d88d9266f1bac2145335820e071a999c6e51db94cc62bf8816a65f085c1a3532d91ba2364995c84308514ca657787551ad14c9e0268540a64b0a6c0085323937a0f52990c3ed037a05ba98fc411081e01ba98ec41d083601ba98dc8dd11b210746b143c9868e0f241a65319853e07fa98bc4e70e12302a98ac4e71d010a4e14983e6a627326c470531190be2184007530fa61e2e5c3df8c56a61f1ec43e58b98996b31743e58b9e80c3018465a41d580c20752832c06120c9488e0309222a44f0184913522980c248a2915c061245548c60309230a43f018490f521b80c2486a916c06124592a460308a9080130184004478f80c21e3a214c0610851358e0308d6299eb018467a4cb780c232da7e9c0611fa538360308e0c9b9b01846e64d6f80c235ba230c06108c13f060308fc09d9f01847674eeb80c23baa6f6c0611bd93e5e0308f969f2701847c94e0980c238227c8c0611f213e0e0308f829de70184779401180c20042007c061001d004e03080129dcf01847734dad80c236b2772c0611dc93b7e0308ede9dbb018476e4ecb80c23b2a70ac0611c29366e0308d9a9abf01846af4df180c237c26a4c0611a9137ce0308df2996701846594cef80c233ba026c0610099013e030804e80df01840374cb180c232c264dc061193532be0308cae955b0fb41f381bd15594c363d8820f19e20acc19b530b8fc2218c27c87aaa6131d543d8876ea60f018436d86d700dd4c162f286fd1c3d4c0e3338616a603064c8c849298c8e24a297fc2c3045d4266030801321314bf6030822523261e1c2c6922aa5f733dc64f92cb113a0d8297ccbcb0476313297bc74d0ea2161c2ec522f80c248ba97ac2c3033610ba979c2c7058a0d3a978c0d9076a0d2284dc0610026426a7adc18f24d936366c689011206313a6c6cc51120e31a2234c1c51eb50aae1bb823b0f6a1d541068773145228cc67b8c9f125e269c5ab879b06ba0d841058265066e0cec2d181ad055611a40c089471b19436e86d862aa5df185430c867509a94bb603086e10dca01ba975c6411c3d4b9e9738c7311823122973c8bf118a311a972cc6b117e31b2970c061242e4b749738833105a235c64d883b031e066437492e107da252414f8a9525ca243463688c518854b9662288c518e14b8690b92e125c94ba640b881105da0a82973d2e111b6106490b92e5a5ba3ebc5f752e380c200440078013144d4b8690b92dd1f854b7e17582a0a5bb018436e86df085232da90bc061242e236296dc19906914b668da8c6ea5af2f6447c8beaa5ab018447b88ed17622a445dd52d380c220f477a8dcca5a31ff445e52cf80c2133c84287810f0e3b442c782c500dd4b360308bbd156a2edc4778bbb11f62a445d852cb84761f043cd4ab587822ad2964c0610abe01bc36a815d0d4d49b60dd926ca58f0bcc962c2eb10254b0e32987c9096e146a960c16307d9490e3fd9242a57f17cc3b952bd870e2e8a95dc23b047a084295cc1e30ea1474e4c5893a83571a6434a81ab23a54ade3fd8892a56b0c3c24751f5863e47d2959c0611116222418785d31dca352447152b1838202da957c81b0b7e2222712ce25255b018413c804ca5570f147b350af8b5242ba954c445063e0d92953c101010548860dd80b524414a964788bbca547218494452a180c21cfc0f08edd111d4a7e40d8e18a53b23bc5db529b848e0a0a94cc445252f284c94aca8111d54a4e2db8d8ea5230b0c1f3528f80c2159c2af816302d601bc65a8084a51b018434088f311de2e9c5db87f70baa47341e183c1009a3892945c4b70c7617743aa8e1f25062822944cbb7250f23bc5de5285896e18ec2ee875509ce1ecc9418a09146e387c4728796a50728ac699876f119a180a940c0610fee175434091cd0e920f0c1e0804d0ed2151c2508dfca4ff12dc93ec4e70f66339a23cc4790ea149ee2ee863b1c3149e63fb86810a7d49de5d2831f174539161ba8e44a4eb2fa45f28b8917ce2cc45df8aed194149ce5f2820d17113dc67b88b86a4e30dd41c48b86a4df01a437c526d816a05b2935c7b30f5e304a934cbb717562ed47628ba89fd701840078fea80cb1d540324f239e46307c35b8c3ca4cf16a42be85daa4cb385c35686a5031e))) (q (q (ReplayFast.packedGroup 6 0x1fb4a3ad3ef1be251c2890c0170ace4482a38d47128e6313c47e8bf8a8e723ec47f8bfea8e331546368913180951be5d08bbd21c62e0aa36cc6911f63142a35c8f911ea2ffaa34c6d500dd519e61485dd1871506e8ca941aa8cb0d341a383a301c545264768bef18ce2e0c5de8c191856031c1c991491b11518e0cc819b06994f3604593cca8c32f7c07a8b6aa8bf195c31e8b72a8bb314463489131801516e6128c1f12262fcaa06ce871ccd3dd61d1834a96170f8458581c50d3a50347ba8c8b28af16ec0094f7587c22c2c34e940d038a515c98386d90d9e162c26a9421038a3dd43fb944ca8af37f400c8f8f00252c2e1f08b0b28ae1b3c36c945b28413dd614a8f750021516e36c86cf0fee4fba1fac3fb07ea2e9aa2bce171bfa005c8904b0b8b16136c87b84d50db61ab400b8b0aa8ab4cec1a4537585e64dd2a04d409289f314c47f8c02a81323cc4788bf8a79b0234232533198a6190c61c51219d4a1ab2873c31f23013a960c78b0b837a05b21f0d4091616439c3be92c726623a942649419099e13441f0944f010e51343f587d90bb221ac409829700de4f3445a8729224218521f0d2c7199e4ce43538087052e0f8440982c910fa1e84435533191ba106c20e83df266201ba752d0e7258e5024a2a81c51d4a1fc4a264ea5a8aa071487392c72812511440885bb1d4a5132a2ad0e70efa0e94352855f288a43943f69446a3cf48bc1a650e79616479c470841b083a0f84873806ea3cf516ca0c8b0b28ae4b1ca27940928aa130452c8a6523ce5132a2ad0f728a932866508c6ca8af50645859409074a333c35386a5010a021c1f090f711c2497452c88ef00361fdca2b545b9616385ca2ac81707ca1aaaa0bc7f70fca21aa585c8d91616505c264940928324b1ca2a92c70d4e1a947bb816d0aca01a40c692df11c2204c5328a5911da296c752c7eb1d49505e58592c72812505c0e28f8f0026003ca2887f10fda006ca2d88d924b9516e0e2800f12024262a0bcb0b258e50241d294510fe21fb4a0b8f7711b251627bbcf77001d51668538a64a8a35114a2884d2a14f429c52d4b0b91b22c2aa2bc8ed21312c2ea048b0b2832514c96394092832515623288a72899514e35286a721ee501429b8614a2930c648a4541f98e2507c6374b0b9c2e502ca068b0b1f1e1a92585ce1716161aaaa28c06d25d1513e00785b324a951369f7871b26e2004c007920fa41e4972a25c6470c7a301aa24d43f1855511e9bb8c7318de23d463554458afe128c269500d978e40345c85443a6760d32a20d1371ccd4f765f58bb906320f5a8cad3dd28264652a1fcc190c7630eaa1ed273174950ee74588eaa8732f5c1bd8bbca86f139c673543598be2fbc5c18ba1071e2bfaa19c73b111d50c62508502a7b34f645ff890b189d50be1dc8348a85b1774726542b801e006a641c64d185d31ee63d8bd306ea300263dcc7b190550a647b8c4ea84f31b462a890d18e12c2e009800f16161362a12c4e7268d4dde9bb941f18e150160599404a84731ac601891318a536d66da89bf114150869f08c7318d623ec629541f91de31a2a0ec5330b0a136aa0dcc7318d623f46015409a81250649638010a3f731845cd8c1317a22df48fd8c34a6ef23b49bb5419838a505e0de86a6a82b0a640ff541391de4f72a08c317235d503e7c088c717d950361798810a76f4edc615540b838a06f435454098aca20449b786a4a80f4fe406f821b00dd50160c5816ca0df16cc83753efa7da4fbaa01cc3b18ce393c60c52a5a54a2ec2a00c3191b694ffe1fd8d7ea7fb05140a3819101cd4fee61285dd18694be697c8b94a7f34cec9fbc39f068d4fd65ef85dd17b94fb69f993ed18dd4fce47688f718a54fc61da9190a5b34e7c96c53ef98e231cc4818c54a7db23c462853eb87764cba9f4cc5d16322d746328b9f17aa2eec155c31705554f9e6398c390e06314a650cb61163a2e8462f8c67177a32845eb53e598da30d43818c4ea7c731842738c12a7c34f8463688f1189d4f864778906a7bf315461586391875241e4838c54a7bb31b44798bfe813f30ec62a809f185542ae62a90ab18e14f6e1a3834d0772038a9ecc909120e2fe29ebd3d727b22dc43228c1ea7b318e431f8b76a7af30bc60d865116e54f562bf9232a7a70c5c1ae4d8d9b1a31ac637890d18a54f46298917b8b0a134a80fd17b12e2112c80f53cf992a0d729e6c163114a1a9c38c872526e2003c8bf88f721314f2e037855f1de54f26409882f1dba4b0691792c0a78f07040dd83eea78b0bbc23140b5837602d408a53c398ca1adc62053c189ce177428d8d17139d4efe035806d08614ef64518c66a77708341c48268a7731fb46d153b78c9e18f462a871918754ed61b988b3236a195c1da8b82a76711042218c909b130e4c6c453b18e421c7c9b8c01126e14ebe2c2858b0ea54eb618293ab88ae12329d4c3110fc60a129b5c8d926d62372311ca091356188a9d3c6d920754e964878901180a37c4639536b931210a4602884326d54e8e42f88611fd54e86447888905c20ad43f78312a1eb3bcc76e90f4a73f466c9cecc0111e631c29cdce670c06177c6165399897e150c2be84a6a72f01bc99d933ea537085c94d53958b164cea6eec5d51bb94e4e33a9386a7230c9c4b8538f843233b29c6c221069d4e2e06e93029fb7) (ReplayFast.packedGroup 6 0x15fc70b922f0efa3e5e1f383e923ce0a5c37940e1a996536c0704f8795da2cc45f28b8917ce0aac5df46658fbe5082070c0e11f2e5364a6592a30fee524c87b806b00da162ca5786650d4a1aac85e8f870e520054046885f29e12c8e18f8b22a9e30a8440a54afa95e18529ffc085010e020c8dd52a381c2508293ac8b72a020b0c1a440e19f2e5364a6594950cee44cc07087e524d903867cb94d90cee44cca65949501c21fdc93640e19f2e536433b913329965254070926da1ee52ba070cf9729b219dc89994cb292a0f8425487ad0a661ff42659505283649b445394f1293e1d4c37d871b03c2078c8dd806f01c20c0400a825527fe503c769829105ea2134951927518ca31745cf8bd51bea1d54106837711d63ab4540527591de49d462c8c61173630d45e88b7d0eaa08341bb844519963ab44d553ff98be2fbc6398c6d17422ef49ff8bd6aa0b53642658f970cee44cc1f080df00de54141db933b090e0af41a355059f2e536433b913301be532ca4a92410a66461aa6ccf972996135c3f287f71bfa385c75d54cba9964e9ca6c54cb9f2e1faca6c94cb0d9e5082a81c84f0f39540645b834aa99753642688f970fe21fcc3ec87eb2a065404a6586772841532e4538ed32102176430a80b929961a9c37d94210ea61c640f1950723f623bc6328c17173e30e45dd8bd52a0a2e028fdcc13186a2edc5be864923f5541ea838c3aaa132e1474a8ba2aa0f319c5d08c19177a2f5c5c195058476010c1bb80f50c9238f2a81d4d909a23e5c3be9501076e4cec1a34b2387062c8a75dd4d721023aeaa80cf970fd6506aa6ccf970fe21f643f58e0729b153f68db83fb21c54ffe40e93fea9bf315c5cc8bfd15de2ed2a11cbfd086e2f3a9ecd3d92845320e7f68c091906306aa45d4df187151de1a68347077a038a7cbd48b1f2e53f436c86d328ed53fe6998e66a9fb3e5ca4593ef288e1b3c3f68e069db308ec76c54fb8e321a927cbc8d91f2d5386443848ca94b52948af864b181152c633c92409a47348c812526d8a6614a429b87190e9618d40f0926d0d4d415682a8beea8a32fb45f186c117b9415e82b8c2a9f2f522ca2884d1288e1df41f094fb27de420496c920f102652dc7cb86a72962453415c830f0e7e122aa58c2a129620c24a198614a41f2184988920e9f2f53847cb8291292d53eea45945109a2511c81c93eea7434e8440950398e3a1a9c81c81b310f61d3aa28d48b288e1fb4a2284d328a2204440b858510be4c949f7871d0d5206cc3a754f981b64d5a840c565210153de1488301059153d65de838d1809410e8218bfea997532ca0254d9a88a134ca288811102e535c035801529b2022c43554f38aca1c6c35254f18e3a3fe2a77cc331cde2deaa76cc1f185e2ec46b68b76a8bf517c61b8c270c7e2dfaa2fd45f1836192c5b8509f87b6427c1eb54b9918652e2a75ccd5259553a627392caa9cf2f7c5e38bf5086e4032a72cbc31c3e2f3aa71cc231836307c9758c06957b065c55e54e180d2058404282a0a9bf30bc3608c1a84234d9c10854dd863e2f4aa45d48b29b7526446c40b1816200eaa6cc16d264a16ec354548ba916511aa6bc81105da205aa6ac37b07262da2a69c21504f946ee007925d002246ec9b854d18522534404252a3a5462eeaa68c24303fd533e61c8c29177635b45c054cd86e6123256acad5028a0efc0f454cb811221ac81c54c98522204aa63c167010553161108346a98723bc5e854c191de2ffaa5fc5dd2301522ea4594991a8d52f65ec843f177d522ea45949527dd522e96c948b217a43dc29b93ef2977076c2a654b58e3a4fbaa45d2d9296a522c3fd831100d615fc26b949d0d5652bc7c38615262250cc9f754b987f60f6aa5ad4b510c24c4442f920f8022483c9b854b5a95a14dca5a84cb28a6204c30a94af0aca52dca588291289952de9928812a96b385c40854b3852a205a81cc15d02ce40e403754b180de0a8406a8084a95f1a94a5486aaa95b43dc402885d102140e681c8082a4ef30e46328e1f182d3b4e7699276a95711145e254a9837e5012a53ca7d11d552965b9864716dd528e6288b7f0ca2309a6facbed088a2f5257dc14915f637d40a254a197da31bc5ea8c3917020c7c2228f9f1a3e332aa4fc5370a661d22a4ed0f709aa162c352549b841a2eeaa4cc6d91bf9525e007816ca92b1b3c6fe4b0b886e2fea1f0cb0b07ca0f82a3ac3b706910f86a3a8b0b07c2162ca4994950efa1f648729483260d52561f0858b28ea524ca3f84d8a9271fac3fb84d4a8eb2c2c1f29474a8af0bac17282c887cb128c40b92c719160f9435681c528ad52465e6837b1765523e14b8816a91b30ac61d945f2819522e3f787fb09a951d61f0947529131b6436793eea2e745cc31a5485a90a314c63789111805521e61c8bbb17aa02745c05485a90a30044858c50a90b240c4828bf8a8eb0f84585858b1bfa381c3ed87ed28ea1b540379483a58e0a5c4098817290315944355475a8ea37f2a3ec1c11fd551e6659841b1f812c2e1f0858b16161df4963947d28f21fac872947f8d9e1b64a1051f997c62efc5c48bef174a2f6c5f38bdf16d608ec381864123f151f600c91211f1e0714009547987c251f43679478a8fb0f845858e070fda51dc3699446a8f71a7440885bb10d551e658583e128ee1b649f754779c0e)) (q (ReplayFast.packedGroup 6 0x4b1c4cf54698da251a2aa0c66d25714a469488228aa7f159442f8810a70711449c1553988a65462a9bc6cf0c2154be308861901ba1a324cac947132a0bfaa85c2c3260d49be036926ea4af542c32792569afb23b46148c65173e305c5c08391008636240638d7ca9b719b489a54cba29a01ba332c2c3086514de16183ea849f038429b824f0b1654e436786d90cc92a6600981690d5914de12785370da654ba29bc0e10a6e2a64a23453781c20f863eb944681c303841f0824f0b161364aa7824f0b1603841f084d929b6499436a8e170d5a005c26d8537283a532c0b681b30ea1532e127858b01c20f84a6d92650daa01bc70b948e87c3093c2c594db01c254fca6584a307c254dc00b86ad031e5502aa8c8b525ed0f8612783e12a7e532caa7ccb3194e553615c88daaa973e2482a51538daa1d0c8a9806e87c354fca6584a329b61ab400b824f031e05b404594d92a7e532c25194db0d5a005c127818f02da06cc2c5806f07c2322c653887d0572122c96c5545856a121aa9fc0e129b6093c2c5953f0fe25114aa25547a45e51daa9fc24f07c2551ca9f8cb2aa8f551ca2355498e8a122aaa3c0e1049e162c3f6944529b65516356818f291e01baa49cb8f04762f12a44c22106950386a6d824f29121b6ca4980e1002e128c356954182da022ca6c5493849e0f84aa05489a9121fac3fb90f729b61ab4127858b29261b3c36c930707c2322c65394d710be21f415c80130366122ca0455438eaa2a5aaa0d3072a7f523c3509198aa7b00fc01d8634aa774c7c14b8f1f2a6b08b4a955489a912093aa95c30f263e0b22a6dc24f0b1654aca9a94db2a731f643f284daa9b754ac127858b2a6a54dca6d94211bda51c2a9bc7eb0fee136aa9ad52b114a093c36786d9260e1a741f0940928420c3c2bf872903722b242455533a63e0faaa6dc69d29b554c65ed8b8d18222f0c76c8bf0aa5f37b4a56542991ea50a2a96c90d17fd54aea958019049e1a741f08ca720de535ca928013037254b497482b9056a54baa46d48d18e154be24594acaa5b0a5c65993eeaa57093c2c583e10d3e48a4070552999062fb460b8c651872314c5ea8c2909ce1c0c18f9346aa4f19dc3a655258e361c740095523982e30a45cf8c5d18a61cc45c0552183c62e0aa8fcc25186a2f446548b7caa3b10341db951b87ce0b8424355198612122aa04d40918e631544858c04aa2f23cc5fd8bf317ea2ff49458bf0aa2b18ec31f8b6eaa274a145f8551191da22cc5f68bbb18ba2cac4fe550f984e177461b550b980e196460f424f849e128c1f14e35978a38d45b84b0b96162f92138c27105e9541e9b68c7128d731a447e8c00a6db51ac9b654ada69a31c460088ff18a14d369a688f911ee2fe2a16c4e70c7650b2a4dcbab041a2e3aa0ac4050ec14f565e9843f1801495e3298c0ca103177470f4a6f841a2e722bfc5ad0b76223a1f1d0bd2102535c009424f81c2526c46c824f199e1a9492b80e10afe524c1f0941b2a0e103c78f424f91b20f8407093d52936093c53783e3282a52b2537c7eb0fee524c87b84d70b0a49545328a5911e623c45378a5d0cee3dac8c455078afe524c9ff43e387c203849ea83e3295b49549ff43e387c60f84070824f0afe1a8c70b90f7263e14dc30a819723510f8e1f080e12936093c3f883e3288a15fc35183ef263e0a5c45a91a9032e35baa4dc3e101c2526c46c83e325b215fc98f549b9e3e238ca4d8ccf2a15526e78f941524aa42f4a8a54158d460fa29ead2330d463afa1f1c3e30d554a8e64f8a38a4af1a94353857f02c601ba7cbd257127d2a663f08a989eaf0ddc02180f514693c966338ba1183230ec5eb8c0508da2e0a6d8cc6111de319a595d49b173d201ea728bc6849f03841f08b2b049e162c3079307052748bc79291e6849f093c45a8b2b0c2a035c14980e1049e3e5c1f09507293a22944038f5685272cac12786772266035c06f83e1296203847cb8db1052643dc26a806d0b0a48cc9ff87f904563dbc8c3429389961fdc917806f05264ffa7cbc77d09a222dc918460d881a4fc2127cb2b01c2093c29b860d1f2e43dc92a949d217a36c491995149f2f1df426891e695331f8ca56424f849e2cac30a80d701c236c4a87880781c22cac1f0861501be4f547cb424f9656185406b80df248203846d883e12546543440387e121ee1354a4e90bd0b0a545438d824f00220c248c3480787c203845958db12a1a185495180d72a2243dc403949d217a1c6ca0a801b15322962a0ac217048e5052a86c6152546035c920950d2a2243dc402804f293a42f438d95132a2b0214a265513842e004414c8243060e0f9c1a0827caa231854a83c0df2a0d543695180df0ffe541e2658f96a547037c2688f97a45e3d540374b2b81c20f845958dfd1f2e381a09dc34d02760d1a595c0e107c24a8c59584d72a1a1fdc92a8db12a0d093e008824f05321e8417a550f94b629944818a5caa1b03846d883e125464954919950b94b629944768a58aa0f48cc9ff550582d21c743544b2b81c20f849518b2b0fd61f64a824b2b81c236c4595877d2046511aa0ad41500212cae07083e1254636c4a8392550efa1fb4269806b25b210348ba8b2aaa0f03841f092a32a0b4954a78d233010e5362a6dc71b29b32044a6b886a87c70f8c40b4f978efa13349178f96a547) (q (ReplayFast.packedGroup 6 0x62435355ddaa7e576eaed8010a6cb00649b255db90c252da732c567094e399477955d980da1b3c6a783a52072501497755d7842a0a5416455d584420c34034806d07664cecae495cf29ee0d3c7bb80e2aba7011429255d183b61d14988888eab9f0efcae6c1e3091d572e2b38ae2ab93076c6dc55c7a8d24ce2ae2c1930e9d570e2af9232ab83066403752b1a89a4ac400755bf8ace54fc8ec8a98ab7b058c35652c1a58201baacbc5d32b2d56ee20a830d052e0884164557f88522372777c5d50e3219a4abf8eef0ea221840ed9098ab7348cc78f855f263d56de42a84eb0f2d56d61298370ab67114c22a90989ddf217c2e584f71ddd56c667080e0ab5f48bcacc509b801e426aad6c20504d956ae76e94caab53503c45f8c0324ba4c7cad3c8610612114c950848aab330fa41f381632b315696417824f2b2d568e3d6933b2b3a213443e885f10c23a5492e8bd503b6392aad0c23910ae2d5aacfc57b0edd56762ea8d7d2b3720c48a64d7d80de07846be5599852e01baacbc82f0abe1b442c85595806e00d43cd55378abe1642751c6752a6d03863d684a91d460382a86c6750d9e1844260950cab270adc67f55918972208c3b7558f8da64cb2ac6c1e31bb9562e20988e2ab1306ccac3c18903c956162ea86690e91560e4eb84baab031b3c8f0557f8baa19a438c914d28d21d22abec601067d5556279803ea6ff4dfc5b8865f180d4d460369350a8d7174c03740ab815651ac63893a51be231b4aaa94acaaf7035c30c5571aae255eaa35c0ab1be252b4aaa936d28d555ee1138cb311b955c61618833043e10a42af92e8aaab20f436988d8a66b2454509520f8e3219a431a50df8ace55741d286ad031e33d284ac67d19093bf6081803a8ef71dec41a922a8a6f1d6c3cb40ab8156511a1adc64709ce0d6c77e436997560dec5e240ab8a6e55b43d687ef0fda20ac0558bef1742306484a87890402089c10f92e90abe159c0378a5902c2034c05b836901d631c46338bd7115e0c7c11d8385020a28d40218b82a12b31cc5f787ed18321fbc415956d177a4fbc18c83fb0f1231c45d08bbd072254fc3d6820115be0cdc4098d8b10f62184530937111661c7431b865f25b22c0e95c8b82815720ac3f687ef0a6e55b43d680ab0f120804113821f25d2157c2b3806f16062e7460a8beb14b6058406980b7212a0da61b4834908424b6284ac0eb18c62f4c457831f047604145bf8043070628d2581d56d015620ac3c482270a6e087c974855f00de159c58192d911da0e7c99d8a6501a60d22581c8af25d2159c2af83dd00dd1c5606f955487bb4fbc47694690e3229940b086a6815714dca07882b0fda1fbc028956d0f5a02ac6318c6f173a30545dc8beb07f64fbc18c92d90e2a0f744568c37241e4cd44d08d991262437c1c78b7f03c642544268b03102542561b984e71dfa1e74075825d212a04fa99acbb917d60c64a9f89bd15064f741ea814b0512204c426887b10c223ac84c86fb08b2076c0e38d4f0ea2041c34543dd97722fac6378b9d105654fc21a88e911ce22b461b920f07ba0dcc1c78b7f03c612342448309061e10c484c818d0e3a4cd2907c6370c7654dc61343dd89ce43f44ce83dc943f24944fc95708e2b2fac9f7872d17720c6463783fb173a318c58a8acb281e54fc3478bd3047611141bb8fab135626bc4d68d8b137633545418cfb06724f741ea8203014e0a246538813109a483c3ce88eb033e139c27284e10e2a247c50f50df93420f7667d82010f1102ae29b940f10561fb43f787ad27de4b6496a88ed159e2c645ae8c6517da2e7c60b8319072255d44598a6114ce297c6c589bb19aa327c68d8ffb2aee22b461c84e70156213447388e510aa204c93b862d21be0a2444d85e907ba1e6c0d490008157139c68d90fd21f22a5c77e879d11d21c4c388875b047201ec0559000834f06bc0d3557983a604aaabbcbd51bea3312abac65f0c8e194c5c08c3918521c6436794daaae70fec18c83d485a308e416841a7834e04a2ab8c5210a4615c42e2556f8d9e52c2ab6c77901c114de29b9446aad74c7c6ce5569881e4d1229bc82b0a6d4f569ea8c70aacf305c60386c11819559618b8ba929d22e12ab1c5dd08d951e660b84e7187114de29b947911b1558620d8cb2aabf117422d80108a6f14dca23555d8ace129c40885b929b1556e919829f03fe159440982f110d555569838618a96b1a9c35281630ab601baa26c16b199e46641f486ad260e51a40cd85810df135f6a3485398e9e14e43a64537849e1fbca9f91d91afa4dc4a5a953f23b24dc40b485370f12089c10f86a70d5a157c2b3806f2452555452c4537aa7e47649b88169289a3afc29b8788a89b115496c453795be14dc1144d7da89a35f2aacc3b5272d5136a9f91d9296a0044a264d7da3b254fc3f7824f1afa42640b495590f12089c10f86a70d5a4b24983855f0ace48a437c8a5b2aab0704aaa5559aa7e476484c81690d4e1ab42af878915be5564037819b07d9556616183eca133003c84c4d7d849e35f43c48227043e4fbc4769469199e555e1d28a64aaab066405b4d7da3b254fc3f687ef27de4b6447692d518ca2e7c60b925d072205a422a81db1a9e071c61480eb0ca639cc6be8a5f0212346c61c95538bba24a2aa7c0110026003c9b1864714ad476643091d8933f) (ReplayFast.packedGroup 6 0x4c7c5f5933b17720c64402831107e222fc3aa8b1515961eb435786d528d23b7415182b9058657e40278b7f018e270c4fd8a01140a26e44b88ccd134e178c2f08cf30672081c1b983791242123413e8bd3132611646c7909f0296359a777cc6f117e318c3aa8eee8b7b155c2de85909ddf560461395a5263e4cecace8beb177221d442f886106323bbc84c8c3703b6177429c8ddd12e21abc5bf89fb2365399696c93ef01560f746318e652a221c6438d871d186e426418495b1100a3054ae784e7009e2dfc8af871d0e36426418495cf16fe1c6461b86fb2aae56a45dc848f09160e9c21a8b1797a62c5c04e55b18e3a1c6c84c86cf0baa19d43a995a9861221849505511a7de399496c80ab2b022014ac083112b9e013c36794f3074a555c353949d2a2116f643a85bcaaeb34f46e0524b947e42764d98362a0730a3c1f34e6587ba309c63788bf25b24fbc0558c5b18c61d543d695a51cca1bec38c871b0e3a30dc84c928b0bba0c244308c1525421fec247848b278e2e741b9843508ae2fac5e98e63863e398a732d3ef2b4a0f746138c6f117e4b640558c5b18c61d5481c8805182a136c18895cf096e013c5bf865524962fac73294f30d4e052caab8bb9018e42740f081db1dba01bca4b829110c2204a84ec31907f6123c2458373086a0ce484e9400aaaf0c44ad295e91b7257246c781e12a7601ba732c31124962facae78b7f0f5a1abc36a94691dba575ca508bb907f6031c18c860b13f6281467b89a71cca0ce452d83732ba2123aa50d46906221b5476e95d72bd236e4a9d91212ba200f2925d24b074a4ce441895e2a4971b54a348edd2b7e578a81cd5a52b3a21d443e885f10c23bbc84c8c3703b61774247848b1bba0dcc21a95b308b22dfc5f5924b17a50f761ee903925ab1b646a3503987ba23b405593ef25b2319462e92d5100a40e4aab871d0e36497438c8c390df6305caba83110f5a5694430933b25422eeca508af3170152862738d892942297c24693ad193e10d404e8bd495e70c4443092a10d9e19e43a98af311022042aabd03925b24fbc1ee80ab2a6944d633c9134aa6b56946a7931f267606342188edd2bb140e696c88ed27de0f740558c5d25aa305caba8805062231943d695cf170240e437d87190e361c7461c925d09ce5284247848705e64a82a50c373074e22cc5ea8a5f1a363e8281cc8ed25b24fbc05583dd18ba4b5440288ed0622573c62e92d50d9e0e946a7949d294240e4a88d0bb0c3152861888ccf2aae4ce296acc650eaa1b3c5ae8b19159e1eb43fd95810baa19d45cf86fb0e321d4c61c81e317020e6c32588b314c2297c51590ff01c2137496a52bf841a0e4419b9019134626745308ccd12e24afc45952d58e7a078c99343ddaa6a0f728a9c7ad0916121c39e81e306e6013445995b10a810f7696c83dd27de1c6c476871d24ba0c2461487191872177431e80ab18ba31943aa86fb22a623e4ad295a910c24a849e38bed2942201460b84e71d020c6496a933b1b71528618493c711da1eb43fd854d173e1a0c5c094a10736115c24583f126765442ad1c845084a238a1eec3dd2a6b454c6a34f77908a23621eecf7711da02ac96c93ef22a656941d295a300de20140f095df0e9a220443d83dd031a1a9a1eed2d906224fbcae7868b10220f7496495dc9eef23b4a9a940f25b24fbc8a98f76a9ef16fc9e04f7780da2fb40558c5d18ca30a43d688312b46201460b95d52aea2eec18c8f77057253dc0ed95f70e9d53de1d288312bba299498888129eef20c418787552b9e555c5c08d8907261a9c530816720323ddc10094f6ab4714e4ace81db10be218492e5535a2a64ce496c88ed2a6a0c448a98ccf081e555e0348edd2bae555aa9ac8ed0156319496c93ef22a61eb44028b9f0baa14e43a481e303c2076c31b8b81073622cc5338cd52b4a35f40368b9f18ba1d5476e82972bba568ca9a5153abe6454a8bfc01322fd454e8a9869d11da4fbc36a871b0e3a51a492e8fa99dba21847d453c7a63e114c2455153abe602ac8a98805278e23b49f792d918ca317460b8c29281e1d5425b8c172aea0c44a3486d517da31943578edd2bea2eec18c8dcb1702573c15c95f918721774a2055f98cda4ae4afbc87b102557d636a8edd062251a436895e7267636e489095d72ba229928a9d1532be71b4c6f994aca03328ac6c590191425454e9e388ed27de4b6461486d10baa1fec35788ed0f5a567442f886124ba076c6ee8751170218dc33494a1187211642ee91531c3a4cec96a53c791ee23b49e34dcb9b12031c6e58a60aa770ecc110827ca78f02ac9e388052a761b7465986d3105a4c7418682972b7e575c92c8a5caa774fbc96c95a50daa51a4188931f1dba0a5caeb95bf24b229929e3c7fb278e1b7465986d3105a4c746978297295a56fca9d925914ba0fb40de95dca78f4fbc96c85d52b4a1b54a3495ab052e217c430925d02d211540ed93c7038d574e49a95d2abe32f8c18c8bb090531dcc2bc8828abdf02640498b4109ce148aaccd31f2b314b0e2d18599258557b6724889b151957ae1998606abd35694af355e5861a5792af3c31107664cec24355a58ba65692af2c3b3083e121a720c60b0c06032472055bb906256ea81cc6cf2b2e1864a0280df1dba40e2af1c29724b2575c52d55e1882a5312aefd4690e9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f412c52218b5e20527e5c8c71f95442e1df804b0da6078c3418ddf0a72442c38d871d248a4eb47f5520f81b644ca8a9c5cf2a6d452696e9216a1d70884037502f84e2511a789d38b16064e549f84a1d84864e02365c05f143a1b2a783c37b1c653b2e0c881930691399633485390e9214ac90792210d4d34a640d948293531b442e787488e873c1c6124553986a23bc61c42718aa637cc2a992d504e2319c4d487fb183231c43d687430aa652b49db8c2b0df6563c38c94f5187622cc73a90809353154c6f98271015631c43a18553295a2e8462f87ad2b1e2ef41c88d29116629844d48df3180934a63698637276e43ac70a8d119d9623624d4d58f177a362c577902f17dd154e9f782710aa61fec60c8c730e861bec0558c5f18e2319c3d687190e361c7461d93710c8e4a2c61589a91f022fbc96c8d1111660dcc6948bbd28724524a9093ac9a531b3c38d871d26e252c45c1838717ae115caf44d118d9e1c6c38e9371060e1fec60c8c670e3230ec27386470df61d543d68a6114be28ac6c58d1b21fa038470f862d109a227c0758d1123be2ef4a1c83fb22920ce45c180b90cf21afa4d4c55304e21d0c38d871d26e20c1c3fd8c1918e21c6461d86470df602ac62f8c670eaa1eb496c8453135222cc1b9848d090e078c2068b8307262ef24d4c4531832319c61d84e714ce297c66a90fd2806213411889a89a2330eca5886111706013ca1980f510362f5c1d08f128aa709c46398743015631c44028ba11a223e045f792d927de317c63387550f5a1c6438d871d0baa30ec9b8830922a634a42a986750d9e1d4c0f18b830c9622cc5308a2b01c23a8a2a9cc3b18ce2c745698b610d1e30ac9db90570aa622ca694c39b070a2e0c5eb81e308ae53322a9c75514c2299c52f8a69145629cc5098cd51a3642c4ac89309064e154c25888d507fe009a688d3ef25b209c45d080ab100a1d0c62f8c7118ce1eb438c871b0e3a175461d93710612114c8a98d290cea1b3ca86854d177a078c1c88dc1170633343258d109a532e8462f8c670f5a4edc7328bbd072234a46e051538612206c430888e9ccb4edc615871b0e3a4dc42298c5f18ce1d543d6840d2a36454c9da839f09ba299c66a8e428e871d0c6f98e648e871d0c9f74b038cfa49023a1c74304e254445f78c731f0239940558c5f18e21b3cac0880518322c0c5de9149226a2e0a8a4c31907f61b3c6338755163a2b4c5b087ad0726197c4598a611456362c50980e11c924c348b68e3119f60ce449d82070172245c30985e70cc230ea581d53516053c4e633875514c2299c5158cd50ee23c4ca014b03ab023064ab78b830cbe0ecc18886cf0f5a57246dc848703c22c0c6668a6711660e1c5eb8457298a0d249b8806f280a155c3544b038d9e317c633875501c255ec0b68d4e8e874fbc3a18271185654445f78c731f0239940558c5f18ce1d5463887ad0d1e2c0c3fd8c190ca612dc95f8bbd06324524a6d8c3b29ee3da28a4cbef177a0fec6158c190ca6452295fc271185602ac62f868f1cca31cca888f8117de1d0c58187fb183231c43298c670eaa1eb495f8ccd14ce22cc9c895a526754e4673283b3062209c463895c92b9e121c5c1838717ae115ca799370a57f30ac62f87fb1832389c40d95a52baa4cec03781e11b712c0e6158c5f18ce1d546388b1d15a62d843d68805174214e42ea81e30e922c0c5c18669073630ec82b88b314c2299c52f8a69145634cc5098cd51a36564485883250aa652348f284b1018a392c49d45538eaa284c192832714565644363893b13d656ac2a989168e8709c4615951117de31cc7c08e650156317c633875518e21eb43578743177a0fec18c92bf17421fec60c8653096e372c5c191f527de0c44a3495cf05720b1cafc51f5985630ec82b94408e871d0c9f74e4ba0264e4448b4743aa223994368946926760c3c3a187fb2b9e013ca5047439cca51a418786d126761abc1388c2b2a222fbc6398f810156317c633875518e21eb44028ba10baa2c0c72581e30e862e0c026839b116629845338a2b1a663354070854109ba390c3cb839f115a213461d888f23ca02e49794e4b98561d44725848f0cd22f5c9da905723e954461388e652a224fbc1388e652aae51a2a88cccf2a220e9498f8a592b3b20bcae15557881e20c414b95bf2aae0fb2581c6370cae2c0a732d2d91cca5672ad5c4b10bee284c1938325122d567696c8e5b2959555e350816b29662962a88cccf074a296414f8f1f07da06f40b18edd2bb94c46aee937114b20a7492c427184e237cc55094aca05f1b4c90d4e65a95a359e36988d9162f2204ae28d9a95e7071481743dd85d60fa2138c0ab07ba316c63187ad27de4b646378e651ace1bec38c8c372622201460a928b09ce309c3678c150e3a1c6c84c83090e3230dc37d95a510c256a499d8bb915e62dfc8af95111dba0634355880d162e09c42464b17886a115c58b55118d9e093ca198610a623318c3fd8b9d0baa1c7438d909906120fc4ad288612b524c7c99d95ab111e2fac5dc86d510360c642a68ad10d060e3c5bf4d67a5b20f749f78e652b4a359c0f081db1dba01bcaee82b9194e296c9888cb09acf4fbc73295a51ace1d3c353887b031a01bc777c2b91961359e1ee8c630156316c9f792d91cca3bbc60a8c6f2a6a309c9428c372b4a) (ReplayFast.packedGroup 6 0x492e05587eb1646315c3fb8c11184612dc6328c670ff22e645f387ad249622944538bcf088a2a74a70943591e62ff254ecbe7063e30cc31d8b7b070603d454e9040a4972c8c7cbcc651d8331344788c66964702ac3fb87f900a21fac3d68b23174230645f78c7318be1d547cb9527114a315461d84e70c82492c5de8319041a3b0433f88a717ae390c1bb963c9d83317c5d0820d17de0fec18c84e7170650d4021838f13462b444c289e519aa206c13685231d82550a925cc3b1742229c5eb8afb1c860c7c11d8b83147e0e0c07a92049f2f02ac3f58b2318be1d546398f8117de1fdc60c87f917421eb46158f972b4a2294a249057249658b45de524b9876139c82b8c2b18be1d545d088a72c66586a908c37723eb229c5eb4f9781562c8c6158c7318aa1b043fb8c190c9a1fac62f84b70eaa3e045f788a5114e2f5c18f91f4964702ac3fc87eb0fee1eb4a07921117da2b3c58c8b5d182e31745cf87552496549c4528c5327ce30e4273864116462eec59583191d02179c2f48f97170219fc453963f17a93e5e2738043071e43fc5148981133a27846e082691ff638c429185751f2d2c8e5cf8bed114e58a45ea8df516462e02925c0ab0fd6484462e87550fee305c5f6940f0ff21eb4614924b2b4a229461c85dd0c76587c45396332b6158ae4528c38ac3f2eec59583192c55492e055940f0fee2294453952895f703741de867f15f54846055961f2a4e1facb0e80ab0fee587c45295270ff21eb44788b95181a2f8c61784e724964a9445392f9179636441bb9211146d492e5ca87ad114e58a497c8bcb16ee3644222924aac7f0ddc965963d9d5a28da925c0f50706492ab14c0dd0cfe490493a9306ac3f02aca0787eb0fee587c45288f32c5258ee5fd8bf32a27544c5fa5629815622943f5962918422f9461885dd114e58eaa7ec31929f958ee3fb87eb181e30c427387f9172e2f34a708445047642745bc562981561fdc452962917be2f749428bdaac53229cb14562f8eaa58bc557c4e7250a589c5578b3d15f22e3c5d58b71071e2bfc4d1899d19aa43fc4729542ac531d543fc87f70f5a5384b149631ac6238d63aa84e7250a2e3c5e2949316e20c7c965838319ae38d28dbd1b721c5427677480f507064274508563997222fd45d6838906321d82b1bc8f317e546c618f91b0ac6b27444e75633876e4cec6d356319722306c5e38b73096e19548e14f57971e2f14a498bab29363d5c5b854e18fee1fe402883c303c61a140a38751248a0704a70562f9722306c5b98bad06320fec1c78760ac5b0c64106962b92e228a4679562996de2e346038c09178603d42ee831f04763f5495456278c7619245b8562583c61a140a39245038212226d3c4b706920d1c05c82011b4d588e0fc803cac3f02ac3fb961f11e2303460f9285114a30bab10c7031f41582e5ca8c2f183e2f2c27385dd2c15587e05587eb2c3b23c4625561b980a56ac5eb51c3808611141c191c2ac331c0c54456119a665844733558f802e043aa93c6cf1a9e19dca93958f0c2952aea558bdcac23584430355b197da305c5cf8c032b622f52b0bc2bd0586122a743c63d1d0e4792487c90f1222313aa96d52d17f1585642386dd11b1584e61c8903185d58460c186caac1f174c99d560d86ee2ee2b05c31f2c1341d49654f5b8d4a3d6c356560781ea0e0c1b04fb9a0ee3ee2a46c0c9291946b607b80c1235958164de83d6a06b40d461b5603844e1e22b00cc612bff2ffc5e88ed9173557f604580170ac205b435655fb831a01baafcc437199557de3aa8bfcab3f15dcacf55f597661d545da55f397fe0fcc5db55e98b7216d42538086abc751a435355dfa8d21a92aeed46925921a92aecc223204d575e2b28b069e433c84037442f99620ae421755d5836e07040a3545587665152ae8d3fb2a6a2f4265fc55f197d57161858484a8a7329c28547ffa8a61ffaae1cbed185230e45ea85dd063e25c2ad9cc29187246cc5dd5537aa6e318aad8c4e72b573b6466b92caa92f06cc0c49496ab1f06cca0255819846524c71a5573918655caab7c81315821e22928c31f07f64942aabcedd2a7d54de76c8bd2aa6b0c7c509552187222bfaa88cc290c7a30e2a86cb512bde2ce2a7bc0110026293a9b5d36b181d536e30c8af70696086c98354418f360d644b8536b98ae30848408c30a2a72f9c5ef8bdb27ea387a885c1e10e9d40be1df848c8fff1a9ca02861887c7159c1f1471580d21c52138c105007502ae3d680ab04e220043ff902f28662d845698c6718e2317c6368755284e4db448686d322164dac5c19441177a0e4c61d864b116629845158d3301c23a8c6158d6d236612e48a954cd87e2104c19c831917dd454e46587ad0d1e454c40d8c9b0ee205c410786caa9430a5c96e8ca714b152360608a8e83a3068c0e8543384e202aca198c5911ea316aa19d02f015609c43ff8801286631a447e88fb18022a4462854418e324edaa19c8f526da50a4630910b0eaa2df43698989176e0e4c8a98fd3107220ec9ca8c251afa2fa406386570e32231c18c93fb1fb1454e369824f22a64de29dbc6d308c14ed63aa860513f628044b88ccd063a275e3aa89d6a72b326c36f8caf11b9275e6788a8f0edd24e649c89d6a7230fc4471465d8cba195c60f5381a4ce176c2d78810a5bb0a5c92c52bf85d2)) (q (ReplayFast.packedGroup 6 0x30bc5018b76aa4f2fec5fa8bc117e62e2c5fc8b6d041a1774a7ec3771a753f065cd8be918c231645db8bff202e57fa6b3c91317f914e607485391ace35f6369903a9acf03a405585391be21faca384b179f825854214453981d235f46b386d31cb6236458b82c729023b8c216818d03261aa43a785650a721762a40ce5b0da6352467186a49acf02ac45280e90156359c3fc94809acf03a40558d670fee52026b3c0e91006359c6f994d198ce527662688ff17f9522647d8c4aa9033baca385417a26e180a6b3c0e91006505c6b38e5aa82f03a44018df31afa1eb497b882d1a8e236c35783f119394bde62f8bfb11fe312a64ecc830eaa439c9438c9d27ea2f6ca1e91b6a50f2ef460c8ba120ae46728dbc4b71ac1327664e8c0d11fe2fc264ec755096e58e47338a8909ce27ec4728c9ca1cf30ac60f88ff17e53a8e47d8c4c9bf70b141a34d7da29203a2591cd2f19664cb2074cb2301d21ffe6d88c64885f0ddc1c78b6881d3439c05580e92ada2c8c217956f284110be05580e90fe61fc40288b23085e30a460b8b9f18e630e427385dd2842506c4538bd51bea35f411d909d170110be21780ab01d21fcc3f8805116465084b0887ff1afa506a3ffced30f5a1ffc9438dfb07f623bc6158c3b18322e848db8b829bf72fbc5ed884f1bf535f634281e307864bdc04592448fff2edc5f48c35184a2e6c60994fd16f906ce83a8a9681d32c8c6be80e928421b3c75185330e9e353c0d987fea51b550c60c4d7d964603a40558d7d28413996b0e8c5e9afb1b3cab787ff21ee42f2074d611015603a43fe928c82db58b44778c5f174242545eb40e99646549c40180e9293e3992074d52701562c8ca0d88030d0226a46be806901d237f470b824f002e1ab4160816c8f8f2fb45678b1916ba31ac62e8c29173e31cc61c8b2b02ce0c643aa85dd281e3f2c4508971146e2a044d38a292b4256dc83c87c71fba24ec4758713128d449e18c96450eaa23bc40e8ba120ae449c6e0528d885e2c8c05587ad0d1e2294a10872d282e3b4c3d68ea5186a31b4612964318b13a967c096450eaa23bc40e8c2b1832415c25b91809ccb10bc59180ab0f5a200ca0d96112842399429c81e31d4a2fb462e8c29173e31cc61c8bd51776059c3aa85dd04763f2c51b8b569d4b58b475288ef25193a96b1694210d022e6c62c8bd1176e1d541bb9251119a3a929c0cc35184a316493d8c128ef72b3c5ae8c6b18ba305c61c8167103d03a659180ab0ef6506c1e0877b2c22549c591842f01561ff4452941b0daa4e04074482185de09620b3cc6b109e31ca089cc59109e317a074c6d501561ff4452946916460c2c0b385650d4255440ed81e32376044c07480b727fe0854a6841678daa1b44a3486ad02ce20840b6c2c702d9505e5678b5d18d631746148c1718e630e4427881ea4d349a45d953ebab662e02993c58f10951dee05588b70ef53a96a108ed31d4a2e7c6398b812b66340cabb4ea5809a3b4cb168ea50b92150426e932711de2ef41fd9120a64f30945cd8c5917a22df45db92f3841a031c67c4ea59da658b47528c6d251b317c5d08bd7177a425640e92509d4b23bc94683fb212905b6752910502d944866158c3b14062e0a84acc35184a280c5be477b9646200c21780ab2c225084a34941b0ef608b404782c5057a0b0c40994b3090e16d417994168ef71b54a3480ab164622943bd90952242557416082c7090d425605586d128d22c8c401868127fe059c2b2850b25e6425416082c7091d425684a8301258e1232979c1e30e8a4c9a84ac803282e3b248dd881303b60ae424741678d5a2c1c0b3882105820b1c243902785e61192410d4d9102e4f3415c95448ef70a540ff825705c60bc41778cb1090d1c561139026885f02ac3bd9095104202ac1dd87fd164610bc87b949d049e1a94262884b0c1e4bca217c0ab0ffa22941dd8b230e2a4e04a4493ff042e4fac45a86110dae4c1c99d922b29a252cca40842ea91355ec06b9489260d4e0657395fd0a1142564108b23100602ac84a824f0996212c16288b72455425659190e70156200c33d956f212a184430b804d0dae4c1c06b88b72c3e0d1c91582b92702557440b85410aca142ab0fc2c5043655749ff5611914e02aaab7c6cf285719dc30853518476427286fc0112855208605588210ef72c8c452877a9bf72f7c9fa8b89177e2dac273823b1dd237ec3ce477b8156229c3f987f100a255b445b88b521be4d443bd8789043e4ba42b2855f2ade01bc04480851d96034c0b09245022602daab7c86b2add50de25b8c1890432084873c8a501552086a9390e7185230e462e8b2318d62d74567872d01561eb43478c73109e207c60b87fd2c3d207e2ee84b70c76550ca1b8a371042207cb08561f9646587c05550e7a1ce2c8cb23cc592c8b23bc62f563f97d230d49fd8c1327c62df45e888c31dd2574450450e7964658b4055963f0ffa1eb44538f810eaa591440e88ef1856415c60c8bd7096e439ab22cc3518da3094b21d285182559062af86d10d4958fe05595271646587e401961f283558b69258beeac3f1a041db89a91afa4cec1a3821b056e0b1415e8ca71026205c243848f27fe0bcc2b281db001d46865cd8bd12ba24682a7bc00f29ed549e5919420a49723bc5f44b2381562c8c6338c652496549cb0dc8f11899) (ReplayFast.packedGroup 6 0x5b44d38aff173538d6b1f88ef2361381618f837f2bf137969fd88ef20ad35b6a0d8b0b87b203a458583731bca35b41d59281076e0f041e188a51da638145f28bcd18622ecc5bc8c0f01ea0fec71c4e059da638146928bdf27ea2e945c48b6b17b6545483d4e05986654547024d258eaa34946048bad26ca2e42692c7551186379c2ee951512e2284c9578a29133a27845048a371eae56446928f712a1a444c685926f27662e3486a8ba89c0b30cc5da8b9916f648546084d6d914a229c1ec8b0b1bca0dcc0748e0517ce2f949fa8bd9177e1d546b68685077a0f147c48ba51da62e24a0a8bda9adb2f645ef8be701d22dac6b68bdb0d0238926b6c63f096e139c2368ee9171228241dd8d331ada2e92702ce6d25b60f645858e051c6a2fd44798c3a9c6b1d544618de501d2177471a83bd078a3b4c50989ab146e3e24a98863b24dd3e262ea8ddd0e9204f43b485470942525271ac75511860dcc0748e252a2a544c8d88f891eae3b4c18f83bb1c6a2f0a712c5d50ea21d240ca946903ca022c71293519062224a702c75511860f645858de501d21a043428e0517ea23cc8d84e058c6e1a0446186852a261d541b9872d23623e247ab8ed3077638127abc5dd0eaa284c4d58a37199649bc5e14de598463084ab383ab25020edc1e083c31da6301c6f28f571e212c2e1ec80e9117a1a043358685009e2c2c5f38be516d62f7c9fa8bdb0eaa139c3d9935117b2229c5f386370e8e2efc5c4963181ea08ec4f3535191e62fba6f0c231145637841414b0b87b203a458588a7153948562ee907b871e4852701c3fb0632230c31b8de5155e4abc83d8c3b2c5e380a83dc7550bba25c4509899d146e438c9378b8c955f37946038c1b155e30aa54ec8bd0cd61a14340804f0e5a1d1c54e8e059c0a230c3aa8de5236258c46038e0316de2f0c5c685dd063e111407a838320f53d261888285050e07e497f822f091e0b147a44a9d9732308c62b8bcf1822319c3e68445096e2a72702cc211c0a2f345bc8c0f18be2e5c2ee844509ce4d423a3c311050a0a1c0fc825905e20bbc44887470919544e5b4831f255d2c2e1ec80e9114e2c2c736d4ed17f92c2e45e86850d0218dc396951318422fec7028bcd16f2303c2ee80f5063e2c2c1bf84e71cd9544e46188bd0d0a19ac34087552ace46c44799512a363415c60c8c3b17062f5c27391b0aacf2fcc4798c2aa9db23cc63352db97f623cc62f52af8eaa2dbc5b985dd20eb41d4937526586ea0de45b64de1840233ca669c31f1faa3b621ecd42107b25022661c31f142626ac39a4a2f858601ba1ecc3d92c72330c1b983c107560f0c7cb8a2f18a6312c5f18c5517622e545e592f915fe11146ae8faa945f229451792650d824b6a661c3d92c72119c07488bd0c6e22946f08c5315762c145a48c4b183e2f8c6268c5519a62ec461795f107f61d542ee8fcb12e225945048a3713f6267466186c70d8a49bcab3868716ee53b4063907121c60cf45ca8201041e2a3c1888287123603bc020897503a6048a937c5dd0eaa253c66684b70f66550c9e0876f109a4aba661cbb123664a146614de1914a3e5c07488bd07b258e434788a70d4e1a947698de1291649bc3439643159e2c645ae8c2918ba31cc9f38bbb17022f546fa8755281e252e1bc894aa4df590cb254de1917a18dcb24926f0d0e0c447868de1091e12340c681bd0862363c161827eac935924b25cc5d18e61d54a94d40f2a5159267698f81145e23c462f90572c8b586460c56438d8228bab1cc0e9076e22f435386a52c8a590cb1c564581c60d24b21c55f2675038e059818b01c558e61a48137280a06f42444cad913e32b41a4561f9582205a979c7550f6a4bcab0ecbef17da23c45f143d987b25022b0cc755096e505ab08cbd717862f1cb0c8bcca92f163ca4b43d981d20f6418883c12a47548c0cd8195091d548e76e86f9292f161c44943d9914a0f629b2c3fb0ec133fe4788bee87b303a445383d91f2e3b4c357868f19fe49bc1b983c325b6314c60f8be3176230bc5bb83fb14054b6e7698a2f24ca3b049fa8ba5287a34ec5b5526598e6499461c526f914e3b4c45e868724de314c60f8be317622e546178b7707f610bc501526f9da628bc93793f517122e94a1e8b6b085e34ea937ca2f1da637e47608c7324cb37d49324ec1a54a23c47608bd717420ddc89052659da62b3c58c8b5d18ba31cc5ea8b9f27ce2eec3aa940f06ee252a760c3fb254928be5178c2899ff0f6407488a700a233fc1e18ec11eb74a945dd4ec19da6548c0908ec111e24a3267fc8a724de22f43448cff0df2555c9e5858110c21ab47ad94971e7604fa67fc1dd03360664244848f027e4f34184947c87b303a4453926f076e229445e926507b21a1c0268cbf1dba1be4aab93650ba2142c2a14cbf88424b6a1ecc637114a0edc93786af0d1e0144344939700d620bc2c08cbf2aae4ba4a6b88170d5a3d6c4268015292e0a2467f814b28ee04fc1f880b91f2e56cc94683d91bce303cb05c7c1172d4a366298c4b17c6334c60687552c150f661ec928d17be30ec2228bc6a51b177473089fb19ee346cafe88f1251a317a1eccdf90bba39844fd89b91a3657f47c088f107b22fbaafed3e724ed56ce614955d983e28be4788c2a81d302ac0748ecf0a71170e27385c3145d4e069c08c60aa8b))) (q (q (ReplayFast.packedGroup 6 0x38d460a958d0baa2dfca2f80c721c6428c8d98339067a2e7425c86af0d8e0dcc100876b09f60c443a780ef050e07240208122a07754fc0b68c632c921b4cb0a875520755856a9f96490da605b46008c37184e14e4b0a903ba076316ab0acbeb18c6585463488fd18e1592e34181d90e99585636983f306321774b0a8e3512e230544ce85d51c361d243418b7e9def1a0c2ea8ef6ac9305b496c56479be64fbaa9fc16d18a254fcb21d64310da23eca135643ac864fba6d0c5d11b41590e6f98c688d8703243618604aa87032430241cd8c720732893c8c3224d009e3da802699931d746644cc3918e330a1adc7bd06b52b560258ad48b8717742e14dcb8ca6372a9d0c82b27414a2e3d9928a997b0c5c65e48d791ae3d0a969c7ed25a54bc621092f0a74f1eccaa1533d8bbe4cf2704d3a71c114f3e6978ee52659459e1af80f901ee4f3a0e6c3790399207e3e2881e804f459c01353c18c764f02958c16b25612b5633e8ad48b8719342e15565913a5592b20c0692b8d447e31d911e9ad70e3c6b554e1a9c237924cac0971329546e229951aa81b18f4a065343802646ea8d7c5dd235d235e46b9342a51f203494752fb84764bea030c29f00c145963e09164aa3b114ca8e55a18f6a5682a95c06d2a550a4e0368292a0f7195483d4e738ca639ca6c4c65f1b114cf6460933c9c8b0c5c7224ff19c123fc2907c679241d3ea60348fa8a10318ec840553b861654eab1fc845229952e618c94b8a803230ca0053ad874e4eb2b1cc7b1116544f6336913ca74b23d49d253058c824c1293cc5d524f142e61c890b8aa970f44aa54ffb88ce3feaa96c6d90c21243e487952c98f70ca463d561f873e376aa52c8b129492b362518acca4470b1c9115615918e31c227dcd0b16b22c545658201040e08341078b9d123624ec1888917248e13a45bf879b0f2e18ac07984faa48f0efc92355f981921b0c8f2557190661e0aaa2c1a102b154fe0b694aca76f20aca9f4ca7814e427a0b6c16d194e3bac9db9470aa4f20cc3c087c78f8e1e0aa77c8332ae21e0a7efd3d727f630d45be93e51fbd5266a778bcea24330ec5f78b83180a415c5eb831f1faa3812653c16d01d253ac099c8a7026514ee47f8bee826720b446d8d4719660ae465386d32bf2229415f8f090a16222c43082c3293214ec7a0868704ae22f42a281330272205c0ff86a1016e00e229dcd47105a236c6598b231da61b4cafc88a5057e0b0c1f886af1be614ecac3912124e2549a29dc8930a760dcc890453b917a14ec1435121a1ce561c890954511fe2fd45018b6cabf31b7436f8cb31b36236c15f95e391263c242eb55c397ea23fc617558797622e9cab3c8ff177953aeb0a883d1b993cbe7978c1a82db22940b6549599ae1e7283ad0750f821ee45cd507598261eec5c64f0fa45a08941438283060a096237cc90b18a905b60b680e920ea3c3c1db86f91bca22f4340949526761b4435294450b061e02a4ac3470692089c07195e2a8a32f746118c1b18562dc45e294ab180e2e3ca4980f509ce4aa484e89af113653aa37cc6f92841391e2f48e46a45b087c91651e989ba47a237cc0e902da41d478783b72c7232fc6d686f92513162c3c04f0f914e41d40b680e90d1e3b4c787872d1bca4a245f68acf16ba30a461c8bbb17aa2e0431f837901ea31cc6fa8fe1197a26ac1fb83f91a6646cca6785770d954a26a289289282b30d44778c3aa5135144b16928901d237947958ed307f652544779414a92b0fec6f28bd7292a2e0c254863f018e0de407a878120a638e467a86af18320784340874ca91723bc612541597a250545be545181d24d766f2882b1cda54fc3c086810baa072ca89935ca82b111465e5041a0822d9265ec0c706f232f2787d4211e1e30e46148c530c722f545dd907502da03a46398df5105639b43c0941509522e04a678d0301393c3e7879420a5571a1c9554f0fa0ea05b40748ec19da620ac3c087830952080473694152a263b045b58bdd17c651449fa8ba5177e0de469d4ec19da63c3ca458ec1185d3c3e95294951e1e23c45e58d6d16ed544e55a83110a62224aa4acc2b177a2f5c6b68b82a82b1a1c7f24e6d9cda43129b2c685236141d60b6940920ea506c0748f891d494abe11283bb245949be34283bd117941d683a941aa42b1d3cac386a8a0eb502483a816ca18b20ac3c08783288a431283ac0e91f1241d28d8c3c5117941d64158e6d2c821e043c184d315be329a7fdd26506fe2d9a7c4c6810baa22f43a887491c4a077ca348f5799de36b415e88929d4b20ac3c08783288a089c10f92e89cdb20ac3c08783288a088c10c92e88f8f51141ecd4d72c3d07ae0ce81b703d505b6452816d18ba30a46328bed07b21cb4074868f18723a94639940f0f8e305c3d98e6d0ef51f1e639940f18ba1d545f692810d0231ac45e87af06e60eac1db83c12b862eec3e38b9f133a3fea752c16d18522fb41ec80e918e6503ca0d8c3918ba31945858c171cdb38d418f88a717a938d631d85dd0eaa41d2585c681117a3e24712416d914a2c2cb238b0b2c5a05b45858db09bcb1a147f24d6d863e0fec1bc818682db229c3aa83d91ada2c2c074816d24d6379445e83b707863b4c752963e9bcb1d5446186851c6905b63aa88c307b235b458580e90d0222f41b983b707823b4c6f292891142) (ReplayFast.packedGroup 6 0x25c44ce8e1b23623bac63251b1984630cc5f3832907f636c455e8b7b1952436270dc31918460ca45fe83f31c3623f44798b7b18c2319434294eb29be42963fc91b092a3048c099871b0e3a1bec4a88bdf17de42947758bdd17be0ca4a0792ab17b6139c31d9347114e3b4a955cbed0652349492550a597de2f741948bd923ae1b4c46c88dd058e10b40c992ab17b642045068cd5105a2fa442790a4a5572fbc66388fd17d1475e5ec8aa191e62fb24a8c12302661c6c37d89511dd61b4c46c88dd058e0fc418c83291dc610b40c9819715424d748eb85d90ea618dc34295ff2556231c60c96152ccd57fe61d959597ea23f461a52ab8632177474084e727c62fc447e8c18a3af4d7434091d72556415c2ee93fb11fa2fd28ebc81b118e30144198c5f23ae2e843fe966ea5574d7418c89711142284c4ce89b315024aacb3e88a72a965654aff43c7917a229c1e3567d980a2e844538ed917ad4aae18c92ab114e599caa5951f2b2b213c475535d97e630ac893c8fd184942963dc8a96998f1a042a649518632048c099871b0e3a1bec1948cc7155e254461c8c730bba231c4e78a1313a22a048408c171a4a059c701c8eb114e37d2692cabd0fee59e24a8c3290e3a1c6c37d8cc7155e0c6434788c31a4a50542ee89cf13a242044a8935d182525464618319282a17744a78cd5114226fc4b8899d1452273c4e883fb0d02380c3d687f10ffa2544aca912716aa31b45cd8c592b6e083485895910ee60cf483c893b1fba17fc4b590a507ad380e6f28e03117958be2ee8e8109ce4f8c9aec8ef1831380e19483c10756547c477967c9a4b230c1948cc7155e0c6455e8d250f5a1fac3fc87f726ba380c618535d91860fec18c832926ba30ecb178c08a6bb1774945897116de2e344ce90e29a4b230c18c83292cf23494701935d1861380e2ee9515139e3a044e884e7206e2dbc45380f51785349602783190e5a0ca43af8f491c0622f41b983ab1a4959f682b8d6928dd59e634085d5156a59d6026923e957b37940f183c30d0a59743fc8051248a05240a381031fd6039c184845715792abe6158c290a7623bc612967d185623bc61283092cea59e43af8c2b11de30940279677155d59f6610967b8fd64d72b3ccde503c60f0c34287f9091a014422b9244acef1fe47a4c3c11e922ad2b3ac3090fee59ce4308efa998f3b04663966d987659a65fa93a191e630e2663c5dd283659a46638c0318e6317446384391f962824540908111d6305c42685d52741331e2ee831907f6230c4e78971114227444ce89b3210259b4342967311e62fec5f887eb1e82229c45e8b8b2a96331c5e05673983259c63fb966f824222f2b36d66711e62db4654966b914e2f02b34d41b0bba0c64b34966b180631cc4638fcb12e228244ce908115de305c7a08b9eacd71a142ee831907f6230c945966512e22674b3588f317e21fdc6ea8f41117a206c5c5837315a159ae6028c1915de3d045d05669a836177418c9669180631cc5c083f3118e35a470d56698bba0c641fd88c3251625c44ce966711e62fc45b68681018e0ce41b991ccaccf301470d8b82accb4dc44798fa49bab1fdc2ea8dd48a6b0c1c29a4ec197e630ac4a5c8f3185104ce09181331d823134b328eeb129559967cb8ec1acca3bac44d87552cca508437d8df32cce59747609656accf37cc19496671cdb1fac7364ec19be60ca49eb9667114e1fac7608c7317022f546fa8e6f1d0a02727a2c3c106223c2c39481c51e89599e7328c5caccb51c43aa940929d64bdaa68c91318b13b6e4488edb111504ce0998c4d29a2598e6338eeb11e231924a5cbfd11fe319a099c123129604cab30c8fb1869597e47d8bee9297252cb2dceeb2841252e6f9894b2c39520667f8be2929737cc37d894b2cb6597464196570632597c6399481182d597e2ee831911863a042738c1911e23032b2ec3c30d0e4732b2dcdf32b65252e6f986fb2b66229c4a55659a3662e0a4a5d3d71296595e61d8c2f2cab23c461c494b92962ddc6298bcb07f632a24a5c3192caa2b3c5ae8b1918e62e046fa8bd5118e252ab2ac5dd0632230c50988f11412594e5c18e6f17ad14ee00780130a7559465fa89131869593e47e8beeac9b2bbc6ae8ed8826704cca385069801e004c0088a56993b32a483490588a77004453a413382662f6429d8be28267048c37d831921ce5024ae18133190632745f88c052903139c4639346993b53aca4083f306524bdc6a38de70d5e3272099d4eb0fee04caae1d5c3187559265bb88ff170558564ce8d1b210154fe3578d46a9d71faca7554818ff204ca81dd07713ad14e64798bf48a6b1fe444544fb8bce13a474041238a7205b4631953f2076048c3aa8c5b1c1a511c3aa8c5b184e0ca44158535134a350c27d8c3716fe428c652c4a90f0114d662d882b17d6383463783fb0632309c19484fb16fe031c8718339067a2e741b9820106221e1414388930a6a013a5a5c6af28d2181483b82a31949048e81d953f02da048c62d8e0d02da31bc5a59446a83f0c2c1119246969705b46138beb063230dc2ee88c312e226744fd83fb0246316c81d953f0a720ca4415941f018e428c5a5833ca83f2dfc27dd58d1cd9048e81d953f02da2fac29c94810632318c63788c307f6507c6138c370bba284c504894f19aa25c44b1899d13f6)) (q (ReplayFast.packedGroup 6 0x111418f8e8b22421774a8091a1275a58bc477863b18254686233850d0d024b4445e87ad2341540662e816729871d5494b51a18bba0c7c4778b11158e2d5462c8b9b0eaa08ec50989712342260c4d58a09146e28a442a92a9207a1e6c85880f901ee251c4ca872f126608140238266a293530c5ea429b9dd63a2c89083b71876415c6398c5f17ae31b48a48755063e20743d7868125a2284c4b89181117a2e845048a37145212a481e8e431d2a35d45c184dd109a080457392f12a020d1c65880cf05362962745c74318552a760b6871d0e360edc54e94ed23192a760b6871d0e36229c7758e8b02da1c6c1db871d153a4d8ca76c30910c256a4247933b2b4a3d1a54ec16d0e362c8c77591210df617748a48a9d210218ec5048a111b3234cc4d98a831ae253b418f8445142623ac3aa875b0eba1e4442a8857169a2c24954952981f203dc64954ed97aa4a2c5e64a9d9dd60edc0b6871b0e3a305c8348a9d061256a4ad2933b091d520642693159dba223a8a4cc5f289230645eb875526293a2e59183b70a76229c6148a9d0ff2514402895a91a4b1a149224b1795422ef458b8df117764a74b3d8aa0962f05b45de8aa10e361c7437d8b17176e23bc7758bba962f2ecc5d58bad176a37cc6928bbb25162ea2550cb17174a2f648a48aa117dd2c8e3fb8ec0962f2c8c7458b1728363a960b6871b0fd63a94760c6810baa22f4913923e9d172c8c7458bfd29da45246324e8b96464524b3691211d821d5474551219186231c6394ec1a8363b040b686fb114e1774890948118062f5418f91af14262e044d5926f1db21fe45cf54818bba23cc5fd8bc125162fc43fb926f16da18fc7015121980a2f5c890831f24de284c3fc89ab1db22e82760d1491d814b6e4a58bf296472ef45d68b231afa4a365d388f317752c8e5d38bbd17562ed45d9895117761b4c46c8e5b10363b8c163806f03262c8c93f8ba9198e399647e8bb696472ef46a3906a92a323cc5d341b983722c8c638895118a137e6112922d03ab0a1c14182e304b106e65918eeb1f2e2c8c09192db03723bac0b687551bf23174a1083b703a937e65918eeb284252044538123164606e496d8755113a226c0b6868f1cca1fac7a2928d1bf230ba946c3b70fd622f431b816d0df64a347be88f117962ddc97c8b95088a0e0c7378e8506b93df65eb8ba11706594c11d838301ea3df2946d65d1d49075641593b70fd61e043948ea5099a071499d81d4837306e4b318c4c83734b6c77594211dd658744538eeb2cae3bac0b695b10df61774a9481b902da1ca42dd85ad2b620edc37d928d0fd622f47858889061e20fcaac9642a51b56c446185dd1dd605b437d96670ff21fdc641928d0d82584418f8e8109ce23c460c5667ab6206e40b68729076e1bec45e964325e2555ab21c6370bba590a0dcd5b11dd60edc0b681c50372229c244848d08424cec20f96732cae05b437d85dd2cce54a66298c7317aa54a431c88c71c0659745c056738fd636b43c084cd288a162c85e5667862205b437d966710fa4f2ab33c8c30bba22f431b96432cba4a3436088f12c22317c60c831f1c69590e461966711e2590ab33cbd71c062e0ab21cbcb1c062ddaad8ceeb2b6555de51b92caa62b0c7c98a52db97624b6ca8fcbb711f62ef296dcdf31eb53a2e96d8c5c9647048c5918e8b229240b2a19cb79179a492e7378e851c093a2e59193d89cdb254c0654b23a8122c8cac34e03863e58d47374b4b9036222a44ad5b11871048e0918133184e318c5f588950e3a1c6c84c8c7128662d2c701875518b63834a238e1b861220ac430888a9c0731c4a198c3718c62a44638871d0e36426437d94470bba3f2c5049081182a0c24b394b4b826622546388c0125b223f43698d4718d122560998c512c8622524a8d3ed1be623ec6344895a95a04ce09183290266254444a8be717de1d545f28d7d17da2d2cb3d924a96972f946be8abd97da2abe5f788f317b1225638d871d0df6386c775889518ca0fec6d8918d1866308c37d8329157a0c245bd8ca9179e0eac22b95a909192256775889d112a0ca43aa8aaf16963a2c73693ad2a3e30e40b38c17210236645418e02aa3f0fec4779415182642045048d8b2a3e01445cd90e316fa078c1e19666aa3f1fcc4538de52a3d4eb63aa935c9cdb0ca455e8e6d009e0ca462e8c31181e2de41fd90811412362c8719677172d3a2e19486811a4a4b449ae87f1114e379445e8373275a37d40b38b9f11d63a2cabb53ad87f623bca8f535d98ba23bc62c52d187824b425a5c3291dd62abc3ae875b0eaa227444d8c3b163a2b4c5b08c7326e2317c1fd935d2bfe3064a249081141234cc6c58a8d169659f441a8cf50bb207843a98685170651bc65493ad17ad59f6aff889d0652535c1f1855f288a43943c082010fe6462c028946f06e6078cb33c685114e4912affc6810fe259ba9aecd2526b9386e70d86d311b2351caff8c6118ce585647e8bfcabff1d5481088330eaa2fec47e8c589c37386c63394eb97fa503e4798c649c370ca43aa8e1b28364d7473691b0a6bb39b462f4e1b8e361c74a0d87550652386c955827590561a043fb88bd0baa3754449878300220af413a8228a5571d548d8cc5d11e62fea70dd37118be20ac6ea4951824604cc38d871d0df625446118c3317ce319c2ee8319118e) (ReplayFast.packedGroup 6 0xb9c1708cf51025079e99d841f0abe20d49744061816e018438d871d2702079c39c86d10da651a49a1827b86024f1a0f3c0b700c21c6c38e9381114e142437d872d0d1e36bc0f393431d164524229951d0ef63b1445f85530bba09ec958903d141228ac6998d8b24d2428c18b80c719520de42548a1306760fc43b3829d15ce3c7c92c8a4e84f737941e181e30d0a4914401827b091932e66f283c303c61a1492287f300a11a8e1e181e31a49079e9c0947b263e079c7b783b71e3254741139359069201bc0c8848e83cf4e04030947b263e02dc38e871b03ce5664a2286a308a60fb400882971971520e0f0819ca87f0f0cb1253ff852e33d440b4ec598ce30ec82b943f183231b462f8e1f249e3b129cacc1311fa2fc29c0d395283549fe0278286960f49ac3c0858300dd0e961e181e30d0a050a030d61d016e54141d28b070d4e05a40304b078d1e1cb4745877b0d5e1b44a34931f160e115422993431d16520caeb881b109a4e04477927e960f51a496e8f1f160d3a9e18b8ea6a56323bc5be43a5816e5874a3d9339074a134c95885650bb21d3c3a481e1116a49ac03752b1874a333ca7892b10d514ce6a3d86d528d233d414b9483291e1a84a994061999e1a94a799339160e0044030899f0586556a583d3ff0ace0e9436884db160e2b9caf48508a4ff319c61d8c1924fe317a65cc80d197149ae3c382c50f011dee6328c5d24d61dea8a4d14917ad1dee3bd8c64ac3b02dca82941aac0330e46328c1717022e7c2368bd4abfb55840b4944d1d7e020aab0c08901165872a82c6d31cb655846d7841d263a1624671874f0e92541434281e4816f229405b529d977a4a745dd4ec988ca3b22adccabf16122d3449e4ec990d63b2424355b397762f5418b8bbb17aa2e04acec3791d35235e46b8daeaa570c1ca91c249050952865f18bf917963b645ca53c998ca31743aa93c89f53502405b94a102da1c9439194711a8e32cc34e8fa91f4a544e8bf950191fe4dc21eec3dd07d953f6449888905ce0c4aa50d39528111cc65e08bf116da2e2c5fd8ba7062e1cc29eccc2918ba305c25b93e8a7931ecc6795311860e0a12952cdad0f013fa62a385450b0a176a7bed60117d13d165fd8bcd1db22e5a719c5f5067137e64bc82129b4f1fcc1dd8df89a7741d46308b990fa630421bac37506fa2e1252ec3751c65296636f8cb31ac6088c3c143e5858e10ca0f3cebb25621aaa05bc0b7185e30ec9ec83e51be659520e6d1371c5506e6ac983e6816f4f641f28df31f2e4f641f28df32b6602dc52c8c4b0eaa02dc62588b1037217749ec81cd1ede0f947c68a5d03ce08ac6f38c83181a01b4b194a59839a4f6445881b907ca02dc31c85dd076e10347b78df31f1a079c69d8a59045620c447894a09a7731744a48c1683cf0edc20683491ede597407183ed03ce564a4a4c7550baf1ecc6d341cda7b20f946f981cd1f2d079e6f983110ff20f047a295232a024ce4353806d00d220c4207816923b2224c2478eb10bae490c0f341cd87ca4f646f995b307ca229c05b93d91be621b423388b1037217740e68bb112922c146258c5518a62f2c3aa8317142625c44c189ab146e28a452e8b9525f208343da83772b4242c4132835d2b6e11344ca4a5d9be60c443fc83c11e8a548c66783a514ba4ce414f8215106254aa0e6c5dd07ca229c05b93d91be622c40dc83d10c7207343608a591fd21d547be8703177a2e845eb820d0f6a0ddc18b92871a7659745c14f7d94b21b0431c85dd15124a944788c192cba59b47be4fe991e2317a52ccdf306221fe41e08f452a460e94a8093390d4e20c4207816911e24c420e6c6390bba2eec62e8acf27ce1d540e6965d182e57f425b87b314124fa47f48a2b06221fe44268b4b0edd07365ae8bd5039a2e021f2d65b27b1073618b85dd207a28245088d8b12d2073205bd3d9116206e46f894fd1ede10341db93c9114e5474113821f276e598c41583e52a2629644788a5d016e45fa52cca59016e4c42a89ca65016e4972a7ed3d9279222c40dc88a70fd637c49db9663105647643c19513218a2b7cb2e967f09864c7c92c96812b3a53f429d95b914e956768bf95b914b953f62ee882b0f060804ace86c111e22ef45d08b83062e53f2b40d25d14ca56e622a95b8aa271fac18895131c1e224aacecbd511e22f5a9e4d3d91be25082958c16319e90f9626383e52b5d3e3614f96832792217c008816907da56749174d1d8bba347205bc16b01165a1405b834524b211a4b4040b782d602dc7c692b0ad0b033c08080b6ad07218414e93c8ad0305ac99c944d0d5a0f7c2af95c1069159fe41f8ef4acfb087c98c567b80d2089c6775255a4aa2962a6cc3bd246151ee41a855f29ae536475d947b23ee1ab40b594f0acef1fcc9575231a45e48c41a4822701b201ba79fc7f11e7d59ce3c4824f0f0514de27485369273012449c84bcacdb0c5c5eb56678952598e3f590c8acaf12a48645643a49e33ca9ecd3d9116206e49cad3952ac156f601b8033006a279aab0c8d92ac2236a9ecd5bd27b158be3638e60ac3b159c54c55bd916206e4a04921b0dba1b7c98e8d9b11b556c6a468336aa031594ade9556a75b23fc8bf4a9d8d021fc445e429b82da1c7438d88a71dd61bec54e934305361ffa8d0c48f05ca122214dc2cb1dd60edc14d85532292)))) (q (q (q (ReplayFast.packedGroup 6 0x46348568a6d213603d431f80c706f2010c18b823b1c790a3e030828f10c20a4a121cde70486303a149c06105260a3e03080b7243e06e426b828f05ea0144453874707ca57f481c45bd9862303c62b8bcd29d22e5a29ac30f2bbd135e03080b7037214d426b45078b9a45341279469296a1d3c28381e10b7a01ba3a3d4e10e3a1a8a29ad5a52b31135e05b828f05ea487c6f283e52bfa374c2e6876711110f9638d871d1ba50bd63fc8f4926ca013a147c0b7114e1fac6f2804f218a079e1e08747156906e603081e72d0606e2121d60b18ad079e0dc806110c206e41218061016e487c0f383d1051e1bec17a845b05ca4f6476283e50f5a545a1f2c3d1016e487c9ec86fb112223cca8b8bfd1bfe2e2a180c29d1dbd0bd60dc806105270a744098edd02c60fba147c1b900c202dc149828f05d60bd4440881285eb1d9c9ba428f852606e4046850900c202dc90f81e7289a0a3ca0e84d6851f0c04a34828f0606223c91183e6852706e4121805100c202dc14982e50ece222a149c0b70526174c4538089243e513408a82f50daa1d143a080e702820f1a17aca8b0d4e058c037830311160bd41f28f3504a9135e7c18ae701090a4e448830328d20c020dcc24303ce018405b921f0526135c29a88a714a221ec53f8463289a0c0436886d5245e06e4aa34a7f90ea093c43d808b2bfa14240db8f8d2b4a2b9c3a7922f01064b74a344a51816e01841218535114e487c14984d714a2174c53f84632b5d29fe917816914fe0fb414b946894a33e34ad28767245e56bc44795bf08c60c4c96e80828a6b02dc030921f0526135c29a8a5110f6229c23181b7116a1d4281cc85f1ba5294629a80b700c2487c14988a708c605a40db90390e9e2944a3482bf056a0fb281cc061016e487c14984d7114e14d4231888114fe51a414b88129dab23cc5f84a7f82d21a9a528ca51016d14d605b8061243e079c121829307a214d4afe88a727b2217cb324535816e018490f81e704860a4c26b87ad07a2229c9ec8ec50a6a14e453f4ec598ce30ac60c8c0518be2f5c5de8ba1080a0dd418b907294ff0f449ec80b7117e29fc2df85cd29ee4d8c834853b231a29b48568755096e0c5c9e04a7f816e0a4c528c767111d0c0618086850e911d9eb208edc8a6b018405b921f2bfa0a4e38d871d0525135e0f38061016e14d4453876708c655847c684d72832020cacb9469245e4b723b3c0b700c214d493788a70486487c29c8a512bfa217c3b34a519e8e56ba29ac24303ce018405b921f14a20f1c53f88a70a6a118c0b486a70d5a51a43a0936926a2203c15f83ec8a6b14e4afe96650b9a3c2429a830094ff30e46148c5d182e2eec5cf8a7f1701374e529909b29ee4d8c834853b215a29fe2ee907a94a3090c03080b7243e079c1e88685114e22f49ec921511e658ec5fe45d7a50a2fca29cc313056a0afc1f34535a8d2488c9a2424380c202dc90f87f926ca013c121871b0e3a0a4c1838535077622f4142873b05e2224229ac061016e487c45387f926ca090c37d871b0e3a0a4c183804f03ce175c21a846b278a0bac29a88911e8e0a042df82c500de058c1f683f11a4a4b6c6678dd30a7254542ee90db117e23cc5fe8bf11c6a2fea2ebd21f0bad1dee162822e8baf0c1c3fc85d70a6a3d1c3bd861a85273e9492e88f326e1090e05b80610ff24d9402788a7243e0a4c044830714a20eec1428287278a090c110944d010a295ea3494b494a301841498307011202dc3fc9365009e229c528846b278a14d414082c52b8d29460308293016e1fe49b2804f243e0c1c3fc85d70a6a3d1c332877b82c601bc1f290388ccb48a435345d781120234176923d07de0f9c14081630cc90a4e05b80610ff24d94453921f03ce0a4c1dd88bd0c6e3b14231944d1daa088410b9469296a293c53f8a7514ae29443bd87550bba175a762c1690d4e51a43a0830d26a10a4e05b80610ff24d94453921f0526118c39c85cd06021b54a34830d1e120aec1f283e6852702dc0308293086a05a43fc9365114e079c90f86a72bba0c3414b935107da16fc3a083f1117a3b1490ac12117793b166678dd32c6e14e4a8a85dd1d8a32f48d4c8f316d9436e18b8ec596ce2ea45da8bb301ea139c25b87b321b5374e61c8c29177632f45c04ccf97aa0a664798bc08527487cafe41e7816e01843f588a703ce1c6c38e8ccf1d8a1d9c14c829308d60b941758d9f111621049604293a352058c0718dad052601bc2e98dd31b3d46a61f483ef245e0b846cf42998e3a1fac1e3873b053211ac764c2e511213b1666780b700c21fac93790c48533487c14c816319de19947544299a3520fbc36a82990d5651147fe4ccf80c202dc90f88a703ce1c7438d87eb26ca013c6d38ccf0e7134966158c3b17ae2ef46548b82999f20ac8ec43018e9e562435341e7816e01840f383009517333c14c828f296a02123bdd22f082e174c54547679f4a4d8c834853b231a29b4529956321351ce67d2925d26c614ec9b88a6d14a6288c8564301acc620aca2295bf1c0e134c2e987490d0a48520f3c0b7243e598cab095fd288a381ca054061816e22c4030813315422c5c45381e705363bac173cbef17d223bc5f641e7816e22c40998aa1162e0edc0b6871d0e3632e4027807f1b4e079c76482e705ca4b1c24781e119e90b9e244848703c2) (ReplayFast.packedGroup 6 0xd2c10b95e082630efc1a5826f042e0d24210841f081a515497e804b03c6075c7a08131028a2b5433886330f4a092445747a5a0be3ac42e387a50a8616e465847a59c2e577a319c3bf0692108420f840d20be1e946584131809604c4319824b0f523ac42e385468c670dbc12c808d05e23d1c7f486330a1657a600b8114abc30efc1a4841f081a417c210804b027e0dbc12c82f11961577e2c692e8abaf0efc025803b2c463cdc2408284ab8f070423255bf8202075c79b4eb587260c7475a55b18cee59baad7c5af0b761d428dad1b5279e4db2980d6772b2e4c04ad2c3b71f45565e3f895898cf64b3a980c8a71c1e0144792c0df077a19fc98081489c1f30646028b8317ae2e8445188a518ce3c9461d889b164514c63c08f09112614c470755758bbe3122ab1c8db11b255863738428aab708346b091ff018203248dc5547917a54961dd9214a55f1ff49575517951e181aa82ccf50f12089c10f92e90b0201ba817c43503c640baa14d429284d53c611887aaa9db1f741dc92fca9d32fd431e8bf2a86f30aca1b8c5ea7474e8c6134e29906238a444554df844e1e0a793c5c91e4d437e00990dea3271f748c954b58daa51a449ec22319dd1c062ee837b2692298452f8a2b1a66362c68d930d2bf23efc3808705127952860eb902ea8ef518ca3b547b93a218aaa2ec84111190f4e18c83f307a5197632e8b710c9e2ddaa26d4a1189950fe6998d8b2b62180a0fec1fd04a1507611d826aa7d7491c9ecc1f904b14f165e8837b176d4ed649f893b123a4ed407b82daa76f08941dc83468e0313ac3804fc79f8e0562888c0370066444457e53b5928e245c07b85a08e031c0486b53a3982a12dc62d4c97983e325c625538999aa3642525ca4b10b547f6677822300dd1c1638291fca4cf499c9c4538180663a0a9a2c487091a4c7c99d82c7032610c2754cea918221f2462b533996ca492c5c352e3863e3a0296ecc4d183e30348408c2ea5b70c0c4454d2b8f620a04143823106e61e646959638826b122c09a8486a2d719f48b552c180960a0295ecdad27714ac61d6804b2a55448e5949123164949a67a28be4a4b3012c91f520198ba36546324c7d879609fa63dcc7b18fa2ee28ddd4d5257a2d9a7bdc3bf1ef5436e10f8788a18b31ac5db83fb17d13a967528be6a07313d42534f8d809a150a7c4c37717a5364e60b8c391b2631727b6cc2f274e312a27dc75b09f53d261868221050d3cd602782809d93014409f4ec5843a1e0a754c7b10f7a303a752cbb507f63192729c90f28b9389663587c318b91de63bc824e8733075c1cc4dff8f921f2c5c641e9a48a07a40c881950c2936de3aa831725960834b1e4db181a2185a6c3d223058a36da694d0f7103132e61dd95e096472a8444f846c962f2ff45b68bf517e22e2c5508bc0912b22546324b0ba9be2f9a3c7c78f2a592b9e55084e711363ba2550c4e704760e0c07a8e5325952a2e6768ffd045201b4269429385262fca53fc8691031176e2c385da89b7162c26d47c598da317c3e28c1894a330ec5de8bd7013a2e0a4d4c13d00991e9e6f286810a8e4b440264787aa2a399a3b3cc2b2cb230ea3a3c2971062204a39cc7a711191cc6451816c8a6b2ecc18b8bcc85cf30ac60c8bbd17422e0c83d8c5e85371cc45fc427989ce43ea13ad31f0911079e3fc93648373012c1e293fc82db22940304133a7463b7440a4061816e22c403081b9026605b45508b170e360edc7758b23153a0a6c17341b9816e0184340827503724734b2e87f70baa0edcb3c871b250211e40f341b9816e09d4030868125a206e47b7840d076e54749ac8a9d091e0d24ac981e301c60fb20dcc0b704ea3db40308681114e4b441e881b908aa114c39c93430e3617243a4875108f21abca3481e3117a1eb46949149253a0c5c29a827906f24ac4650473988a611543408df1153a1ce438d952523751ce699c92008a771a049688de52ce906e613a80b700c21a0496888d7253a3a2c4539149037214ec37d871b26860a746c3811507ce0fbc1f88f3b074a34942a98ca90ccb4ac45c0453b816e018413a86811352566229ace8b04f2328495888bf282a36c4477863f1406031c2ee8b551622316420493b484f3319462e8b9f2aea4faa0f3c6810fe24b444d4931f0cca079c1f3816309862b7c037956921c909d605b80610d024e043fb88bd04ea3b04937871b1c4909d605b806127021fdc45385d504f209d4585871d08d63b2423142758fee3e2438e827484f302dc030868127021fdc45388bd243e17540dc827516161c6c91f8279078e04f466386d10d3e48a213cc7f71e8209e439c8861112109d69db82748a0f0eec45e43e5978223f45e8429397ea2f045b6828f8bba40f20f3cea90f0d06e638e95fc80c302dc4588061037204cc0b68aa1162e1c6c38e83b71d4a0a6ca7692e2837302dc03081b9051e3dbc20683b706920a4c22883e50a0e013c07183ed2b261fe40f345079bca50fc3fc805087cb0edc149845108aa3dbc65c822701c651a435594452cc50a4e2068c990912078c071428f8372018405b828f08aa1144229829305ea01443a38dd307ca217c3b3850709ad0a4e05b87eb1972013c0f382930e36135c2da85351e1221046d6946903c2480a149c2930a75135e2e6871b11220c3c23d94690e9d0a4e529936320d2)) (q (ReplayFast.packedGroup 6 0x1a437a4e0597f22f2c5bb8e0517c53e6e7cd8c72a4cf30bc61c86b318594986a278c72a4b72e0c5bb88ff16d949164798b80a3bf30bc2ee8c1ea3571c2486b50eb90ba222a235c3ed07ce06f423550a7886a0f9c82a4eff9dfe496c60d5055a0aa552ca5e4f399e7230b27f4cfcd0c0e3dce60b84b718b93d8e5e4843f17ed3bfe92d8efe9e6f300c35b8bf29e472dac5ed8bdf17124fd484e4f0f96b604aa77ad19924c20fa270bc71b0b921d226edcbcb11fe2f026d8d4c500dd35ce07a864522292d0e33f8db095ab312497391aa9077236c46e883b1dcd2a6646e8a1d90763b923d4d30518911ce65eb8c67047628e22c4c22700dd14be27084e5192514ae18b8a291466327c49789a7147209a408c833a89eb308461f86b1189512fe7918c4718a61ac461443998a5e01421b6c71f269d0c161bd83170f92486213bc8db11b2106c77241bba01e24b20b7d191266e490209dcbef17be2efc5f18ba51ec62daa098cc2b20ae181a096c06f1ac63bd2058c04b077e57f418893a9248e3ac40eb80b10586123a058c04b007a0c441df93a9248e091c05881d700de528424781c1032e04fa058c06b00da174411784cd1b5a1ce42a1403d877e012c058816f025a1fa4afe929b027601bc09883112752491c0dd8eb103ae04fc067803d09ea588a0ddc5d12bf2218c2c6888c826304b43f481bb019e04c20ddc1bb02de04ec037812d077e012c3f4929b01d21a1c182827709ea5162182c4bf28b109de0dd812d077e012c3f4929b01d21a1ca2c80e9009604b43f4867d0d0634dc9339038837705bc09d806f025a0efc02587e9253614acadf80cf143213d425f8542827704b43f4836c825b03a40dd812d077e376c09b84230276108c1df8277091d04b60dd842302de03a4338867d0d0e02c41df804b025a0c2c182806f2b7e033c5a18a19073204ec13788af08b20dc2096c1bb077e376c0b79247044201bc10b83bf00960a140dd842301d2033c09b962315aa04b41cc452b8846161c2c488e0873312fc00984f12bc106ee07486830d0e4fba096c26f025a09620b7c0b1077e03640ee8f36825b11641cc4103877e012c9f58284807b0efc0258f4900de0efc02583110ba2490c2a184bf007903a605883bf009605146ef81031ef6033c0eb80e9025a06ec0b787a9143a14ac50e81bb01623dec0eb804b077e051406e87e929da57f4009924c8a5714ac91f85451fd216147a4806e943b02c402580e91bbe14ac0588f7b00960efc0a280cf020604b40dd81d702de1ea401f84f5094a004c8ef8305247e07541428221247a0ba4037858910291ea631a84f32a790db6110830b248d06ee7a080e90162012c1df8145019e377caef8d8d077e012c18885cb050a491c2a381f909e200f2096c0e90162012c6ef812d0a563e9a097c8ef188504b60588f7b03ae012c1df8145019e377c394816f2aaa012c1df80b11ef6075c0b78ddf0e52040c096812e82df085c50e8010825f03a402583bf0162051406780dd14ca22a4456812f0ff61ff4853412f9e1e4932096c7290032004c8ef88a9114a1c9c05581d5273243aa074c103084632da058c3bf037603a42118ddb068e04b413b80b10909042e2c786f0816302c408481050f5206ec3fe80ab025e040c0b7810b077e012c1b6830505de09f4a9d821700de00ec25f855d09e6129a1b6cfeb08ca13dc20683ed052e0a7c037803b097e3dca081c3bf01b207747b34101aa7601ba074ca99037502c61df81bb0162040c074810101b204b41b68a998ffa1feca23436d8846519413b836d090914ae3fe95de8a5313c42a04101816206ec3fe87fb025e0efc7b3961f03c63632074c12f01d102c609780b101d3037430b8b030b165152058c1bb0ffa1fec09783bf009602c492281e3025a376c6c640b183761ff405a87fb0f5204bc1df804b0116022408081c103ae070c7b380d9016214a4295850b094a385c95c80e9153235cc37740e981d21bbc21184889c2f0704ae281c30e96164464d8d8c81630704ae287fd0ff6385c05884bf0a82173c2c385891b1a4f6e21188e09c2f0704ae281c30ffa1fd43fd80191686385c6c6538da4b64e34302525b8bbe17746164e178b9e15046fe874a9687085c21193da83771ea409783bf0096548c0458109020e075c7878b430376006492d41bb825e0efca9181d71ece036408487a9020e012c045923f037607040588e1703aa15141108345094a01bc2c483e907b1548e09887a9025e0efc02580dd019e0364096836f0162385c2a284f109e63fac08a83052a450dbe00c8217245a3744008836f09ee493270bc0b1097e4cec037830b1c2d1ea609783bf00961fa4afe960b1fd613e43d480cf115622a408a560b8fd20efc025929b025e04040e081d701063d9c27a80d90a8e15142c295c5a676571403755fd84960c1414255f989f257862e38542abbf1fec6c655d788464fbaadfc3bf1bb504be09786830d0e0efc6ed93eea71b3c8c3588c469c2f2b54142848506d6096256ac08d01120c141428d8f09091ea61df804b1ece151c2a281dd0b0a1e9699d938d00dd18ce2a98c3a86df00ec08a8217048a0a0a098c04b077e0d2409882850902376c1888f411ece1a0c6c64131877e0d2c10b8349081a5154025826f026204fc1b7863304961ea49cc95d72b7e11942464633877e) (ReplayFast.packedGroup 6 0x228c8c688a714da0c5c71a960a9443004c008800f1a9a1cc45104d4d8e4e3e94a8980110026003c84d8d4d14ca487c5138dd3279e42b26e9c8a714da0c7c3938fa506fa004c008800f1432293c53a83f320e649326a6c0110026003c53a85df1432293c84d87cd0e4e3e944538a6d06fa12dc0dc86b70c0628045028ccd134e3534856820d080a47ca6a6ca0113ca27ec67b80130022003c50c8a4f21361f3453a84b70e4e229c53681b9114649bc8c68a5304762d5c812884d0b7e4da250cc50d14312b6e2c6806d29f928660088013001e1ca4532883d11b2381cb314729acca1c9e75880130022003c01c8a8b2136229c5368727215a228c39487f70fd641a4527960b231a1d543d6823b26e206e40098011001e139c6c88a3d13a20244510816d2c52294c550889f1dd11ca675880130022003c01c8a8b0e4e42b41db88a3231a4dc484d88bd114a4d8c50c90691a9a0c3c56d816d260e19dc7d187291e412b6e83484e70f82229c536823b03722d1c0488a0d19aa36443ce94f7109a20acb31881115b6511250cceb100260044007803915161c9c85693711432497401f86391d31353675880130022003c01c8a8b0e4e42b44529363076e22f4451918d26e2426c4538a6d03721f042738d4d147a27440488a2102da19fc33b8a532c4245fa6a6c23b1b221e74a7b884d1ec12a2e3fc8d4c8e4f0ca49b880110026437c3988b470e4e3fac9b187091ba62a2ca7b4dd3a6c641a40088013001e29d4453832900721d7c6e986a322fe1ac4544924d914646327f5c72720d20044009800f21be29d43988b470bbe426c19480391fd64934527907b14a60f0c33993fca49b00440098a8b8fd62a2a393d37121be1cc45a380110026003c53a88a714da00fc01c86392cba45fc3938a530d622b149b1866f2a79437e4538a6d21360ddc0088013001e00fc01c88a3114a46349b1823b21be41a43fb965d0cf61514acb8a530952293c10687b50a56428286fc8a714da0ddc3e084e715ce294c1e1867f117a36dc3f594f695cf08ec1bb831701ea2b9c7bcce8514713a66478917e9b7b1fac6de46398d0254ea0dcc659114e18e40dc93708c733a64529863921be003c00880130cb222949b180392cba1a8c834864122fd06e67d293ad1f4a003c0088013037218e486f88f31b4a299274cc63921be003c00880130c6e19644529363007e00e4324864520d254ec8bf47e59936236231cc86d03721f947d28fd3268506e632c86370022004c007803f00723fac53a8f7926c618e431d863f22fe41a4529953b003606e40a381e31f4a1f9647e9370837300440078013007200fc31b865914ea3de49b1863922fe18ec834953b003618fc52981b906e60f0c1d883bd078a3e9453690ad21360c5c17e924d0fe21f94527918d041a08ec3aa8265130628ac6c58e98aa9f17fc19d524d8cb20044009800f14ea3de49b1863f14a60ef485683c31f4a00e401f86370c7245fc31d90692a76006c92688fd2bfd54ee3fb8a7a9ef3229432c4b1b87e641ca52dc0db03be05023e1c5cf1ef11966008800f0026196400d909911ea4dc232cd0990c6e0044009800f0cb229d4327863d2a7645fa32cd0990c6e196445495e08cb3196484c86370026004400780ab0f862c6c393953c8f8718dc0088013001e00fc01c8a5b0a821f0caa745418baa150252dc6370022004c0078a5b14a6192ca9dc7c326c5296e52d86370022004c00780391fd61b8c307925d0282078c4828fa494b7296caa7872b293d296e31b80110026003c3e1ca5b2a79196684c86370022004c00787c320d2553c32c953d22fe296eaaa93b08f8718dc0088013001e00fc01c85470baa54ea0dcc6370022004c007803f00721eb43e1918d037242643d887bd0f6e57e20dcc7c3231a1eb431b80110026003c01f80391fd6296c00d87af0f721eeca7b90691492151445384cf1b4e29d40dc8a530c7e582e452936294b7229452d90690c6e0044009800f007e00e43d6960b0f86463452787b51492151c2ea917f26c63d043228a52ac17296c83486370022004c007803f0f5a00e42a385d522fe15143e18feb099e05b453a87270c7218d49b14a5b8f8646340098011001e1f0452488a526c61904324917f03ce294a3e1c0110026003c3e188a314b51f0e0078011002600fc31b87ad11524d8c01c954f2bc218f42a2801b14ea1f0c26794f6abf3437ca7b90690a8a151c26785d514ea193c8bf55e18022004c007803f0072553c58d85d50fc2151aae2cde5217656fe1db88bcaaab003c009801111f223dc47695519f4a45fc5488a64aa97487c513553ba2fe4dc447b9098a7b34f64143552383361bda1b7c5850b161d3a082c67100960ee4084810506de00faa76cc2b0d8231caa70c8fb1705531644f8393067152f61d992fca8cb22944538de503c65384351808b2aa1516654188eaa89f18fc92541e5a47e022c7d387490ea206540f24ec1914a228c34087f10baa3b0454e808d076e489c9b485b90a8d4fd634092d08947488c0cd84a29593488c0cd87890947162c2518ac900dd495633f83c3114a597445188bd156a30ec60c8c670f5a1fac5d084e71b6e317a2cec3e324a9000e4608003014e4cf48a8859d0aa14fae2c68d48a7531de4ab753998386051a9a7c7eb1fc94cde6f288a310054a6e33b91328deb))) (q (q (ReplayFast.packedGroup 6 0x2eb2326c5df1e860c5c4e688c50c9a4082a6cc7551a1e4daaa52cc4d18ce23ec63054a387d255a40c7806ea8ef104c6d78f4311ae20e48f1546d8cee4d6c30a907d01ab035404154558c22185426590bb289f4c7c1f4543388260f9a9fec3172b394f6631f913f206d2aa62ef86551f9a180c54680c5017a2aa29d6c29f07d9400e3ad9002a73b4e746374ff98e423fe2644c4d51912020a9c3d4a5186e2dfc3248c148cb7196c5bf93290c6e4e1c60a88a922bd196e32d87db115252929add2ed26b5196e9948637270e196c9b1937f99ea4dc63c18781044e1344037536381be4d0e3728614a65322a4a2f465d8cba528a990c2c504554b7e3ee92fca5934dfc5bf8c270caa3052960cc5f18961bfc61f4d979f9a1adc6cb51c788aa0f9a8bfc86710d2294a175d2df05d640e622a8a529b6301bc378830b2b9d1e8ea14946d18e114065c1838717ad02160438839010e16342c7957b07660214123821709fe228ca2344ff8fc60c4413f4085810a021c2c685830766020c81c917f01ba0d1402788a3288e1f8c8e34085810e16342c183b306920d1c06b82170106129c3d184fe8107020c04244ff9146021c2c683b32322160c81c858f0c220d2406b8347042e129c280804f2bfa13fc5298db1288d49a64b981d29b63228cae4868c810f0ecc7d1933b1b610216043808514a545fe1d9834928aa488c2c68618813f50dc04f4ce9a5da1d4a252c82f0ba62222047d26927de511c96c885d0fc60c446c292391e8e22444158edd106217340f0917f002222a42818019094a33a49608a5305d635646dd804f011e0a02960c08924ea0a828bfd269288e4b649f7885d1b0a306463887e3247220ac62f87c91dba078418888910b9a20c47a388ab18e608c41258a5324ea2fbc82f92c10842488c0cb9439115234a440c8c3b0c324b24615943722fe5032960cbd706225724ae7848b28722e0c21a865f1a3e3eaa93ad31f08aa122a934cc7124d221743f1882d1c5248e49a68ee51a8d49a6638936d1522509a92ec1e30d063dea926c4231a9944ae0638655041a0ddc18b8e9b1a6244aa91bc7f90cfe229c02793d9050947ce40d881d1e8631ca326c7550ebe312435885df0bde3064a1b864d1c32505c40d8f4325cd463682b8c3b0ece32ecb29517fa20223b4887cc2b0d6e3122880cc270d6e311286fc86510c6294a863c74f0e9a175434550ad8e12311a852cd490911426e4638c3a893b23044de8a1714ee0f5c1ea869511aa07dc24e856f054e3f6a84ccb731722302460d907b1861422631396272a2a301a63ed2c118f941ce15a83149d67192c759506997be0c7c5e350478cea4212017c683009600ba7f5c0f519963a148cf4fa5a60e2c0a082c4f302093d86019803514722ba26acc3bf1ab126364c6891902aa427a790c5e50365107613b8d630dd2107446e4eb18bde05b45e48bcf0eaa177c5e3863b09ce487c5df88c9279e2f5c76987091d013a6693794b101ba49d49764e65906623643c08e5d8b1637326e9cc1316fa3d045cd4d4d91ba1ba465b4cd397ee44045c94b479cca2e9a591c8a51dfd2ab64d689cd0eaa49a2552cc3117f650cc5f24a998b1a184254ac08d08c529ee25b8b6e8833106446e8a9514f61b643984a95883223745368015196e2a1e0348aa494f7106446d88dd0b1e29b455682bb1dce01bca3b819903f62a5253ac419077a46441a383490e6203640678a75056e01bc46d858f11b929d620c9321246d29b620c8d0e94cb2f6c6048b6f180e513c5e14a5383d24dc2318c33b066e06041598630949f010c50f4a499056204a513c38504760282510c89d06360c7448e9001125a215c3cc4a198cea29ea50ac833218d0d6e52f8c9f04760e145338cd50f7e1e6444e836106ba06b43ad879d21f2346c4c2835b01ea03dc3978917221e0b424e3cd33208d25363aa8e5c8e531ca413b41e9801e555484c40299b12031c014402f8baa1fec2a3401b9cea58e2008c7e31299003e0098011001e00bc00d81e926e11ca66578a988e4f274431441e991f623f4477955083731fcc41982772a4d00fe18c932880732a1c3ce402f8022004c007803f007200bc834863922fe1c9ca808fa4805f1c9c45380130022003c01c8a19114a1ca4529867f005e29240f383c503d100be50c872914a619fc0078011002622949b18a2129ee228c8c684e70fd6229c53687271f4a4dc421f823b005e56ac9658a27147e26cc84490ad190a1344a6c402f84761f041be84e70372004c008800f142a271c017889b113a1d743ad91d5135e26c4415898519aa27443c1879d0c56138c100904b2a511ca6452872926c511b6591889b08d9288645293631442294c394d37114321c9c7d288a714da06e40098011001e1ca453292d5168e1794384924b144e487c9d64a21801e00440098a190cfe22949b1875f0e4e3e944538a6d0072228c8c687b309ce429484d8afb06fa36dc8564a198022004c0078a7514421f7c0b68b470bbe2864527918d0eaa229c53687f921361c9c7d29371118a59945328d4d0d5e486c6698a269a9b23142ef81b90026004400788ff2c3245fc18f954a94434dc40098011001e28645278a7514421cc45a388a3231a1d543d988a7037200e46a690ad077622940ea93630402590c0484d4d8e622d1c46280130022003c50c8a4f14ea) (ReplayFast.packedGroup 6 0x1e0c1ec8adf19832b342da8812952b217c4308a5290eb1ed449f905b20b9211e4538de51a49202e3f8812c9013343c2098d49108e2364359cce30b160f643c4469381162a5230dcc5f18ce2f5c5d084af86ee1aca238c919095e246a22fc82b105e3b74416881b109a2184405885f10ba21d443c88771012294c0de81b708e2186c3498c7318ba319422f8ea517762f546328c5d036e071421a848f06e61acc5cf8cc1078231ba660c43518ba31945ea8bbb06e61acc5cf83bf17020c5c3d88cc11e0e521c1ae80ed046233646668a6711664fcc31b847899b31ec458c8b5d02e24c2467889d7095208046148281009e198c7684cc198ca31743d889ab135e26cc5158cd514d64c249008d89116612a426e8c170c6e14fa359c3171b823304662445f8eaa2f5463983ed08be2fb46dc8b9f0f6a3a5466a848f076e26bc5138c6e8d2721744168edd106220ac404886110be294c41784710c3606dc0e281bd10ee21e4405884d103610d43498c5f18ce2f5c3aa86b306e63e5c22f8bef063e499c6dc8ba10f6a336266bccd71d29499e5f7845f06e62f5c6338c5f177a49445d083bf07822e0c9f7910b08f24bb4a3486371856476c6244f97905a20ac430880b10ba217c52981bd1dba20bc404847107d91ace2478ea48d2721744168edd106220ac404886110be294c41784710c3606f440586b30d263a961f6845e8d2722fc0db81c5037a21e4426881b086a115424783731d4a3b4c7cb926714ee29c44d089ad1a5a26e447588ed24e61d544e686ad28160f045dc86931889502e7b88cc5170a2e4c349c693280149ce1b98bcd18b633141e08b96a4cf22fc40d926717660fec46a88f10d5e480c625526786e622fc43b881b11da499c1e08bb907f623549f686af2215499e426881b24e61ed49335273917e206c5c283fb11aa23c435792031729499e3aa92672a120fec5685267946e28fc6c589b3198a3dc27cbc37317ca2efc5d288ed17d60f041e1927317122dac3da8dc1047614aa752c879036e123c1b98455117e071443b84351b720edc47693ed173a2f4c885823b25da51a46138c4518b6384c2ef8beb1c030c7c7ea8faa8d6706dc0e2887918ae50d422a848f17ce1acc70083b711da318a700c8bf10363a9446a88f10d5e480c62646b386e629dc4d088ed18c60edc1e08bb515fe2e6230dc459114e4b62238c1b7038a21d4426881b2446502c901847108b25022238d2e7032e0fc421a93ef2a3e549ca04931f08e23b4c45e861b114a19fc33d8fad1f2e1864a9484a91c0223543599267189649f46064e0194ee29c44d68d2d11d6294230dc63725ce12fc46a955d14ee29c44ff8d2d2a52177c4b886030c3623ac47887091c02325aa94cc3d11e23122a93c4170842117aa8fd2e718e6311c6298c5d18ca2f5437f88eb0eaa2a04a8f8a13063e0c5c5f684171775547e2f2962aaa27204c2da8816a7af071452950ed914a4f5a30dd0ed18bd116e22d861aaa03036c0cd8614a9c34c74375921aa9b319fc1de80dd028953463588c48a0771ff4a688bbd207630ac33d966ea8b71cc47d6503b8bde1cc42f788a50ffa53445de945b207631546248fad0d62229c7a0918ca9a31ff41dd8419114a2fbc61d88a31e82229c45e8c6717062f5c31b867b0d02415c0b692af1f5a3f0c62f87551c05516e340966ea07722949ef4c9da42e55846a64913982623bc60b46ef982639a462c464d87da0f9c0de84628bb7176c91f41cd8e621bbc20c86af0c9a244c45387f9114a3bfc64e81cd179630bc81e8f41114630346268a891cca312a0e6cc9d039a193445288a720761abc39886ef0832516c39886ef0832559c9eb86af11fe4632a2dcbf5174e2f0482c8b6ca077327439886af0dde07343268913114a1fe47a088a320762fd45f88bfd151239945fd503b91fe306461d8c671512399462f4c9d839a439a489cc9d1226359e4538bca922732740e688a717a2244c5e04c9da8b619340e687310dde1abc4518c9d1e8222946418eff1e82229481d8d671826244c5f84a0b9a6640b45058e609acf5294a6884b7273627ec68d96511c3e359c63054d1a9a22fea81dcc4d185e3034544903b189532764528c9ca94b1fcc732503b8fe63fc264ed45b0c9a073439886ef08321abc77f903d193a2df44898b6c9417206c505943ea05b28ac699903a993b594464e902ca07b2ec46178b77236632ec81e545b839a516a326c7310c99478e5fb906b91fe30f20e6c7310dde0f042098f430b1e1bc40ca848f062207346248c3d11f6310a0e6c7310dde10644b388a31e86163c20991e3086a11441e086f1032a123c18894a50bbe073462a8c4f19562ec45e5884f062e19344758a83139a1d546878c4a839b1cc40e6864d914a3eb20e6c9670c9a194408b87310d5e1bbc20c88a31e86163c20991e3086a11441e086f1032a123c18894a529b22a0c0e68bbd114a46320e6c5df118a544c47588fb0eaa41ac5e88317039953664ff843b2a3d408647d8bb68c9b1cc43778f430b1e104c1e086f1032a123c188864d29c22df2326c9670e621abc37788a31e86163c20991e3086a11441e086f1032a123c18894a51e8222946418fad0c9a2a0ca6c950115124084a89c8c511d6343c0895501983223ec60954d9acc230ea326c5df08321cc46cc880729b21934a7bcba92102)) (q (ReplayFast.packedGroup 6 0x1b0c80544018972083420084030676282c060898310e916f6552921b0d5e0b8c3fb921f19061f7c3fc87ad2a4e201c55f8b09169a2ecc29a8b9718622f345fd8c5726d60ddc2738a09141a284468e8d331b16279466a89b30192447c20085bd199224fa403caa524361abc17187f7243e320c1e884f51dfe1f7c3fc87ad119612dc9cd89fb1402281468d8ccd13ca269c88888072a1a381470f94f705562e42702c2e3154612dc27a87df0ff21eb45da8bfd17320c5c7e8840106ea206caad856b1fdd376e4648b1a9aff54fc5444aa5aa4e0b8c3fc87df09ea3bfc70790551f5e2ab454188eb109a26f468887f716362a943d688cb1c0a4bdcac38d7f1bb5383e5de8c5f17de30145d08c671f8600fa702c4f51dfe0b8c3ef87f70ff2549c7d78aa51636344431d8e05172e2f945e68bfb26d6315c7428ed89c0b549c17187f90fbe13d477f8faf1a221fdc58d8aa5155a2a0c475884d137a1eb44658eb11afe2e145d28ba72bea2ed41be8e629aff12dc31d8ed31f0e09e45fe8b9907e6430425b8ef11afd34466188bdf175a2fd45c8803f18652c6e6078ba917b62e345f8803f18212a966108bdd171e308c5d5803f17e513d617187df25aa05b214dc2e30ff21f7c3fb95272a76383c14d94e120aa2994ae184f5154a2a0c4d68e050c8254c2552d4e11f5e3854475884d20ca351a27ad1e309e9299670a86e31a22446a27ad25b2b8647e46ed8b7524962fda14dceff2876299490f921b09ea1abca9e829b180e2dc45c78c2315ce2eaa14dc29b11fe40f2532d43b14ca5454a284a65954a29945f84aa5954a54f4769943b26722d9c5b88b6b16ca2db45bd926516354ce67698aa51cde28246c58b0b0eaa2a8458b9339171154f65d18b87178a2da483d8bc2a9e353c45e4553b916a0b8aa70d4e11c29496e8fc8ddb2a7630145c5925b17e954ee6ed953b183230ec5c18ba108da319aa9dcddb1da6570c2f28b332c91496e2f290a924b5478eae185e523c553c661f8c0b17262ebc5ba912b183952766668cf2a87742645d65295888a332a27acc4b176630846188bcd16f213d482c42e3905a0b8a6edcddb17ad45665d28bdf17ca2f9c5f18be117b61bf413c50e789ba53c2869cbab2956308c61084af171d3b265e7961117953a3e5f38bdb1c322f72086cbef06322ef201dc10d00753496aba8c2a96a3228c5da831721b110a61dd834885c7549c46c88db0336228c45282e30b1601bc15c82bf11263c2421492d509b72b3440b44298b16136c03085d50de10b8e45288a71146236446d86af2a4e0b8c036856b292e1b9c36e86eb0b0e3bfc444842919fa1064a7e83bb117a18dc5a88bef2076317c6158c6717ae3f0c18f964496a3229c67e88d9114a1b9c451949d0832236436e8faf0dce3eb467e9055109a23ac54186eb1dfe549c5a8906921a630c25a8c9ff0776106467e88d90dd61b9c67186af0e6a02e473090e68e6b0f641a54429911221344528eff1f5a229c45183f10d5e549c2148f4308fa0c4424088bd0c6e1d047d787348e832e8462f8c2b18ce34943da87552cba4a1a39ac637114e3b4c45288a30e6a2ed46118c3321b2315c5a88b0d17322f9c1bb9053088a50fc94a4735914e1cd45d98b9717ca2f341bb823b088a50ec7d547358c6e229c76988a50eaa273c4b88a131a8627444ce8a8111d652aca0b86052222009425880b90e6a2eb45c88b4117be2f1c1bb903320ee420a39ac637114a435c31484dd01d61cd4b2e8f8c8e6b3b243444429833653f40e6842c85c7229445388a311b2236c0cd83f12a4e01bc2148d49263a0ae416182bf20aa3b4c449888b1e12213439a86e30da61d042ea8eff117a0dcc90a8faf05c63a3c5568a8311d63cd47d487551142284c4d98a372a624e9ca734fa998661c246204f35a2b230fa556ced313422ab45854e8f83ce3cd2171c2e304b200647474735911621344538ed320aa229445195272bc63ea43788fad0cf622f430b8373242a02e47d788eb150626844d68aeb1e82376c19c8b67174e1cd45d64aeb9da62c2c5758cc506722e12575cba3179a2bac5c34fa991464b547d455278fd63992171c2f105c6222aa8fc7ed2cfd502e1608ee4a0df41bca0554a38b1e488ca5152b5a56a3b92837cb8507262d941cb81e31f620dcc5d088ed11ea2e7c5cd93ab2a3e294c2e6906f256a3b94a93874ea56b109495a55278b9a16ecb1f8ee5105a429647184730afd41be1b98fb1072e2e141c98b65174223d45cd81e3275623b45cf951f14a6173485286e7108641bc3a7551f83c6116485286e7108623629d5c309275554264b88a2913f633cc19a8606a8172e5447b8ba0a7b7078c1da8423091e4bc41878d9b1dca4f6a8bdc1e30d061d4a0fac75d142607d43cd4a7b94f62dc2738c0cf1ce1042e46e810b11b532de2118f93281632da872c3f11a9942a607a83831cde3a147f0483990724392405c0d9215110ae3f8917b101610aca844ced803233b27f7c8d91fde236aa82cee511b100265368833242e343c004819b2a09034e0698082a2f72124a6f45278a4e45eaa84c3bd267d51ee244848f05ca0c52a05c3b7197d43964198d0f11b2066c03782c31592439241cc83911b24fce671858b142949ce9828c1ea4cf16dc0e18a52a0b751ec4e74f97811e319a752c39306f247d46384cd98f02) (q (ReplayFast.packedGroup 6 0x27449828a91183d0dd617382e30fbe308c6af82e30fbe229463382e705c61f7c61182fb09ea1fdc3fc80512a4e2bec7d4829a85f70dd417187df05f60b9c9958c2286eb0bec995837486fb30ec5508b8286eb0bec20c82e705c61fdc3fc95271842301c5c78bc516e22f743aa831f15423c4217dc2e705c61fdc3ef87f90f5a0bec1ba94e1180e2e3c6118bc516e22eaca4d9493071e010c18b8a35114a3cba1bac62109ea0b8c3ef837d176a2f3c45283751f52319a1beced305f60b9c31084f505c61fdc3fc87ad0eaa0df46038c1d171e2dc45d58bdd2936524c1c78043119233921bec2fb0eaa3b4c31084f505c61fdc3ef87f9114a0df45c38bc9177e10045d1437d85c61fdc45282fb0eaa3b4c31084f50ff20df45c98b8d17222d945c484e70c9203d4464905a86fb0b8c3fb88a505f61d54769862109ea08ec1be8c0b18122f6c5d48b6f01ea23241bb8fd506c10df645282fb0eaa3b4c1be8b6715422eb21bec2e30fbe1fdc45282fb0eaa3b4c31084f50ff21eb4106837706fa2dd45b58401919200fc6af8b1686fb08ec0218aa104d22f7c84d892f11410bee17187f70fbe1fe4a938bb3172e303c62b8bcd16f222945738c3085cf0df45488b1b05c61f7c453837d0bde188427a87f70ff2549c17d82e7114a0f0c7d68c8311063d0c46d88d91da60fc435787411d923ebc1ba8bb52c322ea2173c2fb1636229c1be85ef0c420b8c3fb87df0ff2549c8768aeb2a7a0b9c76983171b5e3d0c5d486af253d0b9ea9382e30ff21f7c3fb862116362bac17d875506fa100417342fb9636229c27a952725820bea173d52705c61fdc3108b1b0ff217bc17388a709ea53c446290ed139e505c6a18c9714161bfc17d4b1b9d260df2575cc5715d6304253dc6e71a91282e2f784b714f6302c21d8ba89107210c4418d491b02123a21bc4371c010df617187f706fa2fc460c8a0b05c61fe43fb837d09ea302c60c88c50fbe549c310921f279e2c6a505c8ff18190df627a837d141631245fb93cf20d5282e1be8b23083213d417187df114a229c6bf93cf1f5a282c47f8cd29aff2f045fe8c0517ea2f6418f87551f5e1c2431d942499a731346178a890d5e485a591d52718be2fec47f93cf18952bae5da8b9920f62dea1bec8a70c4213d417187df0ff21eb4a93829b055622947d6921f1c1e3ebc3848d10855730fc5c98bc9188231245fb8baf062e08ec1be82ab23a9188627a862116452afe62085df18452aae5c985df171d188645394e109ea0b8c3fb87f900a21f7c3d695271fa62aac33f88a5154a2bec2f2829b187e302c5c98baf1792310431083771b6d2aae17187f70fbe549c3d687f929c23f4c27a8aa3114a2a965fa8c3118122f1c5c88c3317be3b64155932b17592a8e44f889b0bca302c5c98b7517922a8462048d7978e17945e4487598761794624437585363f4c14d8a9105360dd4200c6af1f250dd6a9382e30fbe1fdc27a82fb053616f446b84010ff21eb41ba88751f25235e641870511ae3064505cc3b1afe319a46bcfaf088a4562382d4ab18550dd618b8375171e3f8c611437599060c5c1ba8d330ec64e6c7d7943686eb320c18b89e31412543496e837522220ddc662900d06ba0d7c5618c1118ce1c142718627046e08cc07b911c90eb549c17187f90fbe1fdc27a82fb053616f464186af105a10047478e911fde0fc42c3874121a6111443a8377171a2e4493d8b9890eb3a441f8831705c61fdc3fc80510fbe40341af8a0320a603ac05c9041078604fc403c48103ae1b0e54a888e8b7b20b47a1440185f60a6c17187f70fbe1fe44d589b1145634cc4e88401243e36bc7a18c8329c61abc40d83750c06370425b8c1088030bec17189ab14562a8c4d889d1135e27946c58d330fbe0a6c3fb87f90f5a549c5488f931d22320ca7192dd0d5e0fc4a86915306ea41dc88886c31f7e180c3a08fcb06ee12648414375971a2e4470f8b9885f70a6ca938bb30a6a2f3462f952705c61f7c62b87f9172e0ddc11d82fb06ba10d422288d717c90beea9382e30fbe315c5488c4b09ea30fc3fb8c0f13622744982903e8537229414d42ab935e33544c289ab14561d5411d92cb041a4eec28890a0853713d417187f70fbe1fe4a9382ab29c23b4c14d8c0f18122f6c6058c112a62179446487551fa90a6e15594e109ea0b8c3ef87f92a4e0a6c5f28c31187e315c7a289b113a24c146a386e318950a6e15594e105c61f7c3fc829b17be2eb45fa8bc717225934619429b8556538476982e30fbe13d43fc952705362ed45f38c4117fa2c2ca1185e511920fcc4ce89b913960f541448d47105a205c357937285370aaca7082e309ea1fe414d8bc117462e1c5df8bc90bca232401f429baa4e0b8c3fc87df09ea0a6c155867f29c20bec27387551da64b2c5c98b8917162e142f288c9086e0dd41f9827912e22284320899d13662e5457586e30172185217dca371b160bec2f28baf19a62f8217dca3f136628f44e892eb1b4a5132155c2e30fbe13d43fb87f90f5a549c77f8aa5243e0aac60d8c21180e2e3c6118bc529c608ec273938914190aae552921b0d5e0b8c3fb921f19060f4427a8eff0536045c3ef87f90f5a549c43688cb0b7a2bd45558c0f175230245c68b3917e22f0c6088c0d062e0ddc11d82ab097210044d189a5199a26146a18dc105f6) (ReplayFast.packedGroup 6 0x2856916883981a60d223f2d1211f022fb2399c8331056511c072c83728d2039400a946d0e61039667a80e5114605b406f929a81cb33d4451816d241e4a6c67a8191106e51a4a79883510560394867867726f91bbeb378bbc8b833afc9b78cea86db19a41b6442b8b1e12242438195058201ba1e2c4c30105073e172935881d30e145338a5f06b6335464f8d1b25f64b2c07c889b113a332473d8f511259018e08b88a301d2018c1e286370ce61a1461a87e5182605b46218c4f0dfa309463086b1151231640e787f31fe250820e7cc1302da310c37e8c2518c21ac45448c59039e1bbc97241cf98c241d42338c25182605b462186b109ce47bc5048d331dc212cc2558d99144a283466a8a0f0dfa34742ef8b11158e45440fa8175014e245c4b9842b00f217040e787328fcb0f143428c4f28e631b2377d2e1107110ae50785df22a21a540fa80a71f750f168708c6d0fca018c61288a302da310c2ef8c610dde22f41b983c5077a0f0c5cd8bff047610aa377c8a300c605b46218c6d118a1f9461285df01d2304c63088a5186a139c31d80910e1228245088d33141e26cc5178a911f26313c3578ee10dde1a5425487f30012152c50a4a2f86a23184a38872917d23df497187f30eaa31623f2c7e5117a0f0ca0d4359913a18ec27385df141228dc8408d050c562a5c3cd870b015a0d6416e8e828fcb506c1e18c6d1146018c0b68c43184a31ac35b80e918263184a1088a5186a139c384863b250a347462c80b90fe60144905406380c619fca38941b0dc6446c06d87e480c70f0c33f80631179048606d86db0c29018e4528c351fa6048425480e91826228c6308a2f1886093cab6881b18b2018c57dc84d24f928be4528c35145e2edc7e98121114e2f4418b88a318c219fc07485e515f61d5462c87f300a2374a591c8a50786322257dc7ad182631844528c3509ce4b940d98a13109a28dc0b792cb0fe62e6a090ce2d18d63f4c33f8e2d18d6229c57d80e900a22d0c4518121190e036c45e88031ac62c8c3c48bcf11b5048657d8a2f176e229c45181211356362c731412197fe2f445cd837718c208ec18b91d50241398e7168c6b145e2edc4538bd115f62e6c1bb83170cfe185c05c8339067657cc1068be916463162716c8cb01d22bec02888a70cfe31b44798bff1ba70f0c45294211913078c351939928c9321e9818e2c95f7229c5e88a2f176e0c5c33f80e91826228c63086111da22bec62c87b30eaa229461a8c8718d64b948ca94212ade4bb4621830b1e42573c4268eee990f30d42738c6d0dc654b462793e5188619042f288c521f52bee3f9926b26be1e02517c67f01ba185c07488a70c3e28bc06e83bd0cfe39dc8c88c870442020c262950100dd28be33f8015002e2d0c7389241044a162c644461f81ba0ef40288f250c3e229457d84d1232228bc1a5461fa9b20ef433f8eb9036a2d0c9c5811482df43dc0b74063849e018c56c42798bca09e20b7c06315b22042074d0e102de03a462188a302da565c62c8e63176e3184343850d022e187c6e98e8f862e1d541bb87b5200d187e0b780e91886228c0b68e63176e0c5cacb8c5918da14346308117135628dc6e9823b06ee1ed430f4e6387863e9406e841f069132be11d83770f6a4492074c8a318c205bc1e18f3f18b21d540748687117a1eb44538bd1022e14346e9837704760c5c4528c6d186a23142f28a13135628dc30fc35d11ce2d5a074c16f176e32dc4518c6102de0f0c79f8c590eaa1a1c45e87ad18da229461a87090bca229c5e88bb701d22e6c11d88c516aa2b1c635942103c63a6461286b714ea2fa418f84452ba24a5c4d58a3710ae4aa430f8d9094eb10346ab951d26b2123a30fc0eb01f203dc30f83a50e5e02e419091371cc120ee34b869502ea1254651416f98da504c0b788a5186905be6358bff0a1a228c63081170c3a05bc5db883b27f605b46218f411ba6229c9388bd1047631b4215cbb7062e23148ea89ab14261d5441c8c5882df18744518c61085631643aa8a7517d20ef43438f41114e3df44d5816f00c23f0cae8483b914e565c19488a31e823f0420dc83b083632bc77388d89c1303ac8cf4e059a7a3f426edc317041a41426dbcd39236535fe06e91a69a071fe41e08ab5062219ec91b808d1db533961dd867f01ba4904a17950b0695334e5bb83791795325e86f87aa85f70bec5b48ba307162f02558c48f090e06dc5584c878776321a5e7c19705860d142164b23a6363b9c424921c96370bbc12b4b17973e23cc5c54aeb90da506a552c7f3271d28d64788b949173282c5c18c19177a22e45f74a0b91de310c6098b7d176e2fa445cc65523b5220e9df847f2a464df23efd4c1180519963328b828e83340c6624621a9a230aa27ace090803002441c42fb9ff649945d342e7838218d214dc8a705350b8e18c89ce8557139c45c8e1e8537188427a82e30fee1fe402887df2a4e0bec20082e729c2229457d829b1816376c5ed429b88020b9c17187f92a4e1fdc02882fb114a2bec14d87df29c2188427a87ad154a383c38482aa86eb2e4c3848ba085cf10041ba82e709ea0b8c3fb87f92a4e30846038c1d171e2f145f987551e22139c96595ab147a2f744e8921f24e510061ba82e709ea0b8c3fb87f92a4e22946af8c21180e30745c78bc518361d5427392cb147a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c4278be11546139c324870900713cde5f18aaf1e6d3e965f3813b17122efc5578be9174a2fbc47e8bd91e1e2dac3d7959717b62b9c76d4f0f82761ebc33f8f512b2e3efc5f14aaf955e2e943d787eb17ce04ec5c48bbf04762294acb8bdf17b6187c3e084e716d651841c180430c924bec4c089e104d23fcc2904aaf85362fb43d787eb17ce04ec5c48bbf155e22945ef88ff16d62b9cacb8bda91ff19fc7f2413b82760f04758413b8f5e565c5ed88a70fe62f9c45e88a52cee18dc33b867f17be2fbc5f1804f09ce23fc09d8bd90462597c5458be89d1b064c3c04be58c92139c2f289e3141218ac68280f3143d1ebe3d78be517ce2fbc746829b17da22945ef88a7177e23c48eb8be30cee2ad45c48fe316d63e945d295bf0fee2f6c3248f0e9fc719dc55a965d1f7f01445914fa586ee08ec33b94611f0f28e47bece8f13553c3e5f38be50f5e19dc4538bbf114a2f7c5f7875517b6139c9658a3d13a202445f091332ade1b3c9364e3b840238ea746cbef2c5a2fb479b8f0f17c53a0e37186770c2223749f588d88f5f1ebc4538bbe8f5f1ebc0b68bef1f5e2f9c5f08e8316d62fbc5ee8e8d17b23df4b168a9117d93df61a885df17ca1d5414d8bed0d6e3df45d28ed31f0e25c431b899d156a50f49fe4f7d914a0edc5ef91cf1efa2f6a7c3cba51da6031c4b889fb0c093a0e5f188fb11e23a0a3d7c16d17de2f745f387af1de13e0635885c28f5f2f842ef8be517de3ebc3d78bdb1efa3b6a3d7cbef17ca1d54b2e8be92c5a1ebc4278bed196e229c7a08bbf1da6356c5c44f7d8e121d543d98a89285a1adc4278e839d062fb27a8cf3719ff0a6c67f8bec9e6f597c5f44793913a1e4c1b04f2b840e225c8be4f2583c60ea42464f118fca2fbc787ca911de33a345ec4ee1a40e353446c8079832e326a001c5df11821a5c34a800302ae01e42a84edb914a2f7a6a5c3110baa1fec6a54ecb9b3e20f46a4902311c6088c7724ab99572180a764c31d01820cea44bc8971136227c80c4eb197b22fbc746c46723ae4b5c47e8e8385362fa2238d0610ee21dbc10384708cc7198c9674e7b8cf2185483e80d09ce31d541554e639e1e181241dc02110751c0631e87009cb31ecc8e14d2ba8924a1a676c7551a5533262f7938c8a570e0c2954c4f8c3a3322014c65700512f3e18b91ac954b00645524a9d863e4a52517c71d2bb9282e42e8ef282d71b8c8f04165a36a4d3206bc8b12851020e06b808282bf057c041410f82ca020a068c0d10105033e067808281cf05ac04140b38166020a051c0a30105005e00b80e6802b00540874111802a044208ac015022922ee5c986b7171d22e679b8bf69107064c419882b288d211e06d86e5099e184a41ac70b01f2451a0c9c82b106633d43998b43078a064c45294210fe620d445393651dfe506c3ff83c127ea07843a08883108e3caa441cc730b5e10d413a8df4908f505435b884711de2edc5be8ac517a1211e5de8bd718322e0c3b384e713f6346c77447419886311c393c8ef18911c166238c530dfa30e22ecd5b31851064e1e28e7b0fe656220c4c19303124eb22d6c06316f90f1645388330e662d0c4158c4f078a16b43f89421153a37944529597242a16bca0a88ef176e2df45e88c251d72310a2d7ceff188e2f546149487170230e44d880f50c7e1c2439345ad878a313c419873325ce2d0c41b8cf5106a20ac40d8d3b145e078473887ff0b5a31cc5dd8bd5173e059c18b8377047633144d789ad19aa2a0c3ce88eb262e58aa2d6c5ad11de018c5db8b9b16fa2f446128c43182610bc0638655062e1d047e645ad963a2b4c5b08bbd18922e845eb8d251856306435b831706ee33144d58d3314e6284c46a875d07e2101ca3d8aa907862e0a1e2c833105650842d68eb1078a3a0c21a8c4f16861ccc67a88331056078445c87050b5e488c441842a8b5f20ac419873316863a0c7588c4f0b5a229421a83c519ea078445c8837106a398c31b8a0b07e222ec42386fb0e9e17642d485af10322b0467682a0908f229477f91fb179e23bc4234a0b89160c5445dc08d0112176472c48b9906e20d4415931f1e3e122c7fe831523d60b84a2288188b5b3ac41e28e83086a313c5a18733106e33d441a8833105616b498f942103c251ec24588bb062a0b840468e8d26f916b621a87050b5a50840f0947b11070dcc4418c7311723122441ca0b1be916b6a9181931d92123445d942111061d4c2d6874c9d930c5404680890bb250843a9874f0cd61caa758c82b078a014421a8c4f19ea20cc0ee83c30912065c9059420878b313c419882b0fe20f146f29420878b20cc4158eb10fe23a0c21a8c4f168620cc41588a5078a1c1445e92151bea23bca0a88e9176e2df45e890c519513ae635b8ac4878b33d441a931f1e3e0fa47fe815f07893ac634094209d07565c73dcc4f106633d441a882b284239c637286771cc707848964c4f9066313a716cbf70bbe2fca6e9d60118053326a4c94e50c52387c07a8b6e99131b94a3641ff843e07fa643c709178e10fc5fa4c4f9056506a5ffd3c318452d0e67a8835106620ac5a1922b1d9659dca0d933b039d2f3e6398bed17aa30e45cf90a91701073e24781cf09112d0e419882b158f0edca0d4a2f906620aca104a25a9da3152360c6c11c551cce419882b0e6650820b0c1610105) (ReplayFast.packedGroup 6 0xca409d878f18e60a6c2a295ff1f862a442e483ae8f1f232c56d813b17ae2e843c795ff18be494484a881b18da37543fb95b127624a024d4cde50786078c2468489277e0afc037819b032e1d4c905853d00a11e3e61d8bd706ee08ec194810d0276449457389ab1832362caff8aff18bd16d640988170b6a15a23b4c139177a1a4c2e487f1099e0f143c046939f864b9c20d8f108b93317c6338ba1180a41ec371841b1dc204ec43a803e84ef3f041d790e504ed0ebe6928e0e84ef2d1c47e83e517f62e2c5fe87551db504f609c8681117a04f42e783af1146229c4528adb04ee558c2a28dcd11b2236c09d90551f82485477286e90dc6231c15c8eff155a32c46888a83109a23f447585398e122fda1d8cf9510d50ebe09c83af0d0222f41d8926f114648541e2941b0a8a1ca429c45458f1e05b229cc13b118e22940318d4d1936488c0ef95010e9a3bfc37d8f8e875f04f42e7868102720ebc1e3957f28350ebe026813d0b921a0409c88a3078e22941d785450a160f1400c9223150e4c841a68ed924690ebe91185cf075e2d0c6a684d91b0e4c9a1d7d2230032130c2608a87264248d41a6413d8272506c34088bd027a1d243a989a90a7104f650e8681117a1a4c09e87490ea2065403789a90a8e07942d885b915c504f63498681117a1da40269227027a1d4c1d788a30272018c37d8681117a2b6c45282770da61b8c90a8faf1dfe37347c7d1d511fa410a56dc13928351da634085388d271a0445e81390d261524026813d0ea61b9ca0d469380d61a0445e858b275e1d248c3813d0a733e9c0f2c6811146229491f41398fee17543b48adb0ed204e40f286810fee22f42ea8539198e1d2409e81d903be3e9c31c8a53094237546d684d88a731da409c86810fee22f40f283b124de175414d88a3114a05b4a9186f700d2077ca7e875110564b9c26c91c300323e3c0468f0b0d2614e28e1c6fb1dfe1cac044846926d2383c42691d49ffb01b42c794fc8ed349e42ea86810fee22f40f28769027a1d442db86fb0ea604e41d8926f0536228c452816d1f1648549738eff0e56006404481c5037e3ff49b4884d23aa470c4179228a3ab415455694588273079434087f7117a17548ea861702721da28eac7f7114a228c0f28681117a175426084cb23aa18e409c813d25364d5c3a891d723c70234044872aa3af4da4ad7856926a221e415a8816a3ab072c04685b926d107962ea87f70d02013445188a503c9470e2ea8dd50a72224a8dac29b281146b639892e6a2b30c5c4b8515381e603bc6495141ab7e2ef289bc08d286144b686b94ff1411449661d960717ad44864fd8d1b233d44768a0919ea1db3a1466550d3914e511a0b3c16718c9433e06d8612a18b0fec75350c38fb21e02860c4b10ee535be3af88b11f321ec47cb4cd199a20f7435386ab0b66294a668c16919a1073e21181cf068d344e1cd865f0086344a1a5c34b044e35bc1a44ca7819a0004653411989be12648b781190a4142de27386491f41426e2738bf0a10713243c4507b98e630144848c6c9db31b8ca0d441d883a506a2c2c06f25da1d242c2861099af300c5ea8c65173e1d5466b8ed8a0d70bcca3e506583ce018a828c1db14a5410614d8b809a8b1d5425b8d4505c540fe6058bc3119254d2806c42f16ce0e0c5d14aa98d6e2aa2803cb75018e30727fdc67711793fce3fb85d50d02224c45e8dd1a55a07926bfc5e50e1603cc3144659877235fa082c4f309ee012c31b8105028a051c06781d9042e374432c42dd8f360b743cb4fbf849e55ba7d2c8a711fe1fe430f4f5181a2051279bc3110baa4ada791d14d25d93c3e2ef8e1c991b17943238c8c9db71ed418b820d066e268c4ce8cd5193e3b0674a88e7198935a618b8d691d4d3ade0ed887f0ba649d2758c6b71a39382e86f8d8f0f55369e18792ec9a4f437c5298309111533fe86f888c99931a0c2a6445788ae11645294be99a6633225f3d33b0912121c0f08bdf861e01ba5eec7e10b9622225edc30d256d11c63f480aa80bb01742bd857308e23f44ae94bbf90aa349a5d2c3a92b992e263f1923896d719e43094b5b83c63562598c825127d2af68f2860320ee430a428c3ab11791eee3c19371044e087c64447af9d6e28ca3c3c0ef017a181c5ad81268277228c09d8eb0834b331444e8e94827704ec3d781a50f0e382c3dd478797c6597c09dc1a517d204ecb2e8eb082772dac09d8cff17c504ee09d816d17c22f7414d8bed0d6e1ebc0d287f10d02229445e8bdf114e2fbc5df8ac5174a0eec76041a5834a1e1c5f4829b15791e1e0d2964f17b106965ed813b17ba05b45f085df0f5e2f9c0d28be905361fac4538bed177e1adc42888a51bca2f7ca30863b09ce18ac5048d332cce1e1a344c8a50d112abe1008dbc834b0694428cf5117c506963d788a7034a379434287f31f7d06965df8be717b622945ef84e708ce04ec5ee816d17c2177c3d78b6b009e3ba40d28a090fe62a941e08da71b1607545d2820127f91eee5f688ef17dd06965ed8b6b1712010c5ef84e717ba18ec3dc8b3115da08ec1c1946125f63ba47918963141a069442890b68277229c09d8b890f762f645df8fa517ce1ebcacb8bdb0c3e2dac2368eda8f773e945f3813b17122abc5f487bb177e08ec3d78f0f2b2e2dac5ed8f370cee56fc4528bef2752)) (q (ReplayFast.packedGroup 6 0xc944b844a38c2a185c25184d490e3248c49f896f123a12540d548698d9e05a4428c71d0d4d1f4e0be818102551ea600c85b48f1f0b0c0cb806e8523218440982912795186e30d941a8a732fd429c82928c4718cc38488ef188d186e04f807d0c46229445188a702da32dc77f85c9235a3a2c319813b0c361c240978c468c37452418f807d088a18cc30d88ef18ba31940b394c28c37018c2d6863f0c3511be34095be885b16b46128c4317a23ae461a409f813e1fc4216873111460f14237442d8fe20edc91688a3078a1e0c3c08227099a130c99d842d00dd027e04f941a88df1e0c23787808df3321c7b143438686034c67a87828ddf173c26685488ca33d9460d446f95be133426185b4813f1fc404f846f2ae220cc56f87810c43330440b461fa07a307a30dcb9b16fa2f448548c3488df37c46be837c813f1fc420c94ef08321fc4ab8883307b21e0456684cd0986023456085b480fb027c23787f11cca187c03e809f08de186c5de837d11460a6c62a88a72cba2294acb8bd7170630ec9ef8c2b02da547c07a8c4926764454a3a8a0901722fa230dc29b013e01f462a861b180a59c4453965d114a19ec5eb8b83187630ac512945b20b1186e14d8c7300fa1be2237c07d08de0df222dc45b08ba294a237c61b26f6027c2378bbd0c3619ecb38807d27c1186e62f88a318ce1d545d087b508de2ef4106809f00fa31545b08ad3163a30ac0b68c490c4234941be861b18e65084b2e8b83071e2d3c328843b063a0c6c6b08a01140a12e42588ccd134e247485891c9127d186e03e837d114605b46928c2b1742317c2378bbd0536484463688a70dde3f0c09d829b18da228c2378bbd18be229ca3b91f3086a186a377cc670eaa1ed41068bd7072a0c5c11d90191bb626041328a3710e23a5230fc07d284111be451861f00fa5024237861f914a027c03e861f2cba188e65b94208c3f0edc62f8c670eaa2e843da809f00fa2e0c4538bd7070608ec30f867b239a31b465b890718e5187e61d80f518aa19141db8c671856415c0b6862113ce3eb43118f7f05fb34cc5098e03195a103409d409f9742229404f8b8305fa30622e1c0b90952536a237c07d08dd10167e9947084671f041194237859e208c412893f1286266c17f840522da3e1448e409f80fa2e844538bd7013e187c5de8377046d087610e806e846f08dc14d92552811027e452807d18aa306461d86411856170c14d8a25013e1fac4518c6702da139c7d696572259027e14d8c731876306462a809f13f6346c45186ee8b8730ac62a8c19187631b4a38942110123bac62f86210b864ef2377cc6702da1ea21a5c0dd069511be14d9470885b034ca3a437da36a51c211bd471027b3f4ca10407d974204f460c837d1146319c3e0807d114e187c5c188a5046501f609e8c1917420194636837d1146319c3e0829b18e601445de95b10fd6317c10688a51876139c17e8b83114e2f5c11b8e43180a28dc6c5807c87a7139c4d18d8b19aa0b745f243898f82360c850437d91460df4615806518da0a6c639813d18ce05b462486b707122ef445283d318be1facb3743d398322e843e08c2b0eaa34aa1cad15917ad0e26452806518da229c615829b18e605b462486b71a4a04f460c8ba118ce1f0461d94490466139c5c1926f0fd650dc7508e4286fb04f460c8ba10cd61a145c182fd9146319c3e088a704650a2e40d88d483a3317c3ec86ee80cb229c09e8c1900ca317c0e888a318ce229443684f517421f4c02882331706506c11bc677164508ce5eb8c3b0c9208cc44d889f1541074645288a720ae04f460c8c2b03a22e0c32a8ba10fa64ef4119cc3b17ae03d4273823b1dd2279c508889d136644920e8c06518be13d409e80510d0a229c5918aea80cb04f460c8ba10fa601443968ad3163a019463987291522353464e813b180a0fc45de82fd041a0e2457789a3133a362c6668985193e26e44e491bf072a09945c188a70d0a22945eb905518763914119823708de03ac07b81c90282245c490819712e6264c21681d1054605cc14583d280cb229443691950ebe04f499b886d232a1d7c1be878f076e3dbc206947514ea564c1f681db01c6445c032956e8f1f21b41be83d111961d7c86988a319410df609d813d18322e844518c670eaa229c5eb831f06f91da6254875f1832228c0b78afb18cd0196254886d027a30645d087d3103a232c3af8677114a30ec4518c67100601942738a2919ee1e3c72143af83b649d213bc4a90ebe306414e8d29109a21a493e8c66827b228c6338ba1143a317c3da8755027a1fdc6368277177a229c5eb823b193a31cc40e83af076e229461d85c902761f9418f876902da30ac6928c4915aa1adc4b88a7711aa28a41f88b531ae91da674c8b83224a26ac5158a130ede21d4254956e8b931a041db8f6f2a3a103453a959328ea0fb48e381e301c6445c52986cf1c2d0ebe09e87f704ee2ef464e941a84ef04f43fb8a1d11461a045d08329075e30141c4907b0a8a1ca4453876904ed0ebe09e87f71522229c5eb8c6d143a317c4518c67174231cc84a85c8827b228c6338681027a56fc6f28851075e2ef250ec6810fe257fc8a0813c8f1f214483d43af970601345eb8ba10f160ebc1e887290b921fdcad886392bfe30ac26e92f318bd172663983292bfe32821d7c78b0d02) (ReplayFast.packedGroup 6 0x44cc45382d5137629cc46188cb0c2a185c8a486af088a2354ab9881b0512188216cc8a705aa232c8a4837911de16b216ac12f0bf619dc4798d8b07f60c6416a82d917f61fac45e837319f60ce410080b9157d0b662fd812f114623cc16a8bfd1b16230c1fd83190eaa284c16c8b8b15fe0ddcb3542d98cee0ca40f388a7114a0bec5fa83390bca02e48998bf685ab17ec09788a30cee24f44dd8d8b11860fec18c8329114e2ad47f18a3b19f60ce410080b92266290c57f8abf187e0b645848f711dda111416a9572957f19dc3f5934319dd0b668018dbd18ad0b566c588a70cee2ad47f18a3b0672029c0ba82030172080468c8a732062247435d898f11aa206c84b82d505b20d744d68a8311d63f9c33b9133114a3cd2521cd8b07f60c6451d833919f6346449e89bb14e6230c5c38b6515c22e645c98eed088a02ec8019573054a07bc7ed89170d7625e446a8823042528ee194900d170e0de45b245fb825e23cc6c583fb27c223c45fc85fb189628ec7288a43172a1fe445388ff19a5290e1bb8d66947708041068b7d172917ee9f088f311e22fe455d8b05025e26ec6c583fb0fd6229cacb88ff114a2f2c6068b77185e3bb422280f506f21924ab9809d19f638c48b681ef136208046bd89d116fa467c8b78b95123a010c4b6954502510eae84b807702b104be39888a311e6362c2fd83ab183a30fc5fb9529025e2dd486288a7179104be6f287eb025d0eae2fd88f31b160eac5f98c2129161fac4538bc511e2307c6f28b7106f2290a1d5c8f31b1623bc47883ab0b5a431487043ab87f6177c35b8319157e312c5fd8d8b1a660ca451d8bcd0756473c60782f5172e01448718b790d0a22948aa8c31017218ec7e64a3b9d4e2de41e1965d03ce01445cb920b06ee28ea55fca7307f6230c46a881b1b1634cc3f587810f0612a410086031ca218dc1b988bc8bf729cc46183fb119617ec5618c23161a31045ff8abf11aa2aae4118825127a26ec6c588c307f60c647e5917d0eae1d947ed909f20f2474a2fdc8f311860fec18c88ef0eaa284c77f8e2d17ca307462185fb15562ad433595288bf7362c515820d0f6a17ec19e4be59dfe362c1fd83190652177c612955d0cd62ad4a4d8b8f1ca20cf41bb838f01722f1489e8b70927b24f459a8afb91e62d82521caaf19f524f65218b3d127a2d6404980951b162d4c57d8cfb04022df4592820d169a1fac4539597114a23fc5968b3916822c845b080f5153a192471f4b7d956a1fe41e083110cfe19ec93f4b5396aa2d3e4778b6095f72d8457d88f116912bee4538b2d1fc60de45904ae3931e427a521ca4315ab24f45ac4a4394862a4e5a488f116c1290e56a8b450bbe29cc57183fb1186235403a807300e2015c029805506322d8447988ef166a2d54451900914261d545a688270fd6229c52188a51bca2cb45498ac516812b8e35b8b45127a2d6456ac5ef0e61274e3b29144927b23b45b04779899e19d430b4497892e41222cbc5790aee23522b9c043204a165c2ba857311a913be18481e32b9a12349119374897b01b403486f68933126434a90d70ada3f142cd84bd13a613ba0d5c933126a25ac48d856f0af206ac30440b7816e51fc39840b78e62228c367829b00fa02dc33d8ab52811116e71f8a38816f02dc62f8c670eaa229c03e9307061a1b3c14d87f917ae306445287b307c2116c5de877911fe50223bccc3b1706013c1bc80f5050a08c472a940288b71fe4672804f1e910f86a92807c816f02dc4538779288e24f4a34845b18e20f843bc8c73016e2104186919b1e12224c1d384570e8a123249ec77927dd116e3bc845b27dd1cce3df87d5183243cc633445b8e661b3c615946907c21de463980b708b62fbc49e8bbd021a0fec9cf9447061e3c2422b8ba118e231cc9cf9447061e3c944498b8328de175432b8d8b1832298473f493d8ef21b44a348c73016e089c9fc939e88b702dc36a946927fe0a5c350856508b60fba1f0c77915aa1f641f047798da61b7c3bc8d63127a2b5486187d7284d24f63bc926b196502de52c8ad5127a31cc36986d90dbe358c05b4ad581562b8c03e499b8cae2e0a49ec93d14b22b5457d816d13364c1a56ac8cb00fa511a49ec8cb14b224f456a8bbd2cf62baea3493ee95ab296449e8c711196319c5eb8ad5062e2bac9f794690d9e0c3c4208c2b1126175460c86530f7a22cc52f8c9f28d2210418788930e8a1b5452c8c6717ae2b54a5a8cef1742585c21a8cc4927b01f449e816c96874f1c5294aeb91962964575816d273d2bae367940894b32d0c52c8c71269a2d0c52c86d325b1296603e8aeb00fa1fcc52c9408927b4c1c36d893c96872d3c3eb8b43169e228cb234b4f98da4e944518c70968751a4187884121d52beea138aeba8d2266e111899a95c71fcc0554ad58e662b545de8adb2ce6088c6599469260e1cc49f74adb80fa2e841c88c7095ab0dcc5758ae3044e0894659946900fa509c5438ad515b6488c9444ae395c60d3a575caeb18e259dc03e4aeb833222c4575822700de51a42c7858b284e2a1c3c04aeb86e60d1c571d2232ce52b6e56a922f24464cec97a967295ab0dcc1a44aa197ae0e145d040b7816e31c46f6934c8ef31de465988491cb92a1e3eb80aa94eb1f8c0554a1d87f2427a4e4c45329ae157cacc499b8e6659ca490c759120f))) (q (q (ReplayFast.packedGroup 6 0x427c0a9891713e624643f68c150086165c3d6872d184a42cc8008abf2ae60b2c16688570512294c135881503b626044c3887b1a5a345c47585730df618dc3a841bb845e02dc53988c307f6164c12688ed0376235450c8c4514932a1c53a8a6f18b5286605b8b15045e008c49e89bb11860fec18c86bd0d761dec1eb94b9054a3f723bdc6bb0d7a02dc58a822f127a230c18c869102aa11245ce87ef0fc6316c631820f2669112658a8023041a40c462d87d72006318a0ddc5cd049a23b405b8b7f162a1eb42c9808b045e008c49e8d8b11860fec18c881b119a1dec62281bb02a605540a88a191046316c54a87ef0fda1f5c447914d173a305463182f7071e438c02190030672309c80080b925da09ac71b8981186e4e1c68d8090837708bc011893d141e26ec46183fb06320f5ca5c88e90892111c0f781bb0d2d286611782b1103602dc0118c25127a437454a820d111e0c445ce477b90363be4055424d91da17341178201016e362c53988c307f6232c18c832907a22dfc3bd8c27018e438c8628339173a2f4c1b98311050e09fc449804f049a206c5f488d506d644041b681228ef702dc5bf85cd045e08046c588c306322cc45e983791432292462d8aff0ef62e7250ccb7f0df61c6c2db871f1e16311461b83110bca2e7402690a914324e1a598c5cd04022cc45ce820d18b6292438d85bb0e3e31144448c370bca22ac5be4a498b9a29247848785061e1344976910b00dd2cc62e6877b86223392117c0b71b16230c1fd88cb06320ca41e88e51067a0dcc05c8c87273e4fbc6608c71045e1dec5bf8379018e0e3c5e98c27173a0c443f78cd31e123c2c2e68a49908236b4976910a8ef708bc05b831911860fec6c58e51067a02e46438cc118e22c5446593ef273e00841b98a0f14e634cc0f1877b173a34641bb8bd3227a4eac0838c3703d2164c5248c270bba284c1458a870fda1f5c6229101182a318c384869511aa18ec3ad875d0ade3ee42a8428b918617345398aab05163da435788d51036217c444428b8b9a1c6c2dd910105152aae2e6958d22f616ec357828b85162222524c5cd0cf2455495c80510b6e133c3f6853e8ef7232c05b93ef273e078c117831911860fec6c58e51067a02e46438cc118e200841b9893d13760c443f78d59136a10d4ab9940102ea029c0fb8e1b03d107de14481e31ab22c545398d33033e07140e0958d0d7e305431b86790cda309c61b85dd14262a340fb877b123a1d6c631895590ba29223bdc96d127e056415386b711a908be05b831911860fec6c58e51067a02e46438cc118e22c5446593ef273e00841b9893d137634cc515832907a2316c4aa8bd31dda0ddc1bc8175014e2e745bf831103c612349e6822f033e07140e0958d0d7e18dc33c866d184e4e8c61b85dd1cce284c8be86b70eae3f1a117cb7f03c60c4424695cd18b602e40f48d8f05e6490c5558755045e318c35f80110fc6349c27f866d0a0600643bd4aab96fe490c60a8c5b0172008455585ef0cf203344ab8b4b0f5a1dc47248b30969709fc445877b2446006456c86129557305462d8c27274633cc3ba87ad169508be62d875518c61f8c69384ff11520b1c08a822e92ab0c6446180b707f6362c728833d0172321c6608c5b18e22c5446593ef273e00841b98a731a6625545ce838f16fe078c89e93ab1a32041c0f485cd1a221abc46a881b152a4534a3492ed1555346609f81430d060142555cc45184e3bfc5554d1183c645ec3a9874f0c6e19e438d8c2727463bfc8808602936b078c65b95cc92ab02dc18c88c307f6362c728833d0172321c6608c7111964fbc9cf837306520f44188895516fe031c61389b519a61734672c85f1121334e1888457091a2fa40ed8f3703d2013ca9549b594561eb453a87e3188a318c3aa8a130ee617942548c370cc2185a4aac0b7273e321c188825b06a20c6446183fb1b16394419e80b919822c5423388cb27de00841b989bb1456045c65081e32b9a0e7421a8457136a26dca008cb712aa05d405387ad0ff603348e08cf31829330646593ef273e0dcc1948391072623b4837943917060c4489e8ca103c6573422b8cb714ea1fbc3f1887518be3edc6334cb78b9a3c244488f0b2446480a659c329072241bc1bd8bcb17822d6ca6a4ca186223c92649ca951025321e05b9376984b02dc465886d288d290e5218b1497d3121c9df934497cb1d546184b7d98c6284c415875518b52afe58a8acb1925290e4828af093a72b3440846218fde48e216ac7ef06220e9c143412f85624d9c4e940b78bf602dc16a812f11860c64310807d18be59bc3f388a518ce21d47db45fb816e0b540978a7311860fec2fd8c5f00fa312461586b711aa2074636890b8ff2551a2fdc0b705aa04bc6998637189230ac69285fb0d6e3154715860317061a1ca1b40b791460b540978c5f016e28ac633816d0eaa188430880e12cdd18860978d8b119619dca10867f170619dc62a890b00f90b560978d8b05aa18844518a4292173a9467d890b04022df46024a4382da19fc5c183fb032659cc453820117ae0de4728462185aa04bc46183fb14e634cc465807d18921fcc2fd8f9b11aa4f84a04881b0a630c4429845fb8cee19ac3428c2b0d6e1d9a16cccc50476525216ac12f00fa1fccb37412f8bf604bc33b8d8b07f60c6416c83390172) (ReplayFast.packedGroup 6 0x5640a78c3b0e3219843a641598cea15320a7cb8301ea192c12d8b1d0046080460c804f050208c451c89b113662744535916f1166245c3e48df8825f30940578c6d016e26ec6c588c307f6232c18c939f27de0c4409783391c6205d45c1902f07ad04be61280af18da02dc9cf831111964fbc63889bb06520dcc1c994391706328421a8457280226d40a88a75189102be05b939f045e008c1008c25016e24f44dd8a731a66230c1fd88cb06320ca41e881bb11da31a49f781e303d22e7418883bf1ab2573421a93bf2ae650040f782a503ee04bc62d82130fde25e44be89b504fe491c6c781c5029e250c2cb8159015e05546228179184e1b1430441798d9e44d20acc1e31ab20c441df87ef04fe26d46c7819f12d62c5448b82cb02b1053e58a8171029e05446d68917188a1e1424884d30d9e5062097c9bb016e309463481e3173a356421a940102960efc18895cd045e080453988c307f6232c18c832907a20824097817102f2054421888d5188a0b1c3b28a49142626d413f888b04e6115c6c7906b10ba1afc0e288211a9e2d8a104c9bb086a55cc1449401016e08bc1008c2518d20c444618319015e05545098c451c26292426b881304fe363c1638a2e825f07dc11789bb016e309463481e3173a356421a9573054a07bca008b15127a29cc69988c307f60c641e88209049a067c0e2812f11aa1abc3a691350c6e09cca8b8c26825f208c09742738cf219b4a87424d83c62e746ac82ef077e0c4458a8d8f08ca26d4761836b149209cc48a81472232284c33c8efe83ef08bc4dd80b7184a31a40f18b9d1ab210d4ab982a503de50041008023127a230c1fd831907a202e40ba80a703ee316c10482ef049a0dacae3424d98b62c54699925d0d7e18dc33c866d184e4e8c61b8e670bba1b148dc8a12841302dc5ce83bf045e08046128c6906222c5449e8a731456230c1fd8319248609fc27f8c150f5a29246318c45122a054c3bd8e49025e23520fbc0a702ea02e40f18d59077e0c443f781f7136a363c13f41e9919602dc9f78c2511da2c540dd822f004624f450789bb1b1629cc69988c307f60c641068209049a0dcc1d4833917a602e4776844502ea029cab981e9182a0b3431b86790cda309c61b85dd151a248c4a1903112de264c24b9097051601dc35b8158859b096c1fd8a73141e24f405b8c25045e080401181bb11da232c9f7820d0412362c18c824d06e60ce405c89bb07522f4c7768175088a55cc0f48051182a0a240538c6918b6080c0f181171a66230c0a0882b089217bc1668c452202235427290dc859b083462d8c691056292440982cd152913962ef8a8d0c7630dc0848c92889320ac58a80cd2ce6254c62282cb122d0b3612d80510282083462d820114e6070c3a686af1e662352145c203041231a458a80231a660b3431d8e4083d3316c0f18c6911861754ac686830fda2aac2a687790df61abc46a881b11260c2418781e928d21c846228eff0d2a15bc86e424d816e08bc0dd8c2511da31a446593ef04b6083462d81e3127a26ec6c58a731a66230c1fd8319049a2f4c7768377067202e40ba80a71a3203ac7f089b113a20a2c2ea958d0d061fb4555854d09de070c0f4428b84b634640758b150046305402881490c6e19e43368c27186e17748b78a8d2061093605b822f037630944768c6911964fbc12d820d18b6080c10481e3162a008c49e8a0f137629cc46183fb06320ca41e893ab049a30dc1458a490fda1f5c622805118c6179438484e5200626342c990b31432500446a86950ade3f6a145c3fb118629cc0dd80b7184a23b463488cb27de096c117820d18b6078c9d5824d06520f44224805109ca17344da828b061e19e467444e583c64eac22b81e91e4a1224083830f22c604fa224c1e311961a0c555854d08ae3c94244830f22c1093688c80512b1a1fb4555872103d106ee05b88cb288e02dc46593ed045e309405b893d11860fec18c824d11da06ec5bf8a730402083462d8d8b21c60e3c8b68f4f059a3ccc46a86bb188a0eae4159672859b083462d8209162a1cb4011820114e640c416586c921ba2352165d0032052318a0ddc0b711da2dfc12681bb11960ca41e88b9d059a2f4c1bc82ca859b0e9c66942cb91da02dc5bf8d8b07f60c6419c80c722da3d3c58a824d03761cb41178023127a26ec53988c317a63bb4222957303de0a9416588d5059a24fc364897b123a1a44109875714250b3653983fb11860c6449e80b7045e06ec12688ed1b162dfc7a7916d0672031c61389bb17a63bb4222957303de0a9416588d50d5e02e42b586bb059a25b44c783aa859b2c54011897b123a084c248875f25dd0b2e5ce8311162a080440d92391e6e013c140923d033e04bc411878318b504be0118923127e04bc4b7891d142617ac0ac424d91da1eb40dd822f004602dc49e89bb1456230c1fd8319162a2dfc5248c45049a2e743f787fb0fc6316c60a8c63041e081c8018755142639248078fdb15c5093605b822f149231143d6893d1b1629cc46183fb063208341c78c5b1e9e45b43f687d70892305463185970d76010c46a85750ade0934272870d10aa169c4f0851e849b02dc1178a491b160c641fd820d18b629cc4618c45127a0e3c7a7916d08921aec46a881b04021e24566820900462c5410187d718c6400c48e898f1376)) (q (ReplayFast.packedGroup 6 0x19dc60c807d114e229445183e117ae30ec43a8c67117a139c3dc87f318be1d540e88bbd062e06cc4e7884d13a220444098ee921ee2e0c30886e325da31cc15c82b5029d07464518c6718be1d540f78c6d18321ee44528c3b09ce003c43a88a717ae0464349813d0cee01f4ab18c73103a07443b4831f0c222fbc65c92ec83df046433b81e9921601f20bcc3e1117904f600781190d26228c60c800f18da04f43af87c5114a30ec43a8179177a319c8fa813d0eaa139c3af881b023201f40e8831f17de1ca465c932710961634a1541d192e2273c51489d10ee23ba41008e77170505e609e8c670eaa139c40d811900fa229c5eb83172302273c25489d128563ba437192ed24462e0c63982c1029f2424ae78c04827b046433b8c5f19ea064c98081d0801f04640078c5f01ca01f408c86cf2ce60864111946c801f0464ab786cf0cee1d7c87b94f3295e42f4a7d800f187609dc40d92330b39046608c813d080a04f4a1041199856229461d807d0232053c7d69547027a31b462a807d0fe61ff43f38c5f1832497c633414f82da1f9caa3413d823201f455a837c825f106c76741199146046433d867f009e01f41be83c1025e0c445458d0305e248da097c37d027a04661be807d025e40ec8d68c730d0e2e0c3379057185618dc62a811918be053c5de86c113f6228c82b8c670eaa229c1ca414f80fa0f0481d8a25235a2e0c82b8c3b1856315445188a718ce05b45eb875518923eb46b98e0314122fbc6998a13081a32b208cc07d025e40ec6398119255e2ef2097c07d06fa04bc4048c73023259dc5de412f8d1219cc61d837d183230ac62f812f05361cc45128fad15124ef2097cc3b183230ac62a8c6d28423bac4518c491f02319a08cc7f32cde04bc08c81339146064a097c8a717ae0c5c3f9966f119657fc9b286770cd630645c18c2b235a30ec82b837901ea38e4468876713f6228c64f8d1b12e2319c3c98ee88233232c3f993e10a62502205fcdad108253e2057c8c307f6232c18c8a731b1626ec49e80b7184a08bc1008023015e31c458e8c6d025e2e8456d93ef2a42080c19c8c5f0172053c08c81711e9a38c48198175017e36b446a8b8318560f5ca5c873303c619e43bc82d7226630640289023189205048aa8c6701d62f5c80187390476110c48e89af0a5e263c66a90e90f3504660a78d8b07f60c64057812f15b60ce405c80b718e22e84a908c5f045e080c80d88cb27de30946368b1d0046080449e8a0f137629cc69988c302f204cc4a1893f1326255c8078a1321ba235435786b718561de460c8e370faa30ec32388b314ce297c4f28d1b213e329c08c8fda82671a3c56d833901720ca42cb86bb11aa206c2ba856f026630ac692946f0d2a180c37d86532b1a3062099cadb17421de43998c1900a21e2481184c903762e0c0f18679028245540758739136629ac459864718761854138810926ae1b9414a8a95061e04cc44785a9159906ee32f8d231cfd05e66c580af025e02dc6388ba12a42317c6128c6d045e08041d58c48829f02dc9cf412f816e053c097939e829f02dc46593ee825f30940578c6d062204bc05b8c71045e24f44dd88c306320ca40a78373072650e45c18ca108ae10d44da9573280229d40f782a5189205540dd414f984a02bc636822f0402362c1fd8319067202e40a78c5f02f22e0c0638c2b03d218543f786e519dd07a6057814f18be362c1fd8319067205e45c180c718563094636822f0402230c5158a73016e31c40fb804f05aa2f5c3f78311050208c460c8661187603d451c89b314d636247cb4179984a02bc636814f18be1fbc1fd88c3145629cc1178201016e31c46c58319067207dc60c80b9062204bc12d8023127a26ec69981e3077e2d6c4da827f086a363cab981c103de0a940a182130c6e19e4336897d1856415c5468942829f02bc1fd88c3145629cc1178201016e31c46128c6d1b160c6419c81f7183205e405380b9062204bc49e820f040e1f240dd814f1706078c1df8b5b136a09fc21a8d8f08ae08c40e08bd702860d7431b8d1e829f0c64461893d016e08bc0578c2518da04bc1038d8b07f60ce40bc80a7041e06ec5158a73040231c40fb8c190f920c4401181170cbe013c45982870502297c1d38231193e2f5c51c835d029e03c422081e9187507de05c83111e6e1fec6c2881b248e23545c186af018e30ac3bc867518be184ca5d84a921be4c2463341799b160fec18c8339017204bc61280af18da02dc638822f127a26ec5398a2b11860f5ca5c8435051207bc16b82a516b62e0c8b680c7185605e40ed81bb03ee3cdc6c287790cea206c86f8c5f11aa319c35793090952184a0fbc1e1086a2d6c5c183110046080460c804f0cbe0a1c14083a708fe2f5c221814f187619840f48c5f26b636b416441e984622c743e488b314ce33540f488a918cd07a62978d908377096c58e802314561eb453a87ef0ff61f8c6248c5f03ee30620bccd8b06722d6c5c180c7185645b405c831104b62c740118a2b091a122c1d38bd702f231240f48c1903761eb43f787e318be07de63389152006392465141bb83d20c4463882010376053c61d41e99e6e488c0ac41bb8cc206ec79b92230a9906ee1888b8318e23064027865f1c6e1b949119239109a06ec6778c5e837731c46768f9682f30c446388a750d9e) (ReplayFast.packedGroup 6 0x318c3aa882d19fa2ee4436841317d637cc18c84490bbe23240f681ab062225c45ce8a291d5507b66a485871f2506ae005829b08262fac4368d491be611244648fd3184e177c4168cfd17720c642b583f118c61ecc25b875515962c544478c71109a3f2c4b888a1146e28a44df8bbf0f2e1e643b984e103da083c7ed898d21660f5a091cd49105a0a6c2e892d318b606ac6318123173a1fec8e241ab90ba167a091c29b18e2104c5f5886d1be611244648fd3184e177c18c8645041a1ed409189711b51048e10686450a1a0a6c7e98c2710da35246f984490bbe104c5f583190ad60fc44638123186e25c44ce83371f1235242e8829b08262fac18c83f11fa6309c41690e3067a2dfc05c8671100e4042091c00b05362fac46387b5041a1e2c18c8c27159621b4465861d0bba40d409189711f9626f42248a29133a282451b870903561dc483c90e3067a5684adb900b0bfe0304153903707aa06b49c041ab801608ec38488c50bbe1ed418b8377041a376c4e78a1312e2350c4e889f1130626ac4ce828f195e099405083370676011c15681810c0206aa327c7fb2471191614d8e130eaa318c2cfc7e1105a48e41d5442da0ee03dc890440591fa23e423385dd0bde18fc07a837f051e46bc5048a111b32226418b8321064634cc50789b31506180c6b8836311d600d4216840508921cc45dc94ad279e31a2224cc4305363112202c0350d2a167c202442d91f231bc39888a3188e319434a8855080b15b424a8fba8517075c9538f7a812b23bc2164075a15a30e2039c285050e091c97f4071978e2da45e28bc9018e18fc3848eb080af320c25f8c390e0a30a47b9912c80ab1bf43228f2880a71b147de401f8016007c49b804880170a2c5ac800b16ba0a6c5aa8449166a02545b0400b95260a2c5ac800b164a2bec59a8b4f16aa2ad431b83110ff20f04038807300aa01d40298057080a40249b293f51ff619ac5b08b211672013c59e816d16820a1c5a2928509ce1adc3848b4d1a3a08940638b28880b0a2c20245a78ba64d022cec6e122ad15d618885748b2f08941a3457d90863522145cb6111ee23e4476828a8aeb0efc9214573882636bca5188da8adf057c03745318d6e399a276c67926ae036c9ad44e583de122a22dc7c9116510be2118d811b710b5e0ed8a9485ab1fbc6cf427781ba39dc1109356849b0c2c12294d281334ad42a640978df65632005cb6100162d6404c800b16b22d8447c88f704ed025647d8a911691002e5b080951692002c5ae829b11f62d5204acb6100162d7414d8b5511fa0932005c00b16a5024e06386551bd5002e57d8b3500e201cc02a807500a6015c005900905ae2ca416a809516721f0404988a52a19024e038807300aa01d402980570016402457d8b3505ae2ca416a809516721f044f4892f0126229c596409380e201cc02a807500a6015c0059009012e024c1bb941c812b01c4039805500ea014c02b800b2012024c04a965d114a229c590842f16822cb407a823b08b50b56594807100e6015403a805300ae002c8048637114e2cb41bb823b05aa59744528b21168218fc07a8b3d1472565c4d58e8f2b710b564538b2916720b54596807100e6015403a805300ae002c8048ae70c7619045908b3d1fc62d2216bcafb166a096c45384ed16720144272863705ae22945918b410c922c82272c07100e6015403a805300ae002c8048afb166a229c59684ed167208ec272807100e6015403a805300ae002c80487c1012e024c45295ef13d224bc6de820104cd13b63fb846f15251396038807300aa01d4029805700164024adc87550f6a229c596823b167222945a095ef09ce371c4f044d78982184223fd6170451112647e8b6088371f2c459400b80162d744518ad4880b228c5ac400b80162d544518b5911ea2d821f0c581102d002e005825b0757217441688131022222c4448e2905c215f418983959a923a421b5c8ef001d0b5e5a4864105ab22945a042cd91fa003a165c2b91dc90a2e5ae8277969209365488b34813323b45ae400b849a1eb445188ab0f4222a45ac8b61165a2d040058b390fc223d45aa400b870a015402b807100e601d402995b904b6024c04c86471166299c534898513ca35ec891904f0a4a080425484b7167a002c1a686192446518c40888130b020ae4037400b812a02e406e800b164109363d687d90fae1f6c5ac8b39115622a45968b41070a191c5ac8093013222cc533898513ca413c292820109524074a23422f8e221c346164209a98e21420fbd0f9046a36442d184ec83df076c3a286c283d30ed4ae641d198aa193c6154179852e0fb20a7c3b31aad046633a8d7880fb01bc9768d76801f003c03e811927ea40ec34081e92835003e0a781ef18e6003c03e87f303a230ac60c811902f24d9445386370cd62e0c5eb8c3b114659dc633816d177a139c62480c71dd232ec7e641efa94a01f20e8c11900fa415c3359546829f003ca1b8c5f1856306408c807d114a228c61d905718ce05b43d987551892053c3fc8c6d03a231cc3948c9d17de04347e193c1036621bc8c141d18d6e207493d414f98be228c633800f114a512482b8c3b114e2f5c1f08c2b023201f49b2875518321ecc2738b83009e03d477489e71bc2282209ec7810f06134410c8223191201ba007c00f023207bc349813d18da)))) (q (q (q (ReplayFast.packedGroup 6 0x563499d8e5b288d0f5e1da88b10e361c745298381249a511a1c0c68303c61754277854c80cb1a0c03242778b9e1b443a541cf9036152c40a40e183c60ed43a6827722f61c7c2e78a5326764682055c5d5257213bc04cc71f0e42294a032c1e3007a0ed404c81ce806b078c6644033a7e24cec265861680632bcc3a8400980662c5432280090cde00cc58a88f9163900260198b15163a1a2457c8033162a00d456e865700ca2b8458e8009161a23d447688f716222c6458287e30622352c57a804f1c222ba41c3803716121f2468a8030806f0c443f18eca806b01945708b1d00662c540048b0d11ea23b447b88f916222c645828af10622573c6a488430b4d00c60198b150ca600c401b803480cb2c740198b150d1201943d68033162a1f5457a87cb16121f445888b1d2a3e23b447b8b19160a20f46a485d511c6224c1878ee480cb2c7457c8033162a019457e863d0bba0f5c47a88ed11ee23e41cd839116222c645828af115ba4f6c5724065801222a458640358f92418a019c00911462c32004c00915fa229458a8b1d0b3e165c574803315ba0e1c47b8b05006a2c240708ae10156019432f87ed15e903861c3803516121fbc032c0e1006b00d401b87b11b2228fc4d986c8806719ac2cb8ae90d26019401940e1961239940704033806a00cc36089af25522bb4364837306f60e041c28ae515e22b842068d528d9300cc01a88ed14722c649e78ae48d8300d40188037130a33546c8879d16122134415888f11120bdc3f78ae1070a09aa349c00915fa19b42cb8ae9006a00c401b85bf0baa2bd43de86c1130a279466a86930a46147c6c8865309522c2457c882b27164bb43c48ae52bb208041bd826915c11b065748035006626bc9548aed11da487c58c46938f7a00c401b89e50a46147c32984a90c222be2348c85f1f051a2647c8af0893f17543f6849e8b2f00244568afc84ef1c84b2540ab8f7e00d401880371166299c4c289e519aa09ac0558d910f3a0bdc5888b09109a20ac445888f0fda2bd42df852282d70ecc2cb87ef044a108467740ab806a00dc3db950280132c740b58009162a01963db87bd0f622c4457a8b0911da4b4c58c4009815600dc01a80651602179401987090c5e283466a80090d121e7c3aa82770d222c22344c06502d6002430e878b109a213c588867316121ecc3da8af515c21a042ea81e725a222f46e888908ce7064cb3188890b9a274a13bc037006a019458085e500661c243178a11136600243c5889d0eaa2c240c988ef11e62c445788de5114e2b74574836106f20e0c5728dc515c105ae0328b010bca00243c58035006200cc01b8673162a05ac58c82770c5e28344f28cd51b221e74584884d03261e042548b1d109e2c444788b05111216fc2ea851f15e905ae0328b010bca002401a8033006e39940b5467380ca2c042f280090c3a19cc57c863d222256f450487551a662c2434486919cca2c62344c63d12021adc58896571ccd19ce3398b05120624344888b191622357c5784673963a23b447a8b191b4a2c42337cfd315e119ae47b8b0481c323b458c406580ca2c5458e80e1163223d447c8b111be62bc22cfc8f516210386032859f1629019658e80090f1603843358b1100ca15160b686770a8919ae0b6929b01721b3c14d8ffb16320dcc4538ae90cd652c46f28ae515e23d846ae8ad68cd705b44538ae91ff60dcc94d80b90c3a00d40188033006e2b741538af50c9238f4093889f140e258a153c16d0d9e4a6c33b85d5198e385c0c8853b230d038658e80ab960a23ec588829b11e22c62032c8ef163100263c58035006600dc3d68009162a019458487551b2228dc51e8a2b13a202ac58887f715ea0a9c57c866b1602038458e956f160a1904381862c8cd7002458a8037006a1eb40328b091b2228f44e880330bca18bc13bc709001d02ae03280ab15ca09dc5828b1d11de327458c427791f62c72032c009162a1eb401a80370fd61fc45888af500ca2c14320866b13c233dc68d879b1136444a032c009162a1fc457a87eb16221fcc3d68035006600dc032884f0f3a28f44e882a715f24ea433740ab80122c543d6878b006a00cc01b8b091b2228f451f8d1713a224bc13b8b1101561ff457a82a715f219ac5828677163a23bc58c85450cdf2c042f287090c5d19ae57a86411fad0a9e30e863b222102ae5848031015509de58480310ff202ae5708caf211900263d6878b006a00cc01b88b101562c042f2800902d72c246c88a3d13a218bc3848b1c801300243238af50fda0a9a004c00915ca1e2c45880ab160217943d68035006200cc01b911313ce0f5c50687550722279466a8b0915c21e743f787f516222bd44398522801300243c588b101562c042f287ad006a00cc01b86370c8e18f4321864b15ea2be45828add0cd62c246c88a3d13a218bc37d8277100217540b592b914862c62335c63d15f2192c56e864715ea18dc2678c8480131e2c45880ab160217943d68035006600dc4f3875516120024322cb190b3f23b458e43d7916639d488942a7962223d458e41eda89630243298c1a83570a7c14b810f02b615740374123905a0a6c67e8bb903da0a9c0d5812311b50a9e41688db10ba20b44088ce31a9107b64168cfd0536316c46c8d0f1cca35243f793f283570a6c4168c1511b60a6c7e98c27096e) (ReplayFast.packedGroup 6 0x201e005800927652006004800b1fb51ff600491c08feb0024005901e8fcf002480747d98016002487f402d8012002c01647c58012002c54740278016002401347bb8012002c884472f80161cba3d4c00920251e9e00590d48f43002483047938012002c859477b801600247ee40078012001a3bcc009123d1da600489188ecb00240058ff68e67002448e47318012245a382c00900163242381c009001624b2349c00b0012251a344c009001624922a2c0090016250203dc009001601ea1f2c00b12450ec6005894280bf002c02f436b801624fa176c00b12350a9e005893a853300247e44209801632520e5c58d00de0b1c1628ac7068d02ce45188a5045a53cc030886914a60a74072929b0a8a0f8c75d92c7133e2724409855f1dea1e3c1d880b281cb229445180610cee55bc11681cb01ca4ea483e84d11b7a04f43dd82088397229445180610cee072c0f387f91ff60a9c1dd91888397229445180610cee55bc0e581210cde07ec87a41cb914a228c030956f045a53cc0e58677009a18e48c490f726c642f454a8ef2832349841db91cc80e3003c453807117aa0a6c5e883e511f62a445e54071914e003c03888f11795062e6818ab507820c44430867b246d01c6451818b0326062c34488a706d62f440388677114a3b7441886e51da2185406d819703221d343a98cc70b9a21dc56c91890e5634a400c91e308d20a820c5c8a706d62f4445288a30d26062c2ea866f1fe6222442f853a83171a4c453868906d62f44038818b0f021e0c09e84d10992082656f8208846f1e0426884c90413229445185b5102608b454a82091d8a28ba0c5c8a717861a4c1b58bd100e2062c11b84a51c5201ba11bd0d9114e2f343d9807106d62f444528bc709ce1a245d186770e5a003c4268a951b2a28dc057813b10d20a645e488d71fca2ad411b418b8cee229403580690dca3b4430a84d521ee065c0c5819100320f8c64592e907d20bb40e2874c8d27229c3448ba306d62f443968071119622945e390d9001e1eb43fc87eb0fee3efc5e68bc31792235c11b8fe3199d07ee45388a303f62a5225ad0f50e8e0e26976942a846f002c004870909ce1d545c3820d117e2a7c51d8b69008619241e983891ce23a0487f91c9096a12b418e8a291302009c11b826c8d13229c1b58bd100e219dc00788bf114a2f1c86c93631d322da42518bcd0eaa3b7434487ad0fee3efc5e18bc911ae19243848091244a28244268a0f1de643d42a58d0128551a2645380710cee003c46595bf199d128e3f5816d9b5a4dc2038c00f114e2294451816d00e2128c5e1466f83ce597409c44a3919623bc66788f109462f445e58ba30fee11ba038c8a7114a2f1c00788a302da2f243848bc50d6e232c86c84e70c762a24235912d179a02e425488ef199e01c45e88ba30fd6136ea3a8781107e4cea038c8a7178a228c0b688cb114a2f1c86c800f012a333c4788bcb09462f0c273928500e22f34342934e894723c45e588cb199e0254b2e87f70baa01c426e87a688d7139c31d8d1c87eb1f0454b42edab5e1cac3a640b78fd60f1c0fd88a505da56bc39580b685db1d140ca8ffd1eae01ba05bc7eb078e07ec45e829b2b5e1d44529887705da1e043c180b7097a341c70340b7801e1b241b98051114a2134976860f0586050423590a701d63b4c09d80b7173e2f5463294790f820b6205bc37312a202dc4d5835f199d07ee34280511646229414d884d01160764349868906e622dc1fa87510e9a21dc11692e703f636f43c08adf09b508b6367806083f70a6c007874d23622294b3486c90ea221dc43f85d3109a07ec337822d09451b2676a8c16894753ac12184e7274e33545428ccf05564bb414b82c9094602e436088f3087e01d447546c18eaa2e9c5c5820d19f119be769813b19b2090c33788f317ee2ff45fd8bf517e21d5479043f5915e1a140288b2303b2003c37d871d038a070c0df92e702823bd482a813b11d62a0c4d089ad1262539ca9883f5078a33621facb0b274e3d120fdc019109a22bc14d92e702721d443a685d310ee15a43d481fb246652cc1448dbd1da6415409d92ed048619bc77f8aad07ea4c8a344c1d90d0a051c34488bc8d27076434283bd24de051c344c87b03861d42338c40d238d0f866ff9005172d07ee0fd83e10f5119be66b8c5c8baf1a0c7c642abacd2090c77f85d711e631945cf8c5d182e01d4614823b0eaa18ec155466ba5da38da2ebcbfd17f6300c2eb8bf08c8b179438490a881c353745f540658ff614fa019c03301ae22c403240ab83c619c4055854c80cb019433883b501c202aca2340d781ae167a2e7c7bf18c1169e0eb81090285108e99f806e87af09c40a1410b881a546a06bc0d700663c4c211810a84ef0b84839403384ee00cc2cf80d79be6035a019c277116200cc1eb93ef02174bc4085459f91624fba1ebc8b12bad00ce33e80dd006509de03288b104ee511a1c0cc391d0e30a213bc06504ee173c1c0917b0b02163c34181e3275e1d4403683d7111214fc42e8f8b0b2f006497443d7876a019413b85cf22f6078c34187510b02163c4088a9510fa07142464381876a0e0403282770b9e078c341875122f6163c458840d0912115452985bb17ba22ba13bc68326764fc413b81e307ae153425e955887af22c4a2342778d06078c45883d704ee)) (q (ReplayFast.packedGroup 6 0x1fdc2ea86391df616e40f241cb8cee01e4059829b001e4aac45382fb01024bb43578079053601849738071001e228c0e581d7174e2db438485e5062e49244e6843520aa285c757919883970a6c0e580f52489072e21f81ca81670a6c00788a518622eb45b9966900e20de43aa88a5053630e40078ab5172208ec10687b50a563b6c4678dc0810301e414d806125ce19dc038800f114a229c4518611095202cc0408c3318622fd45d68fe3156a2dcc5c8823b041a1ed429590a08103228c45388a5001e01c4030807905364b9c33b86110952185405c80b30102079c7f1866f17fa2fec12186c117e1020645188a7114a003c038806100f20a6c97386770c2212a430a80b90166075c2f290bb01022ff45d38bfb05f62db418b875501ea08b445040818cee185485d88a3114e2294007807100c201e414d92e70c2212a405c80b303ae17940408ab5009a093c5da8a9b2bea2ecc5b38b8501ea0e0c11d87b5052226cc1b0836306420c8c7698435089a112ca2a872f175219244f34291942228fc450862f2aca137431c424f809a1794038800f114e228c51d824f16f603d41168a11233e18bc32484dd0c723042127c8a7147601c418b804d00c20a6c973824f01ea2d945bc820d0eaa36aa127c071062e018414d92e7045a2844450862f0eaa13742738639181d08b60388317001e269c4d9833906be3f841f8843507d204ea0ebc0790cee018403888a5114e228c61f8c4117ee2ebc7f18ab514763ce45c9823b1f0d020637d870923c21d343a48bf703c607842e9808081670a6c9d0843f053602cc0e5c8f318ca31746238bbb0eaa179418b8fd514b902ce233829b01ea23cc6328c5d17021d540f3866f27d20f4444a4079816601e4a0d4167a5da2a6403740798cee446c37188d900f2237209ec193027902ce4518e8301660edc1e083c302ce1ffc45188a5001e0184acb81911a7601c4090816f9872305c5c08ae71775059e05983c11d060edc94e867706e601c445286330786199407a8071062e003c45187ff032208ec0e583608243003c3a087ff025e0642059c677117a1eb4741806100e2003c45288a7114602cc12d87410ffe08ec090959700a22c8c0978c3900ea059c60b9479170217943248038825f08ec007941511de1c242f285ad18264f8c324909d11ce00e2090c25b0f5a3a0c00788a310064d7474180610e82228c45286330bca003c07280710ffe08ec12d92e70eaa04bc0b7884f0b5a0e0c090416fa94e2d5a097c0711d06228c3ff823b04b619dc00788e7088a2d5c09d8a370b923a3c94e4121914a18cc03092e700e2492470083170276172494e4119a63e121a059ce83001e064433b88bd0f5a3a0c96887f30165039631987090c46310a059c00f1146244c452863300c24b9c03887410ffe1c242f284e7016623bc4278c5d24021d5451e8cd513a22a1431788eb06ae3c82059c00f1146244c45286330ffe139c03087410bca1c24973807118b216b43aa8649244a4b8c87d884d02764a740b78cb90711018600788a51146018409781210cee0394a0d80b303224b441e08119117906465cd88ef173d046645288a300c204bc09080e5283608b4a7986772ade4ea47df88b702de43dc2c6884b10d652bc163951a8167048407288a51146018412d811901664ea440140b38242039445288a300c204bc3ff825b023241d4116941b032219dc94d8071001e229c45e95c52b7e0dcc6a791890df6064c8fd80b311de213c7698df528f20b6208cc8a3114a0184090822d01ca04bca0d825b03221ffc038823b0cee003c82386330cca03d41c1811908de4a7451c81cb93563a3c9ae411980e2228c4528061024208b4072812f2836096c0c890470cca0e0c31980f502321ffc11d94f32ade3efc45b949f1036212c38e8069058e0b0452981cb090e546c94e8435027628e425789ab18ba309462c41918cee55bc6f281e32752200c2998752824322944518061025e003ca10837d0316170c0c8867f078623fcb2e812100a2555c76e8291049e294c30881d72baa424498345c3946a2e7a0c8c8a3114a0184097942106fa062c038800f114e06444788c2f189a4be45bb80f50706170c60695970cf6473462583b71f0e2ec22e1c0710706229461780f511463134030812f28420df40c587c109ce010c573864925f62ec44b189e12b4a0edc09385210946170a0c8c37d114a228c030812f284201c46328c3927ce2e0411d80f50706064460b87c1216e2b9c5068bbb19aa56942518d92832301c445188a500c204bc632823b2842565c33d819118ba3e1c5dd491b81ea0e0c1b146c189ce1b02005c00b157d21c600590dc80130024005887080bb0024005805c87a7002c00483d2923300240059152922f002c0048abc86b30024005835890770024005883a81d3002400580e8922b0024005902c9223002c00490308a5f0024005852e893b0024005849c921700240058aa886b70024005835a9213002c0048a2091af0024005905c8c63002c31848c38012002c52742118016084245fc00900164ed238bc00900161c5a44cc00b001250fa380c00900161c0243fc00b22cd21d6005938090e70024723486f80123f3a434c00b2015207e005881e90c30024725485180160024a4646cb80161b2a41ec00b0012275a40ec009132920260058009143d) (ReplayFast.packedGroup 6 0x204030807900e204e645c8139174e2b145b6866f0fbd04e6040800f02721f7a05bc081016e0844a0d81398d021fdc2838138842302dc007808100f2018445288a7042216bc337941a842323cc007413d8e620a9a05bc00f114a018403c8eff00e20a6c64e82cd186a16b45db87092821027604088a500c201e477f88a318462ff404e8b7b0cde003c45188a500c23bfc611809d16f623f4031409d914a0184451800f1f5230cc038863f016d0206452806100f23bfc038800f1146020404e8c331f52308c5fe8b7b2a2a02de8d7924b16a204ec20c940e813b0204452806100f23bfc038800f114e228c09e81d7013a08ec05b8c0917e2302c5b79515087e1c2448d8e85189d0276452807100c23bfc0eb800f114e228c5c58b9117262d9421f83752a2a0274925832911e604ec1088a6d2c0102de452807100f2018477f8081001e08dc05b424f909a19ca11bc1b916da23f42d688f32081075e5c78b711836301c0dcc7c1052104f604088a500c201e477f8071001e229c12d813d0372075c11b8b710ca2301c3248b33249623cc18b813b185210645d5423780e2003c452806100f23bfca8a823716ea2de45b788c50e12139c54490fb11e623f43578b6717024cb42d64237aa2a01c4007843f114a018403c88a7046e0ca45118cbd21ca16ba11bc07104b622940308eff001e084461f8baf0eaa330c09d8419045323cc623421186fe03d421f88c50e12467c8d78a091422366447988fd113a0c845158d3313662a0c2028d7106c623ac35a86b90f1a07ec0e58c130536305a0fdcc59053631720e5c4b719e6072c3b741d79dfe14e45538bf716da2fc45f98bfb1412283446287090c7e139c25b87550f6639c45158d3313ca2a2487d876f0ee608f488f86b903970ac410841b9827a0204030807900e2003cb3b81b917ee2db45f98ba70e122b1465486af20ce22e20dcd677010201e40308071001e2294453843f037223cc2d741b980f206e209ec8a5001e02deaca829b2cd10206452800f0102079caca808103ce018c0078079016e23f45f940b78102079c00793950102079c031800f016e213c0308071114a229c3dc81cb087e1be409e8bfb0eaa50b20e5c63b09ce079c031800f109e018439681cb2836232c0eb88c50e1234248d541d7956e207c61f41cb8fe64d9205bc08103ce018c00788a32c290206342807900c201c400788a5114602041de80b7053622f43f582aa82cf1a4c15340b780c634ecb0a884f11fa3bfc5fa8bf717162fc45f987090476139c31d803881030184038800f114a229c451808100c634ec5a380b72c2a0c5c007884f027a23f45fa8b8b17e2139c1bb82d8827b107482a40b7816e58543aa884f062e23f45fa8bf717e2231479040b791fa2fea040c8a500c201e4038800f11460a6c1558dbd1146064c3f580790f02020415e94fd0452174c00c84d281031fac0fd888a80f3018445388a30cee01e404095970fd6059c0e5813d03ce02fc27687810f063b1426482bd01a2222c05b8614827b072c0b3807901021fac33b88a3027a0f1a04ecb9106ea2e145b28b8d013a3a1485b416f82de2e7a0e5c0790cee2ad40b3807901021fac45183c51b7a2b7c11b4167810201e433b93630945020603c829b001e228c0e58c65286a228c03c808103ae072c5cc80711d322dec1c188a5186603d40308c410cee003cadf81670fee51d460880b90c92010c89f919e839701e404081d71d32018414d92e70cee01c445288a71146072cadf83b70f5a1fdc127823b02ce51d41a382012b260d4c6048c0f16de2a8c3aa838306ae099417b8487091e10d40db8e01222e0fb409d4357914a30240308071114e260c4c0903f193e04ec711891a86a701e404081d703960edc0b383472b260804038824f047619dcadf87f70f5a3a649b1829b114a0bec6188b730eaa010c1c18269130233dc3cc8edd1d39059e33b936300f20184452933b083e16742c2816703b612042bf872a85f701c411d83b700c24b9c00788a711462a8c273829116ea2de438487551b2258247388a37147a28fc18f8a2b13a224bc09d862f1aae0d4c10090a10a2e09a2148c4e7047603d432483831dd2279c508889d2409093e03c80810cee075c0e595bf0fee1eb474c936300c20a6c9738071114a229c4518b9106ea2e5c5b28b8d15461d5432484e7244a4b8c42684b50275075e3fc83bb1ff5072e03c829b001e2c5c03c813901023a6403888a5039630c45fd8b7908da303a0e5c071114601e409c88a701023a64030829b001e22940eb8aa303963b546e941d780f20a6c00788a52cd1072e3aa8aa309ce374c9658a3d13a23ba48d4408180f20a6c33b800f114a229c451808103ce3f8c33791b12cd21b24a75928d09ce01c40078b1701671d5474795768103020437286e125da01e414d80610cee01c400788a5114602cc6328c3318ae31047d48b51176a2dec47985e501ea0de45fe8ab5061e01345cc81e5041a3044324804321524474843813b039202e493a8617152a43d2059c08125da01e414d806125ce19dc038800f114e228c05981cb08ce2ad418781d7009a1c242f281e5048608b45d495f516ce2e1427386492c6108b618b8a3b045a2dbc5bc8b6509ce1d54b04422d862e03d411687551142284c4d98a0906c242dc11d8b8c845b2e5c5738c0e83cb))) (q (q (ReplayFast.packedGroup 6 0x302a090c25b02de34ec09041138476096c77f822f046e2acc6168c09175a2dcc35b870f062e195406380431c7a181407687f513f5039604a825b00ea018404088a500f21a0407283c31bca078cb2e8f3f022614f48bd8751097a478ca3d8315264e548c24693bf0b020f7c40b411381020394b2e81e307861a0404a825b00ea01e445288a70d46482caea8f3b1352123413b83ee81cb027c04e8071012a08ec12d80750102018400788a5114e228c026900d0226039494e86330cca03d47bc828e82271a043fb85d5239e18e40f2853b0b6e120c3a8409f812a096c04e807500c24b9c04088a500f23bfc038800f114e228c60d8651175604e418b837702263cbc0269581135626c450989d10eaa18bc61084dd0c72027a089d65d0e85025604e80750102229403080791dfe003c4538113183619446148bab171e4fd44b38c070276139c2fd8a092112079c04a4113813a01d404088a500c201e477f8071001e229c4518113185a311c5c98baf07824fd460584e7025e2a943f98de5009e2dd40ea8ee9040228246c593fc825f4fd45d782f50129044e03a808100f20184038800f114a229c08993f5170a2e445cf88bb158a2d94b2e80948227027403a8081114a003c4518113175a2eec5d48b850e121adc273863b259a2a2489688b5176612a4746411380ea020403c8071114a229c451811318722e441e0812f154a1fcc45e8de50c6e013c5b981d5018e08047e68d3927f904be17a8632822701c40078113182e2e3435b8ac516de079c4894113801e1c240388317013a01d403092e70102229403c8eff114e228c273863b210243ec9a384fb14121d746c5810b18ba2e7c0c987f30f06379410085d8821718ec6998d71141e1c2435b80af1f9a2a3421680c9000e1de44f7896f0005027603a8061010201e4038800f114a228c6198c4118462ffc5a88bb5158a2dec04e8b9903ce1ffa04ecc41001e308c6198bff158a2dec1e1809d0c7630448e787fe813b0ddc12d8c41001e308c6198bff158a2dec0f183c30d0a3ea456192e71dfe10b404e89fb140a346c4e589a7233e3d2c34a80eb074a051c05c80510676143410189de813b096c6f283c317fe31946118c411dfe3f3430180b90952482c1cc805124f21ffa03ac081114a018403c8eff00e2003c45388a3013a075c0858051016e01d40979515189e28246998113188231945cc8b7b1f9a42a405c813b081a51d2089c079010202740858051016e075c0979515114a018477f80751146229c6278a091a6635c450889b3141e4b9c03881911bce044c3e0823b1816305c5b786b71f9a1a5407a83830c0602f41b084950ada0c84437411380f2020404e88a30216090c3d68051016e075c0979515114a018477f8075114e313c5048d3302262e4c5cf88bb1f9a180c05c84a909b5064603c8081013a042c02880b703ae04bca8a88a500c23bfc03a88a3114e313c5048d33022606445c68b9f11762a243019667172d064603c8081013a042c02880b703ae04bca8a88a500c23bfc03a88a3114e313c5048d331ae228444d9811300e2003c0c88b7516de2e0435b82fb2cce180a0c8c23b01ea0e0c48d8361089a112c44e832106461cbc4f3412f822601e4040809d0216014405b81d700c24b9c4528eff00e2228c6168c3318122dcc61c8b910d6e19541c180430f8208ec0c8820104d2260c5158d330c064134254812e80eb01e4040809d0216014405b81d700c2229477f8071001e228c7d48075046e30245b98b910caa1f0410842378e120dd4605822983722dd2108c8a5001e01844518fa900a202dc04083b700e230b46048b7317220e0c021823b11d223940d289fb13023f3471d8268834b33dc64f81a483230204452806100f23bfc4538dbd1ede30c48349618825f598c6184113914a003c2a988a3114a003c030810b00f2020404e8051016e064469d8eff00e21ffc3a0812f182e06e45c040b78102229c05b410b83ae01e4040809d114a018477f800f114e228cb3b810b18663ea46088c6517fe315c31d84b71cce27ec68d8c4f11de4192085d67703ae01e4040809d076e018497388a51dfe01c400788a302162ad4319891301ca139c31d9081141236645158d331506044c09d8f6f081a080411493c88227111497188eb0eaa044a085d67703ae01e4040809d076e018497388a51dfe01c400788a7114618dc45a8685009e0844319891301ca199462780f5141228446cc8a2b1a6626cc541810b050608049e48229081a04ec2228e0325521e444754229acee0184214894901723f3461f410b81020edc03c8071001e229c4518231165e4aa412c810b027508461db831115160a1c0fc882104b2579c1788f4683af01e4040809d00c24b9c4528eff00e2003c4518c231836194460384e7027259dc4b38c211d1604ec3aa8ab50c6e4b8a09cc8a300f2308c04088a500c23bfc03888a700a2075c05bc685164502761db93f5239e186a040c079001e02045f9894b001e01e40408bf30536449a040c061001e22c40408bf7013a23f4224409d801e01841148bf68103020403c806100e2003c45288a7013a10fc82a8bf50e5204e204ec00f118a027404088a500c201e477f8071114e228c05b8bf50e12084414d8c9d20862e9c475831715064a5c6cc875505262fec7a084f48423003c45280b717ea) (ReplayFast.packedGroup 6 0x66c321823718fe22c458987fb283e312c0258243058a0adc100857503f208c4233863718ea037406b8b0f189a1d543d88d5f0266093425484c10c1e1dcc114814514522f2c4108cb301d64a8a126c04b22d616aca29423798fe22c4589804b0336190c5fc8237121e090c16282c3120a236c99842438ff60c341434237916231d4773948481bb036c0ca8f6681af066c32188b1162631d463f863701ae2e5402583b9007a08dc58140d7916231d45898c7f04b603740cd864311622c4c63f80d717f231d448293312656394a11bc80b0cb108be27c85cb0a8d066e4588c750336584c6af9352833708bc61740dd8c6e49048c2834b01ba46447ba8af70c2e066c10d84cb00dd08be4868c34845b16a49104229875a05148d3824d1df9084602583ad042201bc2d584c10452091477e8f5084530a0c15e82848423132c2e3854883f7111466241e78eaa07961bb8eda83af223c2e685d3075e294a0eacadf25210736381897f0481064e1c18cc48253049c094869302f705ec93441919086238a0c5c08b0112141400c825882df07149494139ab26206209bd1f70a1104ce03686f4825f020c30a412180d2517415e8cee8227166c2ca852282170e8497e40f98b124fe205bc0df2c0601ba059c7ed2115027e06d819c813b30e43308c528103085c0a74079a45e0f72038c0e70d55018e070897080c33ec45ce960d17a5015e10f917480ab297c68d8a6719aa510431540398072018ca0488a500c6015461c800f007223c4617405580c2018c45280391f5a01c400788a300f20ca4040809d18ca314c04f8057170202cca3c804f02de01541188a8b2841015e31b8c530cfe1a1c25f8c2928f223ec89680572cce31aa04fc03900c60274040807900c2229403888a3013e305c0598b812cba5082059c03900c6314c4518c650bca01c418b806125ce35cc5048d33087630a4acb8fb718b9027e6298c650bca0ca49738fad0a1a190427390fb18ba02cc0b783c1013d02ce1e1809f9bee508204ec07900c600e4038800f013a027c05b80f9284223c455a8b77172a597447f8c0d0fd6139c05940f98cfe23c45bb40b38166312a072c29500dd02de03c807106f203d404e80810bca0c5c03188a500c200e47d6800f114e228ca1088f1016e18a450889b306c2062c97c40b7801e23c401c8063284201e4038837901ea027c04e88a7114618dc3248ab5181a170c97c959714723df4625409f8072003c451961a813b01e4040807100c2018c97388a50072003c451809d2c363fb42f283171f5a003c27d88f12aba4b746068a0914261d74085409d8072018403184bf00f202042f28071065222947d6800f013a5974478861e810301840318039001e020461e40798072018403c8c3d00c6003c040c8f1188d01e603c803900c60204a10409d8072018ca1040818102027401c806100c602041db91cd0cf612fc31b965d10da179497388a51f5a01c445180b718ca314c5c08c2903f6027c6b940b78072018403184bf076e4b9c4528fad00e2003c45188f12aba31345bb8c4b051e027e3aa82fd141102761db87f72a3e48b4b3d933b00de51d406984c3219102061db85e500c2018c97388a500723eb400788a7114602044788c65182e4bac5068d9919aa2a0c04e93a711d6317421a8df50fd610341f488bd28ea122409b8f0c813b229403080391f5a228c031800f010223c46328c1725d6283466a83b700e2213404e85c30f8208ec0dc8d9317021facb3181931f4a22f464593d111110276451806318ca2294a3c803900c2062cb3b80568103018c452806100723eb4038800f114e228c6298c4d181a139c0408a0d142233544d9809d11ce215c42a809f031659dc25f955d1512312a04fcc4d09ce2aec2e192f9259622743ae875b06ca03e407b87330e05027601c88a3189a018c00788a5114e3db4b3b85c325f241b2040cc0d189a42dc96e8fa516ed01e603180391eb5018e01c8071001e0a6c0318317063e04ec20c90211761018e14d8061001e018c4628c4300f23f4c04e4079853601840078063118a310c7d78419175e228c620803900e2027403c8daf1e8602040e6881b187e12bc5c9409d91fa2fda031c03900c60df204ac34506820a1a03ac77912dd018e452806100c63f4c77f4063853600e403c80751fa6229400788a7114602744e789d1012a018c7ef409d80c200e403c80751fa6020400788a3012a0a6c4658c610eaa07ea04ac84f1d4502067f887f3080101e6038800f086a11142b9813a80eb229403080391f5a01c400788a3252e23ac54189ff1b32025403c828f185e30b403a843b01022eb204ac8a3012a3f4c78a8c22812b229403080391f5a228c04a94e30fe23fc204ad3850dd63b9c6a4884911b501e614d85ad00f24e142f78061007204cc7f78f430d6502061db8cfd131232fc6b140798072003c4518ea30eaa522203acbe5186500e60408a91114a018403c8eff00e2003c03a809d012a096c04f80e500a202dc0b78113062e04843e080390d6e08a461641219812302c75c8b6e82272eb45d481b916cd00e645188a7114a01c40308075013a0254072825b00a202dc007807925ce027c0b7900d0226048411d8eff025e2dcc5b79515045a139c3f5824f007104be038823b04b622940308eff001e04bc6049099155e35aa097cac50372)) (q (ReplayFast.packedGroup 6 0x82217ac039188a383417a43b78baa1fb44444037806e0ade1b28c46806f00dc7068c3e806f00dc1d78c43056e0f041db83bd0e7e221424543b787820ebc1db8c428787106c3e5820d1cbd0f061d78c43007231141d08baf07e2104c6a48be10dce174c4218889111e1eb4188848117261d4c1c8820d0c6e27f445942b7856e352437385d310861d3c240888e856f0adc1de8d9b110a3c721dec5d325664de44439548856f0adc471910b1b350ebe3938a91188d06ae14e82970356294c2ac85630add00de01c8c4507422ebc01b836506f60e441c98c4717922e4c5ba845718920ebc1e143bb8dc61ba477286e7084a36c21d7c3110b9a223c2be82aa806f00e46228c49075e0eec01b83bd1cd6310a1dec3bd189100de6248435007231141e08457179200dc6a485d3078500de1de8c431abe30741d08baf062e00e462285d5181620b432992b311c61eb435788b314c2297c5158d33193e0f1c6208cc517260aac01b43c78072311432987d70fc630fc5c9820d20990f162299038878300e462285cd07850eee62483bb007231141e08887110a4acc1d743c391ea310a1ddc473007231141dd8c430786240462343c391ba502c46d43c198860ef601c88f518890eee6248473007231144768c47076f0adc46f43af91da311a17ac2f5188d0e8601c8c4505ea0e821d6c6371165015602a88b287570c441d98486874b208c17643a381c636721d0d24d188d0e66417888e86fb021c37082bd06ee455c3a481db06fa11d41c48245115a04441b843899aca04ba1bfc3450c290df60438311090e115c54c857e86ef078c33c859d26764fc21b2c039188a0bd64768c4884ef22b401941f18902120c1a741b186ae1f6c61581f11152415c3478b83177a2f5c61d827718e60dd40d88365135506c65eb8b83187603d40078c7123762ef452882f503610dd650483659a66362c8d988d11d4d06c65eb8b83001e31c407a86572ca616840d889030e2d09de5eb8b83187629645de80c7001e31c432b8317237609dc68d96530df611820f8c1f10fb639920f8c7db06ae30ac5de8d25001e31c45c1865723762f5c18b80c718920d94639910f120a3f348bc89fb140a346c4b488a9177a30ac5c180c7001e31c432b91bb17ae30ec528918d01ea07c438382f5089e15144e24365993e09da1abc7db1b4620cc967867b27264fba077c7551b220b740e640bb863a03bc05d9086839f232445089cf139a26fc4f88a7707aa1a5446a8289039d06de80b9536820317342e995e7267636e40db81e11b1e040201bc31116ea0e4c8038c1d0baa302c32985cd0ba6352441693790d5e1d142458457179200dc18b835714c100de1c988b31b121f246208037187d0d5e6058c1d1a66362c4e18e9b187e08046e14353873640aa1a0c1e3074610342288488862b4bb43728edd22990bf679b8b5b0d150bee187927485eb0c5c16d42238fda133c33a85d505d21524111804c85d319d49769084859b0efc78b42bd873e174c2e6845717cd0adeb1f8ee485570c44ae7429b83321d4a14ac1d9020e051a149ca530b9a1c7caa04291802e09c2145c20d27f9095e9d683e907da0a5c175425584aa095c58d82f11f05032e0a880cb050b1de44ac4283939645420abcba9018e2dba053c0a702ea055a13bc9fb133a3fd2132c10f07d1093e25c86b51ccd093602f89f883fb0ba40fe41f983f2094a121c83f251108de25b8d3f208904f606080c9027908b682d8a3706aa364210ac7bf06b622ca0cdc207066d04ce27e8f0081bb2fc447c8c1881af035c4588c75116236347e9890e81af22c406b8b0f01ba0e440cd864318fe31d431b8133098208549dc8c4b041a167c30b80b9045a28cc4d3833f07e23852116c0dd1162035c587819b0c8631fc63a82152772312c10687cb0266124455d850d18ee08b444e914f045108b663f819b0c8622c406b8b0f01ba04cc31b8c75042a4ee462584c10b3e185c05c952d187a32ac2f2820d0722096c19d899d12e21d5462687e1075508a644e831b063a1dcc0039582842b22c463a813318fe130431b8ed11db904ce4588c75026608549f786ed1b35085609988b118ea167c3758ee70db255342da41339162035c0cd8643026657c490d93ee8267037445880d7161e066c3218c7f18ea2c4c09980db257a312c10680b90722096c31b833b1346333410a8c4d210a18449318c4a826722c406e825b0336190c63a8c7f0c6e184c2678c4b02661d5462682158fc20eac9f741339162035c0cd864318ea31fc31b8613099608a4af88215290a4c74099422981ba22c406b8b0f0722066c3218c7518fe18dc30984cf189612a410687cb0ee628cc4d3833707e204cc10acd5f27dd04ce70a948481bb066c3218637116231d45ca80dd02661842108c84d1b2904ce4588b1318ea04cc63f84cb00de036c0cd86430c6e08445ca41338336190c0998b948423037430a413391624fbc06e88b10266109446e41339eee394a06ec8b1162603741df94ac81bb22c45898c7f009631d431b80dd02663b9c03784cb0b0e577c2a44133846e18dc63f88b118ea2c4c06e830b0452085410884711fa604ca108c04b0bb602341088102842b0c2c036804b0fd257f492390d1056e085416284c10516294c27c822d0a8d08a611b88b1162631fc02586370ff608a411780b08453) (q (ReplayFast.packedGroup 6 0x4ffa347c68f0e551b9e34786f68d571a3c37845698d1e15a201bc6ab006d1a9635280368d4f1a9c01b40e781ce00da0b0c161006d1a7634e80368ac3158401b46d78dae00da36dc6db006d1b7e36f80368d431a8401b415d82ba00da0b1c163006d05a60b480368ab7156c01b46dd8dba00da371c725006d1b6638e80368dab1c6c01b46d38e3200da368c6d5006d1b3e36980368aef1b4401b45678d9e00da2b2c565006d157e39180368aaf155c01b44758ace00da1dcc55f006d008644e847480130084004405d8aee0172001c6b7000508b63d9822c83ef00140fb410587720412364c89922ed08561c282148d831f348ce40e98c8e03a2359c58723190df61d9837c87030e0429546ad8bc61e1a354c2c71bf51a8e2938e4280fb19d403e469f8fde47f21a9c7d506a50ade1cd82b6827b008409e41bb8faa06ea2ebc38d196514fe2eb853e8d2724ac48c468d8faa344a011c023122102c63f480b0804b009446b468b8d063c9a117c7e1045d1a1e32f8e7e8857488c215467d8cfa211a342c3b30f491a0633a87c28cff19e452d467b8d6239a213dc06d04f5037606e85168cef20dca6f46739ade003a337d4e90a751996712852a8cbb5444295465ba92213021b4c36909e91966a1c800e8cab53d40074651996a14aa293cf99001d128625085268c9341bc2a94643915618a2320c6a9006d18e63568036805716a43fd92b100960a542ea8ef714a616e40154633977614ac1c68c02807300e49cf41b7807206da17ec03905f918a601c8c7a80c300e403040638072018a070c03901c1002e01c800a84e700e413946238072541a082c0390209187e01c939c8c3700e486345fb807231f2047c039011d176e01c93868b9300e499445c780724b222e1c0390cb5170601c865c8b6b00e49d145af807240d22d6c03927a916ae01c952e8b5300e4a56459f80723da22cdc039288d165601c93dc8b1300e43d145878072517a1e4c0390791161601c90aa8afb00e49f6457380724b622b7c039220515b601c8e12879f00e41e7455380722e722a2c03918a114f601c8aca8a7700e460043cb80720f2a1e6c039079914e601c8bd28a6700e4634452b807231ba28bc0391829142601c868c8a0f00e461b44fd80721a2a27ac039184d13b601c8bb889b700e45bf44d7807222ba267c03918c5130601c8c5a897f00e440244bd807231e2140c281077e013a25ac03927dd02b67d985e5015a41fc4e789f10d2d12be3bc89608947152c40844958b02204223ac7570eb222fa239cedd26e911c63fd925888df1fec0258683247d08b63aa85e5191a191c273822c88db262c3989097237d015632384e700a908b6509822c88c700e45e98c3717d6380c5bf4279807230dc60a8bb904f2316a1f5c7331331004e00992e68357204c0d5881080e3216c3448a4c80271f94009816900e2039c14f83eb10323b7c640928f0aca0f14aaf846287d700e43f2846d002501c63f2801302d201c401c93ef288e295c1f1ca950e8d01c601c87e50026058c34f83e31dba511a009c7e500e20fac6a8856700250fae01c80710ace2bac355407180721f9403883ed052e2bac668407180721f941f592d900724c7c2af93ef19d61b4403843eb80721f941f58565101e0fbc1e292d887d71ab401c87e507d61704575807087d70a5c1f682c7102d004eae585bb052e523c16383eb23960bcc009446d82d22a54a2344619dba2222227c8c50d35112e32b86030c0a031446b4449863e3f545af443f807230dc8af8e6e88772ac44714429878a441220cc58f153110164088c8b0aba3b4403744018bca58d431443c18b1e160440a43bb9ea601ba1d7c31902a62734b02413b82762faa007c00f18e10eb61c691dc87430c743994365993e3eaa01bc039188a00dc61e88f718910bd6206834d06920ecc11540378072311401b8bf711f2312216bc69322e2202215bc65f1bd104be26b812e806f00dc1d78c42825b442c76e4037806e04b415b887710f2210c6cd8d490dd20784245874f05e607142dd8a52825b0adc01c8c4507422ebc16b8c0b1e6e2e4c1c885d505ea568c471917b07e2104c2138b751b4a2f8460e83190cae438c6c58a611166106c3d6812d187d0bd601c8c4507422ebc16b8c0b1e6e2e4c1c885d5006e1abc3718ee5183a109418788930f5a1fb43f08c3f18820bd445986570c7a2dd461681e32b1a0f0424542f58eaa0e845d7820d007231141c88037109a2984533889719aa387474a8b75174a2f2216bc3a1175e00e462282f5187e1f241b28c47080231043aa840505ae2e4c10683ad0dc630746798ce11ce50eb61d08baf05ea30fc16b8b93041a100401c850d100a0d946238405188a1f24471937907e2104c2e98be1112639442408d8b22ae29841d642d785ea0d946238405187e10046208755007231143e48037109a0e845d783bb11c60fc42098be105ae0c645ad8b751b1229845338d8b19aa0ce454b80b9200e481c61642d785ea0d946238c3f080231041dd88e3082600dc179841905ae0f1c20ec1c508c90eee1d08baf0072311435786e3077630745ba84b71b950b5e16b8036883300dc42f8456880b0e845d78039188a0dec1c8839317922e4c5ba8ca103c60eec22b90a5078d100642e8036878f3d649bc42d586220b521e0c2f301310ef67f091d101da) (ReplayFast.packedGroup 6 0x151409d85a7061604541bc80610c520dcc6a98b5b07be1ffa2d3c8cb096915160e780170a0e18a4030811505e213b418588c10cb21c242f280af141228dc540844511e223ac2a2884d1b0a2e2491c86210a2e133c3d6865b09ce1d543cd83550c5d005e40280610c520c2c18882f1039e04541bc83730cb2048c009852b1152133c40f81e31aa62d6c33683f1002e196c1eb888f0ba6173498f82090da61d343a086d11ddd082628b87b30eaa13b409d80af146e2efc4d584350c3a0c5c29e81170b4e20544de89cd041201dc42b8798841317ac30e81170412067c9628a528413082438192a912be03f240ac4ed027602bc51b8bbf135614f42ca957302a60a243cc881510ae15a4381849112be082407e92a88b4f17b40aa8db487af19b45ad8d5306222a5442f906b0e4211542d386352a824efc3c7818b10f609fa00bc66d16b6078c45483110fde18841eb8e1b136a2a5483580990b4e18d40e680170a09207e0e786290616048c25a481988ea2042407c825041e1dc21ebc7ef07ad202ead781d6900b0184314830b022a040c1bc47ffaa260f12299d5130d410c2e0e7859b0a660c2c2a247f98f220ee497480370d4a06fc3ff45338cb2073c47d85328d430a5ca4783c50d4254ca212c56507890c2e08a862906f2018418584252a091fc642987990eb61cca3ccc8530f321e5c11f852e8fd7214c297879c88bf117c35294450f01086610c824726311f762b286e90fb91f969068c811022159423a83b9078a294c3efd31f04c90f5e37b8ed701a20f5a3c8c8670fbd1cee2b3805c8c4b02c404587908617573c471830b1dc9140e4088747077201ba22fc6f71dae1e1a1bdc3971779040e081864e839f0bc41bd8bbd0fca0184178837b177a0de431483730622073cae68396839f0bc41bd8bbd039e0e5e47b8bb0839f0bc41bd8bbd06f218a41cb81e3078e073a08ac37905e2018431487f9059a04541bd82c5977a073e4768bba822b18a403083790ff20b3425a83790ff2045476e418d8d6e1c7208ac37906e618a403087f10cb61fe417884ed062e0b141888287059a2d6cae687eb0fd20da408a866d0a0e09cc31b922307e210d40f1852b0a2e14f40098411031a117c09d8659015e26ac4f18a090a061d3c2df8881167e38d402084cf0a3a13743d5823125521a9c31286b7039e180c4ff849c8a071bec39d908111221f8c26741158622573491187eb16b6078c1438517059a004c40d91570e9a1d4c037931f038a173444081cd08ca363c13f92ff0032045428186d3099e177c3aa87b323011fa60f186790b3a1fa403742c586e601841bc87f10ff218a41888287095216d416281e32b9a19e43f5859d2446433c03742c58c5201841bc82c50ff1200e06d8edc859b0c4416642c586220b3425a428780961fec59f82c5050d0de617891bb06f213b23ffca53264a29fa3fcc0610c52166c2c487eb1dca3e4a3fbcf051b591fc641587f08fe7057435347f19066166a3f5c30b058e573a3f4c06929f11f9647a93c4890b10d42228485263e04ea3efc56510211f763a087db8aca1f0e36a86a48f734d6c06d866a8baf103c208935a85e314e41788bd70a7246ec1b985d70c52018418895cd0f4b23dc5e547a387721a922ebc539174646ec31487a317a21ee45e585d703c619641e387a4884f23b429c43c79a92109c2098d9b14f6174c9e6937527ae0f1a3dcc53911ee2f5a281c08d05e61eac45485028f4b23b45ea47a38a7223d45eb42f1a78a23d432c429196c60a42081c5750ff60c44178810310c602c23c8c7fb062202342e58cff02050b364218d9b1a920b321c8c163006d0a3619483910c9107fe041936303fe0a349ad478d8e6627da141c6b902a20a0c301478781ce1a9a172c2e505e6222a3c1c70921011d1648388608e8701b403486e68e8315dc368806e8b73151c2dc923e8e7f076c86f472b8fde154a394c6371ed6176a393c55714a51c96021838304d51c8e0b486d90d4d1c762e686d50e9d19361e68488856b0ad4181864c8e3754e452947198baa337238bc7ef0622076c6cf92748e034cec2e9954086f30de426d46f9862e08040f18fff26064bb405c9617067610d44ce8c9f198913fea8f967b272d0f3e1a4834d044a0f3a140c311050213fa250c7dd10ca092c18387ab111a12843c0430d861a517237bc4c90f011b8e36f86e28deb0e7c7d180f909a218449dc88ad0a110a0e14189fa8dc71b74037455f8dc6157c52946f191b6236436e8d4887b70f6c1ea81510ef519f635294a9006d190e0a9816782a2059a174c4e9096244b2111ca0f142645441928800816702cc33e92bc8167088c174884101650e5e8dd8b5b00c107361df848f032e050a015c6290dda16a43148397174e0e4c5b6936d06e607345f88683005615ca0efc1df0da21d2a0e6c5a9174e0e4c5b6936d0c52190c5fe83970de2073432387bd180a15cc37b88c50e123d2c5048a0d1b4a34cc50789e519aa2fcc88f81f50dea1abc7728e610c0641dc151883a8def16a49b685730d9e1bd66a38572839b17745f9867914ca15ca000c79b05ba073400088748de31374456802f21362fd2376c8ad17e901762b286a48043226c010405980b2017224ec89d09391bae18b870083ef1ed40fb40e989ce03a2356c5df1fd118fe31f86ac835732040d546e980d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c7ec46df8de221146cd86e31bdd1b7635085ac8d9f008420986c9878a122a350c02110ba20b45c44623989630843118b788cab31346118b7b0c471ac470e45ad875e16220eec3b503ba03640a445a9899205822d2c393228514ce35085650dd101762af805c89b31abc353405d80ba1fc2257c6a50d4e2cec8b9445b88b6008436f86dd193601bc14b853288b7008420988e126260e442b2880d078a50ca224c1a30f4e44a221cc1850d9510de2ef8f5c875f2a44010419181ee467a082d0ed1cdd01d67e98020807f34cc01f907700e903ee3d78770804300842d440dd895e03ea038c5a500e100fe2ef8d33007d029e2f185e114ce33545308a2b054e00b44ec87a919e607da01fca0f0c0a029c8a8402ba65a34bc37140218f02188c010802b0a76003c27a80dd0982041442488ad279e13b409d831908721f0c2678755105a141c2d785dd15063f2c01f8a090aa6064442343ad945634cc50995eb0ee900ae0108781005630ac1d7802b0c46037462f8673279e2ef432a878118563014569882d004221b446588b314c234cc6c5884917de043481983ad115622b46338c3b086e20cc43444378eaa362c51587710ede20f448a8851063a1abc9c88338805700843c0802b11f222b43374403a1822422015c6230042100c06e93cf086e487c47c8bfb17fa2f645d3802b0eaa58e45308fcb0bba1bb221bc1050c45100e3c088f917e5037641680dc87e7362c7198a12875f18f4185c8ad18750b2e459940d14c21abc6c5913111c50b0e2ef86b92a8506de40d8d9b0ee21dbc0b887c48043188c010800f0b5a20b40db80dd91b2037436741b78a724f3c2768317002e20b43c084f50a76130408284cf0eaa487c09d87c307e606dc2a988470bbe0b8c4e688a1086e11246b483af13a226f454189a7047e16541ea81911ca2055407e90971322258215cc6d91925064646287090f0623ac28b884d0baa1fec4444105905a21740c888128043188c3c08021279e005c16182b901ba0b2c6028c2b17ae319c5de8c5f0bbe0c5c3aa921f17de232401f8a131742298408240dda79e20b490f8d0f11b2064477180dd1dc90b2e311802105860ae446293cf002e20b43c088f917e62fec5e08bfd174e177c3aa8317060a284c5f889ab0baa487c82a8cc517161fec5ed934b1dca0264ac242c3915200820c8cd4705963532082c7811856188c62f824f2c72306431b86570baa1fec5c1802f009613cc082854909b237f40c842b98d9e1b4c185424f8ca6116a0c8cee303210086311882d279e008490f8d0f11b23b8c77286cf057203761619513102e2b242b440218c464f3c00b886d0f02232c42490551da600845698c051856317c82b8c3b17ae2fbc5de83f30ce618f45e788b314c228ac6c586c908060eb45778ba1011e319c3aa883d2b3e21a2010c623279e21247699055002e1e0447c8ef10f862a9c5f98bfb17ea19bc5e08ba7004257dc42140218c4620b442e88130512211c01088b30f5a1f2444485d501b900862ee8a6114be34cc6c589bb1426327c68d824f20660f5441a83f70041212690f8622908f1b3c6a348438f0223e47788bf317f62fd43378bc117fa0c7c2ee93cf0f62284c00b8e7c906f38745c1479189ea141c2ee85870f2120ce2bc857b1ccd208609e833a903f1bec6aa4815945634cc50995eb19e5201609e86cb20a51ffe36c8a528fe3294c0b486a68f87231c788479f8bbe12e485a429f853e09923c8d07109b51e063118da50b5101ee381807b14961fc21d0c31b07411bfe59d86348de70c643f38801131e28741b5421189ba08422d8c5b10ad1196e26e80ee8cb3052c75f4629877200dc030c06102d22a521c6c38d0055169e37e86ff187515862b087c28adb142430a4389871201ba2a2c55b01050f9647688b317760e4c5c043df83c619e42ce43c788a2078c792867922aa167418786f32ad50de601a8da71e490da629c813b01c24a621aac3e514350c2e46c88dd058e1a943538ce32bf506262e68f9119d60a7c0c484110b6646943a742f180323e44675806b0ad10a6e0379559069213f414d427f8aee1d0499d830f106207bc247427d84fa09fc3fd804e85af4cbc04141cf87b219f41a7411583563262073c40d0f2248341e28a5302d20fa2030c16310323e440734017903e0f7c00b81cf0a0e0c2c17884ed062e04541bc80610c520dcc0f18f371aa62d6c28b83c700260b5c35787410da2159c16182b906d218ec2ee8355282e205c65894450ada43c42604355895243c42da42d7839e18a4185837300c20de46a981e307be2d6c1e3852b09da151498f813b015e28dc50489e3279a045479b85170e5a196400b850710da045c178825b0b4e2e2491c8621099e1eb432d84e71b221d5416e8355177e206426a82d70c6e18ec3a684f50db2184ca5b80d085af0b5c389862c8b4f073c314830b06e601841bc8d5303c60f7c5ad83c70a5613b42a2931f027602bc54093cd002610d408a8f370cb2213417988eb14a61bec0de874d226a1d3c320863704e621eca2285a70ada1e0426045a7909a073c314830b06e601841bc8d5303c60f7c5ad83c70a5613b42a2931f027602bc51b8013022a3cdc28b80170a0e0bc418b85a710ba133a2d3c4e720b60d543cf45458aee4efc38e83c487bf073c314830b07be048c29543df839e) (ReplayFast.packedGroup 6 0x10405789ab13c60d7428e823109ba0042182c0210b6a145c27a85dd098214ac3e691ff060a1d643ab8397027a208c7028052872f083441284071d990c1601080130a2e13043e684f50bba14ac360876111a60e5a159c0210ae50636357818c8007016427684c1005622ac15980170006154a159c02110ba098e6c285728007008429c8507001e13d4295853d000602c6479853a8007008410683170baa1a0c3f0850d10ba045c01a958d06ca3bec25286af0df610b417b86e702e202c43ac87570ffa001c3bc893313de25bc02380031306282413190e71e95000e2ee8d33141e02bc02980031cc102c600985dd268e47a4a0b405980420ebc454802100b218f432e88ed187501664548059060a02c402c81d1082623b40478673187650dc5d088b3281a083453088cd11a22cda058c05903a200ac14c80b106090a66476808e8163008400985d50fc21434209885d0ae623b444480352b1a0d94569867318762e8440d8edd0d5e1bec4598e87078605c45308a5f01821d5c0578d1b05310166010801303a2104c015811718723174a3388ab17aa0c5c0588c171ee61f24127940d14c2299c5158d331b1645f450989e50c0e1d5c06480c100b204f4107918b05661dda058c02103a2104c4558bd510ba00ac08b850d0fc21754058802100260c5c62e8acf0ca22e7c59588b314c2299c6c58a13130a3b243fe8933008e09b417b8890882722ac00b40b1804200bc27c80b10ae500ae454802a8517004c89c402b804222ac00b828b0a56130427684f509b6003c2838539144614ec42e802b0aa60c443f18b891b0a224476e85b50b9a07842008d6d0275100620886c88057008418b852b041a44ac01585170d6e0d92145c02105160ebe615839591da30a2145c02105160dee62e830591da317a145c1d11156005c2c383051706023c5d08bd70516106a182c1d111562174476830486cb21743f085d51df61294714830900de1d040f0910b0e3a1ffa182c021002e161c5ea83650ae6361418243658042161c7b98c17299e373c127430580422e043288b9f07ca0a2e66f828a85971b1c01242c582d21c8c8cc874083a3008416241b791da2ef2009c021002500ae6db8e9a80430084548802a832b173422b41578cae031c7ec4123878a294c0ed848882070ea4055407588861104403881d2b5a1da2015c0210b123a4c2c48103004200ac68780751a8d040e2c480210b7a00842c48d5f0246040c015815706f60a340ca8c5f18aa2e842938bef021a30ac0e888c90d62177c20d8a611a66362c8be8763164e0b0c83b901b0049065614688c511ee312c5ca8be32be2307c10685df032a22a4626875512e228a44ce954f2141065618c828d11ee231c6258b95183e1f2c106841b14c228ac6998d8b112e45f4509833b203640cc7648757004a2ae409e4123820600842c48d5f105a055c2de843701ae00ac0918c5f18762b4c62a8bbd15b630ac5d0852717de043437e820d0d62106c16588c91d0e298452f84b70192030450790190ec6346c48a8498824723dc5f181231761055e0db858882470c64015828d01ae23dc4638c4b172a30bc8ef8c1f0f96083420d82cb14c2125c25c8d8b22fa406c41041038042048c2c44075a7e63522015c5ad072a0ebc03a8157187616b403a8195005600840ab8d5f1d26023c4168c2b177a317c62a8c670d62169c3598a8902063062015c19500ea16b40158c5f17ae005c01085ad1abe30ac0158bbd18aa2b4c0ab8585001e023c22d867318ce2fbc45986eb14be08fc2208364832b01d40ab8c3b00ea16b421785e500420c440918d5f1d26104c6158bbd18be315454a86b10ce61164a50883680eb100403a83af0b5a1a8447b8c4c80eb008454880210b5a357c350882d1d2601d4200831102ae035c21784370b82259cac583050ff6368478486ab032a1b3a2e0c8c5002e3b4c4a686e2885f16b40dbc6df004101d62d681b7004220b403a86f088270ebc41680210622223c32790af234506de01083a7082611446eb4075918a10040ab85ad075e035c45580211d2601d4217850d11ee06dc60f442f918a10040ab85ad075e035c41688ab00423a4c03a83a7062210bc78491c508ae121c6a485d1036e301a217c7fb11ee3032200c021024616b2166c8c505990e5e26084f50b6a52fa166c7090801055e2d682cd02ae0e563f78e64859b10bc010415780423f4c0ab41b79d520e520abc157075e1b742d68021024606dc92b8ea9059a0e5c62a8c5f183230ac33d8d3314c214d6459843b915a005a1cbc5ad0dba0ebc0ab82cd036e008409183971b910b3601082cd0de10e5e4568304872b23dc62585df1762313460695f117c61d546a29219129e0cd4a4e4305918a23dc6258bb1189a30345e587550609055e2d68157036f008418887fb1b420e520abc6dd0b5a00840ab800f177a317c60c8c2b286e2e0c6338ea91b1200a46e58393018e1d5453085e30d5e06da0abc0210b5a20b437886dd0b5a0084091882d075e0c440ab83a70876104c6e483970bbe231475485c10caa188c47b8be3181a336c6a241579b923aa42e080171166298469988c50bbe1e04509853502ae2ec433d8ba88f0357d432a87550c4506de5158d8b036e533447146ed94a6173444746e983b6116424646e391ee312a0abc8c5002e1e942ef8317060a)) (q (ReplayFast.packedGroup 6 0x56dcac680351e4a154437d830f0d2a1d0200ec0210026000c00084c1099e1d5427a84ed0a56040c00e8825080e083c19b89a3133a2684666897114ee1dd42fb88d4803b008408180010006133c26084f5003a1ed42a9800f0a1a1d54276852b0e5a15cc4798f370336136c00f82870bbe1b4c0bf42878026031c4b8828b133a1dac74d401f8042004c27a84db018e14ac29e85070bba284c4b881af12ca28244fd805305da007c4ba87912af1066e18883bf050d05feac288310e81040e01080010006133c26084f5003a1ed42a987ad0eaa13b4295889f06320c5c09d85390ae63cdc1888451074e0a1c9a28487091a136c03683f10392031c59f80411cc604ac36389650206362c8f841038042004c18d831d004a0c5c29c83190276227c2a9850d1e6e0c4422883a710363c949a2848d075a136c2b581c912ca031c00f812a803b008426784ed098214ac0bf81030ae6066c00e8825080e083c19b8d3119e1066e01080130cd2175429584090d8e03240d783390bbe26843698a772b0a1d4446a874110360c3c0f7401d8042004c334861d0baa14343aa852b0a7a066c2ef86d32b1a56143a884db0d5e072406381571e5600744b28a37134604ac666959105da007c4ed81f682af178c3d48025054e182c69e95908207008426084ed02fe133c3aa852b113e0c5c18d831d0a7215cc08184db018e055c1ca80250f8a2094203833f1a6220f21cac01308121b1c1ca8604808b1abc35b804482af055c303417f8042004c26787550a56141c2ee857302fe25c451489fb133a100c0d7883d104a066a0d7c4090d8e03248bb419b80261d544b889fb133a100c514883d035e233c0cd4403818241dc4688338835f004c3aa8971145220f401288cd282d05fe01080130eaa14ac29e8319062e0c6c18e813b0a7211440bf84b1074206bc02d8825080e083c41e918f146629dc4d3957d11a906be00984b909620dac09e81af08121b1c1caca0513fe269c53b833f0eda23520d7c36b027a58ba0bfc5dd02fe136c01a8b5b0d5e465c2a9417f8bba031c85181579c42280440d8ccd1e6e1dcc106855280bf017c15389f90e62171425684e10a3500060008c2b00420e52000c02100020dea030c1631dba0182022c6d32b0900060e8800302ae3aa40008045085a1d544768c19286e194c0bf8a61087658e20bfc653145634cc0b795911c4e33cc2f08825119a081c09e860a808b00847548c171ee6194c2b98535004231943aa8653159e1cb45308a671456362c0b789e52792389c2ef85e30bc20834103820f0da61cc4499817f17020114aa085bf0a4905fe01085df159e031c6e594c50af610e2000cea903da05fc216875511da30ec82b8c19286e139c945802902de278c5048a3714c21484aa98d0b1b2222cc9a481af04be00020bfc02118e6519c60b8f7318ca30e43aa816f141228dc70f88e5274d05be009881482af0744001815702de100c0bf87b10f96104c633417f8042004c00181d102ae05bc20185d511da319c3aa85732b1a02ac08186d301320efc5eb85df061205fc5d044138d0617545cc87fb009600bc2a484f31bfa23cc01a8bfc8807008400985d518ca1ec43aa85732b1a02ac08186d301320efc5ea85df06122e7c0bfc3171bb63af46ad416f83a2055c0b7800302fe10bc201416f871a0a34ac6802f0aea05bc5ad4403802600844768ad318ce30ec82b87550c7a58e45308a2b1a6602bc7958a1317de0c5c2b98bd7006a11443578b5b122e42c45d0417f8042055c0e8817f06e618cc1468d53006a488c79b417f802600840018c650eaa1ec461c94670cba31cc0ab81d12c7229845338a5f14563cac5098cd51a360c5cadb8bd502fe067c3898a950ae6451c0f18035075236140758d190d5e02e41c0417f862e05fc12d865b005d05fe0108755159e2e7c595840282af14340e880030e5a05fc456801702ae104c217c7b1085b23b46334413802614340ab88ed15a6319c5c18bd70eaa195c06383172c723f6453085e30bc2225c5158d8b1e561ccc10795911e9e0daa0abc02100262b3c5c08c6517aa195c06387b10eaa4d2418b8a6114d2055c80c8a2b1a66362c7958e2f1af61784a6287a9041a083c399893300921f4c1b587c52b3e182a1d7c6690baa56143a995a9013105fe01080130b0e05fc6398c671706415c3d887550726031c70e81572c721b1c18e8a6111a24a0c6c587c5067d05fe47680210026161c5678b8128ce319461c8393018e1ec43aa963902ae3a1c5308a6714be29a418d831d1a66335468d8d7b299e56dc83884b112120e843b48977126a23e4024817f02550e5e18883a70dd209f454a82490dd90c1618880b19b0a01663748a94800722a4001402b8042187a001c02100b2003c27a84ed098214ac0158507000618ec28b88ab002e21740588d85060902c601084f50a0e18ec28b85dd001e14ac058830591e619ba058c0210aa6083442e8539062e17543f084f50a5614f401a958d06ca3bec25288890d5e1bec18486e71036488c0c7801100e604ec9d6825126160f14914407387f62bfc22289a109390046009897114522674aa787748007008402c8507001e13b4295802b0006145c2da88ab002e14e418b83050aa602c401087e309da0c5c42e852b03c60c441df8b5b055612944da848511220f1403985bf0276) (ReplayFast.packedGroup 6 0x13486f822f1df600e61848a52805717543f0888880030084000859a803f22ac0cd862480030004001401d9036004642e87e48007008425a4001800213d400e8011002e000c28b863b0289000e0108573003e004400e800109ea13b42608003007200ac2a940398022005c1b98304805700840098373099e1d54295820d0f6a0e3c26d80ab0a0e17744b88a29133a1dcc3b885ff119e0cf200fc5d50022005c00e86370002000c276801f0a7615bc1c5855309b61fec456804b005e11c42a48fa709e237f43a4401f800213b40088017003a13d4001801f008e00aa00fc31902761144197889f0baa0dcc26084cf0eaa154c3da838f09b645ecac681e309de10ac2448053263e12a42c0923304a64e0c93384a71df90046010801d0002130400180110b6a15cc00984f50a2e18ec28384cf0b8e18dc3aa84ed003e01142a98b5b055610d41f883f3135600e405c8f3b032e0ce4148899d12e2177c36986ff0c7100e635f913d01d60d7c29c401f862e005645685388023000c00e80010982133c3aa84f509da007c01c87b50aa60acc79b8015103617cc3b58010802b00840008003099e13043da85530baa007431b875509ea13b42958f370622011c40d858709b6031c0608201115a14e406485df0be21b4c3a4875124461d040ed82bb01f60fec09d83e708f20f14229827d06da005412c40fb80260ce464788d48193008400984f509da031c3aa852b12e235a44fd88d10c11030619d8d310ee900e60108013003e1754000800f0006007431b84c1099e1d5427a84ed0a5600e425485f30bfe284c4b88a37133a23cc19d853b041a154c6c2821100c900e6010801f0006007400084c1099e13d42768039008a154c2b9804783363cda022c0130eaa0834850915d145217d44b840398042007c0008003003a18dc26084cf09ea13b42c384db018e45742a98573002617543aa8f371b0a206c426918119ce177c26e86d300ca18d43a487511bfa06d4456958e803f00840008003099e130400e801f0f6a154c3d684ed062e14e42ea8637005622b402585b904c5007e01084ed063a0c6c286800f099e1d5427a853d003e12c439889330072011408b80470ae60c5c29c8319027611445ad8f250aa60bdc10680fa808b0084267800f007213d42ff852b09b60304022857281830c7418d8cf11466269c19f91c9080e0092022c31d041a1f142a981711dba3cda01cc02106360c7429e84f509621cc449983a1133217fc18b85390a1a14ac436881b104a1db40128409067e268c4c288f30a763cdc2a9910d008e045c015c8ad0b0d007e01084ed113e003c267875509ea14ac00f802b0ede28c46a1860911e61abc29d8035008a161a015c4ed09ea133c3aa801f113e003c40d80390056014e01a8f370d5e154c304820d1a6900e601083170a72227c27a852b0b0e01143048a01199a1dcc47980c10a75007e0098021062e14e400786370a5614f443680b90192031c2fe83330662136c3b99213146629dc49788d511e6206c41288230ae60bb479b9155132e154c020910c803b00042608003099e1d5427a84ed003a145c2da87b3003e00e400b817f0026542201cc021099e1ecc3aa852b0a7a1cb4436800f0072178c2f0805301fa081c399816f041e055c362836a82df102436391bc81fb405467940c19036080410683970aa5014e010801310da1cb429e852b001e00e42ef85dd0a0e1b4c2f085e30f661d5406385f909b609cc456853900a61dbc2b98ccd2a82078c53c85cd0e9a23543a083f107f60c3c364813a80a7004c06380c9104a208c176813d12ba3cac11e89ab14720d740d680fc8073004c3d9875502de58640d7897123020a2c4f18a370d8a28a441280c1177e33cc103805e803f1ecc3aa84f50072007c0074039913e0cb41978d40803f00843d9875509ea227c18b8539063204ec295801f23fe10f46a0855310360804479853b08a22d6c1cb401f80420c5c29c84f50a5602e406384db00724a1489e8506803b000c00084cf09ea13b4260800f003a005c00f805302ff17740a2c8ad0a0d014e0108013002e0dcc3aa84f509da14ac4b88a29028a203c02941458042004c3aa8971133a14ac3da8553028a0a2c3b588f3067a14ec1f883fb0622121c228813a828b004c05c80c709b61a0c025802f115a051426e850701d6416a029c021002614ac27a875512e227ec0298a29142628dc4c1801706a21434276886d02fe1814357803906e61d5401a84db071e154c3fd8f371b0a0c4440d884d0ee23cb45ab417f80421d54295853d0192031c060833505da1dcc49a8997136e009402388f3073a568411a82ff04cd007e01085d5099e1d5427a852b113e0c6418d831d065a0cbc195801f0f5a1ed42a9817f104a395c14384a9059614ec1c584db0d0622b4345847085970a8c3a08553027636143918a94850f004c6cb417f8042133c3da85530eaa14ac0bf881b1e6e15ca0bfc01302fe29dc46a86c7004a395a0bfca2d13fe1dd41658604803f008418c813b065e0cb418e831b113e1d5427a852b1a82007c0128825107a28c46a186051f9a00e435780350e46136c1c7855302072a546c2401f8042004c29e8755113e0cb41978d4109620e844f684b9063204ec007852b0d8e18144fd8a0119ee272c6668cf1103615cc79b84510aa622b41c7850709b6))) (q (q (ReplayFast.packedGroup 6 0x24008800117763194639859b0ae6019433080cd182e001451b8a3f19aa362c4d98a671b122e0445682ab16b62f541f88435062e3c1c19c80eb01721afa002c0210002004403281af18ca1ec4002885716ae08fc06140058042000403280cd182e004463287b10eaa2efc47a8bbb04b608444dd8157150626b453181b51b122d5c5c08005115a0aac1ef8b5b17aa0fc498f84351e0e2fb40d48eec8423008400986610eaa2b3c4d58a611b122e0445682ab07be2d6c5ea83f1263e10d418b8f0717da0d74075823d0d7e02e419c899d137208444b841578042004c0008065019a305c0088c650f621d545df88f517762b3c6c589bb02ae06d44d98a6b1b122e0445682ab07be2f541f8931f062e0cdc5f68a13040e08463b28eec82af1ec412d8b5702ae00120dac0211b16000403280cd182e004463287b10eaa2efc33088f51776096c47382111b2200144568bd5062e47447838b8101d60aac78186be800b004c38181b512fe00148018317048108460108795115a4f4c5ea41b58042004c6c58a2b0eaa1ec456786890e0629141d08a13261a1f9c103882919e10196010801118ca1d543d88acf000230e403281b52c72299c52f8cd5193e346c90095b71b223d2c47288e70462159c316862701d6227c2f3887f17aa00343ed8456836b008432586471702011c60b41af8cc2159c369913523c222b425741578026008438788eb089a030a032c02109ba004463287550f62000461c94790cea175479b804700ca206c5c084a90c961dbc6709638819b0ebc9998f36803b19d46c294bb15290026010801100024c3c00e81570b3615cc4768c6717421d540048983146e2984b1c80cd187606bc0c08051183236245c1911917ae1a8c2898cae835f213474a88ad17ad0336323864b18322e0c2ea958d006a4bb4418914d109a2a5474a81c506f22f5a004c021002623b45d0820d18ce15cc2cd8a2b1b16283c0578dc1216242845f7881b119a233c41180cd066e39e444f831706360c745eb80091076472437d8b832b1a01441e340cd8ace033439181ad897e05d654a88891116173401c4157836e0072066c5670e4647840ac86d52b52294a00ec02100224c3c0008bbb18ca2e7c5958c730eaa166c2b988f911ea03345f6801d02ae28dc530963902de305c0ba8bd527d2143c965416f875e4bb43708831061e05bc0f792751529055e0108b9f18ca2b3c5158d8b1b8242842bc8631062e030e4568bd4803b00846328755173e30e400e89ab146e2984b1c815717aa0c5c760401d804230e463288f5019a2fb447c8b9f159e17bc5158d8b1b8242842bc8631113e0c5c5ea845102ae58e45338a5f19aa346c061801d11ca49da066c021173e03344d58a61144e58e45ea8157115a30e20c0c3af266605ba0bac02100a2305c88c8d89170105be2ea8f23075d055e01086470c96305c5c080fdab1a00d41bc92ed08ae20c4187857e819b00845678a2b1b163704850901b1ca215e41fc886881871d541fa8537045101164cc82fe803b008461c831717aa12a456785ef0a1a19d41bc8229009a2e0424884930a82192c7a5850b1f161cea008c02106f6008425a80210002166c2b9885d002222ac3f183111712361404788911dba20c447688a90b9a07842008c171bea30e43e486471166297c64f87e9290d0046010859b0ae6000401883e1002223b45de8ba11832033406180210b3621744768bef0e8e4bb41068ad30ae6119c4368647083629845338a2b1b1626148df801d113a1d648c5833b080e233c05c80451fa22e0c2548b6a803b00840098647083629845078d8b145623b45f7820d0b3621742b983c30ee6392440d88cd119e209400e8811066e0cfc2f2854b06360c7434c81750011033647680af14c2106c32380c3915230ea008c02100022eec59580210ca22e7c2cd857318e600c402888a9002101160218eb507d64432008c021182e119c42e85ef1872191c20d8a6114ce297c5158d8b130a346c8df804517da1d1c97680c3113a462c19d83f1017203340088edd02c6520a066c0210302191c44d84e30eb22b3c384919f21261ff44a989c1019a102c7ce82f90d25030e323841b14be346c533898514c228ac1e187730186206c156801104da14447a540458042305c61c86470836297c68d8a67130a29846c5846710da2b3c3c5831920360cec05c80450ace030c44d80fd170219e40f183df226a455430981410db257a426a40fd8c8e138c3468f9d20e20b3c40e40c38836298451583c30ee615e406140458026191c20d8a5f1a3634b453389850e121794646909309c61e843c98a4711d6412c42c40318cea1f842ea804502ae4bb416382c11122437c0ed803081870084567886d0e5a17bc5308a691b1635ec07e8869035a2f540b785670186014c32f8b80835b0c5c6908181066d066e3848eb2830b204c714888b05c20c4a0bfc85d0055030e010856700a6030c5c08e7900861f4a0bec7e31036217491c417184ca294a0a2d5a7013103f60108acf028a03f20b7c013004229a46bd8a61141e362c061833f067605dc0be889f0d2e0adc384914a8187008405c80c3170219e48aa41578fc201142ea908f25d905160c18185067d03f61aa86cc81f71b643f940c98b9a03060f0840080a70ea40f1867927561c7414a8a52808b1f8433a80352976) (ReplayFast.packedGroup 6 0x13943a640418aa613042678755060a0fec0f28014803b0014267800f080200fc001830500020c4406685070e120104032850f1dba1b940f08411003a123c2ed83a704f2109a020c03f000a141c2f2870909821d5400184ed060a14f4000813b063202bc1fd82e306760cfc51b89f1145229c44ce89bd2b6e33ec107820700821abc9768241065e0cb4418882302a20554400849b1e6e0f6c15382dd08da145a020c005060a13b409d80af1412141c01f80030002007402085170b9a1ca404840cd88020c4400180010cc203340ab817d078a08bc54a8eb709ca3fe20bec08d10be075a066c0050002000c20080cd0a2e0c44267800f007e13b426083050a7a04ec1fd88ad0a7207cc26d83df077e573c5ad817d07ae4f34911820883e702bc4d580a1047e1d5451b8bbf063247441de87050bd612b419d836d133a3d3c077417d800a04ec18284ed015e26ac29c8fe101d60fec0008003019a198418884cf0982078c1ef83bf226a2d6c0e683d70e3e3b74104414d862e1f8c1888305015e11144d5835d06be332c11880eb09b60a0433c83df2b9e1e3c35f403f8002000c2b3800509da1304182803f0a221f6c283813b015e260c5048041099e0d9428b814d02fa154c1068aff134633343b88fd1237e226c3ac84a903e619e430841f38a2e141c26d85db0086138c838826904da02ec167800a82fb2174002830509da02bc4d5800300021f8c4558e290a722a740f9414d90ba1304182881b02fa204c2a9828915fe26744dc9573088a22ac29c4041800a0c14276813b015e28dc50483fb0632141c00184c100021d540a68ad10aa6007402085171062139c9d3879b11ca08c40888539216e07ce3f484da829b00142608755060a13b409d80af146e141cadb8983063223bc233853d000217bc40d88230082154c1068aff0416268c4ce8ccd13720cec85085e70bd207cc0a689d50ed212ec11a8e4e829b0c14276813b07f61e4c382814d07e907ce57f899d137208344118825015e260c077877b054e265cab9887305fe07ca020c00509821d5418284ed015e28dc28395b71412278c4d58319000614f40008311003a145c27393a70f36213447388e50462223c2df81110a723f8485b887f01d6136c25686791bbe010428f411186220e9c22b8f2504fa0dc424386e902224bfa289c45107cd0c062b387230fb645fc52983c50601032642e83110fc62e2444880c91db914462b3804689cb4bb4187840f09c9143e00285070bca13043aa8003000201941888f3709b6176c28b922504f2213429c8451045d143633a91e10baa0564a5d80351f16078454a804d0d02532a01fc8a9035d004e009803e8a17004c3a2436980260da21edc01307b50a0e0098282804300843a142238026088a104c01304110f9601083e487af00841eb44fb80421b9a056c013015908b6009822c80ab004c02a44638026118a13cc01304f1018e0098062813b008404e44f38026248224bc013092d13860109478870300841c044d58026492225ac013107512be0098dda85c7004c171449980421762249c013200512460098e00890b004c82d41f5802607d223cc0210d59116e0099618887300847b944338042519a218c0211b2510be00984fa885b00849e4442580421992209c013282d102e0098e348367004c0d9440980262182203c0210cb9100e00985ae880300842cd43f5802616521f9c02124ed0fae0108df487ab0084a6743c380264d1a1d6c0130fe90e96010857c873b00843284397802648621cac0131c5d0dee009918286f3004c8a8436d802646021aac013129d0cfe00989cc867b004c450433b802625c219ac01314250cce0098e8086630084567432f80261a5a196c0130d290cae009869a863b004c475431380422f52182c0210a550be60108bba859700845c042c7804230a2160c02118d50aee0108c64855b00846294291804231ca145c021182d09ce0108c3884cf0084218426580260f52131c021086509660108c5c8483004c46a421180422e7a0dac02117d903be41283a481873cdc999801c808f01840238425006d0016010800506f5011e0088061289d001601080050969004636b882f0c51002603083e907ba0f142af85650c710016010859b004215cc002800900220004188821104822ef40238567003a30640d78c3b0c8e58e45308a67015e33545f793a70e46018442681b4808f004c1208bbd15a608443aa87b100120c440028001018626ac53096390c6e011c61d80cd183236245c188ad0556078c1ef8b5b00ca2f5c76983f1086a2fbc783835d01d608f435f81cd017201bc19c82a31346267466689b912e239242f586f281872b4c3aa87b11456362c0578bef00ca2e0c0778c3b0cc203340ab8c191b12392432f8a6714be279412c880f018509665c18f4f23920c5c100839717ad030e009875510da1cb41b580c322fa284c18e83a100be12b4270854f128903be32580ef2c71030e44f80c281df004c52f8d1b14ce33543aa87b10622096c2f2864b12e245f46858d7f062e2f5c07783a709ce1ba4081c103183109064768004845f223c0eb85d3053a4c7c1f342298c8e0242108c005002210b20dac6a7006e4a8436a83b91685055e3308edd0dca078420881450e99030e3f382071d59011e32586471706011c60c406585560f7c98f40058042)) (q (ReplayFast.packedGroup 6 0x15343a481e1013236b41848718802b001400a87d70006065c01786d902d2012c39186390ace0762025c005105605fa017c02f0fae437c02581210ace1b443a08dad046a4b6c52941218096013c86f81e70fae048452988ab079602ec125931082431f5c2e686d5041a1a9c8838163024201ba025d0df0fae175410e80bb06ae012c529882b0941012e98586d50ac2091c3c3402f83ce1f5c0de802f0db205a402587230c7207663688208809707640b486d90fae175434181df0e9636b43a0919908ba083c744402f837a1f5c86f802f046a294c02586d10e8236b496d404ba1be1f5c52988ab0096079c454823f02c60e4489787ab1c1607f41f7423f8fae36b444582e506060b8413183e6846b1f5c2e686d5041a08760908740841f0afc15a420d8d4e1a940b18209a88a2c1a025d0df11521f5c0258a530496128464b8dad225e1b441c8404b8fae173436a804b061a1d02025c7d708be1a9c0b18dac805f06f40f380bb0d0617543eb88ab005e012c27c854914a6092c25083070efe17ea0f3c1e708aa0b120f3c7d721be079c0f0820883cf1f5c86f81e7041336b4444888b0ba62f7a0f3c6d108221c7438d41c985aa4c7c1554197802a065c15941bda20e159c33c80bf0c2a408c73d80db0439065e002818d8fae25544158e1b1582408a00ac0150565014e2ea846e802b00540018053000902d622881e307524e0c9d5813f0912094c0cb8b6280a720ac3ee83c5016a2a5439185770a661d0200ac0530006001400a8c67177a2fbc1598c2b001e0a440578a61024a05ce1038c18824b1ef432988b2802b014c00181e702760acc00a84f50a0e177418284ed015e282400282070a2e18ec26784e70c5603ac84086fb09c628dc4d5896507f60c6447488e5024a136c27e8a030d5e1d340e481db01261cac066412589ea145c31d85dd0a7a049429c8cc510fe154c3ad84ab0fde2d6c20980cd037a1362092c1e309ce18ec18283a901fe154c68c87c101721e748298231031a115c1b840ff8fde0c4437480cc802b13d4369861d000a13b409d82070a2e0c140578a37135625941fd8319099e14f43af886d1056083400a820909b6031c19c899d134a26844dc8d4314ee0fd4ab9814b05121a9c40986af0e8221348bb860b04820a8c44d85e1096621c44138173148204ac092895b0812146442980fe8413001441584cf115a082429c4015888a0052106c00510560c1427680af13560c6426785c7115a14e42228209998a154c3f79239077e0f5a0f3c0530006079c10481ed0e5a23b419882f905760b1c1458273086606d427087bd116629845338a5f1a66362c4dd8fcb13ca346c88f90330eb61d7484088e9041a0fdc365813d0701083681983190662394440282a504c9082600182b3000a081e3f685d51056033438c81db0db20c3c3a0874e83cf079c15941858da656140c286d11b5907ce47682f883cf0014001882b030a014c47682bb058e0a2c0da87bd0ca622cc52f8c9f03ce084451388ad0625079e3f781e590561f1c86441858da6561438c830f0e81014e02982b282f71efc3de8b8c81f71fbc76b40538006159c00280b3035e1444029813b060a13b426785170a0e02bc27389e301f6154c3e0882b0fb605ec89a8e7b0db2576a0bdc82b0aa602cc28b856709b6176c85f84a90c321e2485d8adf05721a9a029c005000614440d7856701661cb4436817b06620a4417c82bb051609cc0da84e10f7a191c4598a6114ce297c6c589e5193e03ec1088051144e406c18980530596010c3ec8e31217e148c3888571049a17120bdc005000614440d780b311da319c5de8171983230ec5f787bd0c8e02bc73e40fb8fde0b542b380cd01f61a7a0a6c71d08ae1232066c82b02e9032642e81848177255456f9028816b018475f88131022140c40c829d0aca10440b8407380c218e42b28256803b007426b40418db601ba00fc6671da24a9200ec7ef1056432476b86f709a21a7c0af956a800b0074002800f000613040008041056601cc0648005115614e400f88a90a0d01ce2a980310f9a145a020c01d000a000c2608001099e1ecc3da85170aa6030c159401d803a0aca01fc74707750076002800f00061cb427684c10002119c200803f003a22a4020813b00e614e406485530062014405a81e307be027c034830f04f649d486f8edd03ad02d628b820d062e141c2f287090a7a136c2ed804301ea041405d82cd223a421c22687fd02f5027e97681e307be4c7c037867f016a027a064c0c9027501ce455801c80bf11440f183df075209d2020c0051152141c2f28709000613b426083050a7a000405789ab115614e454e8fe109b603ac07b83df003e154c01880cd00a201cc3fe867f0d761af403782a3054d007e002830509da02bc4d58a9d09b6000c000801f0299007600284c1099e1d540078401007e0c14477800309da000400e85530082141c2f280cd0276079429c845100be0564a5184e480bf0c143aa85530a0e1794066813b0e5a01441e3805e83cb1d540f388cf095d017e283851709ce1794384820d0eaa0c1429e84db0bb6010c91287d906660f4c05d88551452278418d91c92162392402f41598cea17540ac94bb006a47840f0804d0d1e16dc76e8b1f0a19033618c8aff134e0cf2020c661008204ec0ab816f097e05d40ed872108aa) (ReplayFast.packedGroup 6 0x14c01481d8813f076c02f83df05f6027a046c67900be01940f183df00a24c7c04f953910820c3c4058a528053014c233801f002a000c39680050ebe02340cf871708aa027408688ed05960cc415d828b04220b1c6c480c70f7a177c5308a691c3a00a46c58d7b0d7212ac85c80bf012504d622a81db0ba63adc98f81ab091255ac1e6410d8e42076c33681092a821d340e385d3031e13ea04ec72103b619842ce874d1b4e49d2046c05308ce007c00a80030e5a00143af88ed06620aec145809d058e177c092865314c229a46998d8b1af60b0c04682cb018e00a425581630422024c02190b90b4a068c05fc1d302fe0e844bb408d85260234060409d8c3a1cb404e85d7017d030654a8a53078a0c240608dad045d03ee33085d71bb2185452983c5061204d424388ad079902fe330882b028a03340908a9523b21d2444381d680a7000c00f83d1002a00142ea87ed016623b419882bb058e00bc13984070e1220ac0668f37076e067c108884d0f7e22cc5308a6714be34cc66a90fd21f214dc26e80130a7e1abc254803507a900be06887ed005e014c05f804d0156022c98f847d292d02fe017866901661fb42ea85470dde13dc27d8a5306120302045d58d03c654e404c4053805e19a405982d50622361427d81e12b5e030200fc2b3017e04ec18284ed015e28244d58319099e003c00f8015000600140ed80530a2e022c28387090bca139c3c180910c5e13d431b85db01d616740aa8311039a1a7a045c1db060a02bc4d58319099e003c390808b01f619b4aa08109027a1d342e98311039a13ea045c72103b6133c0078661115a16743a685390dca07ec34f855280a7076c09d830509da02bc4d583fb0632133c04580050166034427a85070d6e280c26d80352b1a014c01081c3038a154c0fd853907523464244819904cd02fe159801f0116005400180050282319c1488bbd17de043405783fb14c205a460c87bd024a36244598c2b170618dc32383df18761c8408488ad0f7202fc31a8bd700d214146d9869f21061be45d041698522319c04585d5016603446158c3b0d6e18f450188b317061efc3418471174105060a081f281a3076c2ea80d08283007c00181db08ce067c04580150e5a00143af816906320504476833105760b1c2ef817105161ef40cb81250ca60e5c1398a610eba1c8469982c3105605fc165866d02121d3431a80211676165c282417f824a29a46bd8a611b16031c0148e9b067212cc15782ed076225d44be81d30126084a0b8c14111da0b1c2ef82bb0662076c2ea80d104e6101c38481710d5e20ac79b83b7042221343df82151d0e387418980b90596041c1d48d1882e30c640b883f707f2076c2ea80d104e60aec203842f058e0cc401a854d0e9e0b2c0e2882b018e0bf410887bf1d0e22cc35a8a6114be0a9c6c58a0f1a3627ac85c87bb1a0a15420b8c1db0baa03442038273058e0aec19881710d5e414c501882b01720b2c79b83b70d065634108884d038608540a183a9062505c60ed85d501a209cc3f682c7006a0b2c4158ca5030d05060ed808b0e5a17bc05988ed05760a2c0cb8273013a1c842ce88ad0e9a0c4c37292ed1b5a0c3c34f814107e2378c31a8b3b0a0a0f6484141418516065c13980510422050451382cb136629ac6c4416991da06d2068c7210cd21d4200fc01f02760acc0028003002a13b40b88517060a02bc50489ab0632133c00780d109ea1e0c28380fb027a058e3f780cc827b154c02881fb223214e207dc4f5060a136c2e391da81a30014001801509da05c428b8305015e28244d58319099e003c09e85070e12179427380910c5e18dc0bf85db01d61b940f18dad02aa1fbc07d86bf0dee03420aac55300a2051c1d481fb0a7104f60018005002a05a4090c6e51b5a4bb454a914d0b9a5324529401f802a00140b186af0242007c14882f9057606d414583190f7a0acc0cb827302aa0b1c2ef81250ca60e5c530875b0eba34cc6c586030c0a20ac54a84b30c4204f480d821082ab0014001801502c6048400f829105f20acc976830f0dca36b40da828b057603343f78051042205541f881b70596362452f8c9f144e0c4c1878a9503de45340ca848a836f078c88c848b06261194a2b877d0df105563f782110cc217bc0da8319052205041658d8914c2362c19c80b90c2e12a40dd85bf152a45320a0c3190662045c88c8313144e26ac6c589bb0926394419c8eed04060554142913a803f06dc0908163000600144768c6717de043460c80af0f7a26ac5308905116636240928c050c6e191c5c18c2b03c630ec97680bf061e007c3f7805117423a5c39c8bd701d633140a084350c1e585c3c4401fa5da007c76286f711263c2413887371b6618d20b8c04b0565058e00a812102c607440ec8c6702e20a420ecc8ed037b0aec139828b032f1ef4323809b012105fe2ed87290b9a1a3c89a4163856607440018121002a00140bf8c6705222fbc60c80af0f7a29844598d89024a18dc5c18c2b20fa37641ef816282ff119c090801500061cb400288ed06620aec0da828b02d20b1c2ef81250ca6298452f8a691a66362c64f8d7b058603343f780510422289c18991190596031c0148043056e12cc22485a482d31984308907d1bb213440b1c56914a620aca6b41218566000c002804b8fda0332017c6690baa)))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c0f183b50cda09fc3a6404580021b4c33485d501a20ebc3a88045090609fa02fc001057a0e7c374804590361b0a011c0010006017c9878023057606d4148825904221d544568313144e23d44d789b305820acc66a8a6b06ee3a54b1c82cb109a197c0c0828a8047000402f930f000619849b1861d0566100448288ed1202008c1bb8c6715a62fbc62f8ba1170622b45eb831f00ea58e43438c1900fa0a8c046823b0eaa28dc51f8335125e26cc1b0811f04d609a410287e7198a0b44022408d97ae319c62f875517423a54426818080eb2f5c18f8c6718be1d545d08ad314c2299c52f8a2b09260cd44c28cd5193e42c42f686a31d2a331416f85a3088601d4382870300861da4032c9dd03ed017e00080030cc24d8c02a88ad056610041d983770622012c9e6827d05de363c04c80d103160b9a02ac0010442085c976838880970004188837707661984af383ab1b76174c370841906fe076c6ec888f247a09f2011c2b3035e100200fc3290001005e2078f548003000420040058e461f6c5294001800a005c4558005002e0dcc001801f09da012c26d838f0716154c29d80ff0006007c27680050096136c1c5853b071e154c01184cf001e017c28b85db098200141b9801706221ba428384ed060a2a5400080af0276114402a882f045d000627387b30002001400b8a09146e02446c8856704621f6c088405f800213b400284db071614ec1c780c30aa5012e1598023003e141c267800f09da0c14001872d000a005c1b9886d0096192402f80650a2e014404684f5013e02bc09d84510fee024a04fc5dd0c761f0427389e3141228dc86b84e30e2623943ce823904be2022049c00506e6005c0f193ab0096114405a8489020e10445298a95007d02360f193ab0cf20f7c14a814914a6036c2e695af1b5a532a032c005002e0dcc001805f0fda1a0c01a80b303c6033410381070042050ca8f95c080bf000c0f1804b000a005c1b980010cf203f402884bf052a05244018174803f0744001800507260a341c6804b003e2e0a02ac4510231007e0028393051a0e3400f804b8622001400b8b5b0556078c22b8cb70b9a1fbc00086792b5e1d4c911888e804710ec002401f91da0b2a00ac7bd00a9004e2738052800b0acc02f8015003e012c21b8013000a008c148800f177a30ec6158bd70c7a1adc03281b117061d9c60c80f506ea3874502862b12d214542d2402380be012c00f8015000a1d7c0328023060a13b426d84f50a0e3ae429c40238b0e008c47688e905f209cc16382cb06260c5c07a80c7158a0a3c9ec86b5141227446998d8b14d20f5424c83e5092e098428c893880cb01940098003000a072405d406580ca0aca02fc8ab0025012e1598013000a441c00f80030096076c02f88ab00ca1c5c22a931f0c990196002818d0025017e02f818c8097000c00280130fae0332011c02311da0be418b831280530a441f5802391da09cc1658feb0625007e454801380260aca00ec54b0659004e01184cf001e13b429e8305003e0f4400a8003000a00a428387090bca007427a86b70096145c273863b210211ac8968a09141a031c2558a0f19aa136c19681c90a96154c3e081f5002620ac0cf8a951021012e18284f50d6e003c283870909da1fb402584db236627ec41580cd13963cdc0ed837902960192025d58d03c6072402581bf00cb11543f6882b1d7e11fc3c284cd09861f7a00ec015004600a428385e5001e1c24267801f00061cb4002886d0166145c273805f09b6176c0488a09141a283c4c289e519aa00740cf871708aa154c3e08043217e014c254811310561e24195865903a900760598517001e133c283805f0bb6024450689e509b6139c2f2801d0aa61f040dc90bf0a7212a4228882b01821e2434881d480bf02cc032808d00a2027a014c0030046133c00784ed060a007c00a872d000a21b40178517005213d435b805f09b6171c0638fcd13f628045028cf7139626144f28969105647640498099033e076c38b8455026a1d3c2a980210f82010c09380eb038e052c0ad8379267a01bc386854b06de014c91984dd094e043a049c9cb0bbe14f4182882b019a030454a87ef0b2600fc0c481ab1022154c2088d9d0a96158c0498539267a028c0d083170759017e41591d9052611540864029800a000c00f809d0051008e01182b2805319844158a9507c63204335935b080a0352011c01f002a000c396800510da00a46338ad3177a008c61d85e5017e067c38b8ba10f7e03ec60c805109ce191c4598a6714be03a44c289e519aa346c5eb8d05125203ac0298b8300be02d207dc5e5052217543f680b318561adc31e940d1c3a22cc2548b8314be14fcac68d1b103d02fe61d85e515a60a44633804b18321ef432388b314c2299c52f8d33130a279466a8d1b1a0a24a470f80eb0e1602fc61586b71d0e1d9c05c81e3039234645d083a901d22f5a05fcc6718763064273872d10da023400e8b831742014e461804304720b4c3ce402380522ef41488c67003e00540018005005e30643de802308aa02740868c2b17061adc78740238052319c0028003002a007c0178c190f7a2ef4148805318561adc2ef81250ca638745308b831a66362c45681e303920a4c1618a8d20ee180c5eb8ba12a7212ac18b83f100460cda029c163024203ea014c1f3002a) (ReplayFast.packedGroup 6 0x1002052c0010d6e48ec05c91e50615014e00080b511da2fbc5698c67000e05ac5d087bf01aa30ac35b805317ae000c0528c3b0c7a22cc10a80e9109a127c60c40a597422f5c11d8c2b0bbe026460c8051024a194c5308a5f1a66327c3018927105612a43c480eb0402036c3468b8280a7000405a88ed01aa30ac2ef86b718ce001c0b58ba10f7e21b4569835100061cb445680b718763064a24940d1d0e049427384ab14c2299c52f898513ca335468d81f51a0a3cf4aa9870b014a014c06e40d5800223b4003816b17422b4c63380d517ae03b461d800301660ddc60c8b8301d21a1a076c023000503560038039000502d6200800111da2fbc5698c67000e05ac5d087bf016a2f5c05d8c2b0006035461d863d116603a40b940d5974208ec18f87bf10da2b4c233818518320144092865314ce297c4c289e519aa327c66289270882110c07580db1706035434640db8002078c1da866d028d03561a980ed00860aa440e87eb0b46166429140bb8006008c26b40b5800223b40038c67002630ac00188ad016a0af405f8c3b20ae3064a2480f9014f04942bb8a5f24a6167a009c0bb0026029a066c00108ea073a063d4050c810226000806b00d20784210829a8077000415e839f0b3e16442ae85b308ae1a3c044803b2b6902de00082bd073e05ac3f680af009a02dc0358421142a2f9c261845709e2150a05bc0010fda59fc07c403980020e7c15e8fa31b5a03e426886e121b618642c880830aaa1e2422b83450912121c0ed8038802b031c0608dad016e000426884c90efa005205bc0010ace1e2430c80b70106174c2ad9168818f00042b381e10842037c0ce86191a1a16a2060c16d000102fe000839f00d607843688be70e3a115a05dc001057a0e7c7d185671b5a03e426890db0b22151430c40b580020e7c3f6922d0cee4324a8f806f09864cec41c40af80020e7c3f684fe814f00041cf8fa31b5a03e426886d7277216aa051c5cf173502860bd8c110faa2e6204fc001013201bc113871509a648d4a2140998fda034406640978d4e11d40b040938002087c686946301c61a9a038c00101f201b467a83b925d1019e000806d0772535c974855f0032436c70386a480470004330936326b601b407c841f044e36b4187908305924afca2181ff016e02643078dd920a21d32009c00100260e7c7d18dad01f21b5c37a40158106510a009c001076a199c1a54007856600040118013057606d4148825904e61d543d88007062623d4160800300920b2c1bb80330866005414540498c96347c54e40078002004c12c82bb0f621d540118273052206d4198839f00920b1c2198407116629845338a5f1a66283c19a8cd51a5a346c27983272b6e000c20082bd00ce001c399876913de1e4c03887090f3e0c7442b87030aa2054c227407180020aec13987552b6e0cc43b487930e66101c219827f00e2024c1f940718eaa56dc01a82cb20e21c0c42b95a1063a084437d812d1e6d019e274853711ca435a024c0010026096415d87b10eaa008c1398291036a000c20083770596192c4598a6714be335468d95b7008a06f42f28f4b233e19d427984e90d260df4ad08210802700040118003080223b44808c6715a630ec5f78c5f0eaa1ec40098bd700922e0c1bb803320ae005460c4049863e192c07a88b314c2299c52f833519aa327c68d85e91996249c16d8443047a1cbc3cb80711f41004e00088ed18be319c3d8875517de008c61d89030802000c1cf82bd0026415c615863d1166298452f8a2b14e64a0c2799591096250dc02486af00b6019c412807787fa0902033c335064e34cc569844b0446025c5c1405b84fe0002024c7b10c7a22cc52f875509e62b4c258840912e624cc5308335064e1da468d8a6719aa342c25b8a2b2b2229a46bd8a731a66119c01a8b8300ce01dc04f805b216220941fe81d300920904300812a813f0a9c363844a80cf12dc258863d0d261c148a38067034e031402490b10049004e0008401000623b462f8c670f62008c61d83771706192c4598a6714be26144f28cd51a36004c20080450005024e37d859e811b000433a812e802700041cf8fa318760af41bb8edd1706192c6bf8d05002601ee37486c2802700041bb8b8310da1cb461d8311061e2e84976815900263062022c0010ace1f6c22b839f1f463b745f380010dae0ee433e87348047008c45680030566100402282bb036a096416383130eaa0c7c0488a61011a01ea048c0012c72049432b828b00660b2a03dc01f06260c7c12c82bb0eaa0b1c148833114c2297c5158335193e0284513823d04221ea44bc807b051610b471382b1257501ee00083b30da6561479b86a90e81011615988ad004623b46338c2b17de317c5eb8755063e01ec5308045011b177c19a407b800258e40928657183200cc5c14045803e23b45f788ad17ae0c7c62f8c670f621d54569802318561004159800314c2297c5158335193e01ec7d58cc5047a2e843d48979008a30647138cf3104a4aea022cc5f0eaa2fbc5eb831f14c20cd40688045204e361203dca6719aa279462f8c670eaa30ac5308395063e0cd43d88ad310da10d42218441008a30643cc92c300f501160008c5f0eaa2984515959114e61b4c569861d008a5614357874104820a8caf283ff014e2e8203ec20522ca1e3490440758002)) (q (ReplayFast.packedGroup 6 0x10dc9d5802703da04340448dad01f201b44768c671876306461586b7003a162c12190db054201ec43e83c080f7000415e807a803b139c3a786fb210244b450484a9141e00742c8410d83da028425f88ed18ce30ec62f8c19185604342058d3306b1009e000810300aa000c1bb843703c6017c00383731bba029c01a86fb261e1abc4768c6715a62fbc5d08c3b18be30ac3aa863d05d204a4095856b025a0ffc1fe8223054e282428580ad1452009a096c63d0eaa09041438a7714e228b46cc89cb09e642c498480ad096904ae00081e3267613ec06c8d19069e03ac1008fb3249e1dc2094c001000e0dcc08e863d006a1abc0f18ddd0df61a0c05382bd10362094411811b04464ebc2c08a0921ae137429f887d1021047601a81e31bba4eac37495cd14a6488c2bf411b80020ddc99d8be709f6115c06c95132b260d3a081c05f000e040c09340fd80020ddc184830f012a1d0407e960f0b3d040e02f8003000e0dcc066811281ef000406680bf06120c3c04a874100de186c074848114a6155c32080e30691033600082bd03c64eac04a874f0aee1d0499d830f03d1025636a87fe80bf001c02f80f70002025402f816b00aa00cc4768c6717de2f5c61d8c5f18320c7c116409580be001c04a80f6818f000499d95e71b724f341799050812b000402f80550006001c1b9803306ee2d6c6a98421267615dc2e9859f0db211cc232405f800205ac18880550006001c1b9805f0dd2025406388ed18ce2fbc61d8c5f1706179432580cd18561adc70c8102819b00045c1864b18ce05ac62f87b10bca1d5456982bd0e5a21b41b9837d1f46021c33a856b1832139c06693a724fa48940d98a3d095a1c1c19383251a2e27443b4892913ea04742e28522819b0c44a4040c7800202540b580030622017c02a803d06ee07b421b88ed18ce317c60c80cd18550256000816b00060c4402f8055000e0dcc09488ed18ce30ec62f8b830eaa1ec4325809520ae30ac0638c19286e10f4941811b1412554a063c0030622001c1b980b0812b00043d88755000e0dcc09483110dd20af42b3837d012a021c0a6873d1832139c0958a2919ee1e5c426888f0b1a160c06386188257001c1b987b1261233c425482010c3209f4a0282490e4e1902094c0010622078c6a9814d0aee4cea02ac00700aa22b4093c8ed1541044e476810f97420e6c5c140558006001c1b988ad01a603da025c00101a60c44330936300aa012c13e93cd1b1e076c2ce808681a7000433681e316b6354c06981c508ca4cec2e984ef22ad03de476850081a700043808d52819b1adc70c4071800220ac0388421197e0d2406680d2812b000404386d706221fec26586190c2203dc1a2809504fa14b412280830ab6129a07bc001010e1b5c265861905ae156c33e40778fda3c6a024c5cb10be2232014c00107664b7a003c077036a001c20082b30522000c08780290226000400f82730516191c19882590f9222cc5308a5f1a66327c4558313063e01247f082cb01ee0ddc163843308720cd473386070ffa060c736412580020ddc0f182c7027e02e423c4029800201dc08784010566000c0038031080e06d4455831300660c7c014836482430004329865f058e0ddc165407780ee100205dc001076a19e41a54077817601dc0898006823f00043eb94bc8233000431b81dd0b850056000910726761f5c07d806f01be343400a86db069218541da88a90a11044e3eb80fb10ba255481490c920be2b0445491370f5503f600083b503d2078c184830f0e3a122452981c10db204fc2cf80d928d502ee159840101fa01dc003810f017607b414c83e111662984699811191da043661594370a6230ea05dc001021e001c23380fd00ee044405d8003120623b41bb8bef18322e8461d8bd71706176c34385e5063e03d40218a5f14d2327c68d8d7b05b635fc2d0812881fb1004000816500ee001c08780e501fa044c76e811909fa000c47681e10da21d4c60c8ba1286e04345c14119a5e20002089c001021e01dc00380e503da03f41f088b314c234cc42e881110260ee4ac9933b069a02e44769437026103f614c800681cb000442e811101ca20bc76e88312676037c36d92f10ada1f6c30c92ef03c234a400c82a105d65462072c00101fa204c40c95932886037c07280828223000442e80851711043e4548006821b16fc0dd407780ee100207fc0010d4e1a94071815d07721a1207ec06d0dae1fe203bc077056503eeb3d800080ef00040018007006202ec01985c9115223b45f78c3b20ae2e0c03b818d18bd01de0188c2b10ba0d94339802b0d6e22cc743881b281a298452f80c5017a29cc2798077004903a60ed86d90c3503760008d850e7e36e2018c0010062021479b40bb9156001a053c001015e00ca003c0070565014e6df8000800f10040008053052206d415d800702d608443df80bb058e03540538313144e26cc535812511660a2c04c8406814f014c053800701aa0a4445680b70379035614888f7055902ee0008053000e05ac10880a70576000c01180b306ee00e4139828b05960c4c05ac5e50371029e200800100a60a440da82bb000e05ac10880b5058e000c0538313144e26cc5358207024a0a2a053c001000e014c05a8003058e0aec15e80b7017e22b414580f903da09cc21980a6816b004c05d405380a6) (ReplayFast.packedGroup 6 0x60c06c803e80cb009c0324025804a100202ec13309ad009602e8025015223b40138587025a30ac5d08c5f15a6319c5c1810f18761adca068e8708361d5425c84b1018a02f45308a6714be00b4515898519aa346c3b8820b22b63414077870481530acc0038089010e01cc04a8002804b00941594065933630aa012c61d00ba04b40138007001223b46158ba118be2b4c6338b83021e177c3aa8657116629845338a2b1a664a0c19a8cd5216256447e684b7018a02a4012806506d501760a682b280230044030811707da0fa4ac9812906ce049a020c01100c2045c1ee83ed00ba0a5c020414d800e04b401381331f3e23b40018ba115a6319c5c18bd70a22027400b8c3b046622cc1ad8c19109a175418a8158813b055c04e40d78112053422a829e802f001c01385db01ae14440ac92ed061e20c400b817d0789027604e816f035904ce04485132b260552096c2b300f2001c04480870802000c051c1030622048c0f08edd02f9021e229829d02d9003626b800700f2053c044802708a23674798800d04de121a040c007025a022403c8081010e060c0ca84c502660f140c34037800e009c01b812d0022018408b808700de0fa406c86db03d501a603480a2800307740004199853600020cbd0db0001039e0738000822b0454000419585ae00020c7c3cf0001062e0f88000830f0eac0004101820200020c1c2f5000105fe96f800082f70af40004175868200020b9c37700010206040800082e31c54000416da3da00020b5d23b000105a6686800082cb108c0004163942a00020b0c16b000105760f48000829f053c0004155a7ee00020a6c6710001052664c8000828f19dc000414397ce00020a0c3430001042e0858000827f4dfc000413da6c60002042c085000104de8c98000810f021c000403d807a000209acf49000104c665f8000825f59f4000412dab760002095d1e7000104a61e48000824f0d1c0004125a6760002090d559000101fe03f8000822f48bc00041139f460002088cf190001043669b8000820736e400040f9873e000206fc4210001036606f8000819f036400040cb869a0002057c34f000102b61a48000814f1054000408d882e0002044c40d000101ee112800080f30ecc000406d876a0002002c7410009009e01382b2800b00040308004806f0004add80610e82001601b8005077201e202bc6d30d49009e200800101120a440038027076a48c4206834900ae033c26393b7107e029c763807b0006078c1a084892a7201b422a8293037902262008001004e0ed40039231081a0d2402b80cf098e02e49db860d107e029c76380a10006078c1a085d32a72122409184550aaa0a4c2c888ed0d5e30ec6158aa11d0d01ee0008027000e103405383b524620d2402b80cf098e20fc76380330002015c1da840d069248c406784c70ab6129c45681368067002426b402788020004003802700f600cc056806c80670004003807b004e000c1a08126804f0004003860d076a103403d808905220964163803300a20a2c046824f0006078c0f49539091211541498273004e03f2019c001000e00cc056c34100050226000800700f618341da840d011201441f0808d11662984699800303c607a4a9c848908aa0a4c08880fc811b0004003860d081a495c0f681e301b654e4084829281130004003807b076a10340198451002e3c7c52a400980021034004407b8002001c20683b51aa6000a003c007080101a63db936080bf000407c80692ab100ee330935a800f001c159401d8002078c5f3806f20d6036468c4007803a00ec03d8006803b017c01d801d000e0dcc00180830a0223b402a408380020c443f1803d06ee2d6c6a9933b0ba63d1ca4b90df038a167a03dcaa111da01b610883850625017e454801c80ab0c4c1c382ca807722ac00e402794c2297c6998d1b1c12049200fc21107360b2a00ec2b30002007c0038373003a0cc415d81b50522009c165839b070e0844189816b04b21ec43aa803b0516197c0018055058e10e445682730866138402f82290e12282454483c3050628ac35a83250395017e00083110dd20af405f8059952a4c5202ac00106221ba415e8087152a0e6201dc01d000e009c165839b04220e1c189831106e602c400140278002007414881b50576001c1b9802705161ef401d8313070a0c7c108816b04b21d5400183770242034c139843309c20ccc47281b28077000400e82bb000e0dcc0da802705161ef4148800306ee078c15e88ad019a048416393ab04e610cc27082290e1228245068a2b1a66279466a911f03ea0154108805f1106022407c806d00f6432486d803b05420f0443e805880f7000425484c70c0e02e468c93551df900ee00090db0075017e14582bb085a097421840558002007c14582bb0662096c0b5825908721d5414181ca804f000408b829105760cc4019803d015e0d4410882590eaa000c1bb81e304ee563401a80cd058e09cc20384330df61abc1748027141228dc68280ad233e568407588751a3206a405c8fb5065d009e00f8d33141e0cd48f28379064e0c94065401d800e017c093805f000e0074089401980020af433a801925da1b8420f8be727f248ec22b821b0c1e14a404140198002478404680191f161a0499d9407247500760008003057a040c02f8055000e0dcc08b837703c6))) (q (q (ReplayFast.packedGroup 6 0x1bc2c585408033001c01780030016006c007809d0a0e1794384801909ad0076003803709e9002e003800d0022000c01784cf09821d54007813b006613d435b85df007a154c3da80470a0e1c24544851700160074070806306d2100c514885510ae285c85895910c860de2005c00d000e003c2838709099e13043da84f50bbe1adc3aa84db0b0e0ba40248e4d09d6012c0058355059a335487c86928097111cad08a7d06390126003800d0022133c283800f0e12130435b82e90bbe1d5442a88570016100c19d82cd0826285c51480f309720de485881668017003400387090d6e0c9c19286930016467c0a98a09141e0de200ec0f90baa45ec08e958d004203e40248a9510be21e40838459003a0dc42c0905f102d012607c80491dba10ac91180cf08ae02bc2d98138809303e424a811a808f001c01e8553005e00cc27a85df0276000c26784c10eaa003c456853901c2111411d8335092226ac1b983832552136c07580ab00a2036a022c9e500f900f6003800d005e00cc27a86b70006133c260800f00f20c4402285070e122a2401e80b10a2d0116006800700f213d42ef86b70982003c45680e101a600f437d80411b0a3cdcac2858f018d010600384f50a2e171c22d403d800e003400885df09821d54070833f142e1adc09d836906f2213442a885702a2054c6c287050a2e03bc3d9837a806f145c2e38e188067001c09d8003005e133c2608755001e05cc26d80330a0e179438480370aa6006429c80e1088a0e0c26a4019800e133c26085530f6a05cc026850709b61d5407c817b0226006428b84bf244a21342304037800e00bc00780330a0e1c242f2800302e6133c2608755006e118c06185da806f0c4403c817b0dd2044c02c4033800e000c0b984db0276133c2608755001e22b4330853901c204f422280330aa61ed411d8193135e261466a8e95109a3b740c08517097e1c9417b888a806722b403c804a805f000c0028007002613d400184cf09821d54007813b005e14e407084450066154c3da823b006e141c2ee8335092228dc1b983830f36016c26d84e7006a145a01bc007099e001c26087b5088a1d5403a84db032626bc66a8e95109a00dc28b85b50b8e396201bc5d5075e566c3a04033800e01e401780e10a72004c27a8003099e13043aa800f00b600cc28385dd006e136c2c380e901ea2a542428d8509ce145a01bc007001a00f49428516806701e402d80d30da61a9c3d180ff280a0494056402f8026008e001801781f203340bd80bf00b622b407480f700b1004e0018005000606bc02284d68023001c29e400d860a001e0068011002e001c16084250fa21f3c10880230515001e1598011000e010400b800700220224006839d04b21f24009828a802f10041598007002e004401288ab0021005e00b800d11da149a011c10d0986001c03d8011026e04342c6812b02fe00343d682190281005e14c80108027037400140118566004400b800d0026001c08880a100d202243d68087028e0954415951f025e01dc037816301ae057c529814908ee0122008c0110045009e06c80c08047004c00687ad004e001c09f808d01b2063c0858069219a0282008c013001a1eb400381110142198c00840138566003498784bd000e006c001400d8802008c0068013008e0aca009c4010566009c01b82cb00260b1c32b802300aa22cc52f8d1b14ce261418982bb0522003400380890222084411d8883010e00cc06a819b04e600bc145835305ee075c0be84291529008e00980170565004e1598023001a004c2008047804a001a011c8ab00270acc01b82bb0522009c165800d000e044410883a5080200e4059802306260a2c13980b5002500de006800711da0acc200803718ce01064558024806f23b4013800d000e0acc088810f0802000c01b8065116629846998c2b174202245c180410d6e177c7e680a50c0602e45eb84a9019608ec100868d21963062020c007080200ee0028002806f001c0888ba1004e2e0c01c80250166306401c8c67004608ca014c7d700a620ac0644025805225543eb882b10ba07f486480e710221eac7af8c8b0b61007e330813d0075005e0038089004e0e8c0b540138026135a008c0070222135c00380870112009c0aa80f908a236740fc8f3106e1003600682b2800b00140538010801b100401b800701120094148802705960034163865704b2000c008801b002e084400f83130836297c68d819b115209ca01bc02505761004003802504b21d540448291001a0b1c01382cb0662000c00885df002e0c4c02a809114c2299c52f8335072a335464f8d1b0642066c139814500360844ad0823b1d2a364447384dd06c603ac07886350a5e19a4145401b810e022403c80a2802f001c04480bd08a2061a008c06102f20012006c401004e009416582910022003445588a906260154139864b0136066a006c2b3004a0aec0088291000e096401382cb001a007c0998313074a027413980170036066a006c081001900460038041002200dc023808900ba01cc36d869d1415009600382b30112000c20088ed004a009c42e808f0e8e043c00280c5045602a42e48c2b116629846998fcd0172032a054c7470152060c06c8edc818b062417840bd804e001c6ce851301f2038cac980ae8023001c01b801081531d1c08a8c81078a) (ReplayFast.packedGroup 5 0x1914264815f02750026159800300120004005885d018a02a2005c00300020c04004c2b3000e002c2a980030276003c00484db000200c40098539002e141c2ed864501c9005e4548000802722ac000400b80060acc00087e3062222ac04292391126174c0634009856605cc0014001856600040448013001620ac04380030012005c54a885f01ae076c75b8469024601dc3a8806d09f9005e043882b011220443a3811503ae0edc1e2847b08ee17342ac81988013002c00480010026000c4158089028a005c54a845503b63adc0a4848b0e9e056c43e824309f5005e043811503ae0f1423d84770b9a00fc098874e80030acc00680070012003c00085070e12002c00984f50d6e177c267882b002e145c31d878309ce28248968a0f09520cb40b881970a964ba200bc007001600240098001000620ac00785070e1213d42ef813b0fda02dca8f8077028e14e4070812500de11140b1812106e6136c2c3810480030034003800b02c2154c004801309ea1adc2ef813b001e133c4158019000622b404c853901c2145c028844504761f0400084db0b8e010c1c18193034a26ac4c08e9f138d0006003800d09ea1adc2ef81e30cda000400b86fb0e9a55042e984fa8033001c008800d001605842a98009002613d435b85df0276003c2678003115a026429c80e10a2e0144222823b11ca005c26d8383032612444d589ad0eba127469983fd1215005e0068011088a01b40f180db01d604249548293135626b41848335091e0fc424e40138566001c0058009099e004c28385e50006001c41593b90a2e014c2a980bb0072136c0dc8538802703b4005400980760acc003800b02c2154c09d80090a0e003c26780130032213454a83a5040e005c36c851703ca14e407087c109ce21ec22282d90b3e0dcc02d40198026002c41580091022135c1dc80f900e2017c03f400985660024003800b001e0e9400c81850da620ac03a8067024a027c3688093012e015a00cc1af0005002e1598007001e133c01780030016006c00c801d000e0034283870909ea1adc2608a890a2e177c2a987b50eaa00cc29c802109b6161c14780f5059a28241908323145634cc50792832162564425a86048043021c2ea808900da45ecac68123004216ec2d98ef300d60592019c08901f211440ba85131b3a121c244959301c6062a00ec02f0032000c005801b0066001c00680110b6a145c27a85df0d6e133c26085530f6a1cb43aa886d115a14e401b84db0b8e007402091b721de208c1918045140100de0448145010e01b4aa085cd024500ce044808b009a19a406885d50112021c0a283af14a61d4401084f703c2)) (q (ReplayFast.packedGroup 4 0x29dc21f903703220cbc12084db01d60fc40bb806d03c60044ae68d190aa60c3c05c80cf0f9a08dc037856b00590066006800700021f8400280170a0e1c2400a8003002614e400484f50d6e177c42e8d851df6154c184801909b60a3c3228a090276283c062832f04a2052c98583c502910066000885d005620c43f084a5024100560038009000217240368003002e141c27a863b0a2e175431b81e30a9a13bcac687e10026001442e8021094a10740a1401180021f8c03c83111aa6040c02781db0202437c448400b801a001c00484f5000a1adc2ef80011036217400780030056145c2da80170a0e18ec38490ef13f6272c251832c800b0acc003800f09820024000800b00061cb400b8507002a136c2e480190a2e16d4027801b0aa600140038011001a002427a85390706010c31f87cd0bba21b409d80e1088a2a7426a89ab135e1ff45158d3313ca27ccaf692088037002400087e300f20c44080813511221d0407490de8033000c1b28000802b005c0018009000201b4041801500a203f40ae80df024a174c2bb859f0db2016200ac06d0baa563401a84ef0129002e01180098016000401480088017001c0008009220e1f5c07d806f004e0d5c08f8015024a154c028816902d6046429c800f000602ec00f92ed03c2136c2838619033a) (q (ReplayFast.packedGroup 1 0x940c640038566001c007800d000e00540018013002e141c0058539001213d400286b70bbe130438480190a2e16d4877912d13f627fc26f8d1b1396) (ReplayFast.packedGroup 0 0x8020acc00980030002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h64 h117 h123 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2695,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3712,Z845,Z845⟩,⟨Z1492,Z4099,Z1492,Z1492⟩,Z2135⟩,⟨⟨(R u71 Z303 71),Z2897,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3882,Z1000,Z1000⟩,Z1627,Z2266⟩,⟨⟨Z501,(R u64 Z3275 64),Z501,Z501⟩,⟨Z1191,Z3961,Z1191,Z1191⟩,Z1786,Z2387⟩,⟨⟨(R u6 Z650 6),Z3508,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1382,Z4030,Z1382,Z1382⟩,(R u70 Z1940 70),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2766,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3756,Z882,Z882⟩,⟨Z1519,Z4116,Z1519,Z1519⟩,Z2181⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z3910,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2311⟩,⟨⟨Z548,Z3325,Z548,Z548⟩,⟨(R u57 Z1231 57),Z3979,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1823,Z2415⟩,⟨⟨(R u7 Z688 7),Z3566,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1403,(R Z4047 u127 127),Z1403,Z1403⟩,(R u7 Z1976 7),(R u123 Z2625 123)⟩⟩,⟨⟨⟨Z141,Z2792,Z141,Z141⟩,⟨Z919,Z3810,Z919,Z919⟩,⟨Z1545,Z4134,Z1545,Z1545⟩,Z2228⟩,⟨⟨Z431,(R u57 Z3111 57),Z431,Z431⟩,⟨(R u70 Z1099 70),Z3926,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1721,Z2341⟩,⟨⟨Z575,Z3376,Z575,Z575⟩,⟨Z1307,Z3995,Z1307,Z1307⟩,Z1847,Z2472⟩,⟨⟨(R u71 Z729 71),Z3598,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1419,Z4064,Z1419,Z1419⟩,Z2016,Z2657⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u117 Z2836 117),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z967,Z3859,Z967,Z967⟩,⟨(R Z1583 u127 127),Z4154,(R Z1583 u127 127),(R Z1583 u127 127)⟩,Z2250⟩,⟨⟨Z468,(R (R Z3209 u122 122) u125 125),Z468,Z468⟩,⟨(R u71 Z1139 71),Z3945,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,Z2366⟩,⟨⟨Z613,Z3427,Z613,Z613⟩,⟨(R Z1346 u59 59),(R Z4013 u127 127),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1889,Z2545⟩,⟨⟨Z781,Z3652,Z781,Z781⟩,⟨Z1457,Z4081,Z1457,Z1457⟩,(R u57 Z2072 57),Z2679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2729 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3718,Z856,Z856⟩,⟨Z1500,Z4103,Z1500,Z1500⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z311 71),(R Z2906 u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3896,Z1004,Z1004⟩,(R Z1636 u128 128),Z2271⟩,⟨⟨Z507,(R u64 Z3279 64),Z507,Z507⟩,⟨Z1198,Z3965,Z1198,Z1198⟩,Z1797,Z2394⟩,⟨⟨(R u70 Z661 70),Z3515,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1386,Z4034,Z1386,Z1386⟩,(R u70 Z1947 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2777 u53 53),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3775,Z892,Z892⟩,⟨Z1525,Z4121,Z1525,Z1525⟩,(R Z2193 u59 59)⟩,⟨⟨(R u1 Z376 1),(R u123 (R u121 Z3039 121) 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3914,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R Z2326 u125 125)⟩,⟨⟨Z552,Z3333,Z552,Z552⟩,⟨Z1269,Z3983,Z1269,Z1269⟩,Z1828,(R Z2433 u127 127)⟩,⟨⟨(R u7 Z697 7),Z3572,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1407,Z4051,Z1407,Z1407⟩,(R u71 Z1988 71),(R u123 Z2640 123)⟩⟩,⟨⟨⟨Z164,Z2797,Z164,Z164⟩,⟨Z929,Z3823,Z929,Z929⟩,⟨Z1550,(R Z4139 u127 127),Z1550,Z1550⟩,Z2232⟩,⟨⟨Z440,(R u57 Z3124 57),Z440,Z440⟩,⟨Z1105,Z3932,Z1105,Z1105⟩,Z1727,Z2351⟩,⟨⟨Z579,Z3384,Z579,Z579⟩,⟨(R (R Z1318 u89 89) u122 122),Z3999,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1851,(R Z2482 u128 128)⟩,⟨⟨Z739,Z3615,Z739,Z739⟩,⟨Z1423,Z4068,Z1423,Z1423⟩,Z2042,Z2661⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u117 Z2845 117),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3863,Z975,Z975⟩,⟨Z1589,Z4162,Z1589,Z1589⟩,Z2254⟩,⟨⟨Z473,(R u64 Z3221 64),Z473,Z473⟩,⟨(R u71 Z1148 71),Z3949,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2371⟩,⟨⟨Z622,Z3439,Z622,Z622⟩,⟨(R u123 Z1358 123),Z4017,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R Z1900 u69 69),Z2554⟩,⟨⟨Z789,Z3660,Z789,Z789⟩,⟨(R (R Z1477 u89 89) u125 125),Z4086,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2080 57),Z2683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u117 (R Z2747 u113 113) 117) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3724,Z866,Z866⟩,⟨Z1510,Z4107,Z1510,Z1510⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z315,(R Z2910 u128 128),Z315,Z315⟩,⟨(R u117 Z1034 117),Z3902,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1640,Z2283⟩,⟨⟨Z522,(R u64 Z3283 64),Z522,Z522⟩,⟨Z1207,Z3971,Z1207,Z1207⟩,Z1803,Z2399⟩,⟨⟨(R u70 Z670 70),Z3522,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,Z4038,Z1390,Z1390⟩,Z1952,Z2607⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u117 Z2783 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3782,Z898,Z898⟩,⟨Z1532,Z4125,Z1532,Z1532⟩,Z2214⟩,⟨⟨(R u65 Z396 65),Z3052,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z3918,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,Z2330⟩,⟨⟨Z560,Z3341,Z560,Z560⟩,⟨Z1275,Z3987,Z1275,Z1275⟩,Z1836,Z2450⟩,⟨⟨(R u7 Z706 7),Z3578,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1411,Z4055,Z1411,Z1411⟩,(R u71 Z1997 71),Z2649⟩⟩,⟨⟨⟨Z190,Z2812,Z190,Z190⟩,⟨Z945,Z3833,Z945,Z945⟩,⟨Z1561,Z4144,Z1561,Z1561⟩,Z2236⟩,⟨⟨Z451,(R u64 Z3174 64),Z451,Z451⟩,⟨(R u7 Z1118 7),Z3936,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,Z2357⟩,⟨⟨Z590,Z3390,Z590,Z590⟩,⟨Z1322,Z4003,Z1322,Z1322⟩,(R (R Z1875 u5 5) u53 53),(R Z2486 u128 128)⟩,⟨⟨Z761,Z3629,Z761,Z761⟩,⟨Z1428,Z4073,Z1428,Z1428⟩,Z2049,Z2665⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2863,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z3873,Z986,Z986⟩,⟨Z1614,(R Z4166 u127 127),Z1614,Z1614⟩,Z2258⟩,⟨⟨Z480,(R u64 Z3267 64),Z480,Z480⟩,⟨(R u71 Z1155 71),Z3953,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2377⟩,⟨⟨Z633,Z3454,Z633,Z633⟩,⟨(R Z1369 u89 89),Z4021,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u6 Z1918 6),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z802 1),Z3680,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1481,Z4090,Z1481,Z1481⟩,Z2118,Z2687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3739,Z875,Z875⟩,⟨Z1514,(R Z4112 u127 127),Z1514,Z1514⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2925 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3906,Z1041,Z1041⟩,(R u1 Z1650 1),Z2301⟩,⟨⟨Z529,Z3319,Z529,Z529⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1815,Z2409⟩,⟨⟨(R u70 Z677 70),Z3547,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1394,Z4042,Z1394,Z1394⟩,(R u7 Z1968 7),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2787 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3787,Z905,Z905⟩,⟨Z1538,Z4130,Z1538,Z1538⟩,Z2224⟩,⟨⟨Z421,(R u123 Z3088 123),Z421,Z421⟩,⟨(R u70 Z1091 70),Z3922,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,Z2336⟩,⟨⟨Z567,Z3359,Z567,Z567⟩,⟨(R Z1292 u58 58),Z3991,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1842,Z2465⟩,⟨⟨(R u71 Z721 71),Z3589,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1415,Z4060,Z1415,Z1415⟩,(R u71 Z2003 71),Z2653⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2829 u53 53),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z950,Z3840,Z950,Z950⟩,⟨Z1566,Z4149,Z1566,Z1566⟩,Z2240⟩,⟨⟨Z459,(R (R (R Z3205 u122 122) u125 125) u128 128),Z459,Z459⟩,⟨(R u7 Z1126 7),Z3941,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1744,Z2361⟩,⟨⟨(R Z602 u5 5),Z3417,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1336,Z4009,Z1336,Z1336⟩,(R u117 Z1881 117),(R u57 Z2497 57)⟩,⟨⟨Z772,Z3642,Z772,Z772⟩,⟨Z1452,Z4077,Z1452,Z1452⟩,Z2060,Z2675⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2889,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z994,Z3877,Z994,Z994⟩,Z1619,Z2262⟩,⟨⟨Z493,(R u64 Z3271 64),Z493,Z493⟩,⟨Z1164,Z3957,Z1164,Z1164⟩,Z1778,Z2381⟩,⟨⟨(R u6 Z642 6),Z3488,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1378,Z4025,Z1378,Z1378⟩,(R u6 Z1924 6),Z2579⟩,⟨⟨(R u65 Z821 65),Z3696,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1487,Z4094,Z1487,Z1487⟩,Z2124,Z2691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3713,Z847,Z847⟩,⟨Z1493,Z4100,Z1493,Z1493⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 Z308 71),Z2898,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3883,Z1001,Z1001⟩,Z1630,Z2267⟩,⟨⟨Z503,(R u64 Z3276 64),Z503,Z503⟩,⟨Z1193,Z3962,Z1193,Z1193⟩,Z1794,Z2388⟩,⟨⟨(R u6 Z651 6),Z3509,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1383,(R Z4031 u127 127),Z1383,Z1383⟩,(R u70 Z1941 70),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2770,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3757,Z884,Z884⟩,⟨Z1520,Z4117,Z1520,Z1520⟩,Z2185⟩,⟨⟨Z368,(R u123 (R u121 Z3027 121) 123),Z368,Z368⟩,⟨Z1057,Z3911,Z1057,Z1057⟩,(R u65 Z1673 65),Z2317⟩,⟨⟨Z549,Z3327,Z549,Z549⟩,⟨(R u57 Z1232 57),Z3980,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1824,Z2419⟩,⟨⟨(R u7 Z691 7),Z3568,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1404,Z4048,Z1404,Z1404⟩,(R u7 Z1977 7),(R u123 Z2628 123)⟩⟩,⟨⟨⟨Z161,Z2793,Z161,Z161⟩,⟨Z925,Z3816,Z925,Z925⟩,⟨Z1546,Z4136,Z1546,Z1546⟩,Z2229⟩,⟨⟨Z433,(R u57 Z3112 57),Z433,Z433⟩,⟨(R u70 Z1100 70),Z3927,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,Z2342⟩,⟨⟨Z576,Z3378,Z576,Z576⟩,⟨Z1309,Z3996,Z1309,Z1309⟩,Z1848,Z2474⟩,⟨⟨(R u71 Z730 71),Z3602,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1420,Z4065,Z1420,Z1420⟩,Z2028,Z2658⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2838,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3860,Z972,Z972⟩,⟨(R Z1585 u127 127),Z4155,(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2251⟩,⟨⟨Z469,(R (R Z3210 u122 122) u128 128),Z469,Z469⟩,⟨(R u71 Z1142 71),Z3946,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2367⟩,⟨⟨Z616,Z3432,Z616,Z616⟩,⟨(R Z1347 u59 59),(R Z4014 u127 127),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u117 Z1890 117),Z2547⟩,⟨⟨Z784,Z3653,Z784,Z784⟩,⟨Z1462,Z4082,Z1462,Z1462⟩,(R u57 Z2074 57),Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2730 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3719,Z858,Z858⟩,⟨Z1505,Z4104,Z1505,Z1505⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 Z312 71),(R Z2907 u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3897,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1637 u128 128),Z2273⟩,⟨⟨Z510,(R u64 Z3280 64),Z510,Z510⟩,⟨Z1200,Z3966,Z1200,Z1200⟩,Z1798,Z2395⟩,⟨⟨(R u70 Z664 70),Z3517,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1387,Z4035,Z1387,Z1387⟩,(R u70 Z1949 70),Z2594⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 Z2780 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3776,Z894,Z894⟩,⟨Z1526,(R Z4122 u127 127),Z1526,Z1526⟩,(R Z2194 u59 59)⟩,⟨⟨(R u1 Z379 1),(R u123 (R u121 Z3040 121) 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3915,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z553,Z3335,Z553,Z553⟩,⟨Z1270,Z3984,Z1270,Z1270⟩,Z1831,(R Z2434 u127 127)⟩,⟨⟨(R u7 Z701 7),Z3574,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1408,Z4052,Z1408,Z1408⟩,(R u71 Z1991 71),(R Z2643 u113 113)⟩⟩,⟨⟨⟨Z187,Z2805,Z187,Z187⟩,⟨Z931,Z3824,Z931,Z931⟩,⟨Z1552,Z4140,Z1552,Z1552⟩,Z2233⟩,⟨⟨Z442,Z3158,Z442,Z442⟩,⟨Z1110,Z3933,Z1110,Z1110⟩,Z1730,Z2353⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,⟨(R (R Z1319 u89 89) u122 122),Z4000,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1852,Z2483⟩,⟨⟨Z751,Z3620,Z751,Z751⟩,⟨Z1424,Z4069,Z1424,Z1424⟩,Z2043,Z2662⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2857 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3864,Z976,Z976⟩,⟨Z1590,Z4163,Z1590,Z1590⟩,Z2255⟩,⟨⟨Z474,(R Z3237 u59 59),Z474,Z474⟩,⟨(R u71 Z1150 71),Z3950,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2372⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨Z1365,Z4018,Z1365,Z1365⟩,Z1905,Z2557⟩,⟨⟨Z790,Z3661,Z790,Z790⟩,⟨(R Z1478 u125 125),Z4087,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2081 57),Z2684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u117 (R Z2748 u113 113) 117) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3733,Z868,Z868⟩,⟨Z1511,Z4109,Z1511,Z1511⟩,(R Z2165 u105 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2911 u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3903,Z1035,Z1035⟩,(R u1 Z1644 1),Z2289⟩,⟨⟨Z525,(R u64 Z3284 64),Z525,Z525⟩,⟨Z1210,Z3972,Z1210,Z1210⟩,Z1808,Z2401⟩,⟨⟨(R u70 Z673 70),Z3524,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,Z4039,Z1391,Z1391⟩,Z1958,Z2610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2784 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3783,Z900,Z900⟩,⟨Z1533,Z4126,Z1533,Z1533⟩,(R u123 Z2216 123)⟩,⟨⟨(R u65 Z399 65),(R (R Z3076 u58 58) u59 59),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z3919,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1704,Z2332⟩,⟨⟨Z561,Z3351,Z561,Z561⟩,⟨Z1277,Z3988,Z1277,Z1277⟩,Z1837,Z2457⟩,⟨⟨(R u71 Z714 71),Z3579,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1412,Z4056,Z1412,Z1412⟩,(R u71 Z1999 71),Z2650⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2813,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z3835,Z947,Z947⟩,⟨Z1562,Z4145,Z1562,Z1562⟩,Z2237⟩,⟨⟨Z453,Z3178,Z453,Z453⟩,⟨(R u7 Z1120 7),(R Z3937 u127 127),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1741,Z2358⟩,⟨⟨Z596,Z3412,Z596,Z596⟩,⟨Z1325,Z4004,Z1325,Z1325⟩,(R (R Z1876 u5 5) u53 53),(R Z2487 u128 128)⟩,⟨⟨Z763,Z3632,Z763,Z763⟩,⟨Z1449,Z4074,Z1449,Z1449⟩,Z2051,Z2666⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u64 Z2867 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z987,Z3874,Z987,Z987⟩,⟨Z1615,(R Z4167 u127 127),Z1615,Z1615⟩,Z2259⟩,⟨⟨Z481,(R u64 Z3268 64),Z481,Z481⟩,⟨(R u71 Z1156 71),Z3954,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2378⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1375,Z4022,Z1375,Z1375⟩,(R u6 Z1920 6),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3689,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1482,Z4091,Z1482,Z1482⟩,Z2119,Z2688⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2753,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3746,Z876,Z876⟩,⟨Z1516,Z4113,Z1516,Z1516⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1043 117),Z3907,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1653 1),Z2302⟩,⟨⟨Z530,Z3320,Z530,Z530⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1820,Z2410⟩,⟨⟨(R u70 Z679 70),Z3550,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1395,Z4044,Z1395,Z1395⟩,(R u7 Z1971 7),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u117 Z2788 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z3789,Z907,Z907⟩,⟨Z1539,(R Z4131 u127 127),Z1539,Z1539⟩,Z2225⟩,⟨⟨Z424,Z3098,Z424,Z424⟩,⟨(R u70 Z1093 70),Z3923,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1715,Z2337⟩,⟨⟨Z569,Z3372,Z569,Z569⟩,⟨(R Z1293 u58 58),Z3992,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1843,Z2466⟩,⟨⟨(R u71 Z723 71),Z3591,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1416,Z4061,Z1416,Z1416⟩,(R u71 Z2004 71),Z2654⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2830 u53 53),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3841,Z951,Z951⟩,⟨Z1571,Z4150,Z1571,Z1571⟩,Z2241⟩,⟨⟨Z460,(R (R (R Z3206 u122 122) u125 125) u128 128),Z460,Z460⟩,⟨(R u7 Z1127 7),Z3942,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1745,Z2362⟩,⟨⟨Z609,Z3422,Z609,Z609⟩,⟨Z1339,Z4010,Z1339,Z1339⟩,Z1883,(R u57 Z2502 57)⟩,⟨⟨Z775,Z3644,Z775,Z775⟩,⟨Z1453,Z4078,Z1453,Z1453⟩,Z2061,Z2676⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2891,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z996,Z3878,Z996,Z996⟩,Z1621,Z2263⟩,⟨⟨Z495,(R u64 Z3272 64),Z495,Z495⟩,⟨Z1174,Z3958,Z1174,Z1174⟩,Z1780,Z2382⟩,⟨⟨(R u6 Z644 6),Z3491,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1379,Z4026,Z1379,Z1379⟩,(R u6 Z1925 6),Z2580⟩,⟨⟨(R u65 Z824 65),Z3707,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1488,Z4095,Z1488,Z1488⟩,Z2126,Z2692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2697,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3715,Z849,Z849⟩,⟨Z1494,(R Z4101 u127 127),Z1494,Z1494⟩,(R Z2140 u58 58)⟩,⟨⟨(R u71 Z309 71),Z2901,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3884,Z1002,Z1002⟩,Z1634,Z2268⟩,⟨⟨Z504,(R u64 Z3277 64),Z504,Z504⟩,⟨Z1194,Z3963,Z1194,Z1194⟩,Z1795,Z2389⟩,⟨⟨(R u6 Z653 6),Z3512,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1384,Z4032,Z1384,Z1384⟩,(R u70 Z1944 70),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2771,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3760,Z886,Z886⟩,⟨Z1522,Z4119,Z1522,Z1522⟩,Z2188⟩,⟨⟨(R u1 Z370 1),(R u123 (R u121 Z3028 121) 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3912,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z550,Z3328,Z550,Z550⟩,⟨(R u57 Z1234 57),Z3981,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1825,Z2421⟩,⟨⟨(R u7 Z694 7),Z3569,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1405,Z4049,Z1405,Z1405⟩,(R u7 Z1978 7),(R u123 Z2638 123)⟩⟩,⟨⟨⟨Z162,Z2794,Z162,Z162⟩,⟨Z926,Z3817,Z926,Z926⟩,⟨Z1547,Z4137,Z1547,Z1547⟩,Z2230⟩,⟨⟨Z434,(R u57 Z3117 57),Z434,Z434⟩,⟨(R u70 Z1102 70),Z3928,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,Z2346⟩,⟨⟨Z577,Z3380,Z577,Z577⟩,⟨Z1312,Z3997,Z1312,Z1312⟩,Z1849,Z2476⟩,⟨⟨(R u71 Z732 71),Z3610,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1421,Z4066,Z1421,Z1421⟩,Z2035,Z2659⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2839,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3861,Z973,Z973⟩,⟨(R Z1586 u127 127),Z4156,(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2252⟩,⟨⟨Z471,(R u64 Z3219 64),Z471,Z471⟩,⟨(R u71 Z1144 71),Z3947,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,Z2368⟩,⟨⟨Z618,Z3433,Z618,Z618⟩,⟨(R Z1348 u59 59),Z4015,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u117 Z1892 117),Z2548⟩,⟨⟨Z786,Z3656,Z786,Z786⟩,⟨Z1468,Z4083,Z1468,Z1468⟩,(R u57 Z2076 57),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2736 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3721,Z860,Z860⟩,⟨Z1508,Z4105,Z1508,Z1508⟩,Z2158⟩,⟨⟨(R u71 Z313 71),Z2908,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3900,Z1031,Z1031⟩,(R Z1638 u128 128),Z2274⟩,⟨⟨Z512,(R u64 Z3281 64),Z512,Z512⟩,⟨Z1202,Z3967,Z1202,Z1202⟩,Z1799,Z2396⟩,⟨⟨(R u70 Z667 70),Z3519,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1388,Z4036,Z1388,Z1388⟩,(R u70 Z1950 70),Z2601⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u117 Z2781 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3778,Z895,Z895⟩,⟨Z1528,Z4123,Z1528,Z1528⟩,(R Z2195 u59 59)⟩,⟨⟨(R u1 Z382 1),(R u123 (R u121 Z3041 121) 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z3916,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z554,Z3337,Z554,Z554⟩,⟨Z1271,Z3985,Z1271,Z1271⟩,Z1834,Z2435⟩,⟨⟨(R u7 Z703 7),Z3575,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1409,Z4053,Z1409,Z1409⟩,(R u71 Z1993 71),Z2647⟩⟩,⟨⟨⟨Z188,Z2806,Z188,Z188⟩,⟨Z933,Z3825,Z933,Z933⟩,⟨Z1553,Z4141,Z1553,Z1553⟩,Z2234⟩,⟨⟨Z443,(R u64 Z3172 64),Z443,Z443⟩,⟨(R u7 Z1113 7),Z3934,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1731,Z2355⟩,⟨⟨Z583,Z3386,Z583,Z583⟩,⟨(R (R Z1320 u89 89) u122 122),Z4001,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1857,(R Z2484 u128 128)⟩,⟨⟨Z758,Z3621,Z758,Z758⟩,⟨Z1425,Z4070,Z1425,Z1425⟩,Z2045,Z2663⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2859,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3866,Z977,Z977⟩,⟨Z1595,(R Z4164 u127 127),Z1595,Z1595⟩,Z2256⟩,⟨⟨Z477,(R u64 Z3265 64),Z477,Z477⟩,⟨(R u71 Z1152 71),Z3951,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,Z2374⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u123 Z1367 123),Z4019,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u6 Z1912 6),Z2560⟩,⟨⟨(R u1 Z795 1),Z3665,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4088,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2083 57),Z2685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u117 Z2750 117) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3735,Z872,Z872⟩,⟨Z1512,Z4110,Z1512,Z1512⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2923 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1037 117),Z3904,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u1 Z1647 1),Z2297⟩,⟨⟨Z526,Z3317,Z526,Z526⟩,⟨Z1212,Z3973,Z1212,Z1212⟩,Z1809,Z2404⟩,⟨⟨(R u70 Z674 70),Z3545,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1392,Z4040,Z1392,Z1392⟩,(R u7 Z1962 7),Z2613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u117 Z2785 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3784,Z902,Z902⟩,⟨Z1534,Z4128,Z1534,Z1534⟩,(R Z2218 u105 105)⟩,⟨⟨(R u65 Z405 65),(R u123 Z3086 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z3920,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,Z2334⟩,⟨⟨Z565,Z3352,Z565,Z565⟩,⟨Z1283,Z3989,Z1283,Z1283⟩,Z1838,Z2462⟩,⟨⟨(R u71 Z717 71),Z3581,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1413,Z4057,Z1413,Z1413⟩,(R u71 Z2000 71),Z2651⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2823,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z948,Z3837,Z948,Z948⟩,⟨Z1563,(R Z4146 u127 127),Z1563,Z1563⟩,Z2238⟩,⟨⟨Z454,(R Z3183 u58 58),Z454,Z454⟩,⟨(R u7 Z1122 7),(R Z3938 u127 127),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1742,Z2359⟩,⟨⟨Z599,Z3413,Z599,Z599⟩,⟨Z1330,Z4007,Z1330,Z1330⟩,Z1879,(R u57 Z2490 57)⟩,⟨⟨Z768,Z3633,Z768,Z768⟩,⟨Z1450,Z4075,Z1450,Z1450⟩,Z2054,Z2667⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2886,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z3875,Z988,Z988⟩,Z1616,Z2260⟩,⟨⟨Z484,(R u64 Z3269 64),Z484,Z484⟩,⟨Z1158,Z3955,Z1158,Z1158⟩,Z1775,Z2379⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1376,Z4023,Z1376,Z1376⟩,(R u6 Z1921 6),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z806 1),Z3690,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1485,Z4092,Z1485,Z1485⟩,Z2121,Z2689⟩⟩⟩,⟨⟨⟨⟨Z35,Z2764,Z35,Z35⟩,⟨Z878,Z3749,Z878,Z878⟩,⟨Z1517,Z4114,Z1517,Z1517⟩,Z2170⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1045 117),Z3908,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1659 1),Z2304⟩,⟨⟨Z535,Z3321,Z535,Z535⟩,⟨(R u57 Z1226 57),(R Z3977 u127 127),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1821,Z2412⟩,⟨⟨Z682,Z3563,Z682,Z682⟩,⟨Z1400,Z4045,Z1400,Z1400⟩,(R u7 Z1973 7),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2790,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3791,Z913,Z913⟩,⟨Z1540,Z4132,Z1540,Z1540⟩,Z2226⟩,⟨⟨Z425,(R (R Z3104 u122 122) u128 128),Z425,Z425⟩,⟨(R u70 Z1095 70),Z3924,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1716,Z2339⟩,⟨⟨Z570,Z3373,Z570,Z570⟩,⟨(R Z1294 u58 58),Z3993,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1844,Z2468⟩,⟨⟨(R u71 Z726 71),Z3593,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1417,(R Z4062 u127 127),Z1417,Z1417⟩,Z2005,Z2655⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u117 Z2833 117),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3854,Z953,Z953⟩,⟨Z1572,Z4151,Z1572,Z1572⟩,Z2242⟩,⟨⟨Z463,(R (R (R Z3207 u122 122) u125 125) u128 128),Z463,Z463⟩,⟨(R u7 Z1129 7),Z3943,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,Z2363⟩,⟨⟨Z610,Z3424,Z610,Z610⟩,⟨(R Z1344 u59 59),Z4011,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u117 Z1884 117),(R u57 Z2503 57)⟩,⟨⟨Z777,Z3645,Z777,Z777⟩,⟨Z1454,Z4079,Z1454,Z1454⟩,(R u57 Z2067 57),Z2677⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2892,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3880,Z998,Z998⟩,Z1624,Z2264⟩,⟨⟨Z496,(R u64 Z3273 64),Z496,Z496⟩,⟨Z1181,Z3959,Z1181,Z1181⟩,Z1783,Z2383⟩,⟨⟨(R u6 Z647 6),Z3495,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1380,Z4028,Z1380,Z1380⟩,(R u70 Z1935 70),Z2583⟩,⟨⟨(R u65 Z830 65),Z3708,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1490,Z4096,Z1490,Z1490⟩,Z2130,Z2693⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2699,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3716,Z854,Z854⟩,⟨Z1499,Z4102,Z1499,Z1499⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 Z310 71),Z2904,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3885,Z1003,Z1003⟩,(R Z1635 u128 128),Z2269⟩,⟨⟨Z506,(R u64 Z3278 64),Z506,Z506⟩,⟨Z1196,Z3964,Z1196,Z1196⟩,Z1796,Z2393⟩,⟨⟨Z656,Z3514,Z656,Z656⟩,⟨Z1385,Z4033,Z1385,Z1385⟩,(R u70 Z1946 70),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2776 u53 53),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3763,Z889,Z889⟩,⟨Z1523,Z4120,Z1523,Z1523⟩,(R Z2191 u59 59)⟩,⟨⟨(R u1 Z373 1),(R u123 (R u121 Z3029 121) 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3913,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z551,Z3331,Z551,Z551⟩,⟨(R u57 Z1235 57),Z3982,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1826,(R Z2432 u127 127)⟩,⟨⟨(R u7 Z695 7),Z3570,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1406,Z4050,Z1406,Z1406⟩,Z1979,Z2639⟩⟩,⟨⟨⟨Z163,Z2796,Z163,Z163⟩,⟨Z928,Z3820,Z928,Z928⟩,⟨Z1549,Z4138,Z1549,Z1549⟩,Z2231⟩,⟨⟨Z437,(R u57 Z3118 57),Z437,Z437⟩,⟨(R u70 Z1103 70),Z3931,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,Z2348⟩,⟨⟨Z578,Z3382,Z578,Z578⟩,⟨(R (R Z1317 u89 89) u122 122),Z3998,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1850,Z2479⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,⟨Z1422,Z4067,Z1422,Z1422⟩,Z2038,Z2660⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u117 Z2844 117),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z974,Z3862,Z974,Z974⟩,⟨Z1587,(R Z4157 u127 127),Z1587,Z1587⟩,Z2253⟩,⟨⟨Z472,(R u64 Z3220 64),Z472,Z472⟩,⟨(R u71 Z1146 71),Z3948,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,Z2369⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨(R u123 Z1355 123),Z4016,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u117 Z1895 117),Z2551⟩,⟨⟨Z787,Z3658,Z787,Z787⟩,⟨(R (R Z1476 u89 89) u125 125),Z4084,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2078 57),Z2682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2742 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3722,Z863,Z863⟩,⟨Z1509,Z4106,Z1509,Z1509⟩,Z2161⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2909 u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3901,Z1032,Z1032⟩,(R Z1639 u128 128),Z2276⟩,⟨⟨Z521,(R u64 Z3282 64),Z521,Z521⟩,⟨Z1204,Z3968,Z1204,Z1204⟩,Z1801,Z2398⟩,⟨⟨(R u70 Z668 70),Z3521,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,Z4037,Z1389,Z1389⟩,(R u70 Z1951 70),Z2604⟩⟩,⟨⟨⟨Z88,(R u117 Z2782 117),Z88,Z88⟩,⟨Z896,Z3780,Z896,Z896⟩,⟨Z1531,Z4124,Z1531,Z1531⟩,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z386 1),(R (R u123 Z3050 123) u127 127),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z3917,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1699,Z2329⟩,⟨⟨Z557,Z3339,Z557,Z557⟩,⟨Z1272,Z3986,Z1272,Z1272⟩,Z1835,Z2437⟩,⟨⟨(R u7 Z704 7),Z3577,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1410,Z4054,Z1410,Z1410⟩,(R u71 Z1994 71),Z2648⟩⟩,⟨⟨⟨Z189,Z2811,Z189,Z189⟩,⟨Z937,Z3830,Z937,Z937⟩,⟨Z1558,Z4143,Z1558,Z1558⟩,Z2235⟩,⟨⟨Z450,(R u64 Z3173 64),Z450,Z450⟩,⟨(R u7 Z1116 7),Z3935,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1733,Z2356⟩,⟨⟨Z586,Z3388,Z586,Z586⟩,⟨(R Z1321 u122 122),Z4002,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1863,(R Z2485 u128 128)⟩,⟨⟨Z760,Z3627,Z760,Z760⟩,⟨Z1426,Z4071,Z1426,Z1426⟩,Z2048,Z2664⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2862,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3868,Z978,Z978⟩,⟨Z1608,Z4165,Z1608,Z1608⟩,Z2257⟩,⟨⟨Z478,(R u64 Z3266 64),Z478,Z478⟩,⟨(R u71 Z1153 71),Z3952,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,Z2376⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 Z1368 123),Z4020,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u6 Z1915 6),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3670,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4089 u127 127),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2117,Z2686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u117 (R Z2751 u113 113) 117) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3737,Z873,Z873⟩,⟨Z1513,Z4111,Z1513,Z1513⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2924 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1039 117),Z3905,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u1 Z1649 1),Z2299⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨(R u57 Z1220 57),Z3974,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1814,Z2406⟩,⟨⟨(R u70 Z676 70),Z3546,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1393,Z4041,Z1393,Z1393⟩,(R u7 Z1965 7),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2786 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z3786,Z903,Z903⟩,⟨Z1535,Z4129,Z1535,Z1535⟩,Z2223⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 Z3087 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z3921,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1707,Z2335⟩,⟨⟨Z566,Z3353,Z566,Z566⟩,⟨(R Z1291 u58 58),Z3990,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1839,Z2463⟩,⟨⟨(R u71 Z720 71),Z3582,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1414,Z4059,Z1414,Z1414⟩,(R u71 Z2002 71),Z2652⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2824,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z949,Z3839,Z949,Z949⟩,⟨Z1565,Z4147,Z1565,Z1565⟩,Z2239⟩,⟨⟨Z457,Z3204,Z457,Z457⟩,⟨(R u7 Z1124 7),Z3940,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1743,Z2360⟩,⟨⟨(R Z601 u5 5),Z3415,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1334,Z4008,Z1334,Z1334⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨Z771,Z3641,Z771,Z771⟩,⟨Z1451,(R Z4076 u127 127),Z1451,Z1451⟩,Z2059,Z2674⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2888,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z3876,Z990,Z990⟩,Z1618,Z2261⟩,⟨⟨Z490,(R u64 Z3270 64),Z490,Z490⟩,⟨Z1163,Z3956,Z1163,Z1163⟩,Z1777,Z2380⟩,⟨⟨(R u6 Z641 6),Z3471,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1377,Z4024,Z1377,Z1377⟩,(R u6 Z1923 6),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z811 1),Z3691,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1486,Z4093,Z1486,Z1486⟩,Z2122,Z2690⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2765,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3754,Z880,Z880⟩,⟨Z1518,Z4115,Z1518,Z1518⟩,Z2179⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1048 117),Z3909,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1661,Z2306⟩,⟨⟨Z536,Z3323,Z536,Z536⟩,⟨(R u57 Z1229 57),(R Z3978 u127 127),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1822,Z2413⟩,⟨⟨Z686,Z3564,Z686,Z686⟩,⟨Z1402,Z4046,Z1402,Z1402⟩,(R u7 Z1974 7),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2791,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3792,Z916,Z916⟩,⟨Z1541,Z4133,Z1541,Z1541⟩,Z2227⟩,⟨⟨Z427,(R u57 Z3106 57),Z427,Z427⟩,⟨(R u70 Z1097 70),Z3925,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,Z2340⟩,⟨⟨Z574,Z3375,Z574,Z574⟩,⟨(R Z1295 u58 58),Z3994,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1846,Z2470⟩,⟨⟨(R u71 Z727 71),Z3596,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1418,Z4063,Z1418,Z1418⟩,Z2011,Z2656⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u117 Z2835 117),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z959,Z3858,Z959,Z959⟩,⟨(R Z1582 u127 127),(R Z4152 u127 127),(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2243⟩,⟨⟨Z466,(R (R Z3208 u125 125) u128 128),Z466,Z466⟩,⟨(R u7 Z1130 7),Z3944,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1748,Z2365⟩,⟨⟨Z612,Z3425,Z612,Z612⟩,⟨(R Z1345 u59 59),Z4012,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u117 Z1886 117),Z2541⟩,⟨⟨Z778,Z3651,Z778,Z778⟩,⟨Z1456,Z4080,Z1456,Z1456⟩,(R u57 Z2070 57),Z2678⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2895,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3881,Z999,Z999⟩,Z1625,Z2265⟩,⟨⟨Z500,(R u64 Z3274 64),Z500,Z500⟩,⟨Z1187,Z3960,Z1187,Z1187⟩,Z1784,Z2385⟩,⟨⟨(R u6 Z648 6),Z3501,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1381,Z4029,Z1381,Z1381⟩,(R u70 Z1938 70),Z2586⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3710,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1491,Z4098,Z1491,Z1491⟩,Z2132,Z2694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
