import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 110016824881924623227781164) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 3424553) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697964) (lf 116560312827956) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6376054807)) (node (node (lf 1433759) (lf 141303419363565) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 3440993) (lf 102815948431523) (lf 102815948431523)) (node (lf 9445602264933595480224) (lf 125358553464916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 120960977551514)) (node (node (lf 18143619768341) (lf 1711438235534327868) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 14362001413) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527527676485877828) (lf 141302345490653)) (node (node (lf 14832607389) (lf 141303956250849) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297257) (lf 12483436602) (lf 136901614297257) (lf 136901614297257)) (lf 8707854109071898132676) (lf 66528037642281))) (node (node (node (lf 303109) (lf 9298240007368016167084) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 3359031) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705567) (lf 14631223350) (lf 69823216705567) (lf 69823216705567)) (lf 53332287348809)) (node (node (lf 1812127763) (lf 8892402629997261095088) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 3539307) (lf 3288703013) (lf 3288703013)) (node (lf 55531042021443) (lf 15034171488) (lf 55531042021443) (lf 55531042021443)) (lf 121510733455565)) (node (node (lf 119309428007061) (lf 8523735103) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674337476628) (lf 17046741118) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 128107668906181) (lf 9445746397715736690848)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 15436226662) (lf 1531963) (lf 1531963)) (lf 16040714443) (lf 136904835899593))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324271) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89462576903014139050622984) (lf 3547567) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200551833775) (lf 126456320278586) (lf 140200551833775) (lf 140200551833775)) (lf 119311441764553)) (node (node (lf 86321931657363) (lf 991335) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 3506553) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377247941) (lf 128658162139236) (lf 125908377247941) (lf 125908377247941)) (lf 69825498701903)) (node (node (lf 120407194837147) (lf 70927023841345) (lf 120407194837147) (lf 120407194837147)) (node (lf 101167352037526) (lf 13422878792) (lf 101167352037526) (lf 101167352037526)) (lf 129206509478091) (lf 15906676933)) (node (node (lf 106113677910169) (lf 3211535) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 109961363914776) (lf 35738222026805) (lf 35738222026805)) (lf 114912858317001) (lf 1630363545496281162))) (node (node (node (lf 1679493) (lf 140203773452463) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 3539279) (lf 128105521160357) (lf 128105521160357)) (node (lf 96718788228421268019740704) (lf 138551351017536) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 136904298930329)) (node (node (lf 84022336846697872777953286) (lf 17249018073) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 1089543) (lf 16040452267) (lf 16040452267)) (node (lf 118211393167559) (lf 139654083887216) (lf 118211393167559) (lf 118211393167559)) (lf 140202699579599)) (node (node (lf 6241361947) (lf 70926084087873) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 16107233392) (lf 31339638497305) (lf 31339638497305)) (lf 5436448837) (lf 66527500755045)) (node (node (lf 11476983971) (lf 3490073) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187757) (lf 109962437656616) (lf 106115557187757) (lf 106115557187757)) (lf 51132995510293) (lf 62129722712141)))) (node (node (node (node (lf 1335429) (lf 132507057873069) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 3195179) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808193998979228) (lf 125356405981236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 119311441649815)) (node (node (lf 1187857) (lf 132507192074417) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 3375461) (lf 129204361715875) (lf 129204361715875)) (node (lf 4765294659) (lf 136353669906516) (lf 4765294659) (lf 4765294659)) (lf 68725987057749)) (node (node (lf 84628054252196339615170568) (lf 17249050861) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607919) (lf 15033475168) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485861384) (lf 123710025113761)) (node (node (lf 2214846487) (lf 9482770506747171700960) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184565) (lf 13422960712) (lf 136902151184565) (lf 136902151184565)) (lf 6376005711) (lf 136904835916005))) (node (node (node (lf 1351813) (lf 1957999) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 3277113) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691405471) (lf 128655075131446) (lf 106115691405471) (lf 106115691405471)) (lf 66526426882073)) (node (node (lf 10403111059) (lf 2072825) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 3375473) (lf 7315234853) (lf 7315234853)) (node (lf 55531042086981) (lf 16107913328) (lf 55531042086981) (lf 55531042086981)) (lf 139103053766813)) (node (node (lf 6789122479188201341064) (lf 141304358887615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685090997) (lf 10200743943) (lf 12685090997) (lf 12685090997)) (lf 128107132035209) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3547567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371881811994) (lf 16107315312) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8781650092566125297862) (lf 136905372803241))) (node (node (node (lf 6198790635083801870468) (lf 132507192090799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 3162439) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9371810785588751548574) (lf 138550948364346) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 136904298930391)) (node (node (lf 117110136283283) (lf 1040471) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 3375485) (lf 4228259887) (lf 4228259887)) (node (lf 8412670172895966150788) (lf 139653278580836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140202833862875)) (node (node (lf 102815008776339) (lf 70927023743073) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558581) (lf 14362402902) (lf 35737953558581) (lf 35737953558581)) (lf 120410416439491) (lf 13208364209916567142438)) (node (node (lf 123705863938201) (lf 3326223) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504349) (lf 123155503644696) (lf 33539064504349) (lf 33539064504349)) (lf 123709085556937) (lf 1630363545428901930))) (node (node (node (lf 918828892453732484) (lf 9372026984762365821102) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 3375445) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744829) (lf 14631370824) (lf 141300197744829) (lf 141300197744829)) (lf 9150593986187843240088)) (node (node (lf 100615985504407) (lf 16711884985) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 1187973) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 4093878293) (lf 141304359002305) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023593) (lf 16912539772) (lf 66524816023593) (lf 66524816023593)) (lf 7315497029) (lf 62129454243913)) (node (node (lf 55528088969251) (lf 3244315) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665309) (lf 123156577386536) (lf 103916399665309) (lf 103916399665309)) (lf 1531274456545656852) (lf 59930565189677)))) (node (node (node (node (lf 1597575) (lf 139104127639757) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 3211569) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356244511) (lf 136351522422836) (lf 35738356244511) (lf 35738356244511)) (lf 118761685827734)) (node (node (lf 663569) (lf 132507057856689) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 3506533) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 13624713411) (lf 123159664394326) (lf 13624713411) (lf 13624713411)) (lf 68725718556749)) (node (node (lf 119307280507029) (lf 141304224522429) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607913) (lf 15436128358) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 141302345474209)) (node (node (lf 6375596059) (lf 9482770504547611443392) (lf 6375596059) (lf 6375596059)) (node (lf 106115288604825) (lf 14362484822) (lf 106115288604825) (lf 106115288604825)) (lf 7449862223) (lf 132506789404873))) (node (node (node (lf 319495) (lf 62129856929839) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 3522875) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200686117047) (lf 139650191573046) (lf 140200686117047) (lf 140200686117047)) (lf 66526426865737)) (node (node (lf 46730922074131) (lf 2072805) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 3482023) (lf 12684992683) (lf 12684992683)) (node (lf 112713432342723) (lf 125359358771296) (lf 112713432342723) (lf 112713432342723)) (lf 139103322218653)) (node (node (lf 7969822190145161576584) (lf 140754603065534) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1499191) (lf 12080021511) (lf 1499191) (lf 1499191)) (lf 8560262138234951729288) (lf 1603340847750348836)) (node (node (lf 53330676293663) (lf 3227913) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399583387) (lf 16912621692) (lf 103916399583387) (lf 103916399583387)) (lf 53331750395977) (lf 9150666052579048063144))) (node (node (node (lf 368657) (lf 140203907735759) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 3408201) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (lf 136903762043033)) (node (node (lf 6641530511650192507012) (lf 712759) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 3473789) (lf 4228243495) (lf 4228243495)) (node (lf 47834058006599) (lf 138553901154406) (lf 47834058006599) (lf 47834058006599)) (lf 123710025162911)) (node (node (lf 837756402579759250) (lf 70926889590881) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558569) (lf 15033491552) (lf 35737953558569) (lf 35737953558569)) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 8264866511433774596240) (lf 3277077) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738221977645) (lf 131951596797976) (lf 35738221977645) (lf 35738221977645)) (lf 8265082710607389065360) (lf 130857723322570))) (node (node (node (lf 385055) (lf 62129856913489) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 3490133) (lf 1400875) (lf 1400875)) (node (lf 141300197744801) (lf 128656283091016) (lf 141300197744801) (lf 141300197744801)) (lf 122610379350219)) (node (node (lf 118208171532435) (lf 136904835801273) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416605737) (lf 12080685108) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 53332689952801)) (node (node (lf 10537361557) (lf 141304358904033) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719541) (lf 10201735192) (lf 106115288719541) (lf 106115288719541)) (lf 14832738507) (lf 57731273269289)) (node (node (lf 55528894308389) (lf 3227941) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138605) (lf 131952670539816) (lf 106115557138605) (lf 106115557138605)) (lf 14564368581) (lf 62129722662989)))) (node (node (node (node (lf 873787397950718084) (lf 132507057823917) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952419553286) (lf 3424565) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823350956079) (lf 105565330604086) (lf 69823350956079) (lf 69823350956079)) (lf 53332287348821)) (node (node (lf 1712273) (lf 141303419314353) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 3391851) (lf 1417261) (lf 1417261)) (node (lf 46734143692867) (lf 131955757547606) (lf 46734143692867) (lf 46734143692867)) (lf 123709890978005)) (node (node (lf 88520954912905) (lf 1153060608667254972) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497287824) (lf 16643981317) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502125705) (lf 9445746397716005191888)) (node (node (lf 12819112095) (lf 3195139) (lf 12819112095) (lf 12819112095)) (node (lf 7084382990303170461848) (lf 15033573472) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14966989007) (lf 128108608430249))) (node (node (node (lf 1368199) (lf 69826572574799) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 3440961) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 117660227125306) (lf 105015911309471) (lf 105015911309471)) (lf 53332287234073)) (node (node (lf 46732801155093) (lf 1876149) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 3408249) (lf 15906250925) (lf 15906250925)) (node (lf 125907840311491) (lf 136354475212896) (lf 125907840311491) (lf 125907840311491)) (lf 1826911)) (node (node (lf 32437539397651) (lf 2105473) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107859607) (lf 12483354682) (lf 101717107859607) (lf 101717107859607)) (lf 1486230763086635074) (lf 130307766132901)) (node (node (lf 53330676293657) (lf 3260685) (lf 53330676293657) (lf 53330676293657)) (node (lf 855787295844155546) (lf 98966247473176) (lf 855787295844155546) (lf 855787295844155546)) (lf 101553310987325458780586000) (lf 9150666052578913616040))) (node (node (node (lf 1417361) (lf 131407411994799) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 3162443) (lf 128105521160359) (lf 128105521160359)) (node (lf 96716463925156082222497824) (lf 126456722931776) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 119311307448473)) (node (node (lf 7822230220957885309060) (lf 8658034745) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 3383707) (lf 12819243183) (lf 12819243183)) (node (lf 98531217821735768159698950) (lf 138554169589866) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140202699612375)) (node (node (lf 1286173) (lf 70926889394241) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 15436144742) (lf 66524279136281) (lf 66524279136281)) (lf 5436448843) (lf 1071984270166769830)) (node (node (lf 2617548835) (lf 3375385) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311901) (lf 98967321215016) (lf 68723839311901) (lf 68723839311901)) (lf 8855446076609772716176) (lf 130857655943338))) (node (node (node (lf 1695889) (lf 111225344864161882050265136) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 3490135) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115557105825) (lf 139651399532616) (lf 106115557105825) (lf 106115557105825)) (lf 122060556427466)) (node (node (lf 7895918115861830975622) (lf 70926889492541) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91880723694654925561987088) (lf 12885991488) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 48933703852101) (lf 106390194929471084095537184)) (node (node (lf 12684894365) (lf 141304224751809) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719529) (lf 12080783412) (lf 106115288719529) (lf 106115288719529)) (lf 15906513101) (lf 66527500738633)) (node (node (lf 88255274414894044026257412) (lf 3211559) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 100067638165556) (lf 139101174472861) (lf 139101174472861)) (lf 14832803989) (lf 68726792429645))))) (node (node (node (node (node (lf 548899) (lf 132507057873125) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 3457321) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697948) (lf 117659824472116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 12617996333166656798742)) (node (node (lf 1695903) (lf 132507192107217) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 3473761) (lf 129204227498147) (lf 129204227498147)) (node (lf 9445602264933327044768) (lf 126458065109076) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 122060489179290)) (node (node (lf 48930482233365) (lf 14020102025498287898684) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030849709) (lf 14362386518) (lf 132503030849709) (lf 132503030849709)) (lf 99135754491495030974873608) (lf 123710025212065)) (node (node (lf 8117414157133615939732) (lf 141303956250817) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297241) (lf 12885426193) (lf 136901614297241) (lf 136901614297241)) (lf 1695823) (lf 62129453998121))) (node (node (node (lf 565253) (lf 8855504637150434525356) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 3408183) (lf 100617059377319) (lf 100617059377319)) (node (lf 96114251522628260181950494) (lf 123157516910646) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 66526963769431)) (node (node (lf 1234000593027235859) (lf 9445818464107209818288) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4094042157) (lf 3309933) (lf 4094042157) (lf 4094042157)) (node (lf 46734412161093) (lf 15302606948) (lf 46734412161093) (lf 46734412161093)) (lf 139103053766869)) (node (node (lf 101715631349897) (lf 8523604031) (lf 101715631349897) (lf 101715631349897)) (node (lf 1387139475112755220) (lf 1187847) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 128106595131529) (lf 9445746396616225063072)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (node (lf 34638710399019) (lf 15704342545) (lf 34638710399019) (lf 34638710399019)) (lf 14966972615) (lf 136904835899561))) (node (node (node (lf 79791760533807327459983364) (lf 132507192090855) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582308) (lf 3490115) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551833759) (lf 128655343566906) (lf 140200551833759) (lf 140200551833759)) (lf 136903762043093)) (node (node (lf 99516071190675) (lf 991319) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 3539321) (lf 1433647) (lf 1433647)) (node (lf 7822338331541218279556) (lf 131956697071716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69825498701855)) (node (node (lf 102814874558611) (lf 70927023808625) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 14227767303) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410282221763) (lf 15369543845)) (node (node (lf 123705863954585) (lf 3244303) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026781) (lf 116558433779736) (lf 35738222026781) (lf 35738222026781)) (lf 123709085573321) (lf 1630363545496281130))) (node (node (node (lf 1417373) (lf 9372026984762366017742) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 3178833) (lf 128105521225897) (lf 128105521225897)) (node (lf 96718788228420168508112928) (lf 139650862661696) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 136903761928345)) (node (node (lf 84023517546408279781031942) (lf 17249018041) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226791) (lf 1106053) (lf 12819226791) (lf 12819226791)) (node (lf 127007486189767) (lf 138555109113976) (lf 127007486189767) (lf 127007486189767)) (lf 140202699579551)) (node (node (lf 2214830101) (lf 141304359002361) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 16643981319) (lf 66524279119913) (lf 66524279119913)) (lf 6241787981) (lf 57731273498697)) (node (node (lf 93469629776035) (lf 3522841) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557187741) (lf 116559507521576) (lf 106115557187741) (lf 106115557187741)) (lf 1531274456747122756) (lf 62129722712109)))) (node (node (node (node (lf 1597573) (lf 139104127639781) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 3260715) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 126455917625396) (lf 1564735) (lf 1564735)) (lf 122609976533143)) (node (node (lf 139273) (lf 141303419363537) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 3391845) (lf 129205167055019) (lf 129205167055019)) (node (lf 5033730115) (lf 138552693194836) (lf 5033730115) (lf 5033730115)) (lf 53332555767837)) (node (node (lf 84628054252200188107210760) (lf 17249050845) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751766697) (lf 15301640197) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 123709890961617)) (node (node (lf 4228128799) (lf 9482770506747171700928) (lf 4228128799) (lf 4228128799)) (node (lf 101716973658265) (lf 14227767313) (lf 101716973658265) (lf 101716973658265)) (lf 7449747535) (lf 128108608659657))) (node (node (node (lf 1613957) (lf 62129856929895) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 3359035) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200686117051) (lf 131953610063926) (lf 140200686117051) (lf 140200686117051)) (lf 53332287332425)) (node (node (lf 84672462880915) (lf 2040037) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 3408241) (lf 7315365933) (lf 7315365933)) (node (lf 97926090784102505085681668) (lf 16644784248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 123709890928845)) (node (node (lf 7969714099905612644488) (lf 141304358756543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416622757) (lf 10201653272) (lf 12416622757) (lf 12416622757)) (lf 8560262142083443769540) (lf 1603340847951945796)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (node (lf 1414163272302936090) (lf 16643981329) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1712209) (lf 132506789159081))) (node (node (node (lf 7379382255801213173892) (lf 140203907735783) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 3211591) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9371810785588751483038) (lf 139650460008506) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709622509721)) (node (node (lf 99516339658901) (lf 1040439) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 3391869) (lf 7449485359) (lf 7449485359)) (node (lf 8412670172896167501956) (lf 128658296356966) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 123710025195679)) (node (node (lf 120407194820755) (lf 70927023743041) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813353) (lf 1785863) (lf 31339772813353) (lf 31339772813353)) (lf 129206509461699) (lf 131407277777095)) (node (node (lf 123708011454621) (lf 3391763) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860085) (lf 125354526933016) (lf 68723570860085) (lf 68723570860085)) (lf 132505178579145) (lf 131407546245323))) (node (node (node (lf 253969) (lf 9372026984762097385646) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 3391829) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691389105) (lf 123158724870216) (lf 106115691389105) (lf 106115691389105)) (lf 9150562459341049888920)) (node (node (lf 118208171548823) (lf 141303956185305) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 10201636888) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 9371950412022486253726)) (node (node (lf 6241361941) (lf 141304358969585) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023577) (lf 17046683655) (lf 66524816023577) (lf 66524816023577)) (lf 7315628109) (lf 62129454243881)) (node (node (lf 55528894275619) (lf 3277083) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021045) (lf 125355600674856) (lf 139100906021045) (lf 139100906021045)) (lf 12544200349672429617172) (lf 68726792478797)))) (node (node (node (node (lf 1335443) (lf 139104127639725) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 3309873) (lf 1368103) (lf 1368103)) (node (lf 69823350956091) (lf 138550545711156) (lf 69823350956091) (lf 69823350956091)) (lf 999917878962077846)) (node (node (lf 1187977) (lf 141303419347153) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 3539301) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13624729795) (lf 125358687682646) (lf 13624729795) (lf 13624729795)) (lf 68725718556701)) (node (node (lf 101715631349911) (lf 16980484317) (lf 101715631349911) (lf 101715631349911)) (node (lf 7084346957107568115856) (lf 15704342533) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119311039013063) (lf 123709622460577)) (node (node (lf 6375858207) (lf 9482761497348356702400) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184553) (lf 1785873) (lf 136902151184553) (lf 136902151184553)) (lf 100949364644900102929465414) (lf 132506789404841))) (node (node (node (lf 581639) (lf 69826572574823) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 3244351) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117039) (lf 105565599039546) (lf 140200686117039) (lf 140200686117039)) (lf 48933972287513)) (node (node (lf 46732801122323) (lf 2072789) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 3539313) (lf 15906218155) (lf 15906218155)) (node (lf 117111478853827) (lf 126458870415456) (lf 117111478853827) (lf 117111478853827)) (lf 8265136760400524181660)) (node (node (lf 7969822190145161560200) (lf 140754602934462) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835849238) (lf 12080701492) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560262142083443769480) (lf 13134568226422339960868)) (node (node (lf 35736342732825) (lf 3178765) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911211163) (lf 17046683665) (lf 105015911211163) (lf 105015911211163)) (lf 62127843418185) (lf 8855486620552901755048))) (node (node (node (lf 630801) (lf 140203907735727) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 3424585) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356228145) (lf 14631305280) (lf 35738356228145) (lf 35738356228145)) (lf 123709622493385)) (node (node (lf 7822122132367603810436) (lf 2039929) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 3506557) (lf 7449600047) (lf 7449600047)) (node (lf 56630687899719) (lf 139653412798566) (lf 56630687899719) (lf 56630687899719)) (lf 140202833862863)) (node (node (lf 981871590655615122) (lf 70926889590849) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558553) (lf 15301640199) (lf 35737953558553) (lf 35737953558553)) (lf 1053955576194228418) (lf 130857454854342)) (node (node (lf 8265006124671624773776) (lf 3162391) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977629) (lf 136349643374616) (lf 35738221977629) (lf 35738221977629)) (lf 8855378520966094717072) (lf 130857723322538))) (node (node (node (lf 9961593105864873607174) (lf 62129722499121) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 3539285) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115557171377) (lf 131954818023496) (lf 106115557171377) (lf 106115557171377)) (lf 122610379350171)) (node (node (lf 118209782145171) (lf 1153058409375531192) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 12214255621) (lf 62125695672361) (lf 62125695672361)) (lf 8486466154191170060422) (lf 53332555735073)) (node (node (lf 12684861595) (lf 141304358904001) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974313) (lf 11274616849) (lf 101717107974313) (lf 101717107974313)) (lf 15906480331) (lf 66528037642341)) (node (node (lf 55528894341157) (lf 3309861) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138589) (lf 136350717116456) (lf 106115557138589) (lf 106115557138589)) (lf 14564368533) (lf 62129722662957)))) (node (node (node (node (lf 1089541) (lf 139104396091597) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 3473717) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956063) (lf 109963377180726) (lf 69823350956063) (lf 69823350956063)) (lf 48934106603593)) (node (node (lf 1204243) (lf 132506789224625) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 3441003) (lf 3288703019) (lf 3288703019)) (node (lf 55530236715075) (lf 136353804124246) (lf 55530236715075) (lf 55530236715075)) (lf 123709890977997)) (node (node (lf 119307817394325) (lf 2089087) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 16644087928) (lf 1482805) (lf 1482805)) (lf 128106595147913) (lf 8302034753247350751392)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (node (lf 9150449853405433594024) (lf 15301640209) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040730831) (lf 136905372803301))) (node (node (node (lf 1630343) (lf 69826572574767) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 3473729) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866551) (lf 14631256122) (lf 140200551866551) (lf 140200551866551)) (lf 66526963769369)) (node (node (lf 46732801187861) (lf 1745077) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 3424633) (lf 12684992677) (lf 12684992677)) (node (lf 125908377182403) (lf 138553498501216) (lf 125908377182403) (lf 125908377182403)) (lf 53332690001999)) (node (node (lf 1270031589472165906) (lf 70927023841401) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 105015642742935) (lf 12885426183) (lf 105015642742935) (lf 105015642742935)) (lf 1486246156249423938) (lf 15638241477)) (node (node (lf 87045020344130017658339344) (lf 3293453) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103366643761306) (lf 100065759117336) (lf 103366643761306) (lf 103366643761306)) (lf 101553901283135817486237712) (lf 1925227))) (node (node (node (lf 1679505) (lf 140203773485263) (lf 1679505) (lf 1679505)) (node (lf 128104447402121) (lf 3195211) (lf 128104447402121) (lf 128104447402121)) (node (lf 96718788228421268288241712) (lf 128655746220096) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 136903762026649)) (node (node (lf 1237015) (lf 8120901689) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 3408255) (lf 16040468655) (lf 16040468655)) (node (lf 113812943986883) (lf 139653681234026) (lf 113812943986883) (lf 113812943986883)) (lf 122610245099679)) (node (node (lf 2214830107) (lf 70926621089889) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 15704342535) (lf 35737953542185) (lf 35737953542185)) (lf 5167996997) (lf 130857387475110)) (node (node (lf 2885984291) (lf 3408153) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810925) (lf 100066832859176) (lf 68723570810925) (lf 68723570810925)) (lf 1744981) (lf 1941613))) (node (node (node (lf 1302663) (lf 111225898279995991998988336) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 3277149) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 7121298999747529801888) (lf 117661971955796) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 999920078253801626)) (node (node (lf 7896026205551489900678) (lf 68726792364093) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494582086001678942224) (lf 13422862408) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120437257) (lf 106390194929471084095471648)) (node (node (lf 14832378013) (lf 141304224686305) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719513) (lf 12214255633) (lf 106115288719513) (lf 106115288719513)) (lf 14832738501) (lf 66527500738601)) (node (node (lf 95119098552483) (lf 3227943) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 102266661453876) (lf 139100905971885) (lf 139100905971885)) (lf 14295802005) (lf 68726792429613))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104396091627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 3522857) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401632412) (lf 14631206964) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122610110881991)) (node (node (lf 1695919) (lf 141303419363561) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 3490145) (lf 129205167038635) (lf 129205167038635)) (node (lf 9445602263833815416992) (lf 128657088397396) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1810525)) (node (node (lf 48930482233353) (lf 1711436585126035516) (lf 48930482233353) (lf 48930482233353)) (node (lf 106114751783081) (lf 1785861) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527523827993837576) (lf 123710025179345)) (node (node (lf 1302559) (lf 141303956119745) (lf 1302559) (lf 1302559)) (node (lf 106115288703145) (lf 12886089792) (lf 106115288703145) (lf 106115288703145)) (lf 5436465227) (lf 66527500509225))) (node (node (node (lf 1122437) (lf 9298226494919463764140) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 3424567) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115691405495) (lf 125356540198966) (lf 106115691405495) (lf 106115691405495)) (lf 53332287348761)) (node (node (lf 10134659219) (lf 9445818464106941382832) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 3342701) (lf 7315267629) (lf 7315267629)) (node (lf 55530505183301) (lf 15436824678) (lf 55530505183301) (lf 55530505183301)) (lf 121510733455517)) (node (node (lf 119307817394313) (lf 14093889002892771967038) (lf 119307817394313) (lf 119307817394313)) (node (lf 1387141674136010772) (lf 1105937) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 128107668971721) (lf 1876069)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455803985946) (lf 15704662122) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16040714439) (lf 128108474212521))) (node (node (node (lf 79791760605864921497911300) (lf 140203907735787) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347790445215167578120) (lf 3178821) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 7084410014100092207262) (lf 131953878499386) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 119311441764505)) (node (node (lf 117108257235091) (lf 991287) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 3187075) (lf 3288719403) (lf 3288719403)) (node (lf 8412634141899923931268) (lf 136354743648356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123710025195735)) (node (node (lf 120407060603027) (lf 70927023808609) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465886920854) (lf 14228185172) (lf 104465886920854) (lf 104465886920854)) (lf 129206375243971) (lf 1062977070777794724)) (node (node (lf 123708011454623) (lf 3260687) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311931) (lf 117657945423896) (lf 68723839311931) (lf 68723839311931)) (lf 132505178595529) (lf 13355938164705535279146))) (node (node (node (lf 1679517) (lf 9372026984762366017710) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 3211601) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421873) (lf 116561655005256) (lf 106115691421873) (lf 106115691421873)) (lf 9150593986187843240136)) (node (node (lf 100615582834835) (lf 16712016089) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 1187845) (lf 16040452263) (lf 16040452263)) (node (lf 127008023060679) (lf 139654620758136) (lf 127008023060679) (lf 127008023060679)) (lf 8265145767599913156766)) (node (node (lf 4093911069) (lf 141304359002353) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 16644104312) (lf 66524279119897) (lf 66524279119897)) (lf 7315529805) (lf 57731273498665)) (node (node (lf 1351717) (lf 3162395) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 117659019165736) (lf 139101174472891) (lf 139101174472891)) (lf 1531274456747122708) (lf 68726792478821)))) (node (node (node (node (lf 1204359) (lf 130307900350669) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 3309867) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356244535) (lf 128654940913716) (lf 35738356244535) (lf 35738356244535)) (lf 122060287959238)) (node (node (lf 270353) (lf 141303419363505) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 3424613) (lf 129205167022243) (lf 129205167022243)) (node (lf 1450199766641705027) (lf 139652204838996) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 68725987057741)) (node (node (lf 84628054252200188107194376) (lf 17249050813) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030833321) (lf 15301910628) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125765) (lf 141302345474265)) (node (node (lf 2080595991) (lf 9482770506747171569856) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280873) (lf 14228267092) (lf 136901614280873) (lf 136901614280873)) (lf 7449731147) (lf 128108608659625))) (node (node (node (lf 73735) (lf 69826572574827) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 3391803) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691372719) (lf 136351656640566) (lf 106115691372719) (lf 106115691372719)) (lf 66526963769429)) (node (node (lf 1220629) (lf 2040021) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 3441009) (lf 11879686315) (lf 11879686315)) (node (lf 97926681079912863791333380) (lf 16913219708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709890928797)) (node (node (lf 7969822190145161576596) (lf 140203773386943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685058213) (lf 11274616839) (lf 12685058213) (lf 12685058213)) (lf 7969930299079227113608) (lf 1603340847951945764)) (node (node (lf 35736342749209) (lf 3178761) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414164371814563866) (lf 16644186232) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 53331750412361) (lf 136904835670185))) (node (node (node (lf 7379454313395251101828) (lf 132507192058063) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 3227975) (lf 97318121824421) (lf 97318121824421)) (node (lf 9371810785588483047582) (lf 109964048269376) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136903762043081)) (node (node (lf 117108525703317) (lf 843863) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 3416479) (lf 4228243499) (lf 4228243499)) (node (lf 1630279) (lf 131956831289446) (lf 1630279) (lf 1630279)) (lf 123710025162959)) (node (node (lf 120409073901723) (lf 70927023611969) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 1785991) (lf 31339772813337) (lf 31339772813337)) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 123708011454617) (lf 3195157) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860077) (lf 126454038577176) (lf 68723570860077) (lf 68723570860077)) (lf 132506252353741) (lf 130307900137643))) (node (node (node (lf 385041) (lf 1974385) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 3424597) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744825) (lf 125357748158536) (lf 141300197744825) (lf 141300197744825)) (lf 9150593986187843141784)) (node (node (lf 118209782161559) (lf 141303956185273) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695688745) (lf 11275378728) (lf 62125695688745) (lf 62125695688745)) (lf 127008023109831) (lf 1843297)) (node (node (lf 6241624093) (lf 141304358969569) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 17046757502) (lf 66524279021593) (lf 66524279021593)) (lf 14027432139) (lf 66527500755017)) (node (node (lf 29140078370853) (lf 3211553) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 126455112319016) (lf 139100906021037) (lf 139100906021037)) (lf 121510599237829) (lf 68726792478765)))) (node (node (node (node (lf 1597587) (lf 139104396091621) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 3375413) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738356211759) (lf 139650057355316) (lf 35738356211759) (lf 35738356211759)) (lf 122060220711062)) (node (node (lf 1319057) (lf 132507057660081) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 3359079) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 111063963566275) (lf 126458199326806) (lf 111063963566275) (lf 111063963566275)) (lf 12839366271999003951132)) (node (node (lf 119307817394327) (lf 16980484285) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855234388183685070992) (lf 15704563818) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 114912455614601) (lf 141302345441441)) (node (node (lf 10805829787) (lf 3162371) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184537) (lf 1786001) (lf 136902151184537) (lf 136902151184537)) (lf 14027448523) (lf 136904835915977))) (node (node (node (lf 1122439) (lf 62129856897103) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 3350935) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200686117023) (lf 109963645616186) (lf 140200686117023) (lf 140200686117023)) (lf 66526426865689)) (node (node (lf 29139004497941) (lf 2072757) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 3252619) (lf 11879686309) (lf 11879686309)) (node (lf 125907571876035) (lf 128657893703776) (lf 125907571876035) (lf 125907571876035)) (lf 9298154428528259072156)) (node (node (lf 1269787) (lf 1153061708313116862) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 12214255623) (lf 105015777091751) (lf 105015777091751)) (lf 8560262142083443753096) (lf 15906709733)) (node (node (lf 53328528777241) (lf 3195149) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222637226) (lf 17046839422) (lf 104466222637226) (lf 104466222637226)) (lf 62128917192781) (lf 9150634525732254580904))) (node (node (node (lf 9887797121271134814212) (lf 140203773485287) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 3457353) (lf 97318121824393) (lf 97318121824393)) (node (lf 70922862567457) (lf 123158187999296) (lf 70922862567457) (lf 70922862567457)) (lf 136904298930389)) (node (node (lf 7822230218758660702340) (lf 8658034793) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702699) (lf 3539325) (lf 11879702699) (lf 11879702699)) (node (lf 98531217785703672605851654) (lf 131957099724906) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140202833862815)) (node (node (lf 981886983952629915) (lf 70926889525345) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023607) (lf 15301927012) (lf 66524816023607) (lf 66524816023607)) (lf 1053962173398221003) (lf 130857454854310)) (node (node (lf 8265006124671624741008) (lf 3211543) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723839311925) (lf 138548666662936) (lf 68723839311925) (lf 68723839311925)) (lf 8855446076609906966672) (lf 1071986469458493610))) (node (node (node (lf 1302673) (lf 111225898279995991999184976) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 3359063) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115557171361) (lf 136352864600136) (lf 106115557171361) (lf 106115557171361)) (lf 121510733373595)) (node (node (lf 118209782210711) (lf 2072701) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446957) (lf 12214902838) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489704943750) (lf 70925010214945)) (node (node (lf 14832345243) (lf 141304358772929) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974297) (lf 11275477032) (lf 101717107974297) (lf 101717107974297)) (lf 14027432133) (lf 62129454227529)) (node (node (lf 88253503491431971867082756) (lf 3326245) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472885) (lf 138549740404776) (lf 139101174472885) (lf 139101174472885)) (lf 14832804037) (lf 68727060930637)))) (node (node (node (node (lf 73733) (lf 139104396091565) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 3506485) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216705591) (lf 116560447045686) (lf 69823216705591) (lf 69823216705591)) (lf 66526426882133)) (node (node (lf 1543675923) (lf 9445818464107210014928) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 3457387) (lf 3020251173) (lf 3020251173)) (node (lf 46734412128323) (lf 138552827412566) (lf 46734412128323) (lf 46734412128323)) (lf 139103322218715)) (node (node (lf 101715094446217) (lf 8658083951) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661720085) (lf 16912523388) (lf 33538661720085) (lf 33538661720085)) (lf 128107132035269) (lf 9445746397716005191840)) (node (node (lf 10671579287) (lf 3227907) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433594008) (lf 15302008932) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 13893198023) (lf 132506789388489))) (node (node (node (lf 1122313) (lf 69826438324327) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 3506497) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866543) (lf 123157785346106) (lf 140200551866543) (lf 140200551866543)) (lf 66526426767385)) (node (node (lf 83418980732527781374738436) (lf 1135043460841767092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 3449251) (lf 15906218149) (lf 15906218149)) (node (lf 117111747322053) (lf 139653010145376) (lf 117111747322053) (lf 117111747322053)) (lf 69825498701911)) (node (node (lf 87421711769747) (lf 70927023841393) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954168998) (lf 12886007872) (lf 104465954168998) (lf 104465954168998)) (lf 113813212455107) (lf 15638241445)) (node (node (lf 87046200935750735069642768) (lf 3326221) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 104466155389082) (lf 102264782405656) (lf 104466155389082) (lf 104466155389082)) (lf 101553901350691461298487312) (lf 61030211084331))) (node (node (node (lf 1286277) (lf 140203773485231) (lf 1286277) (lf 1286277)) (node (lf 101716705222821) (lf 3293515) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268288241696) (lf 131954281152576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136904298930377)) (node (node (lf 30238247673875) (lf 13872528070709319761976) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 3441023) (lf 11745452199) (lf 11745452199)) (node (lf 118210990497987) (lf 136355548954736) (lf 118210990497987) (lf 118210990497987)) (lf 140202699612367)) (node (node (lf 1946378261) (lf 70926621089857) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 15704580202) (lf 35737953542169) (lf 35737953542169)) (lf 6241755211) (lf 1908841)) (node (node (lf 11208532131) (lf 3424537) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810909) (lf 102265856147496) (lf 68723570810909) (lf 68723570810909)) (lf 51133264076821) (lf 62129722712165))) (node (node (node (lf 1433735) (lf 111225898279995991730552880) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 3318163) (lf 102816082665643) (lf 102816082665643)) (node (lf 9445602264933595545776) (lf 14631469140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 122060556427418)) (node (node (lf 7896026205551422750854) (lf 1711438235534458972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494649641645491191824) (lf 14227767301) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 57729259970569) (lf 106390194929471083827036192)) (node (node (lf 12684861589) (lf 141304224686273) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184567) (lf 12215001142) (lf 136902151184567) (lf 136902151184567)) (lf 15906480325) (lf 57731139051561)) (node (node (lf 99517145063587) (lf 3309863) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971869) (lf 105565196386356) (lf 139100905971869) (lf 139100905971869)) (lf 990910679573102740) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 1204357) (lf 132507057873101) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 3162411) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298010295745849426076) (lf 123157382692916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122610110881943)) (node (node (lf 927837191354318982) (lf 132507192074449) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 3514795) (lf 102816082649251) (lf 102816082649251)) (node (lf 1597507) (lf 131955623329876) (lf 1597507) (lf 1597507)) (lf 53332555767885)) (node (node (lf 84628054252200188107210772) (lf 14020102025498287898684) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030849705) (lf 1785989) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485877768) (lf 141302345490641)) (node (node (lf 2214846491) (lf 141303419248833) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703129) (lf 13422362641) (lf 106115288703129) (lf 106115288703129)) (lf 5436465223) (lf 132506789404901))) (node (node (node (lf 1220741) (lf 9298240007367613317292) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 3211577) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405487) (lf 126456051843126) (lf 106115691405487) (lf 106115691405487)) (lf 66526426882121)) (node (node (lf 10403094675) (lf 9445818463007429755056) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 3285391) (lf 4094009381) (lf 4094009381)) (node (lf 55531042054213) (lf 15705260138) (lf 55531042054213) (lf 55531042054213)) (lf 139103053766861)) (node (node (lf 119309428072601) (lf 141304358887647) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608667668) (lf 1187975) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119311039013001) (lf 59930430971973)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371881812010) (lf 16107044881) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 16040845519) (lf 136905372803273))) (node (node (node (lf 110512261243017) (lf 132507192090831) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 3227973) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9371810785588751548590) (lf 136351925076026) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123709622509769)) (node (node (lf 117108525670547) (lf 1040487) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 3219847) (lf 3288719399) (lf 3288719399)) (node (lf 8412670170696942895236) (lf 138553766936676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 123710025195727)) (node (node (lf 120409073885339) (lf 70927023808577) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 14362001415) (lf 1515577) (lf 1515577)) (lf 129207314784459) (lf 1892455)) (node (node (lf 106113677893785) (lf 3293455) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504365) (lf 14630977560) (lf 33539064504365) (lf 33539064504365)) (lf 132506252353743) (lf 1630362445917274154))) (node (node (node (lf 1679533) (lf 8855513644349823500462) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 3342673) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691421857) (lf 117661166649416) (lf 106115691421857) (lf 106115691421857)) (lf 8265118743802991411352)) (node (node (lf 118207768879251) (lf 16712016057) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 1089553) (lf 16040583343) (lf 16040583343)) (node (lf 118211393151171) (lf 139654889193596) (lf 118211393151171) (lf 118211393151171)) (lf 9371954918371161129118)) (node (node (lf 6241394717) (lf 141304359002337) (lf 6241394717) (lf 6241394717)) (node (lf 35737953443865) (lf 16912449543) (lf 35737953443865) (lf 35737953443865)) (lf 6241755205) (lf 66528037642343)) (node (node (lf 29139809902627) (lf 3195163) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665325) (lf 14631108648) (lf 103916399665325) (lf 103916399665325)) (lf 1531272257522401300) (lf 59930565189709)))) (node (node (node (node (lf 1335431) (lf 130307900350637) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 3178801) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356244527) (lf 131953475846196) (lf 35738356244527) (lf 35738356244527)) (lf 122060287959190)) (node (node (lf 401425) (lf 141303419347177) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 3457381) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13356277955) (lf 14631485526) (lf 13356277955) (lf 13356277955)) (lf 68725987057693)) (node (node (lf 101715094462613) (lf 141304224653533) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607917) (lf 15435874309) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 123709890896033)) (node (node (lf 4228112411) (lf 9482770506746634698944) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280857) (lf 14362001425) (lf 136901614280857) (lf 136901614280857)) (lf 6375989319) (lf 136905372803303))) (node (node (node (lf 188423) (lf 62129856929871) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 3440955) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691372703) (lf 138550679928886) (lf 106115691372703) (lf 106115691372703)) (lf 53332287332377)) (node (node (lf 29138736029715) (lf 2039989) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 3457393) (lf 11611234469) (lf 11611234469)) (node (lf 97926681115943859833552900) (lf 17047437438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139103322218701)) (node (node (lf 7969822186296669536392) (lf 140754603065566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163456660) (lf 11275395112) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560226109437932765320) (lf 1603338648727093284)) (node (node (lf 53328528793625) (lf 3211529) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 16912449553) (lf 105016045559963) (lf 105016045559963)) (lf 62128917192783) (lf 9150666052579048063176))) (node (node (node (lf 237585) (lf 132507192058031) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 3375433) (lf 101716168335525) (lf 101716168335525)) (node (lf 9371806279240076607646) (lf 116561118134336) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 119311441666201)) (node (node (lf 117110136316053) (lf 843831) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 3441021) (lf 7449468971) (lf 7449468971)) (node (lf 56629748359235) (lf 136354877866086) (lf 56629748359235) (lf 56629748359235)) (lf 140202833862871)) (node (node (lf 120409073868947) (lf 70926889590897) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 15033171975) (lf 66524279136309) (lf 66524279136309)) (lf 129207314768067) (lf 128108608413863)) (node (node (lf 7084274890716363292816) (lf 3227925) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860061) (lf 128653061865496) (lf 68723570860061) (lf 68723570860061)) (lf 132506252353737) (lf 131407411765419))) (node (node (node (lf 647185) (lf 62129856946257) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 3473749) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691323553) (lf 126457259802696) (lf 106115691323553) (lf 106115691323553)) (lf 9150593986187708924056)) (node (node (lf 100615985488019) (lf 141303956054201) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446959) (lf 12080021509) (lf 62126769446959) (lf 62126769446959)) (lf 7896134315035445444742) (lf 53332690051153)) (node (node (lf 10805813403) (lf 141304358969537) (lf 10805813403) (lf 10805813403)) (node (lf 94300641436780481776779288) (lf 10200743953) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 13758980293) (lf 66527500754985)) (node (node (lf 55528357437477) (lf 3277089) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021021) (lf 128654135607336) (lf 139100906021021) (lf 139100906021021)) (lf 14832836821) (lf 68727060930661)))) (node (node (node (node (lf 1597603) (lf 132507057823949) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 3391797) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956087) (lf 102266795671606) (lf 69823350956087) (lf 69823350956087)) (lf 1777753)) (node (node (lf 1450129) (lf 141303419314385) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 3359083) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1613893) (lf 128657222615126) (lf 1613893) (lf 1613893)) (lf 12839492374438441746460)) (node (node (lf 119309428007063) (lf 16980353213) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497320592) (lf 16107217008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906183) (lf 141302345375905)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (node (lf 136901614182553) (lf 15033171985) (lf 136901614182553) (lf 136901614182553)) (lf 14027448519) (lf 136904835915945))) (node (node (node (lf 1237127) (lf 62129856897071) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 3408193) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309487) (lf 116560715481146) (lf 105015911309487) (lf 105015911309487)) (lf 66526963769417)) (node (node (lf 46731190542357) (lf 1876181) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 3375481) (lf 12685025453) (lf 12685025453)) (node (lf 117111747289283) (lf 131956428636256) (lf 117111747289283) (lf 117111747289283)) (lf 9298167940976408625308)) (node (node (lf 32437673631771) (lf 140203706269886) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091735) (lf 12214919222) (lf 105015777091735) (lf 105015777091735)) (lf 1663051) (lf 130307766132933)) (node (node (lf 53330676293661) (lf 3244301) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466222637210) (lf 92369177608216) (lf 104466222637210) (lf 104466222637210)) (lf 62128917192777) (lf 9150666052579047833768))) (node (node (node (lf 1286289) (lf 131407411994831) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 3490121) (lf 128104984289447) (lf 128104984289447)) (node (lf 70922862469153) (lf 125357211287616) (lf 70922862469153) (lf 70922862469153)) (lf 123709622493337)) (node (node (lf 7822230220957683957892) (lf 8658034777) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 3359103) (lf 11879702695) (lf 11879702695)) (node (lf 98531217821732469624815622) (lf 136355146301546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 122610245099727)) (node (node (lf 981886983952621714) (lf 70926889525313) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279136297) (lf 15435874311) (lf 66524279136297) (lf 66524279136297)) (lf 1679437) (lf 127558852591782)) (node (node (lf 1335331) (lf 3277079) (lf 1335331) (lf 1335331)) (node (lf 68723839311917) (lf 139648178307096) (lf 68723839311917) (lf 68723839311917)) (lf 8855446076609906933904) (lf 129758144315562))) (node (node (node (lf 1433745) (lf 111225898279995991999184944) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 3424599) (lf 58827831861283) (lf 58827831861283)) (node (lf 141300197728441) (lf 138551887888456) (lf 141300197728441) (lf 141300197728441)) (lf 122610245001371)) (node (node (lf 6715326495144419672198) (lf 70926889492573) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446953) (lf 12483338298) (lf 62126769446953) (lf 62126769446953)) (lf 1646665) (lf 106390194929471084095537232)) (node (node (lf 10805813397) (lf 141304224751841) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297269) (lf 12080021521) (lf 136901614297269) (lf 136901614297269)) (lf 14832771277) (lf 62129454227497)) (node (node (lf 88255274378863047984037892) (lf 3162407) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472877) (lf 139649252048936) (lf 139101174472877) (lf 139101174472877)) (lf 121510330671253) (lf 68727060930605)))) (node (node (node (node (lf 172037) (lf 9298240007368016167116) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 3522869) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216705583) (lf 117659958689846) (lf 69823216705583) (lf 69823216705583)) (lf 48934106603545)) (node (node (lf 1812111379) (lf 9445818464107210014896) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 3506539) (lf 7315234859) (lf 7315234859)) (node (lf 55530505150531) (lf 139652339056726) (lf 55530505150531) (lf 55530505150531)) (lf 123709890977949)) (node (node (lf 119307280490633) (lf 8523735135) (lf 119307280490633) (lf 119307280490633)) (node (lf 1387141674337476644) (lf 17046683653) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 114912455598217) (lf 9445746397716005126304)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405299277976) (lf 15435874321) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14966972619) (lf 132506789388457))) (node (node (node (lf 40134926082057) (lf 69826438324303) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 3522881) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551866527) (lf 125356808634426) (lf 140200551866527) (lf 140200551866527)) (lf 123709622509781)) (node (node (lf 83418980840616371454885892) (lf 1040505) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906349229) (lf 3473785) (lf 15906349229) (lf 15906349229)) (node (lf 125908377215173) (lf 126459138850916) (lf 125908377215173) (lf 125908377215173)) (lf 53332690001951)) (node (node (lf 102815008792731) (lf 70927023841377) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954168982) (lf 13422362631) (lf 104465954168982) (lf 104465954168982)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 87046201075363972919820304) (lf 3162383) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1548349) (lf 105563317338136) (lf 1548349) (lf 1548349)) (lf 101553901350691461164236816) (lf 59930564976683))) (node (node (node (lf 1417349) (lf 140203773452495) (lf 1417349) (lf 1417349)) (node (lf 101716168319113) (lf 3342667) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228421268288176160) (lf 136352327729216) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 123709622395033)) (node (node (lf 47830433718291) (lf 17249018089) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 1105925) (lf 12819226795) (lf 12819226795)) (node (lf 127007083520195) (lf 138554572243056) (lf 127007083520195) (lf 127007083520195)) (lf 140202699612319)) (node (node (lf 4093878299) (lf 70926620958785) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023605) (lf 16107044871) (lf 66524816023605) (lf 66524816023605)) (lf 7315497035) (lf 62129454243941)) (node (node (lf 11476967587) (lf 3473689) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187765) (lf 105564391079976) (lf 106115557187765) (lf 106115557187765)) (lf 48933972254741) (lf 68727060930667))) (node (node (node (lf 1695879) (lf 111225898279994892218925104) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 3408225) (lf 129204361732267) (lf 129204361732267)) (node (lf 9445602264933595545760) (lf 123159530176596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 999920078253801626)) (node (node (lf 1253401) (lf 1711438235534458940) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 14228168788) (lf 97318524526761) (lf 97318524526761)) (lf 57729796874249) (lf 106390194929469984315408416)) (node (node (lf 14832345237) (lf 141304224555201) (lf 14832345237) (lf 14832345237)) (node (lf 101717107875993) (lf 12482723857) (lf 101717107875993) (lf 101717107875993)) (lf 15906611405) (lf 66528037642313)) (node (node (lf 125905424130211) (lf 3408169) (lf 125905424130211) (lf 125905424130211)) (node (lf 7084401006900703232156) (lf 109963242962996) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1761367) (lf 110016824868412175078228012))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e745c48b7117521f942538e8d8eea02e4745cd970e5526564cb89949d1339bc04c80950e3e2e543628e869cf31b145ca4e6f9762016c02b86850bde2e3435b870d1cde2eb473c8b890c8e3a1e4618b909d0b39fc5be4e838ee62ea273cc099012e39e43ae877f0eda2ea45d088a51d03212c73ec8bf176939e65d286171cf239c473e8b9c9cdf016c02b8e6e9cfb185c45588b9175a2de473e8acf134629b446185e5172202e43258b709cff10c42414e7d812e025473d8b8511fa241449d83bf07962ed4240842b170139e65d28099012e1f6c3ef8ba91cf2229a73dc3d512a6240273cc617174a23945d68e71173a39de3c38e7591822e82739c0b9064139c63f28e6c9cdf17bc5c68617174a025c34288a911ca22ac47086b717622e74720865d0fca2ea45c487751cdb129c3958e6b9b2a178a734c1f11cc6399e6c4872c9ccb252c20989249cc702e40f88361064539865628a58880712442b784c88803100c03184009cbf0efc2424e5d86f2396e113826c87ef0fe41fb4e59909e395e11587549cab0de419e4e53998a21b43ba8cef09ca31d2728c92f126610d46ab4e1f89da387a727c57b098539362758e4d0ea61854427884d01ea021a726c01709d61d4c3ab884f0461392e7258c6b0c92319a725c64d0cba3242724c57b099138ee71d8e4917c21ddc6364e498f061dd45f54e47909e2292722c09501322e445cc86490e41390e649875f1929390602c805b013220944534e3f98f21df46644e3b9c76330a71ec361007e043271dcc730efa2fc271cce3918de1df45f64e398ec61d945f04d358d5234d271bc5a10b2a229271ac43310a624d2719c8510b8a2292718c431126538be32f87209c5b138c3a94a8f951e285a715c6450c2138a63c887549c4f0c4423e4e25914e0b6c44e4e23843e0d0252acab114a9388636684e10c25387e42687529c3b084c3ad4e1b845a0d0270cc4cd0eb5385e46e8d8d1571385613782d704d5384e47e8d87159138464228d54951f2b344ff49a5951e269450d832294ef2af453b4a7595b229d24e4c9a114d6179a4cfc073133e27226ccc9a11b31383e1e583a89c1b29ac5668a7e9c17123c2784e09829e0ef240bc81700d1381e5618247140b26a45024a01957a2802702ce011201376e40d8dda9c0710c46d74e019a0a28626ffcd0514d937f6212833e9bf7089c3aa4df988760eda6fbc72f1beb37744ff4df38dc237c642f892e9bdf13943a94ded844e366a6f5cde313b537a617180869bcf268c5404de5946e378e5668a169bc31b143074ddf94a237765668a8a9bb720740344dd99582371e54389e09407280c6e384609baf13943094dd593462aea4f2cac513c9374e55d8abd1471374636c867c9b9f0f941db4dcd8fde1d7c3964dcb8622120a6e4c3eb076d371e4d28a3a9b8b171c4514dc386ee0cfa6e0c3c5120136fe50d82471b7b26945014dbb8dae15343414db986f20d0a6dbc84b126136d627586149b672ae46d8cacd159536be1b8833e9b5b173c3904dab8c7e1b3c3074da98db618526d3c63f0c1d36962a786829b471a6433e4a1f9352287a6d0c393062209b26cfc84b125d0fde1fb80689b3b2b3450b83229b370dcc1a049a7934e29c26ccca8b0e5d365e2f38d95951e2ac45374d93864629c46c8ca871439363e5288d8d959a29aa6c5c72f1b1334ec50d4d8795b22b5a6c2c6d90c2927ee55a89fa945726ac5154d8390961d626c0c021003e0c8a6bfc4e51af5270625f8534933701cc4cd89c094af2b0428289e7934e295a4cdc99b13ce04ea6bec4e50ead293655a8a4c9af719043084d798f2235de42588a49a8b351450b4d7587ea12126b9c377068135c63c88758941727ac5538a0a9adf0f2c18f4a95942a2b6454a4d6d894e1cba522ca59158a29126abc5a51aad35ae43085a5010d35a614687d89acf1f743e14d6584421e5c3ab4d6390861f626b0c7e50f81357e3f28d531abb1f046adcac91ab32b6454b4d5785ce021a6aac96b125d354e1ea894111fd35464158cb29a9f15cc3404d4d84fa0ee26a5c8511a9325944974d47951635165668ab89a1b34340024d43887e350637189369a7f053c33e4d3d88520eda69dc9a5151d34e630b860d19d534de4d08a6b0bc9298e00281f314c534d635380689a671f4c3ec82bf0ae601a2698c2e303c534be4b189329a5b07940f14d2b938234a602a89b5933626d24cac9950009349e2a787d69a4b0014531c055132a2b144d94a2195b22882409c9bf158a298a408c813102201a2691c54d1a431b7433c4d1f87be0eda68ec7ef1a370f5447f4d1989ca183267fc8b5180e22cc63f88a9197225a467f835f18a9345e2538c6a9a2b24f44a18cbb115232e2689c4db1a23152424a4d0f925e24dc48583b30cf934360398999158e2702685c9c100e5342609a80ad0155341e47e8d0593462b3a681c4910fa13406110875699ff259c49c8965196e230465988c3192222c4658877311ba231430b86310c6a308c6358bc909ca33f6076861099f7089c3ab4cf9808e09aa67bc35f183133d660c8cf386d22f6a313c627192218dc63346278c46189c6354cf1869e0d545fe4cef99da3314667875f19b933b66768cbf0ece330a676c7610ee63332675cceb19da31ec3118c7e99db18b430e8c9099d7322464d8619197133a60a8800700d1) (ReplayFast.packedGroup 6 0x22b45d64f399b6229fa79bc095012603b41c181309e6b1e5c5ba4e7f812e02544b48e7e9e67256c2db86370ded3cc643b882912613cbe04a8093068e0d541b58b7d16e203b432281309e5b03b47154f2b812e0254462895f16fa2e1421884809e1307c43964f07892e14b2359c05b00ae3c1c78486cf0db21aca794c78f11493c265da8f09117e3c9e4548bac9e4b1e244354f238fb61caa790c4e517413c7e04c809309ca1e5432685329e3b18bc0dc86f89e3702e41914f198c563c5e2db86f6944b2af45124f1583e20c7c6c48d6c8bbf0c8c2ef872e9e2703b41bd81309e1b0254049834706ca3c32788c0ed16e13c3e04b8095068e0d546ba8b849e1b2dc4785c0ed02613c26783805b00ae1adc36286b49e0f2e4476d805b00ae3c1c35b86c90d693c1e5c888a91d213c163c48ed2822f048408b80aa9e0729fc37c4f01914a229c425881517421d845ce4de79bce2aea77fc8a911562ec45ce83d503e20c9a77ec1f10e5d3bee04c8097108a20144514ef985ee21da77bc95511f93bd6364871e9de72e34778c4a70bc53bbe04b80930702396a776c38106813bae7438bac9347268c53685e49dd306bc37e4ee7909639d2753c09701260d1c1ac8ea69dcb08b43ad4ee3845a1d5a770c77917113b7e2a986789dbb22fc5d64a3f8aa61a0a4d4c9a9147d3b6e4648bb49db31a242f28dff12093b5e2db895510fd34166828a8c9dab16dc43a4ed3919a2e82768c9610b6e21fa767c09701260e041374ecd918a2df44608ba1068e0da47648b749d9724e44974ec9812e024c11382649d8f08ec22d4ec5894a1caa761c7e512093b064a98ebc9d7f0dd47504ebd8fca23fa75dc7e709521caa73cce790e3d3ae64658bb49d6f1f743b9872a9d6b06cc05a81069d6700144fc8999958e2662695cd2b00e53ac604c809700b601644258997104a2282752c2a70542118a742c097012a0d7c1a78e8517093a2605a83209cdf02e42f34d7791822eb248bc3c108b9163630b858d11522eb448b8b85122639d255bc69d17292a2e1af83c1063d244e4548bad11622e74489875d0ee62ea473e89978132025c4b28d7692272e944588b9d11662e3445a8b7911522eb404c8097117e230c4628bb517222df4737891315722684545872d0fb61f745d48ab712ca229a489c8b516f222a45d6835f0132025446e893912be265c5cc89130d9e1c7a737c097012607940f88b75044e09a43c9879917522e243ee895d1d26351c74f4a178db22e524cbc35f0132025c46e894712ba23045da8ba91742212c45149178b1a22cc5c688b1173a22d45bc88a9175a185c4cb83bf122e24341f28b81142e39f24d9c9b300a9285e50b8a97935624c250bc097012a2a5c55c89a1142e39bc2058e88952f2a5c4d589331182230c5d08b9110961b3c5d4895b173139be04b8095142e28b41d481351cde3a26241834706420c7c05c81f116e20e445ba4e6f925a19f45ca4997932e163255bc75d0f221e4c5c48b7514b307c46b64997932e22a452c4a97812e024c74f875d0ef61d845ba8ba11cba3a8252ccbad117e2ed44d5c4311d41265e4548bad012e025424089691cf916365d28ae5012e024c044807700b22ec47448b991cde2e3445688b711762eb45ce8b7912a21f9474b8ab7157226ac4d08a9715162b2c47e88ff0d1a1a3c1df83db07aa0f2c02a8b85170226cc4cb8a591d4a0ed413882910f8e1f0c0f081df0b1a14e4245872b0eba1dec1348b749d4b10ac73e4e9791762de445b8b9d115a2eb430b8e9f0ef22e243208e869cdf3a245cc8ba517621a2474b88ab11722eb45bc89511d4a2e247588b851cde39f2758c3d506be3abc05c8eab16e139be5d28bb11d12176c5cc86891d2e3a945c488ab175a254445c8b791cde01e403b807500b6016402b8eab16e219a41b280b91d5e0efc1e58b8108560ed41db82910026005c0a985530db219e2757c9011d5b2b3c4d18a1906413aae3278e869a0f341c55d4ea5973222ac5d6895111722de430b8097012a3a9455c89a1159623f44808e7b0fbe0efc1e58b8517522e0445f8bb512e63aa621584809d4b22e45bc88ab175a3a7c3ae877f0f0a1db45d48b7517423a9473e4ea784da089c5be4ea591562eb44258ea38eaa089c750c8c516f93a7e46e835f069e0d8c45f88c1170a2df45ba8bb517423a762188e9b844e395274bce8917322ec43448ba50132025c02d8059173a20943f28e97175a22bc47288e116f2229c5d4895511fa2b3c4d18a6d151a3a6c5c487751d1d3a6e30b866316e23a6605c85e49d2f2ec45d28b9d0fca016c02c88251d122e643448099012e254447e8acb159e26844d18ab9151a3a4c5c48e970eba1d843b98e8197422ea474088a09d2f2e7430b80990126237439588c11186125c5d08b9109ca193c2978b711d2b1e641b68b749d271de4747c4a70e553a265d88617174a3a2449c88e1175a3a4c5c886470c9618fc5c48b71171a3a3c5ce87e50ef2129c3958a8b13422ae446e88bf06d62ed44ba8b849d1f24e445c8b7906ca02e474788dd117e1dfc5da897117513a3e45c8b79174a2ae474789a10fbe285c5d48987170a0f541904e939d122384748c8c317593a3e45c8b7915722684565893911fe0f545c289751cf93a265d88617174a025c7448bad115a22bc47288ab0cba19845c68b791c82)) (q (ReplayFast.packedGroup 6 0x3fe617c89b580aa26d45084a47956a291a7fbc7ad0cc623ca7fac0a702e2035a7f9c1df041d3fc60f083b49fdf234460e4acb959a2b2c47f4fed90aa24da7f5c829126d3fa64658c8c9fcf23146444fe58f5a193447948138b76204c0394fe3851a0ed27f0c3bf08f9208641089329fbf1b6449b4fdd832a05bc0e84fd5877e23fa7e9c8c719053f465a28b8d06f237f419e822719063f4464482231fa63f527edc8cd18f53f664c28fd78f5a23ca7e9c96f1fa53f564638c8c9fa724c449985a7034a021a7e8c379067a089c4608c829f9f261c2e788a49f9b21dc7e5c8ff1f9336c45554fc7877a0ed40b98d3290431b6463e48179032205a40fc81f00ce2082524cac514913f1611d872c9f87089c19e4fc18eee3be27dfc41d07513ef67de88cb11a2327a7decc1f119230c27ddcc1711a230e27dcc8c3118a307a7dbccd311923252411c22d0689112603280631045111e2248081088d3ed627785970b4a22827d9c4391aad1ac635786b100d1097e130825f0a6911a623b846906790ffe032806707fd3ec60d3844a9f5f16dc41587690fbe21d27d6c6190bc53eae21780e9067d3ea662183c518b53e9e2bc85d09f4b25647b24a6b959a29ac2f14d8f807e178c6c785049f471cac6ef85049bd300e46f44fa190a63e7e21e89309f3b0c1c42988a49f372d340434f99888624ca7c8c1f11f223c227cbcb65010d3e564668ca49beb37d412349bf958a26fa7c9c1f10e563e466c4831e9f1f12442a94f8d919a324a7c5c84b17513e2649b892f0856264a4ebced3175a230c4e040e180e603844e28aa713ad3c3e4b483471e1e39fc5be4f878bc636543974f8588760d127c1c75f094e14047c0cd8f0bc53dfe4b1892e9efb1f9447e4eff85ee21fa779c75f0e553b4e4e08ed300ae016c77f88a91de53b6e42a8eda9dff3bfc4e086b31e5e3b6a7bdc7ef094e3de647e8f779bfe178a536cabd14d93cbe4b68aba934321d44d08aaa9dff16344548f2f0d66026404a805700b63bfa797cf2f1eeb22b45c64f2f9152016c4e080570bb63d9c35b4f2192aa1dd447e8e459a0a1cb2546cabd151927064e08bad11523912786c8cf16f93b3e6ef872a93bb2af44ee4e4593822eb43598099012a015c02d8ecf1c8a24e477fc7211de53b3e4e08bad1722015c02d86430c921ada75cc445126d391672289c11e75391635989c1175a39145be8099012a015c02d86b70e4225b475c4e4597622e444e08bad172a1acc3428f0d0dda1a643248e45171a3cdc4c28b71170a237c4578b7907aa02e41ae8f65159e2af450c83271dfe07947678b749e1b27045d6805700b63bce45686b69dcf1d9477e4a53957a294a4e0cb91138239f24f0c6411a3127064f08ba90d6627046cf8e7493832ec47738b9912a22702773c9e117521acc4b88ee7125d27064f08ba91dce2702770c015015228fa4e0c6b313c22ea45d88b9900ae016c35b89c11de62ae45668acb0d0a24dc4978973170a37045c0843b1d4127064f08ba90132025c3ae89c11742212c4508f0d0ea6200c2728ee1173927063b0876d173a2e2432089c09e1b22dc7584ef3918a23045be8ba1109624dc2188b851e5e237430b86371a322e2269bc0ed16f927864f08d370b1939c61b288b916f134de73e88c117422e5469b86a30d3221b446986b310aa2aec49b89ab132534de73a8d3712161acc4f08ef30b1934de5c689e10c2e1acc02b805b0d0a2ec435b870d0c8e192c5c48b7111822e843bf8d3716f222e45ce8e71174a3bce55d8e7c9a6f1dfc4a783650172237469b8ab89d93005427580f70c292aee42a892e955f1fbc74749e19cea3a843598b950c1e03b45b880f301b6183455d8bb1129e3c8443688d300b22ba4593805b0d0a13942758b89003218f41168ec911ba2ae455f8ac1159a2ac45438a6b15962abc4f08f53174a3bcc5bc8a1717020a340f18f0d116e1a645ce882717321fbc3e985b7105221d2786cb79171a22f405c81ff021200fc5ba4ef3917222ec7798b9c9d930d1c786836d16f22dd40fe8ec89ebb129c2f54f57872211ea55dcf21172a1acc342869d0d462e645c6862d12b63d7455d8abd15023d5a7b9c0a9076d3d5e4ad88bf118a2304307860d176a2df45d084e51eae03b45c48b8516e216dc0dc86fe9ebb18b446e88bf118a183c5da8b7d1eae03b47ae4f218efe3c845c44d9f92ca367a7b8cf6314753c5e3108f169edf026404b87db0fca22844218ba49edb18f46d94f6b84421d526d9cdb311b927063ae876d13813da631e88dc9ecf230c4648bad12da2ed24e0c9c117113d961ea89009e430264049875d0ece3c8429949c18132024c4e04f6395622aba7b0c5b70a0136464b3872094e329c46c883209ebf125c2f14d75812e02541c48d749e1f0d1c7428f0f16f1270e4e180729ebb2dc41b58b849eb7212c7acc43112693d5e4628f5516f93c0604c80970eba3c026f3c1b912be1be46f388dc9d4f0db47538b749eab25a47184a85950e2a127a9c7df11f93d4600a814f147d3d3e42289369e9b1f743964f4b9ab61f0a7a4c7cf0aa53d1e4628bac9e8b25bc04b809508623d0e1be8482942f0f2c48046b3942e2e4435988c31e7526864d08acb11f93d065d2884511452b6648081f115aa287c18f4ad795ae2b645544f3f90d61f4250bca17176a1acc79ec8bf1e77) (ReplayFast.packedGroup 6 0x41ce042859f0fb22d2414750718f221d4a837c5a30b3e1252836c03b006e184207dc1a501f541ae2cc85d6a0d3168c27a506781ee1842832c8cb118e309a831c413083a306282dd05b20c3336c3f28cc8a0bf20ac3e0505d8342054282dc72b199141663f2872aa0af232c60b50558e56298281fd03f19aa1f94661505399a6233c618505181021ba2827c07f00f61ba2826c885111e1f42825c1a501f14126824904b0c6e18f45e4504b98d618ec5e0504999722f4c31c8c74a08f12f42965045896614b26e7d0351b9d35466a88cb4a0871ddc3c08cc4809b024c0265041a0822f6c1a98bb6a0830d9c1a88bbaa07f1f7c3f78cc0a06b40d46488629179140ee81d8c3a96bb1acc3508b5ca07b03cc19f503b91fe0f2c6025039862a0ae481bc2ad0fa540d6311863b178940ce566862316553fde50b8f9191fa1fbc6044ed98eaa1d6c28b87b89b9f32e464d862517a535d61e587ef16c2380447f4d1d80ca05425b6c03b00721d6a5b4c7d11692209a5a0c1df16812d965dc838317f12d860f88d6e96bb19c43528b4900d12d661ad81f1063d2d56206835108b52d4625d8b4d8a9e12525a4c7d105661f625a2c1b906ce118a5a0c2af04112cf60f7872c96731d947c84b378c323b62597c9571a39006658b801896572c0c5974b2795fe2caa592caf9164d2c7657a8b2495bf2c7456f4acd96122b32563cb1b158d2b165908ac4956b2c5455a4aa795f62a9a543caf1150d29f65758a7c94f32c4453c4a61961a298252ecaed14b9296e57b8a5a94872c1c5214b33884a373a043cae9010d29065748a40946b2b9c51a4035804a00d2518c01b14612b8e0148d74809b00940264049804a0122025c02500950076045801c8083022c02040458116011200ec02d003901060168040808b00b4022408795c6021a008c011010d003e0078086801b0034043401996c20062597cb4900312cae5a28018964f2cf400c4b25966e006256fcb6900312b365a88018958f2d9400c4ac596da006255acb5d00312a9e5a08018950f2ccc00c4a7d9656006253ccb59003129865aa801894bb2cbc00c4a5b96720062521cb4d003129065938018946b2c9400c407d80fa006203dc07b003100ee01d8018807300e400c4035806a0062518cadf003101fe03f8018806f00dc00c4055946a01524faca3513e901ce53e8072945b29f452e49b9954e26e24cecaa71339001655a800493e32ad44f849cf956a273a4d8cab5136128265638a5a940f2b1c50449cd958e27324fbcac5140d278e56289f693a72b144e940a3959a028a4e5cacd1459271e5208a30938b29044f1448d950e12324deca8714f1164e5308592891b290c24640a39396028a039c9c700e526e64e2807280ab26f402a49b7936e01524cec9b900a900164ce80049e2b1df478a4f218fde3c82736c7631cd939360088e4c9f6b00ec7da4aaf8ed22aba764c0111d91394601d8e509f5f25547d74f2b92723caa75ac35d1d69390604b8e409fe70e5c7fb4fb380763eca7d5c37b1f553c063b28f089d0b25947804e3592e638d26b5c3471d0933fe01d8d6a85fb023c17e42fb811e0bea0ddc08d037506fe04681be837b02340de45b992ce33fa05ec01f017902fe00f80be85f3023c17c41f9804207e20fac02103e907de01081f681c700bc07142198062086210dc0310435136601984d889af00cc26b44d580661352256c023095912ae01184aa808702442dc401d803a010a020c01d008116f604885bc8b7702442dd45bf812216fa022c01d008935d61578ff292f325e46ba4fa781323e9a79bc6511e6d382e01d8e0a9df7259477d4e4f8056393a777c7971ddd39260158e488baf02642eb44f5807613d2277c03b09dd13ce01d84f289e300ec27844c78056131a026c0350099176604c85d88ba302642e845d5813217522e9c0990ba5034601380d081ab009c06a40d3804e034a06bc02701ad0c5604b83148627025c1894319812e0c6268ac9491a29073e04a81ce83ab02540ea4049806a0122025c0350095074604a81d09aaf00ec6ab40f7806e03da07cc03701f103ee01b80fa846b00e411a4231807208c207ec03701f9130e01584c281b3009c06c4317812e0c5a108c0290421074e04a81d2846f00e411b4233807208ca264c02b0991131601584c4899700ac265420f8052083a105c02904150836014820c841300a41044fdd812a3f727fac0271fe93e3e2b78f8e880700ac20150318c921832817c1b906ba1172816c1810d6e40ae0338408a053153433c4fe98a9a1f5a410c821084a30742158fe8a04f13b43ad50258e3e1c640e6866aa04715343e850218b4e1664452501f913e166c453501d8a9a215c3e84ab18a9a16a254ecab11539406e27286470a5540660238132957b0c7c50ccabd14312a665668a98a02f05bc23f50158b2e1d4a809c27d05d12b2e5658ab8a02306841db500f8b9a1c7a806c807101201a2805c285076926fe4df80729fcf1b4c49a4fd18d9e24ca410cfd1183a20847f3500983561bfa257c5070a12122425750078d1e0f744805005816a0f7419049bb80aa29f44dd50038fbe23fa410cfd1183a20844688c7a8e271c4c4535001913e15e44524fff8336120a410cfd1183a3fa47ff88209f973f2c43a4fff9fa230744b78fe89ffb072c2404999933200127fdc6850cf1))) (q (q (ReplayFast.packedGroup 6 0x1a02921c61f0172490653885e6a47f173c299523d891e13d291dc5cf0e4548e630f8e98a46f0edc15883bca46b0bdc3c0887ca46707c491452318eee20b4395922f9f8246be6ee8aaa8087010c8d78a64a45b0f640d98462a45723fc47e83d907ae158c8e75229951a1cb256bc94b1cca2b5c7e052278336073a912c43b076912ae2ad84aaa4472e64007800d1599488633e8683030215c40344a6383d6298a90fc3db0ff623fa909c377067900ce0198d2924254876728860ca4371b8490cc85f126d485e4ba8fd0a42b067407b52138b1e064c6855211844e0e04135520f815e0c8255ec3d506ba2af2906c49b1a49482e0238530a413003c0088036a40f0734099520589861d125cac8430ea92c1e34e8b95160d480e048808b0a122e1a583cb070d6148062e68722a3ff07341bd8132a3fb123c26151fb814a03428fcc30f114547de6a28320a3eb076c14e827aa3e71dcc5f551f1915a22ac64051ef91562e6a8f6c2b7062947ae3f78874a1e7073487951e9938e2b52879c37b21e5479e0e6871c9ce70d7473951e58a1e123c26251e38eee47860f88f4ca3bf0d8478d51dd8da21b3488151db805a00c45a981f1048d476604a809913821c7a8ebc1cd06f611fa8e9c189037d1ace8e9809501321acc3914f13839a192c78951d5955621d28e9c09501321c828e8c24b048e0b1c17e51cf8086473602a8a66a2930f248a451cb89521fc487f51c98fba1caa8e3c36306b6317a8e2c3c121a5470e84c8ca2a383191c68c50ed8c7243b28dfc68f079e24028dec3cd23771fdc47f51b9892e3eb28dbcf3911f946d61b381b908c146ce32790e0a36312442b784c4a35f2cf469451ad8fe626c64d889b6a35716d42b48874a35306dc0b586f8895f26dc52384aea31346240de51a78b6e2f828d2ce01142d468e1b08e7285e70bcc3fb8876a343285c79c86f6a1170244845519f86ba44428cec7951bdd466e3268d18a333104c85fc3c1217d465e2cb85d4a32b16742a9518da31a19e28c9c4eb158d4646209918f878240ba3f0c5b30fc221d28c6c1a10d01462e0dd9189937227ba8c3c6fd0ac61be28c2c22f0eb5460e8708bcca30314dc3e8517f84520cf28bec171014e03428bdc9cb146d43b601f850721da1422857c033005a42bc59f51798f1637ba4cdc32107520e9c0598191133545de0f383229d130f24744517584e21f4a8b9c6170c5a33ac8708bd2a2e30f3447f829f074d108641d8420a2df104c8b2516d818e060a8b5c89d0fa245a62b685d0a2cf12642f15165878a06e422e516396f20034008800f150d45863448c7ca2bf0dec868515d8eca1cba8adc695133a29ea8acc00f14b9455e0078ac6a2ab341447f5153861e229a8a8c5ad0df9453e076812ea29b28746e38108a297079c692514981760c928a3c65121c1451605985e4a27b26fc89e8d0aa28730344168c0ea28302dc086513f8f2237ba89ec9b3093a2662504c5391412342a89dccb7105a32d2050c0a101c544e650e8dc7134e286c52a80b90c5e00fc2538ef11c7a1bcc2845137937e342c4e18005136643e424e513583c20a3a899c3950ca223cc7d580ed0c1e184419f83410dae1d3c216800f0465085605d80b3136626dc4ca89b1042a0074123511187824442898cc63081a30c2897ca710bc944b60769128a257449c11686150dae440a894c64f09ca1842893c22d09da440a892c4a70bcd448e09a867ca24326fc68589b321f212a42f5449d893a178a79bcb7d16e23cdc5c8511f8c32179288ec4a70e65446e64c882d192d282e09d8a0b04f54466661882d1981445e62d882d18b944563268534a22721dc43a82ed2115444605c902f221f3794190510d85061f4a885c3c103621172884c3c9220f02ec190510583361202881c011001a00e22afc7c30abe1f22880c03f0a1143fe0f8873293370b3c4cd50fd8b3e3e3a87dc8430ea543e634586871a5143de05c8d9321e116c634385b0a1eb1df46b650f381da04b2878c62f1d3143be05c8bb6a1db122426c50eb81da35fa874c5b7105a21d2873cb9f16ae34aa872c5a31f561b9a871c64521c303b430750df815a0f0419050dd8b561bda86dc5ab114543660f28a8a8b6316c437b50d7847e116a86ac82d1951434e17b845aa1a303b419f43c7878e433e0f6831e83b3092c12481d90435433617b8b44a1970df462a50c9830e3432863ccd50b6e31c2862ce0d0bc5430e8618c7f0c3631aa861c6190c423192860c5ad1a5542fe17b835b08b542f63c487a118dd27a609d80bd139e27a285dc5a509dd42e64688c2aa16f1e243a950b589761252859c5970ba11086176887c883f108420f8d2aa163036c19f50af8b6e141a856c091011a1bf27cdcb951f3542ae4648c02a1533234853c8c918f542964648c8ea1473324850c8c91925427e34384a90bc5427664b88551929426e84d836906be2f6284dcbdf06c62ff21a7c34f06ae0d8c5fc434f97b20d3c5ed509987822d6284bc27f0fa9425637086e30021424e2cc85a30a65424620683c508b5423e5ef877718b942361468fc6a11716d42d78d2aa1132b1c4628b1ca10f421c5ed836d1775421e1ac8357176d421661487e51849420e4628c30a10306840a9507f86da00fc125507d99921dec5fb507b85c20b940f1507984561d6a83bc28d201a1f4a83ad00d0fa1) (ReplayFast.packedGroup 6 0x4d2657a805d1efe24cc17388670886166c0e78720a68f020407c534585c608ca9a1c1b90172041a9a0c8c716414cfe4668b02a67b045407c864903a14cee1728232a6730bdc1ea8fcca66f25bc94c533585ee116c999c8ff266336c451b532f86f6073423d532d84660d12763c31b158626a455c8de315f2002c004800714ba234c57a8213265a102c763532d95ea0cf41a280ed073d3b1e21d8af707823b1c545532b92e64ca62188930a5e3185c0058009000e2c0c819862925e22baa993c5870b79494e3f78e929d3312646924af59d322bc457a88c524a54c961df800b0012001c48393031d7a1f6c58b8ab51486211449b86df0dba021c989828b0cee1f5295ac6d325694c660058009000e18d430e8aeb16564c6436792a7125d494e4578b1a9d332bd474c9252a6470bdc2db887ca19f0f448675321887a0ed294fc3d1063e4a76150845aa4eb22cc56f525792b21a2450b4e999d322bac57a800b0012001c94e9256a4b721144c95257a4ea3a64575925b24ae03ac02e8025004e4a7a98fc05d004e0094322929f82564954307525795ea495c94f529b8f261d5292bc00b0012001c92b929aa63b0a2c1de531b92be4a964548b1aa5374a6c9528af4a61b26c402052a5918a233c58d8b11259e3dfa94dd27524b601740e98e9915d62bd418d805f001600240038adf08124c3494d929d8ca24a924eacd2913a94a6e93a925b1d322bac57a8027004a002c0048007253a04ac06d92a524ea2be41ea925b1612256474c8aeb15ea002c0048007115a0e5c57f8a5d0d123e941a48acf15aa286451289a9063e3b1c199525ba5362c84003800b0012496c59586cf1d322bac98c8af5118a233c58d8b1112da24bc967c85f259d4c3693a8af915ea017c0058009000e102c2068a5b076a4c3449b53198c96009c01281c301d604aa98bc2dd0fa54c56173844ca6270a2c21e83bca6230f544a0845aa61f0a441dd514b83da452a883c3d3220d245e1a4840d122d4c36170808710b60a4295dc02b004a1eac95d4697933a29ec34b530b8056009c2fe4e9995ea002c00480071d324a92984c02b004e18fc2fe530784d62bb274ccaf524ea2be41a4800b0012001c74c8b0911522b7c8a8928b915a2c9a8a8c3d501721a24317912e8d771aec8a84e9995ea4a2c9294a718172187c5388e98a51703fc0058009000e19244568aff260e1a149458a42a60f49d457c80070012002c4548adf07aa2bd41a480b90642287450c89a7159e4c1c4558b0ca60f002c00480071eba2a9c9818b17260b1e9c977530392ae1fbc4834f5d8c663d72980c1f11cce0c8a89cc0b922714ba633092e8a50b231c94252ff93061e9c47952fd83e243d297dcead11fd4aa63d492a8a5f320b46b352f784621d6a97ac83f137d4bce2ce875aa3770ed416e829087b70f6c8dd52f18722481a977c02b004a173c3238534a5db1bfc08685b70089389e4be8e26a4eb2bd493a929ea5d7001c005800911662c9a974c395240d4b8e0058009000e1924330865d160629f457d84a72485481e0138025240d49e63309206a4eb002c004800724f24b8c93a52e5891614e293ac0070012002c57a927525ca4a92973c28b010d4b964b78930a52325a494852e3886610d493bd277010d49e693a8af5125e0024003800b12de4a9293acaf500160024003927524f24a9296fc14d25be1a0a970c6df0cf14b7e3e783bca51b01140845279886a002c004800712de49e293ad28d10c22bd40058007001249d2946c08700160024003885f251a29e296ec3df07694b6e0058009000e1a1433c8a42a5b30b6c18a510b8822442a0b2c46102ca116a96bc967125d4b56327860ea5a70c1417452d18d9224ca967c861010d4b36111842d06854b2e2a68086a5930a2c3e952c7800e00240058a42a58b230453c5279a4f224ca961c843227d4b0634c8a42a57f22fc59052bd886236da954c02500524aa295dc5cf0a694ae63698d4aa56f24c4499885310a24ad636a8086a567230c56352b191862c0a957d28f16554ab645f8ac6a55706ac09452a9862209ba953c85310a2021a952c8c5158d4a8e3aa82d706254a863a98757109e08c294fc8cb16414a7602e8027004a04cc09780eb03a54a6e4658af4a27307c489c8322a533017c012802904d609bc16b83169dcf002c00480070f1e1ea453c8ee714b94a5e6de82f704854a5649c875d00160024003898512da260457c8b210032231c3f78d1b16222b3c3cb9293a4662972948c9310dc61b842198086a51f009c012914ea51b233c57a528b8d8a19f490a8de0a5130f5478a52878f1e49828a6d14d064549963cd926516192d5617b8b54a50b1e545885283918e29e2940c4a71d1549fe0f8877705ee48a451c845aa4fb04cc097819703a5465e015802500c214c48cb8534a4f7129c0f88f86a4f31b7c52152778dba290a93ac8cf14f149ce4b78b24a4e30f5437f8f39120d49be215926d92de24ca935d1b71e2d49a62538f86a4cf1fbc00c52658016002400387a90f4e297478a8afaa4c712a42508d24a4c3233453c525f8b3e1a0292ec027004a07040748128a4b7234457a5259833e111292bc6d9148549560cd81d2a4a72344581525192c23c5a927c1f30e594936407880d00d1492e0328063104949263d3853487fb0fec1fe8068a48f187c7375245828e)) (q (ReplayFast.packedGroup 6 0x133c9ad8b210876259419f893112660694953535b8012001c005927d25594d0e2e3889ca64b2bd40058009000e036c076934314f94c260dc8106899f002c004800724fa2b1c26792bea52b1f9458a44cf800e00240058adf24fa2b1c9b08b0d25b62bfc57c8af50876133c9c78b0915721a246d89324a2bb03a404344cf92e24ad210ac00b0012001c92e927d158e1d7446e8ab91b622be40148027042a2bc419783bf26c22c3445a8adf1d822ad496d8aff26c22c3492e875d11ba2ae46d888ff0fde2c5c4808689161212760058009000e230446188bf16222cac59086cf12e22aea10ad25d00160024003927d158e1d7446e8abf14aa36f455c8de31b1a37749b08b0d25b62bfc57c8ae100364a5458b821515da1eac3c98afb14f2129c3958d6d055207ac4e480b3017202ec26785650ad612742848995135a0102267cae715c2006c69489b3135e265402084cf0a0908563ae9361161a002c004800703e24c0c553879114f2457425484a126c22c340f88ae715c2006c19190cf01720852981d36114b22c3294ad25d00160024003927d158e1d7446e8abf1b7a2ae46f19361161a2be457a929514ba07c417b90990486296c109833d08764afa94ac86d00160024003927d158e4b1457a805f004a00a49b7527d80160024003939324fa2c240048007001622bc54392db15fe2be492e9361161a4c0c590930913024a5400c929925261ddc52e5309a4ba2be496d8aff24fa2c249818b210012001c00588af150e0f549b08b0d25c60024003800b115e2a1c1ea88f30eba4a4c9328b16a5274d84586800b0012001c46387ef165e2c44567937f25254c0e0048007001622bc54383d526c22c344b692b515ee4b8c4799265003235d45978aed159e4dfc5468a79155e4d6a95acaf5087624c419e893305ca4ad293ec009000e002c4578a8715ea4d8458692db15fe2be401380250dda4e04590939915d64cec93e8663270a2c0c57d8129094e03a44548adf07aa1a247d68a6d159e4c0c50b8b1714b625ac9539308a7330024003800b115e2a1c96d8aff15f249749cbd15127254e568258932a7030024003800b27024e4e4548adea4fb0174013802524f94e060048007001622bc54392db15fe2be492e88c916564cec8a88a7ca5b722b496d5309887624c296dc009000e002c96d938125824c229c0c00b0012001c983d2b1158d4b6e005800700122b1c9c08a7d15f22c2496d8009000e002c45d8a8724ba4d845868af5067e0d0420588b315be0f548178a391baa2374460877b1622089c57652db9612002c0038009270229f445d8a8715f249749b08b0d15ea009401492db08160cec4598adf07aa40bc51c8dd511ba1d743bd9306a5b72bd4003800b001222ec9c088c3165603d453e938f25b649d29c8c96512654b6e004800700162a1c57c805f00ba23d420492db14854e3e92e9361161a2bd446e88c10ef62c447e18aeca5b70f545849361161a002c004800715722b0c6d889a91d7a40bc55a938f14b60ed414580870a9a1b5c96d8f64a71f017400383a1082637040a88b210d0a37429c0d3810c8a4ac29c2caf500ba04540e98199067d4e060048007001601740138025026604bc98581972582074a9bec96f26814cee9c08af4a4bb002c004800726fa2c6c4578a8724ba2c849c28a7d06c24cea9c2d25d16424df458d834715ea002c004800711922cac9c0c651251d4cee5769283a6fe4a0a92ec009000e002c1a3937d163622bc543925d15f20d6c1ae8aed15d64dfc53c933b24d94d6e3d68aa6a6772bd402e8027004a110c99d833b02524e14097533b80be0094014826504d61ea49ad526d95ea0cfc076933ea4bb0d1c9be8b1b15ea10c44b7833f24da49740769381160549b657a84310012001c00588af150e29f41b0926d15d94b3e00492cf26754e3657a925d08620cfc4b7805f11e604544988483254e4b629c5c5a7010d4e2625393878d12178a9c2c66103a54e0e4648b02a4db002c0038009068e2bd47e18a7924da4cfa99bc96b266d49b657a8347067a088c19f8009000e002c4578a8701da03d453e808706ba1b849368b24a703233458892cf12614dfe57a8025005248463cb9210a6fb0d1c57a805f004a00a44608b1126fa4dfc576822704ca09ac16c879326f20c5a9bfd37d15ea002c004800706d24dc4592537d95ea23045888347001600240038fc3067e29741b68aeb118603b459552e7a6ce4b9a9bdcaed26f32bd446088bf16222c849bbc4311f854dd61df868912014aae57a8027004a102c19d92ab08bd4dce57a937188624afa9b7c2271f864d6c132536d8cf24dae2d387d0a6cf216c36e8936a6c34d840058009000e22ac5638af51182230c45f8b1116562c849b3834501ea4b3c9b4c75b0c1624da9b3c007001600244558ac711862cac4608b1126c222fc590921b15ea08bc04386e326cb03d449b93638ea218529b0c00b0012001c4558ac715ea230446188bf16222cac59084410886021c96784ed0dc24d7e3ad935d867618529adc2d9062d4d6649b888512654d5e59084311fa14d561bd935381da37f29a8c0ed0c9637826a0caf510961d541178e1f010e110c6a0534f92e64af29a6c4410886021a9a5c93915ea002c004800712ba250c4ad8b2516422c247aa8431256a1b54367893105ca0cf41a2837b01f1) (q (ReplayFast.packedGroup 6 0x10c419f833d1cde465c56384cf1faa49de4988933034a4b3a7eacaf50862002c004800712e625d49628af500560094030822f1faa24dc3a8885f0baa14ba7eac00b0012001c7ea44cf842a2bd42698b210862002c0048007005239bc8cb833f067a4d8426789730f6208bc3a689371fab069493b44cf842a2bd42698b210862002c00480070052133c7379197158e4e3c55c8db11faa2c5c3c892c49fab2bd4218833d26c22c3402f886d0fde1ec411783151faa11f28cbc00915ea10c419e896f232e1e5411982e51261465e4b78af508620cfc003938d11e619349ca4e6f95ea08542698b2108620cfc01480071cde2c6c3d693371fe63f949ca4e6fa6f20852269c00b0012001c26992ad162b002c00480072505134e2679361161a00a410a925d15ea017c0058009000e29747378019118e2c4445f8b1b115e4a145438d7514b610946fe833d045e0c5458a898509a6465a936d26d046539be01482150016002400392ad25fe134e3269382899f08540058009000e2b7c24e8b2111524ab224ecaf508623d5424e81a5067d127657a84311eaa25a419e893105ca4e2a014c00b0012001c2678ac725622bec2698aff24ba12743ae800b0012001c2678ac711ba2ae410a8af51cde4a3c95f800b000e002453e8af500ba10c419f833d01ea4c0c58481d100522b7c4b489310906095c96740299b6236349b08b0d004e002c004800700521a249ba8f5d065e02e4543530395ea49f621892169cdf134c0058009000e133c563821515ea39bc19f80ed0cde22fc90b8b20a4db0b9498b4e6f801600240038ac726e60852269d25d093a1d740058009000e133c56388dd157236c410a8af524da4dc493e863f0016001c0048efd15ea017419f833d01ea181c0e884d324ea002c004800711ea4b6c1df89010d0a290c737867ca5b711fc23d88991311134e57a833d26c2134a93ec009000e002c45d8a8715ea4c2c34288b315be285c52d84251bfa0cf407a80070012002c4598adf26161a149b08b0d00ba240447e83bf0fb61f941db83b5156a054c339867505ba18343e885a5010d3bf677e8af4a4db002c0048007099e4c1a773c657240d39be574805d00be018467480070012002c4598adf26c22c341df83b11d7a240447f8ab50d0a1f6c33c854d010e0b943e944d3926624dc4b9874d0f5d133e24e8afb042a002c004800714b24a2c5849361161a0024003800b115e2a1c3ae84a7099e29742698a91134e178c344939289a74d8497e8b0c899f4d845868b090012001c005937f255229e400c85b7099e4d8458684a70012001c00588af150e2a444d389e70a02134c595933b1cde29f252cd361161a0024003800b115e2a1c57d92e914fa22b457f84a70172365c0058007001222bc54388ad15fe4d8458684a71dce006497e8aed26fe29e4267caaf2725127657d821526c22c340058009000e127458d88af150e133c52e877d115a2bfc253926d16124ba453e80b914b2179a936d361161a08544568aff094e001c004800b11522b7c4578a87099e29740f8877d0d123e1a52cca6f1a762962798c6891ef52c5602e800711e6120c0cb933c899f4d845868af5004a002c004800700524dfc954826f14f20064175876326fa22a44568adf15fe1fbc4638aaf164237742188aab1e61127610a937b24ba4d845868afb0ef2237455c8db1004e002c00480070052133c58a8af1116a0cbc45d8adf077e2bfc9ba8ebd1612127455a4b1595f6133c92e9361161a1de446e8abf1b7a2ae46ee821503e229643969361161a07c457d877915ea002c00480070fb649b458a87e515be25f44608b1126e60cfc19e8213045e090c175901f0906065c043526d800e002c0049361161a2bec2538b270ef24b1457d8af50016210c87d87550426090c12382eb007e3ed45758efd8c8a4a3a52cd3611dfa2c32267d361161a002c00480070032133c5938a590fde49d28aec49b0e5d29660058009000e4d8458687790032497446e8ab91bba133c59388bb1e122a1a267d25d26c22c343bc88dd157237747499361161a002c00480070fde2b7c45a8a59150d085692e9361161a002c004800725b62bfc93e8ac7099e00643b988dd1572377410a8afb24da2bc445a925315bd085657c800b0012001c93e8ac7042a133c00c929914ba49749b08b0d0ee6237455f8f63158626a49ad8b212562002c004800700320bdc015802500c2457429785310b56191c32792351612175453e8829236a1664955c40b126d45760058009000e139496244cf899e2bdc57c8009000e002c9818a87078249f45639361161a4b6c57f925d15ea49b455392ab269a4e3c19f833d1572378c84c832115da02e4111915d15d54d360048007001649f456392bf264b4d3457a530380be01740138029065e22d420252ab842a002c004800724fa2b1c01580250b8a14bc27092b0899f08540158027004a002c00480070052133c1978a8726de2cac9368aa725de2c2498192ab0b8a1384297530380160024003927d158e4b6c57f8af924ba2bd49c7833f1582371c99252ab95ea10e421b8086a4db08540058009000e49f456392db15fe2be492e9361161a2bd401280290ef2129c46e8ab9158637744d4930315da09ac113826f14f20bac6b689c901720c7457592ab24d94dbe0058009000e49f495944cf95ea) (ReplayFast.packedGroup 6 0x24c200dd27524ba002c004800700522bd40228af106ee2b1c9b08b0d06e629743bd88dd157e3d8c55c8db106e22be40308b1115ce006c56f823d07b222ec57f858725462a9c68384d30d222c246948a650b7e3bfc58b879125de4ac2683c587008a2bc4003800900162b7c0148af524ba0ddc5639361161a0dcc52e877b1a0e23722dfd361161a2b9c00d85bf2456162c7e052a38b0e011457888bb15fe001c004800b00522bd492e8377158e4d84586837314ba1dec46e8ab91bba3a4a2c3c04515e208f445d8aff000e00240058adf00522bd492e8377158e4d84586837314ba1dec46e8ab91b1a1f9447d8ab51de2161c553423d800e00240058adf24ea49740148af5008a2bc41bb8ac726c22c341b98a5d0ef6237456189a9157e295455c8db106e22be4573801b1d822ad4963823d245a2d1447f87ef0ff21ca42c38d2915f6473653285bd807e440499385048b0f01845888af500520114578837306e24d84586805f0fb61fbc58b88430f224a8c965423d801600240038adf00522bd40228af106e22be492e8377158e4d84586837314ba1dec46e8ab91b623b0455a806116220bac17b8b17108623fc3ed823d25962a9a11ec00b0012001c56f802915ea0114578837115f249741bb8ac726c22c341b98a5d0ef6237417b92c7047a2afc52a8729220214142c3808726c22c343fc927524ba002c004800700522bd40228af106ee2b1c1b98a5d0ef6237455c8db115ce006c48084d30d2647342de52c780c22c440058009000e2b7c0148af5008a2bc41b88af924ba0ddc5639361161a0dcc52e877b11ba2ae46d88ec1156a2afc6de8ddd11fe1f6c3f78b1710864b1c175872f25962bec2538086a59749740058009000e00a457a804515e20ddc5639361161a0dcc52e877b11ba2b04542837115f201845888791114216ac2e78b090372134c37f52c7a6c22c343bd800b0012001c83f8243154e084c7145275a4ba002c004800700522bd40228af106ee2b1c9b08b0d06e629743bd88dd157236c41b88af907a22b7c570c7fb07ae23fa1e8c045116a2bc2022c007001600240228b2701fe0f4457092749a83067407c488391061c7a570c45106360184588802915c235045678d1a9a8300a40308b1106361144570800b0012001c9638b17115a2b1c1cf88c30f2622fc5958d4116414b1e6ea8061162249749b08b0d001600240038d9316364dfc52e928d8eee48ca6c9c77311b92b869b08b0d15ea002c00480070fde1f9458b8ab510862b846c1c7931bf52b86456839e87a3001c005800926c22c3457a802924ba2c941be8379158e29743bd81f111ba2ae46f1831f001600240038045164e002c0048007164a0f44003800b001249d21e8d25d00160024003802915ea0df45639361161a0de452e877b11ba2ae46f18ddd03e201845888b6114b610943968007001600249b08b0d16c2296c1df87db0fde1f9458b8ab5076e0ed4421828b0fa2290c0a692ca808b4d84586802924ba2bd40058009000e0114592837d06f22b1c52e877b01bf237455c8de31cc5011605c9361161a0c6c07f8061162200a492e802b004a002c004800708a201141e892c71436378c7b18dbd146e2ae406f8a5d073e0bc45a28d9d16122a9c32e87950a6a16ac2e78ae10031011605c9361161a497402281f11b2602e46c185e69b3b129c6cb92fc9b0701142288029063603fc11c839f11d202e49b08b0d24ba01140f8806116221144014831b01fe08e41cf800b000e00242538aa70f2a367455589ff0056009429a85ab15c22c5c2e7939716112b869b08b0d03e20184588925d05ee1ddc43e82431052084c3aa49c98f2a00ac01284e50c9a14c2022c0611622497457680df15722b046e3804481bf002c004800715ea00a41c08ac700c22c44113925d26c22c3446e88c30eba1dcc3bc8b2b117e2c5c55384e51b062c82022caed01724d845868ae70056009400580090036001c6f18323220e07ac4e484a9094e12846948aa701be26bc3cc8b2b008a139408685310372191c58440df95ce2b8400d89b31a5226544d780df25194b1e1e881f3064d4b1636d860ea55b13c430a4061801600240038af5005201841c084ce80c3018499f528385e207bc1215197a6c22c340f88765005600940058009000e22a44748adf07aa0c9c50d8d3b1e0235b43f78aa7162e2ba62e7924889a7002c00480070d12021e45d8b2680c34d04963806115ea4d84586800b0012001c52e876509a62be43a3925d00be10ec36c8e6f126624dc41492a7259e00641a280ed14fa465c584928315d20efc91282e1010e4d9c1485283a4ba4d84586800b0012001c51c8a3b1baa3d8c46e8fc116361fbc4b18adea32f002c004800712da133a674cabf1ec63f02030d2c715ea002c004800714ba00a40308af106ee133a57bc70d0cf92ba60058009000e29740dc8b4508ba0bdc2058b171cde4a9c49b406189a62be457b919715ea4d84586876500524974574805f00ba002c0048061000e426450e8de3134e2ae446e8b1b070622b453e8aff01723c54553864d118e179459086850db219f4307819d19d1465e1e08af10016002400383c5116a2b7a7eac3c1167139be57a8009010203d499644d380160024003802915ea0df4267c8c1158d085607a83448053085457a800b0012001c01484d31642))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4084af98db23e6a57acf9b15e3026404a8ef495db06040ba83b895d74acc5954ae98afa1312573c5730aa5298e32c812a94b305cc0a849c9852e0b02483c7ef0e5916fe0bd81d08b0f21543ad44cf958e22fc562449d9ec63b420f4c6bd0ded01861ea890680bb12a42508a62804f173c3c8852e80371cb459e801a804b07bc00dc1e91a49002e1bc84251f8500262188db8800f01840058009000e4acc454801b001600240038adf00ba2be44a9895916362c2401286550cba2bfc0138afa804b0024003800b00362b7c02e8af912a62c6c0128afb2516009e0058009000e2bd400d8adf00ba2be44a98b1b093a0e0452e8377150e0e0c53e802726c22c34015c0b91b39009600d80070012002c56f805d15f2256458489531636255c58b802b004a2ba224ec01b000e00240058adf00ba2be44ac8b0912a62c6c4ab8b17115e2a1c24e835d06b62bac5768661099d127600480070016006c56f805d15f2254c58d88af150e24e44ac8b0907aa22b457f8957162e4d84586926525c623ca02ec0070012002c56f802700364d845868af500ba2c8449d893d127e2c6c58b8b09115a0df458a92e915fe22bc52e8a7d150e02e46ce8aa700bf197497f405d95ea002c004800700be00642c38b1b06fa22bc02e405f893a2c2457a8431003624e495b405d893a2c2457a843100c217fc00d893900be0174003833f256a101c23f91d7032e03e224ecaf50862001c004800b15be006c49c895112aa2c6c58b837d25520cf493b833e80c3006c49c8af5001600240038b2b00c22c2424e8b1713922b7c4a88959127e2c6c5928b2106fa10c42df92a712612726003800b00122cac0308b090036272498d8af89393001c00580091656127458b80611612006c57a88a9158e25145908f550dc64a9c948449d80c22c2457a801b00160024003895b12aa25844a48b1b15be2c94590837d0939018600d893915ea002c004800700c200642c38b1b11522b7c4ab893d26ae2c922c3c01b00160024003894f26962b7a030caf5001600240038061164a161c576837925524de456345bf95ea10bc07a833e8b0f002c00380090472161c56392bf0012002c0038061164a006c49c8af50d9e10c42df8e6f254e24d22dfc0090016001c0308b25003624e457a86cf1eb5161e005800700122bd40308b25004e006c49c8649260a0df452c88f280c3006c9b08b0d00160024003806115be254c58d88ad0c924c1457f88af15f62a1c1ea84cf14ba134e1ad8f14899f006c49c8af50702021e3d488f280c3006c0308b21128e4a92030c01b12723f4495c9324804f006c49c8af5001600240038617004e2bac0308ac7010e2cac947837b15f2254c4ae895f128e2b7c58b8b0916424c649754087801600240038061158e006c30e8b2725d62b7c4a984d3164901860138aeb0c2e006c49c8af5001600240038383115a4cec47988a915fe2c0c56f86191a0e2c2455392070f4e2be44ab8018804f185c00d893915ea002c004800701fe009c57f861f0c6618d43178b2b154e2c6c58489c9260a00640308b2511522b7c49e935680c3002c00480070032006c49c845112ae252c56f8b210d9e3f447bf934910b64c92013c027115a2c6a013c0070012002c4598adf00c2006c57a862912a624ec5958b2524fa2c8200dcaf500160024003801b099e2bc4013837706ea2b1c53e8635010d009e2678af10036185c57a8027004a002c0048007115e22ec5638aff0c6a1874575914f1655133e00d86170016002400384cf068e161c58d85bf15d622b457f8d0715ce2a9c584920715f20d6c57692bb0f5a4a622dfc5bf1606161c58d800b0012001c30f928a8b7f161c58d83470c2e002c0048007115a4cec57f8a7d1a0e2b9c1b0835d154e2c245768fd91649161e1a3861715ea009c012800b0012001c1af836306ca2c945768aeb229e4bc2267c01b0c2e2bd40158027004a002c00480070b0e16fc56386310c6a18b430e8aa715d62c2459580ed0256133c58884e50c261c2429644cf8016002400384cf0b7f161c00d861715ea002c004800715ce2c242df8aed26fe0e0453c8d07154e4aec3d6929926fa23ca573caf500160024003862f0c322bac5958383267516fe2c39361161a006c30b800b0012001c2df88a915be2b9c4798d07154e1e9c9428019164235d495a8a5a9a0f185c57a800b0012001c319861b255e2baa573d361161a002c0048007130a25b44c08af9164200643bb92928b7f161c00d8af500160024003838306fa29f457c86330c3e02e45538b2b1392465c53c4105820a118a2c3c01b0c2e002c0048007164e4c2c960806089a7018457a800b0012001c4568ac70c522bac1bd8ee680c32bd40058009000e2c244568ac7206618ec5758efd01da0dec98f4029a34a35ba00dcaf500160024003802900362bac1c18ac700c24afa1e8c85925910186003800b00124d845868af50052006c5758375150e0dfc52e81f106f62be41c18ac724ba1dec46e8ab91bc62a2c52d8db100c22c4402f805d08760f4458b884b1b6e24dc4b28adf08120f549128df921020684269929511fd134e57a843b25cd0f46003800b00124d845868af50052006c5758375150e0dfc52e81f106f62be41c18ac724ba1dec46e8abf1b7a0bdc1218ec7256108f642a893080370f4400d404592ca) (ReplayFast.packedGroup 6 0x2ace9788bb51c522ea432a8b9900ee01d403c8f451dde1e545c28b750eaa258417b8777105221545d287dd10ee2ab45598a8d135246d4205833d06ee47848b1538d8c76256c6c9538b892e14d29c2c34d06b22de44578bac9e3f23444628b911e3e2eb2714c84b1c514bc676e92f11ee926961a589a4a5e319545cc88c7174222a45d8893f1e7a1a2447e8acf14da4e145c48f1f25e14e1632a8b99270718ac77853818d1223f29bfc533091e13229bec78f0ea54dee3be803f06ce06e417b85b70dfa2a045418a0114a63d8c12591010e523b429bcc2a50556118a2b2c56b0aca1bfa875c655173218b431d8637171a2dc48758b88a6eb34a44d7801ca6b71d743bd935aa6e722bc5bc53578a9e13ac2c6860ca3ef08b48a8c21103c53dbe1ae91509ecf0e0c07c4f3d8fde2ea43c78f6e9dd7025c049826f03ba09b274ac07500ae3a54009828d02a13a5603b80591482053c1474e79892613c2532ce951d4d26d64da82fa8cab195473c8a651e7a2e3273ccbb51ece29945c68b910c7e39e2359c01302a119565328b8d0d66195431f8eeaa3b30f64738c693120129967388bb514ca3b7279bc6910946178a532ce71176a299407f86610d66232c7b38f369e5302540498057026604c405280d69ce329947388f671e513b9e1778ee69e532e443258e79813202545c889c10d9e1c6a738ca650d6647643308e9095eb27140844ab78132025c4258f2894cb299403b807500f22adc7388bb511862bd45d64e719192299255bcf6714c90c9e05c832694cb026404a807700ea01e45c889c114ca2eb4324935694cb2dc47388b9d14ca0dac5c28e7d12ea4762532cb9100ee01d403c8a650c6a39e449c89c11722026404a871b0c8e2e243bc88dd1572377473e8ab7176225c49298ba89ce327045c88099012a01dc03a807926e62e245b88e711cf224e431a8ab7176201dc03a8079117e2ed44b8897517522e1445c877f22c6237405c83d523ed39e64e08b910132025473c53738c8e4d5a9b8c3c511fd39c67388b70a6df0f5c22d4cfb8a9e19e2578c78d19f52ade7938e7d156e01dc03a807915e14d863ad875304b21ee29adcdfb16e94d5e532871aa69b07c48b1534b835e1be29a4c2a508b54d160a783baa6831f94396533f894e2e2299ec7ef175129963628f9a8b7729942dd533b8fde3b4c39553378d124cb63ef8f78a64f1f949835325a662117298fc6891ea54c6e3ba92a2a633053c34053179f5e1a245558db11ea54c2e2db84a710ea46bc39553078d1218ac7364f418132025c3ed87e51e814c164228ba49da734ec56888fc9d53025c04a8ea895e32bc47cd4af59da62bd28eccb910d9e4762786cf451e194c0e241842b080d4bc64648b90a5df3fc411852eb812e024c113837f04d94ba604a809300ee01d403c813102560e2c056916325cf0f5497d52e3826604c405280fc9a4b07ac692523d8a6648f429a52cf884a4b3c0b88d1ea59f22e4031842506e20cbc19e83b5076e07840b7820b049a11ea965c311113d399e3be81f11cce4262964c3eb07694b1e3ee87c0a583231c62552bf86824d1419f52bb802a034a95bc28d0fad4ad61f383e900d134c63e582bd1a622c32959c43d10ba24da957d2af0cf219f42a6814d23ae4ac614583b505ce1f4a957d2af05164ac433b854d076e069c8eb52b18fa21a042d3814d23ad4abe1dd86770fad4aa647e89010fea0f3c4d952a785ce113c0418868a54b255c7e652a38fba3a3a94ac6db2527052c33e52918afe0604034528f92aa35d280dc16f02a11c062e7879116fa1394323901b25221c0494792930992100c2be92952532475c368871b032e184a94cc84d0d9a16a294ac84f0eb20b5c45052939afe27840d286cd23ae213c89f4701a5222df43c884e50c8e173c80d928f0af639243568d7f13c201a40d287010d9a475c1818e46a5232df43c884e50c8e173c947853322f2387c3ab884f23ae1b4430980eb01e201241108034a51f005c3a9860d0eae213c7375285951a1cba93bc5cf0ca61c6293ac79324cb08943aa4ec58ff23b1292fc43512661b7c610525d92d237cc91091d7249b1b8c915c435126548864b4920990c2481e2198930a3bb46fc34691bd1ff1475e5be800f001a004458e51a592fa0c444535197a29e31844a38ce6a29f24ec4a98c62a257173c4c38722a24f008c0108732a1031d548408752a207137c01d508d8f22210c87d87552103137c116803aa0ef015455287fc9c3b20a470e5075a4be19f2706c6190176413c70685e4a0db2dc40078011001a29f2827c1b70d161be2819c17d01a140364158c0c9fb3326461c8c9118a2258485f4fc79266412c1a24efd91a23bf27adcc0b119e2fe277ec8cf19293bd62908e4e95e3259c5784e8592ba18ec1b58d93158626a48c788b516f13a0e7428e829dcf0bd46954ec790aa1d4a003c00724410ff600383fc9cdf001c8ee4ddb800e482269ac007249934ce00391269a0f001c8814b6d800e44aa5aec00720ed2cf6003908c80fb001c03e4b21800e413a58dc00720e92c5e0038b5c80f7001c03d4037800e00da03fc00700fd00e60038038962b001c836403b800e00ea588c00716d9205e00388168d63001c3584b0d800e3f1a584c00720192c0e0038dda87ef001c1fb4aff800e34d2034c00700d12bee0038d329023)) (q (ReplayFast.packedGroup 6 0x1e442a88b311762ec48b186f5092e108c32a8b9912a218ec06e8b8914ca4d6c1138e9f16ea2ae40f88d988deb22b45d68655173222cc5d8895101ba2e249c786f511662ec49788bb510aa1c9404c809300ee016403c805b0ea641c43ad852d0f322ea45b488271d2e1fbc2a887d315723a5489a81e11b6208c447f83bf1bf11bd603b807500f212cc26f84950a9e3e6a211cf1f16f9037632a8b99084625e45d486f5175a03745c2896113ae2ec47ba8a21894e1626344933a832701dc02c807900b621543e987d10eaa1d4c2498221226a13bc5208551029e374206ec6f5175a25e45d4842303264bc45da8f4516fa4e145108b75007e162406e8f3d13ae2ec22c4ca2116ea4bc45da896f012e025403b807500f208f42418ba50712458c0f88df523c1037637a8bad14422dd49788bb51e8a2df49c2845112f22ea42118193081610ac5c089d7176203742c44a218e4a025c04980590f2e0e4c775826f115e083a2c4c58926e50b2e89a87d281bb19545cc89550b6e2c8c0448ae51436285450c8d3b1ec628845678ed710ea0ccc47e91bf0596037434691dd0e5a1cac24d802493af3c9c37ac655173225e45d485b708464bc45da895b13ae2acc5c28f0f12d23da455f8f630dea21d44148a968deb4bc45da89690fba1bd45d24ab3a5e22ed44eb8655173225e45d4895b0b6e108c31c807700ea01e40dc836b1ed22b0454286fd0d722acc3ed87dd174a21543e9893708163a145c08d0f1f352ace7508655173225e45d4895b0b6e06e431c842306d63da45608a850dfa1ae49788bb513ae2afc7b18875105224dc205843b1d0a2e024ebc655173225e45d4895b11a616dc211863925e22ed45d887ef13ae2e144c981b906d63da455f8ac11ec62a1443a86fd10521ae449749d78e4a234c27b897913ae1ee49788bb5118a3a745be49d792f22ea45d887ef0caa2e644ad85b7084618e47538f69157e3d8c52a887510521d4c2668507007e3a8c5ba4979a5e22ed4425823b175a25e45ba87931d4525e6211897912724bc45da823b175a25cc5c2836b1ed22afc6de8ab91b1a25945d88193007e091c0f88b7913ae28ce45d8b8c941f26744e880be93af19545cc8639271125e69788bb504762eb442584230caa2e6431c81930132025c452879316ea0db401f89d7012e02649788bb5109622943c98b7511461f6c11d8bad08461cb474989791719275e9788bb50caa2e645498d3b140a2afc12388dd03e2257c4a88f2b16f22e141fa8bb092f307c445d8b7888474bc45da87790eea2eb45d4823b92d62ada0c9d2f1176a084c5598b8903261d743ba8f8b0ea9064e0c98b7d0426108c3aa823b0f1e3d1a11dc19316fa08ec7a346f5935608f211dcba90dea2ab432a8b9915662e242db821325e22ed4211875b099a1d540c98b7d270a18e403b807500f21e5c5ba803f0a0e29446ee8de313ae27ec11d893912c2255411e8b85176210ac4bc8b810b12458a4fdcf3d08ed08ee10987550f2e2dd432a8b99171216dc43f823b223a3dd24ebc65517322ea42db8639007e141c5288ddd174a1f742c78fc510fd1bd632a8b9915662e242db821308461d6c266875503262df49c2863914a63754283938d007e3cd45d64423a5e22ed40c98b7d270a2acc5c48655173220a4425885517522e942db87dd0b1e21d42118aac8b1f19545cc895b12aa2eb423bc8a91761108e5468dd526364e3479d8b8c832719545cc8ab317124bc45da8193175a3d147778b8516ea1df42118829109621545d48ba50b6e258417b887d155a2a3498d8f7488472acc5c48193175a3bbc5ba803f0efa4bc45da8f45170a19545cc863904261d6c3aa84cd0f1e2ea42db896126f6141c35c8a531efe2ab45d887ef1dfd064e9788bb508462e142188ab31712064c01f8f070ef219545cc863904260d1406d847713b6294455c810b271a237437a8ba90a0e212c70c4477832601e403b807508462e1410992f1176a10c419e837122c607c411c8f0715662e243bc88d301fe37746f185891702163c23b83e51b6e2ec499e872c8b1f4bc45da8431068a1c944eb807500ae01e402d8ea9244a0edc7b9897302a603e43dc86d90cf21d549ab8f488b1319545cc8b6122722ec44598b8c88472acc5c48193007e08e49788bb51e0e1de44698655173218e410980ff08a206e44af8f6915822b0c6e389a90216036c1a28341081610ec1cf845d17020f149bb419396ea084c9788bb503262e1410cc4311ca9064e03c807700ea2dd49c9916325e22ed47838ab317121de41988655173218e410987471646022457281b912be3da455c8abf15822b0c6ee8de31ec629546e38a8513524e541a280db020e042c75a80b9171a4e5c168821913f227f44f189fb141e28cc9cc8193084601cc1e08a8b0b22163c2c484631d4a140417d91ab1a514e663bc86551732022457286fd230e13ec4db81f30e5d4e5e32a8b99037211741ea88b317614e5632a8b99081610ec8c78b80a7274bc45da8f070caa2e64109809701260dcc136833d0f26102c21d843117522e045c2895b271a2b0c4d4916526ef22d45d84f07868e0db41b58b7526ee2e12559c2131e3e2df4532cab3175a299432a8b9925e22ed47148ba915662eb49c68ab91bba4e3c9788bb51c522ea404c80930eb621545d2858d1e0e3ada9c7c4e51d0d) (ReplayFast.packedGroup 6 0x10204ac041012a275c23b409580824bc45da896312d64cf45d84089a6622d5202bc34b1f25010606e8b71175a23145be88c3172203b44608ba121d64bc45da804100ae25a45c289651752022449c807700ea01e404a834706ea0dfc46e916316ea2ae455f81f105ee378c6de8a8b04862e041098f84812b03745b88bad118a2df44618b9101da01049788bb500ae025404981310b1a242403b8059067e0d04494843b059504460ef820a80af01045d680dd16e21954088886d1326108c0208655022221b44c98bad01ba2dc402b88c511862df49a98b9080af0bec0208655022221b44c98bad25e22ed404b809500b2015c20389ab08f50bee0208655022221b44c98bad01ba2dc49788bb5118a230c5be8b9101da380a088c041175a4bc45da8ba912e62e14088834706d20d545658b7482232eb43118a3300822ea45d880891272237455c838b14ca010449c92f1176a25cc5c282fb0fca2e9408880dd16e22eb4519808911ba2ae454b8db1110a223c3e9872500b224046e083bf17020a341058ebf065d2a5e6c680dd16e219545cc80ad019e2e3434485e4871736c46c68ddd01ba2dc45d68623146601045d88ba90222022449c87ab07162e245328901077e22ec5c68d6d094e07942f580ad065d188e0208ba9176204449788bb512e62e145d6807700ea01e48b1835f07aa188c54b81f116ea1e4c73a4a9781122eb4020893911ba2ae46f1831e8c4701045d48bad110a19545cc86230c6e2e445c4913f1ce90bee08892f1176a01044b98b85011224e45d688c51182230c5be8ba1172243ac3c982fa82234bc45da804112e62e140448939175a03745b88111118a23044618b7d17422e4497590eb05f72dd41b4899711ba2a5c5bc4111a5e22ed404c80970fb61f9498288a081132eb406e8b710eba1d843bd8ba116ea4bac7504041975a4bc45da80410eba1dcc74182fa80832eb406e8b7125e22ed404b809500822ec40888089070e26ac2414089946619545cc895113ae2e140448b7506d22a5c46e4a338caa2e643168a3294cb19545328b98811303745b8838b01120d54565cb7d01ba2dc446088c317422e4455bc227156703b41a0408981ba2dc404486551732254455988dc811319545cc863701122e22559c655173225444eb8a97957236c432a8b9911fa29963448a32822319545cc8bb112a2275c9788bb500ee01d403c91631ad604445c283d5159619545cc8951132e2dd406e8b7111ba230c30b88c5172234dc974499787aa48cc37acacf11fd04469788bb501ba2dc4088842386f63a82088c097012a016402b9303090901065d68041171222d40888b7511662e342118ea101ba2dc49788bb506f639fa211c07900ee01d48b18423175219545cc895b25e22ed46b5862d1b262ae46ee91e1174a378c5c288c521322df45c0843b047a39d2088c0dd16e204441bf8ea0822322d437a8ea111660442489c21f0679044606e8b711e5204441a082271ce91bd606e8b71012a024c755813281130e2c32a8b99012a185c3169019019e2e32020cbad0caa2e6431b8423175216dc4ad80dd011201dc03a8ae500f222cc45a8b8d22c6129c74f8ab9157e37746c68a550a123a4c3f98d6d03e201044d790f90bc5108e9788bb50caa2e6477d88c11742265c3c88b890c6e244c5c292bd1d410bee4fd8ba881bb0bec9788bb50caa2e6406e8ba10dea2ec44608bad12b23c345c242fb85f61bd45d889d70caa2e6406e8ba1084634ec4608bad15a223f43448f7493af4bc45da87ef1e822ea217dc0dd17424bc45da82fb12c635da17dc4231a762b4406e8ba125e22ed403b807500f22ec44608bad12d625bc5d48b85115e2cbc8b142c988ba118c16482fa920f10ac498442393ae1bd45c6890717524bc45da8bb1084625ac7a089fb0eba1e9c99f872a93f74bc45da87250132025c45288451c81241e48389d7915a108a483c6f5176203745d0875f120e07943f786551732025c049807700ea01e45c69307171227ec21188af11d2275c8b1826f1e022dd2211c423175927ee32a8b990dea2ec406e8ba10ebe1fbc9838b890e56125c4838099012614d46bb89d780ee01d403c87ad115e4d345ba46f59e4e108e73a80dd88462de49bb86551732275c5d680dd171227ec3cc8b7506da1e445d4938d157236c44ad86f5171a1a24520c7ef11f927ee4eb8bad0dea03745c492f1176a03fc3928655173202640498ea71482212c42a8ba914ca2e924ebd373084703745c489d7175a27ec5ba8eef084527ee9788bb513ae2eb411d8ba913f61bd45c687771cd1275e9788bb513ae215437a8b8d0caa2e6406e8b8901fe1c94469836514821e643c88b75175207c49c68ab91bc63c6a520c6550132024c02d87531bde137c33484c90a69275e37a80dd17124bc45da87250caa2e6404c8093174a29045d6836513ae2dd43cc8eb1175229963b9938d0fba2ae46ee872b0b1a4e2a520c7250132024c02d87950b1a4dfc29a49d78dea2e3406e8b890ef6275c5498979943e398a37ac0dd17124bc45da86551732026404b807700ea01e44568bad0c761bd45d2897914ca3c1c1138b750ef622ec8b189d71a762afc9c688dd175224e46bc49d783e24bc45da8099012e47843968ba90fb6212c3c888a092f303742118b888deb22b45d680dd17124bc45da807700ea))) (q (q (ReplayFast.packedGroup 6 0x1d0c6678ce3116222cc45a8cc5191230443a08c750c3627041df85b917e6037404c837918be0f04623843b076e0d140ce8f7301f116e64588cc51166322463a84a7116a30441a381f113ae1df46b6837b152234ec6ee8c5f13ce2afc55583c1188e10ec4fd893912ca16e466e85b705ee140443e84cd10524d823a0c8c3116a30444598c891162331458c88cd199e2eac1a384f70e8207c44eb80ff06f6317c4d8840b08760cd46238e290782426466e8a1b142a378c82182f71a7636f45158a3708b21cb48e5824b0752056c3f993749363230c4588cc5116a30440f888b31912233466785ff13f624e44b389651212243465c8ceb19ba410c17b89b11436285469d8dbd14ea47841218cd7042621541a2875b126e036c26686b90c0526c658c8bab2132433c8838c47076e26c466b83d110aa24dc3e881a10b3e26aa4d8c2f703e21f748f08a931bba2814555824b1dfe00742da89b093f733140f88931047a20a44258cd719ba410c8f08a891526356450f8d67063e426413883bf076a311a4ebc239116a30444598c89116233141cf8bd3086225a4731823d257a286c66b8cdd1a76410c8f047418082230c4668ccf17e603743cc87570eaa33fc2218741068a249c485819d0cfa32aa4e0c347118617fc2538f15248602645e949ab80820034008800f16211d0e02088c311a2188c46688ab115a22a41bb88e3070223a44738383198e322c6688c1317ea2f54024861f1cc602e450e8d9d134e31dc2f384970a621d04221833519fe1d523a0c041126624c467f87510cab06941a24623985e22a4616458d916a30444588cc503e225944868cdd076e410c17b8c4704862a3c84c40dd97e6089c667409987060dfc5f288c317e5025e06280aa812701046f44079801e341a03bc8d306b61bb427b801d049627fc6de8de3157e230c46e862d063e0f5403b8079116633448968c9c80f3320c8968cea80ef2f0c4598bd480eb339c02cc8c91939010603c807500ee19545cc8041173a2b2c8b18059116222dc5d88b8d12b21a244eb8acf1ec9016602c8a6480b71a2487b4059970a01645ba88c511822df43118ba080b301e403b80751596458c5c286551732026404b83630e8228cc5d889ab12a21f6c06e8b8d0c5a016474f87811381016632a8b9913561f6c06e8b8d0d1208e40208b9d1572363402c8f5f0e8901664d587db01ba2e34565805b171201045ce80990126016403c81e50e8608245a085350a5e005c2c687d3174a2dc44fd8b911db613d25d2cde300f201dc03a8acb1e36458a5c0c6891f592b2e02088b917391d060208b9d00b62e243c58e74840f0f540c9c349063d016e532805b159601045ce8099012e39f44608ba10f0e340202dc05b176a01045ce88ab1db9016e0208b9d00b622ac5d6405b8e82081c5d28e75032613dc0208b9d00b6215468188b70985081e5d48041173a081c4588bb08e8301045ce87410325081e3ef89aa832701045ce8099012e081c45888ab17622eb44d587db03261dfc3b68e808327081c0208b9d11622ec44d587db0caa2e6445b8b8d0d1222ac5d6863712a201e403b80751172458c04c80971d3e2ae46d88e7b170a064c4e0cba9114e25cc73e419380822e744558bad1cea01045ce88ab175a22c45d889ab0fbe2e943ed8b811382081c27b8d0f032639f2687c041173a22ac5d688b1176222e44d587df174a081c3ed874516821f4c42a8e7c9a03212c4504b8180822e744558e90840f01045ce820717222e047828bac9703081c7434b7988760cf2103c207175201045ce879b1cee2eb2591c0ed06ea0d02565c041173a1f6c40a8aca95cb00fc6df8f1a840f081c532cbad008222ac5ce42078eba01045ce8655173201dc03a807912b618dc5328dd511ba081c8b1836316ea23043c68ba0959726ac5d842078caa2e644ad8637040e2e1446e88c1117e23145d08bb516fa3c1c7888e02840f23740208b9d06be0da41038b7894cb39f40208b9d116219545cc8a6515962a04469886d00822e745d889930fbe2e945728f330d1222dc5c64ae58d722aec73a4acb94ca28cc5d887df174a2b3c54086551732256c0208b9d00ee01d403c88b711722e348b186891e32285c35c8b811cfa10ac49b88551ce92a5e00a815094cb26ac5d88a33808222c45ce49fb8132024c3278534935701045ce8655173203745c6868911562eb44a889ab13af19545cc8041173a22ac5d6862d12a201e403b80751172458c3448a6d1baa3a7c46188c50eba2e444608b7d21e22e845b892eb225a2dd43c28b8893572b3c47e465b8f0643a2103cb75040e3b32311c041173a025c049878d1cb9163e49f88fc88ef0f2c97d442381720d34190438b878a2d5217dc95900c10b2e2778d0084770f2c47f40dd808222dc5ce4095815a371c0864041808222b402088af25e22ed4020823b12c62ec432a8b99171a1a2449c896b17520e2c4b78b85012a03745b8807700ea01e48b18f2900c20e5c567928d16e908ee9788bb500820bec11d8ba1059627ec3d38b891762025432a8b9908464c1c5c64423915a010217dc041115a0b2c5d88ba90082163c1c5807900ee01d417d9163012a03745b8865517322e347948689072a0e5c5c28b7500c207c43bb8e448717010406e8b710caa2e6430b865b0cc62e347988b8885f722bc02042cb9152) (ReplayFast.packedGroup 6 0xcfc59787ef034a2b3c3a18223251a2fb26bbc8d1119a309c4568c83115e302c4fd858d1ad624cc6bb8ccd10a61d0c36a81a519660cfc1c1837d1af32f347b78c589aef23342c689fb11a2309c6b58933105222ac65f88ad190622bc60587ef1aee32cc36a874305ca0cf41c0837d17da31643bb8d009aef1fbc4668b9f16ae23446138a210d1218644aa8c6f11fa2b3c5468a6d0bca45148788fad01762f3402e866307061cb43ae88f29ad722b464188af181625b44b788e31966316419e833f1ede0b945e680e90e8528864aa8a209a0f0d846834bb58fba2ed25d8c5db17612e7631d8b9c90cb1fa4927486390c6021443240438122010a6a0c775261534de1ad927e9a1f1fbc9524a218eea2882683c77d2271009601080249a03255c99c405d804201725dac94b24612ec63179172975b25648b74ba992b245925d2c08d23152e8658790e6973b0dac6f3438b92ae0e2a5ccc35b1fa91aee31086ba97230d6c8674b8d8eee472a5c4c95d24692e164a691908b6318ac2d84b7d8b4e41ca5bac78520fd2dc64279274895725047b2448b86f24b320c6c48b095502860c680a0966f0b7489a4aef8b3a39e2565c0a9242927ee45588cd197e22b464187410b1a27ec42d85a50b4e166c4288ccb1266333449c896d11be238465986890c323dec9968c6f151f125c29549fb919a22bc60588ab197e22b464187410b1a24c449b893912da25bc46f896b11c2168c2cc8cb318b233343448619165e3dec5678c6f14da46e42954741915e22b4455858d119a23442058741184e320c65f8c0b088610c4220843b18b231043a189fb151e33346aa896b0da632cc344895924ae467c5678bcd14da28647d69099094e2fb47f98c6e951f23342c6874111a2309c4fd844308821d0c547892f0dba3292547c8cd0e8222bc60588ab197e2344613843118b210ec620858d165e2b3c50c909917da29b44ab844308821d0c4568c83081625b446f88e119661a2430c919f1ef63eb45e68c6f1467125c02385310b2e14d24fdc44308821d0c4578c0b086231641ea843b188222ac65f840b125a16844288ccd165e2b2451583a9026a1a0c65247438082003c006801114f11d0645788ab0b1a23443a08c2517f21d0c414885f10c221544258929125a475c6148c2b24be067c60c8b2f15a22a746b085370d0630823a1c8af11a21d045fc88ad183a22ac612840b0b1a17fc3a189fb086a10fc0cc81a7034630647dd892f1aaa0f5449c896d11c623846158c230fde467c59b8bbb015a04b24fdc9ab012610cc3aa8c190f2e1e541ea8bdb09a6306a3a1c8ad11a230744558c250b1a2a3c61589fb125e24e44b688df18461d4c344861909c61d0a4fdc8d1183a1b4c2d186dd18461d4c8b0861912aa1e543a1cf7b18351d0620588af0b1a110c218844108761d043a18a3313f62ff2519c9ab151e160c45788ad115628cc6008c0f17b22bbc5988b7718122fec3f789570eee0bdc1e29371254a2b3c5648ad5151a28ac4d4872b0e5a0ea41d3845f095207bc167815b030e34aa3a1c0410882110c42f8743001a024c4738ddb068128ce45589ab151e2b2c5198beb187e330c4ab90bf146e36c492b8d1b196240fc65186c71e5d2b2e45691f117c630dc643835b12ae35d2547cd550f1e168c3a94a33915628cc56587530b46138c4978d5517c238ec49c896d151e2fc2565c75d0f1e237c3ca8bf1125e2f844ab86d3151f28845f44a3387aa07c41ad8f15063e28645678b2f14661d4c3c7879518e528ce2d184e31aaa31ca4fdc8ad115616346278c5717be07c42dc885f13f61d4c2d184e3125e355471d8c4d127225b462e8a2118a927ee42f88ab18ae22b4627858d0eba237c3ca892f189a1b4c36e84a70c3631548b08f868b730104007800d00222c922c6c8cd11a2230c31185b90b1a22ac45688a9115e331c6458cd1182628cc21889fb18c128ce02088a9115e304c4568c8b1156331c19f833d1f8608bc1168bf51466217c42a884b1a0e336466f80e90fba1ddc532ce6917a928ce0208931126e237c0d287530b46341a4fdc443088210ec62483c10e822fd41ad8f1518ee1e543a189b19c5a26aa3a1c04110be33fc04987568e83010411387971465163602085b91186234431188cd199e338c45888b5198a30443a08c750e86317c2c6840b088610ec62389b11c5233744fd8bf30f3228ce6fd8cff0ead27ee1e08cc503e242648218a1b142a34ec51591e10e5a0e9c66b87db04e2275e42a87d29363230c21d8c470886317c4668ccf0426024c06e885f09c607c48e390990ea641c450d875d252e33722c6c8c311a2188c2dc88cd199e338c3a18c5f0e8222d460888b10bfe0cfc19e821301ba471c4fd89b10b1a03fc4e0c0a91a811d0e0209221086225a47aa833f067a24c40d289c08e8301044618ce3116a30444598c89116233144668ccf0b722344311874103e21df46b68a93140a287c7318bd30e863eac910843112d20cf449889c1845a217c68347439162331445a8c1103e2317c8e39099188e10ec5bc89fb0426259412182f719b91d0602088c319c622cc64488b1198a129c45a8c11119a333c2dc88d10c462fcc06e8fc306822de422184310882311c62f83c10e822f4c0728ddb10be1d6c2d1859d125e242c33c8caa8e830d7492145b99186234431188cd0bfe)) (q (ReplayFast.packedGroup 6 0x22a460988ad19162a3c30690e10b4a2f544978939233d2a3e37088af1152304c4568c8b0ca223845ea892f233e21444b08cde946716343a088ad115622bc5198a8f0dc2379c4678e2d1ba224bc42d88510b4a168481f860d0c2e19443268e431c9632046438c1d1802319464284311f5e313c5558db1165d392e81f86891c9639b46618e759982255498b4e4b98362ffc5e084311ede3132721c617115a22ac63f8cb11c9639b43428679194138b6370840b115a22ac457893912da25bc4b5892911c218342ce84e11c8238b463f8cb1180e315465b8c6b1a3634145574e2d9c5a32046438c1d1802313c59790e107aa2b545e189a9205d38b671693071812315c6128f6f21c22f2a720c7db0fa240fa716cc4d18362ffc7b790e11781379e5198a8f0dc222b44558c83197e379c4b6896b11c232cc666860d144213846374de79bce31644568c83115e302c5198a8f0dc216346e8892f196616947b7860d0ca22f326f3c041115632fc4568c8314662a3c370858d12de48746e8892f0c9a32cc4288c6f14423332547ca330b1a2a3c6f38c59086a10cc3a14de7915616345198a8f197e22b464188af1816102c1ea8de7127225b44b5892b11be238c4708cb3199a183c7b787ef1a6e28840d18bcd17da31bc0498743008e385616c826c9bcf22bc2c68a33151e302c5328c2706920f544558cbf173e2d5c4568c831ba232cc34489591ede3d945e68acf14da28640c98321220e07c40598bed00ba0e5c7f285e30c5631ba6e8c0410c921b3c307892f0c1a33e60d18d56951f299445688af119e2fe460e8cf90126475c21982e705b210f460c8c17151e308c3678d9992da24ba547c8af17f222b460e8a8f115630947b7925717762b3c5468a1921322f6c1cb8d9912d6237c615826703ca37326ccc8f31fca1ea460d8aaf185533e621a81a30dc630643078a8f8c9219446e88c2294cb010422184410126003c008800d162a376c4748340946701042c68741192a233c60f8443088228cc0078011001a2caa519c58d0e8232544678c1f086231444578c03115a31ec4558c931466216c42885a50b36379c4948c9719322ce47218b2f159e2a3498d872b18ce125c7f987ad0a562f147b78e4a946716343a088ad18f622bc6018c95119e307c2188c5113f622ac649892f1aaa24e44b688df11c2326459c8c911c8628843448f6f2676319c5198bc493f71b74647458d915a22ac454858d13f629946498c7b193a33e436985a30b4e166464889310d1224e44b588df11c232647218a21151d33e62c688a913f6299464e88ad18f622ac6498933126e24e44b6896b11be238441485a50b36379c6488c991a821a247218a8f98ce2a3c99d4a658dc224cc49b88e10b4a18324fdc58d115227ec6cc893714ca327436c8cac94cb010446988af115622b44fd858d14ca25b44b7896b11be238c67c8d99126e238449c8e15067e069403c8229044639d47168c03181e301c6048c0121a2182c3af8a210d12012499d8bff092e14c2716c8ad11562ce48688e2d17be2efc62e8c57189e1d7c7344e2d915a39047168be29c83346c5678a8d11563c0472091f09ceb1f6c936903e9c830f5468d8acf151a286478091a3179538b65f48f6f176d2ce66498c5119322f941ea87ef06b62ce270ac8cf184a2fe460f8c231856307460c8dbf0d121d7c3f78a211ede0bec16b8c1b17762b3c54692331b9a2f6c0f2804704dd33e6467833d184a2fe46118c2b0c46307460c86890ebe1fbc5108f6f05f6306c5dd8acf151a48cc6e68bdb03ca33e26ccca6511c2238c46f896b12de25b446788ad115622a445788d31052249c6cc8df5067a30945fc8c231856188c60e91d718321d7c3f78a211a020b6c7b78c1b17b62eec023826c9beb0b9403c4d999b3232746178de981ea183a6cccd990c1e03d40758bf91846307460c8dd19ede2eea6cccc1f18f6300c6488c51067e03a47b78bc494cb233c45688ab115222bc498893314ca324c60f8c7b193a300c6cc82e51bce01e40d2833f07020e0c5f28dd1178901e602080789bcf1f943f78c97108a32626ccc041115e299460188a9193a22b463d88cf183e22ac649893312620cf41a28381070606945f28fc7178a1d940068e6910ba214c81f4a65926624c446788ad115622a44578dbf10ba214c1728d99198e322c6098c2f19b2337c3af833d0fba0e041c18a6517e9366649882e510a6217446788ad115622bc6cc903f1986321c6078c2b067a0e041c18bf117a237463b28e689b7f01043719095001e00348eb8039006e0d126ccc86d12661b647e88931119e22b445588af10ba0b9481f8d991b7e308c6588c07067a2cbc8654dbfa2c23bda6ccc8ab10da40fc4678c21159e2a3445588af067a0e046518c051e022f9a4fdc58d192a27ec4998d6b8db232924fdc9fb115632fc4548cd10b1a32544568c83115e302c4b6896f12d623844938d6b19663164666860f0c1a309c5108b2f07aa3dbc6378acf179a137450c80eb01ce29e40c987431aef079483d49fb915632fc4548cd10b1a32544568c83115e302c498893712da25bc4b588df11c61b8c6598c59199a1d0c5108b2f07aa3dbc6378acf179a28648688c27032607940f88bed008e38522c6c8ab115e2344466858d13f6302c6138cbf1aee24c449b896f12d6238c62c8ccd067a) (q (ReplayFast.packedGroup 6 0x3a8645788a9182622b460088ab181241fc2c68c0721d61e3c3ca8c0f14422ffa2c7c8af1d8e303c2c7896b1d421634425878f21d624c2793c2710f853a864578ec7181e163c6aa884b0b1936b63268aee8b1f22bc60a90ab0b1e3dcc79388af1d8e303c326860f0c1a13848b181971d42301c4c08dac9d433c9c2c7864d0c1e22bc7b9860d09c2458c0ce8c151a32302c41e88a9182622ac604893f1e5230122c7c8af182a4034457858f180e22bc60a8ea121553ca6341867d0a6e1a146b08d5b1ef93a864578ec7181e26043c78f731e4e1eec70f864922c6183c306819d032e13ac39085cd0aa63ca22c7c8af1d8e303c3c788ab181222b46008bff094e3dcc7938c151152304c3f287bb0d12163c3158acf15a22a345368a9d0e561cc47d685eb0efa079460180ad17b2387c602916321d245bc0ce86830cfa14dc2b88d610aa620a42498ea0a2df0104307861511d21944275804b0076088413550e981e2052c0554f73915e30547638c0f1ee622bc7638c0f22723052793c8af182a43a44578ec7181e45bc7939163118e168c9be8c0a9ebf22bc7af516fa1d222bc7638c0f227322bc46388cb18162fe43c79135845e1d52874c8af1d8e303c2d38f2722c63dce463884f18153d8645788a9182622b4600868921d13c9e45788c918061b6c6024ec78f7622bc4368f611d8e169c793886310d244e404082e5226a1d5c5ff84e518063dcc3744f279ec23b1c2d388af0b1a21848b18f118dbe3012763c8af1d8e3c44519896d1e4e300a8b2c2e7115e1a148738c050b4219f40cf91629e233d8441488ab115e30244548c13115a300460a893d1e222ffc253931b0eea2a2499d8d5921ce14dc6b04f11915e30543dd8f6110da218c763865d1a3242aa763cf6110da22ac4578c091152304c3dd88ad1802301c5108bff1d8e305443188c92336300a763c8af1152304c6038955115630244568c010d123df45698a85159e29b45108bff1d76300c4de91b91d8d3aee3268f10941325543448f7d15a22a746b38d611ec62b3c54687e526763aec43a8877094216bc1628a089ec322bc7b090cb9816231c2c68c14a0ff22bc5198f7318053d8645788a91826432c83f8c151ec224e44ab895512622ff460381a708661b4c8b1507fa19622bc83f9135915622bc60488a9182622b489a8c00a27322ac4578c091152304c4568c010f2a2ffc89aca2121d3301c7b98c050d8a300a7b0d0cb115622bc60488a9182622b460090e9126243ac3ca8bff14423d8460350eb834e1d543a985a3012543a645588af181222a460988ad180225b446f8c070ea61a245108f7d219f2ffc569919d150a26f2865c8af1152304c4558c09115a30048658c15125e24dc4b688df180e1d4c5108f0f17fd432e45788a9182622b460088ab181220b449e90cf1ac214dc8738f7d15a234ec86550e7915e1a1433c8c04a19f22bc4558c09115a300454d8a8d21974c6c83fcbff20e746748554ea1915e30347508c0b0ea6237c3c7892f181e20b460a4ea1981a1d1c41e8ea11aaa3052806c8c718153f560ee92d304213f16020814f028e05342a685470a9e458c0348a8705123e2c3e982e720f63e4e15d83b49f1701042a78547028e053c0348d3100f93dce45788c91ee53d7e7c58f5f22c53e2e3638c049ebf22bc7af4f758456078a7b9cc151ec31b246024f3b9e7624e445788a918263d8445788c9182a1d044984f619ec223346054f618b4e3d844278861181e24f460a4f61a2c63d7e3658c049e7722bc79d8f49919230527a3c54d1e8b153c2774f419bba363439588f70bc53cf602087a70b9e197497f8719072a0e4c02492490a66123c7244f358f4e3cd279dc9391e4d3cd632e852a9e531a0c6024f1f8d7222bc4548c13115a22ac37686bd182a30147428ec7127225644aa8933125e2ff4607885310a210d48b14ec7915a22bc60086191152304c34488ab18123ca46078f1f0fde3c9c46f88e10a562ffc2539307265a302c7638c0c9e5325ac793c741126526f645788ab181222b460088a918261a2460189a71f5a129c5ff86190bca26f42668f290df2180c79381010cc62ee2794c8af1192305435c8f289e5715c42a94f29915e16343a088d1126624dc5fc88e30ea20cf2793c0ad0df2180c0d5810111a2036c5dc8b6502593c7e45788a9115a1bb47488c049e2334642c64f0f915e13943a08c029e1b31044678c169e0f30fc0f88bdc9e0b0d241ad8bda9df7068c2224ef78d0619e40ba81509ddf14ac24984f49dd7018c35b4edd988a1fbc61f4edb817211da766c0a902a13afe020893319f224ba758cbfd17f22ee45fd8eab86a610345d44ea98eea129c3158f608ebf1d8c3af8c729d4f01040068dda9d47320c6bccc0b1af232ca750cc0f201a302a74fd16119413a5e28885150b013a5614383b49d233a1c341867902ea15dc35b4e878b2a15b42ea4e8588061a0c33c81750af61ada741c22306793a0605c835d261139fe0e981d502ee011c0974e7d80820a2c5864e7b82fa102273cc381077a07841194e77888238b2725c6e11c87216c4974e2d90ba24c26f3c2e710cd3746270860c951f01040078011001a2b7a532c5310a6615d42644a3392da37447e8458d9152163420587411466327466888cf185e10c421d8a6518c231245478cbb12da3742547c6e1115e) (ReplayFast.packedGroup 6 0x4a6621e83b505c224da808c1a720214a5e1728230a4ff0bdc3bb887f0ac21caa356c0410d561ab403452758d421a0292fc7d70fa20b841474a5b8082003c006801114b5493e16f828ea46b465c67152319866251c62340878726260c043521d8b3a124c2a85215802e152c14851e18082151c034869f028219f28eec7970ea935f63cc8d7ca39703cc1a251bf83fe41ea8dcc081010a13bc00a80f8a357218449b51738b1e304475088c5118622fc5fc8c03182a089c1a2921b01ea458c43093689d9b0674766516b8e3a224c38d516589da44e62e39298a1cf069c80c50cb8f0e1d5283fc6310ef2129c28050738bde19f280dc78b0ea940660cf867c9f8b051c1dd4f1f850a1f4a750c58f18223a8445f8c149e230314073812c9d433c44750858f18223c7c7a4c4430882458a788cfc5088611048b18f4910be3c427a4c58f1e9230427e2c58f1e3e30421ebc3d705ea116a7c8c5b3094a14027bcc1cd0e413d264608c0a9e3f23145fc4f118b1e304446288c111862fe46058c0309da4d7a5b2c851125d26f63d588a68d63010444f889d061e173435883f71231163e45788a91826163c6068b65137a303c7088c152196210c3c787551e3e24e449f8f11180e300c324860f11e60ce483f4f3b81e201ea794c1a301553c7e45789bd181e432c3c7858f181a210c78f8c031c3e44fc79d864911c245ac45788a9182626f4607858f181a432c4218f1f18063ca479d8649180e22b460086891156302489f8bff094e1f6c7bc4f3b9e7622bc78f8c03137a303c2c78c0d16ca384460a860f01ea41fa79dd0cb115e26f4607878f1e3e300c70f858f181a210c5b28e11182a44e48b14f29915e26f4607858f181a432c421913f17fe1e3c87d84eb1c3e1d545b288ad1802185c319860f1772039c0758b150456458a78fc8af0b1e30345b289bd181e38447a44f11915e163c6068b65137a303c7088c151152304c79d893f180d3c3e1cb90189d774cc46e04e13913a36662ca9168937b2d9445788a9182622b460088ab18121fbc4de8c031b32302c4638c151466301c75d930717fd36666cc88af137a300c4548c1316ca163c6068855182a24f47888d191c263c3c5ff4f11915e22a46098d990b1e303442a8c15127a26f460188ad180219243268c0717fe1a247874d99915e2d942c78c0d1152304c8658d99127224f455d8c149b3322bc4de8c0310da2d942c78c0d233a2ffc787868521ce36646028fc50cf93c3e45588af18121dd44568c01094e22a499d8c129b332d94457858f181a22a460988ad18021a1434490e7180e30142a685470a9e406a4dec8af137a36647a44e13915e366460a8b6521ce30142c78c0d0a9a3e448b2916322e641fa6ccc8af115a30044548c130d12301c5b2896d125e459449949bd937a22bc4548c1312aa3cec60349bd915e3d244578e131152304c4558c090fde23f456989bd180e2d947878d98937b2a142ff89bd1e3d3c3e457858f1e223032709c8af1152304c4558c0916ca22b46008e1321963c3c49b8c1520e63ca28c8c61b1ef541ce45788a91826384c5b28f0f126e3054865886d0b1e30344568c010d0a1a248738c07180a15342a3867d0a9e3f14839901b8cfa174c78c875309de19246f0871b033a02a480d4f1991ca237c38c4f0fa196384c4368b65115e163c60688a9182622b46008f191e1e1a1434490e7180e30142a685470cfa067c049875511ca1e54797c5d30e313c3e45788a918263c3c60a90cb1c2622ac60488ad18023ca64648c03233a2ffc2538f289e3322bc7878c152196384c5b288df11c21d544658bf90676183c8554f0fa196384c45788a9182622ac6048b650b1e30344568c01125e3cbc49c88df180e1d4c3448f0f1e31432e45790ca9c2722bc2c78c0d1c263054788c8550b19384e45788a918263c445fe8957115630242c78c0d1f2220a43f78b65118e302c42b916311962fe48c8840b22ca384c4925191915e22a460988ab1812231c60589570fde45cc47e8ad11ec63f045ec918b87023f0a8b9cb65115e163c606868521ce301433e854f033a3d860a5882300f53c46457858f181a3e447888c15118e302c42b91631ec245cc1be907ea2e722bc83f88af067e03d48554f61915e3c4460a842f20fd3c46457858f181a3e445b2885b12de48ac8b14b65915e163c6068b650b4e3e448b18f61201a3c445fc50cf9ec621da806c37d22dd3d86457858f181a2d947c88f6117f2169c8b18f1191963c4460a4f9190b221748064f61915e2ff45b285a710523d844548c13115630248678c0f0fde255c7c88ad11ec63f045ec838122de37d48b182e7067945be0d281a7067d3e465fe8c0f12ae3e42867cb65115e163c6068845108640368068c14a18b0ab4189507f91962fe27b9c8e709053d7e3c790ea9e332ffc253862b218a3c62750c6dd1809363e0d8908a96cb3d8445788a9182622b460088ab18123a845b28c1520fe16344988c07127225ac46f8c0f0ea61fbc51090cf11f92d967508f61115e22a460988ad180222ac60488c71192232c6058c0317f246745ff84a71e52303c3c791390ea637ec7af84cd0c162f64603833f0efa18ac6c78b649e5324f43ba933a9d433d8445788a9182622b460088ab18123a8460a88c71192302c60190eb233a1d743c78bff181e129c763c93d2675)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c45d89fb11a6046c08f9071116a1c564c9892e823f0134332812e82372f9462888d302361c54497411b86d21d4c3ae90710cbe3264097812d05ee257401e81ab14060922067c8c327b610141ba8341045e09441168039067e110c04984e9269a27ec46180cf27b610141ba8341045e09441168039067e110c04984e9269a032c0568e0318a24f3442f8753023e046c38b8521092a152464747178c2e230c63d8be506d21d7446986650e2e16542a4853d11721ee46a589710d6a1c7a38bc8c30b5212542e384971932179c4ae8e16823f4f6c2028375279a0d04109822f067e110c128822d0072024c274934d11860fac61c8e0318a2033c08f80cb10be1d4c469813103a636449ee85a90e2e24ba9eec5950a9214f49ee88b90f714f766a589710d6a1c626c8d3a70b8616a4201852c823f230c5f2836910be13a43a9875d11a600f4026811f0232148c2949071274e125464c8c930a960bdc4ae8c9704921f744ff8dbd1b622afc9b888dd193a3644675534da12a18526e9cdd311b9101646088c3192a4f6c1ba90d1088611043a186e121c6320c2188c5901da2c8c12883eb21c2185430b864f0c96139c5778c6f196600e44af821f03ba2fb402683690f0a237455c8d8d080a02b406585e502a21a1433d8ca4880b0cbc094817903a509469ed83eb06ea230446188d3002603940618e0306820cfc221809327ba325495f86e10156438430a864b0b2e16949ef825b04a209541978173116a24bc4c98405269a22829eec37501ca0d0419f93db0886024c2208e0307d6230c11393dd18a22f941b493e08e2b013409781290e2a19929f0c37501ca0d0419f84430126217c1138e030186004c05593e327be4f84271804ca7c7110c36e88b902aa018c0b9820b065d4f8606180e5015604d4701837506820cfc220844301264f746288c3910be089c20593df009a2f944978939116a41c464e8c99078a0bdc1d4917b08b54f7e097812902de074c38a892ea7bb34cc3708614a7b70fac1ba88c1117e230c64f8cd321a22c8c076822f044e08b49ec8039018644b4055804d033e04a45b6844b038f071c0aa53d9917e2304669822f1186327c07684eb0c2a069c39c43eb86ea230445f88c311a60fac64f8cd321a22c8c076822f08721ce65b68cae87d70dd421d8b79067e434407480e5192a08bc7e1822d00f200dc274885f27aa24c43a986dd0da6167c39c83e707be0fa41f5815313260ef482682908e730dd49128df902a6018c0658291065e1f4439c820aa7af308c31f8fb8a7ab10ec49b51e18d9647829e9c2d706294bd642092f4a7a30dec6fe51a58f2646929e7cfa11262214475353cd844e0d029e5c3f307e201a29e4c67d0cf2051c2a38068a78f116c9e2cde5063d402e1f6900aa787259c7e853c19182231461353bf86b22efc1aa8bba86b30dac1ac8c18a44f1c8c9138718a77b0efc1e08df918814eee8f193b99b122d829dbc8b513254ed622091aaa36b258417b91b4a1771d5485d8756a7670a2400753b184e2078a9d7c1e503fa2a2c60153ad8f1613ba9d5c86112614ea61f183e100d14e9e3c589b0a74b0fbc1f68068a7473af43f28f4aa743109419e534985564d2294ec2a725394e7e14083b4a73b24c449982e10b4e00329cdc3b3249d34c62e786470c2214cc07380488edf34c45f5876f197d34c63b0877b17d901060208d30a523010494840078082001a1fec04107f939be0208e6e9bb701046ed4d35808234d2899c041226534ce0208d3296db01045b64b5d80822d7259ec04116792c6e0208b1a801f0104007400d80820032008c041002142560209094902f010440b4fb380823eca586c04116192c260208b089c9b01047264b0380822c0a728c0411ca10fde02083f695ff010457f4cff808233fa024c0410091012e020804a9aaf01046ab4069808201a257dc04115f520460208810a7334e5c66388a919894e5e45888ab19c54e562c78c11117233129c9c041076a0edc142814700d105a618f83230e5e05a42b489b6a71f1e44426938b89c61d629c4c04100f20034008800f00761d629c2c84b1c521d4c27180929e170dfc78542cf85de0b3c43d538180821a943508068a6ff2304462821a938726dc09b89c2a6ef0aec1075373808209946be804aa6d30dfc868536192e23f428abc0410022455a7cbc0410dba1b7c7cb535b8fca39b29abc9311bea0d129a9c71d0e4215dc2e952b580824ad29a6c2bf057a0cba99fd33126e14cf63448f7ca67301043ca852f0a56198c024530b808220443e953098c1a185432780f6910722044415303927e4e028acc0410022456267cc04106821d5c67c87549d77230475d88c319293aee4608c5910da234c47a88bf19a64c1498189931d754c1630b86470c9631bc5e6877f06d6237275dc8c1118a309c75d8933088611043a15303918235aa75dc6e111822314613886d11a623d475d90e30c96193c6418cb3132631bc34485b7125e392c3bf882919964bc63ef8f531f9221d275dc6e10c2e230462c88c5184e21b446988f5179a0dac46e877f18de191c2708993126624bc21d8ebb25d71684974c6831b0a19e4969c1751d993aee2058617118a2374460877f179a309c62c8c6f087619043238c411d3e32cc75d8ba8a59b4b344a78951196d4b3665c895519b94af64a7895318b9) (ReplayFast.packedGroup 6 0x32644b885c7114a1d743c893f59ed2319a0d6c3c515722b0c6d889cb135237049b89171074e116c22e81670ad60b140d68d2aa60b0f0c08284410876010c70180cf0d9e4c149bc861527e713ac276800d00754de6116800f10be409a982cdab11822f3462c8c410e86320c1b5863513f63fee6c28ca49b3705e40e749fb8816355c2cb859d11821b3c96b8cd112a6183c36788c1078a27ec51b8ab908b6237498282eb0eba33344b888a493f70f146d889cb1b820ea43428ca5026a19ea1e1c105088210ec20580431c06033c46088c307862f3464a8c59196631043a1836b12be1b8445a8cd1175228dc6528db11b0a37042ce8ffa87870414220843b0816010c70180cf1186234c9bc83c3178a31446e78c9106d637b45f293eb1932366c425892f13f64fa6008800d001e2caa6cdc36b118630e420589291256367c64e83c5175228e451b8c8f1baa36c44e588dd1b820ea43ae8685026a41d49c443c3820a110402183c3125224ac4d584ed0c290f0e46180431c06041422093790816033c1e183411b360d1c9f4892f1aae217c425934d244600342dc9159001e41b49f58018a7d304142208af98dc22be29bcc939023e4de449786e1212a488c9f3c95f0b714de66ab885f10964d3490cd223001a003c867c95b00310f0e04986e11a3d047e628895f192104160218e031182230c1a2810507864fcc117807910be047a1e1c9390786325462c93c31fcf254c66843c3845e01e442f8fe6820b010c19f8373068e0d141098e03019e230c1e190cf045e01e442f86d327aa24d49f18d1f1872259c4b88c97178a31445f28c9d19321f7c1e2878105ee4dc45678ad5140237544d48249020a2372867c8c111862f3464a8c5917da1b3c6d593c31906334431a9361126e33344148df50f020bdc9f188dd19962afc3ef90ce8787010c1a288c111860f0c90c92c99ad6325290cc22f00f21b844fd43c380860cfc1b98347068a380c06783c3045e486403c4d1f845e34cc30a44058eba1e1470f89b118cd0f0e46088d3179a31646598251126624dc4c988511be9094631d81b917da2d5c5879391126e333441482e527d61e0417b823311ba078455f8ac325923d8c4d48c4110ee2e242318411081e4de41e1908a8087033c46088d304a203cc202804327d24f9c68f8d6b12664f5475d93b69a3f03cc1b88d1f07be0cf47ee83b51fe211ec16e82ad006e376c148909527c54fce6598951116a33429f8c53d0b5215d424a53ed92e63aec49a53e7880a23049f493ed18b20dc419e82511ad624dc6fa85a527cd4fb6460840527d2010c12880f311a611449f88ca50db24fb29f8c8c11d764fbe7ef8ca4a7db22d44c98932a7d718ec3c08dd323694fa64608405008632cc0678bcd04a203cc205843b088210c46208ddb18b21b841b5895f27d24fac6a58cd1078a2ea451b8ca51b62272c891cdc107521a1489153eb91a64eda9f4c8c11bb61b8475f892f27cf16849748ca48087094407986cf008625c44978ebb90a621446ed4043819e23042028bcd04a2333402186170c8e18fc6378c830efe4f9c9e18cd1129e3aec5f6836d1ed22ae46ee88b924a632fa75dc8c1080a333412880cf01e6010c30b864727ce1b3c9ee8ddb27c6332c9e18cd1129e18fc641864718de22e490b8cbf1d76351c98d53e7809631bc6668bcd01b6234c205844108620cdc19d8c59245a2fb49f288b90f5d48b64ae877f06d63da456189a9157e36f401f82f71bb2092c22d80ad03ca0efc197404384a24f9c02186cf1ba1010e9f384f71182101466682510d9e1bb40678bcd1d4e11049e193dd19a22fb49168c59008622e465f527f9d4e11046fa8936a45b0dc44ba833d1bea24d2021c7ef06da1e044a788c1161e0bdc9f48acf15a22b545468f63135249fc77f8fc1245a162c02153e991fe4dc41df929918814f9e4608405199a033c5e6825111a631bc025877f117232fc3d793e71d4e11049e193dd19a22fb44a787ef06da3da455c8ddd1d2622ec64153e78d9e4f9c30685a5126d4f9e04288c1199a1dfc0678bcd081610ec21883370676310462c836b12ba3da456189a927ca2fb417b88b508b60f1466853e584da09ac15a8316a7c7216c49b53dd86e63a0a202c2510e2e4f743ad84ed0c1610129f0ce9f12014f7612880f3067608bc90d8dda9bb30db401f88dd1bb204229dac9c515a9381e1b6803f1c0e2372128c8c11186325438b82510eba36446338e178eaa08bc4d84251819e230c5e293b518a2094445a8c9d1c2e32443648c8e9c2f1ae45ce86891c2d4ed612888c3118232541b88a0313f63a9a6c8c7791172324a128c0cf01f2005412893b50b3a364427753b5918623049da8c94a7b71e643ac53b58e2e1d6c19d89369b23230c4608c9509c610169da8ea684a3230c06780f9015209421f5c59709dd09463418c8e82370c4c7da40cf91860dd41f593db04a2101406780e901da1c5c5018ddb023601fc116875b0b4616746c84e17917631ea6c8cef7191d046e06780e904a20dd49ed84051406376c274811a940708bc220833c823710149ed80cf01d2046c38bc85f10c23a9a08dd3db080a033c07480ed0eb60cec11782510236376a08fc9391261046e49b88c313f5033e202825127b60dd44618e0306820cfc9e68213045e08b420584430072024c274885f269a)) (q (ReplayFast.packedGroup 6 0x332467080b110460cf40d28ea707e20dc483d8cdb18c607943ee895d245e1cb2058c5a7034e0b9c00740a18eba1e1477184e518f101ce45f88c10086334c4618c9f019e14f48ec84ed09ca31e491680bf17ee1e1402188bf1182334c4618c9f23b2139463c80cf17ae14f4276922d017e2fdc01f822d03ae44e4631836b0c7a13347a0840b17662c7c46288dd15722afc56189cb1b7a29544d480b10a0a141c94e80db0ac20d049ae81850872312c03981e304e20eb41d380a102be2752039c63d11ba2afc6de803f03ae22fc5b58bb31186327c0f282031c0e092c66482c726fe129c4fe8c8d00e6369c2d68cbca6bb22fc4608cd31186327c276832b801e0b7c19581e2817f08b41b98ded03fa068c75382d926e502c61b5863d11ba2b0c4d48ac11b8e2afc52a8dbd16d62ecc58f831b007e37642828507021615840d9929d136626744e880bf016222ec64640bf932a126405f529da53a0bc4125522d917e033c0218bd70a7a230c64f88c119a64764276913918c60dac2728c790c7a13ac2668f41158a03cc6f68bf70f0a00fc46e8abf14aa141445d8c8d094e22e46645141836645028eccf410a7a102c45f88c10086334c4618c9f019e2f5c9b291d918c60dac9ae8ac50c2a183406d81a3066e0cec2a586170eb61d5c67082e707e21d749168ea719b6237466493f78b422ae424a8ddd092e3ada9aec8bf0086230c64f8615117e23040218cd3045a1d6c4148ee30eba033c5eb91d918c60dac7a0853d0816230c64f80db03460cdc2a583f119c2336c9168cc926c61f745558ab91f823da45fb8d7d18f148b63c6878b17ee31e431e922ca3b3230c45f8043193e14f44608cd306e24d7445c91d8a6bb4d7467c51d9808622fc66488c3193e2304669853d06e210bc6d98ce123b21e040678bd706da08e489c93651e82234c3dc89e1191a18d446e8ab926c601fc30a860d06763b6429085a109294d960798614a6c72a646ee822d06821d6c41483f119b61f746b3872d04e234b28ecc043117e230c64f88c119a614f41b8842f1b6633842128c4b227210b47a0840b019e2fdc1138ded01e635f467c875b0eba1e3441483f10b42336c8ec807f03fa4dcc0f1830b0525476645f8cc90fba31e42288bb3163e125424b88b51d6e339c5448d3b1bba35645158ad11556359c8b888ff0fc221dc13a83cf1ff13d0629e88bf1182010c66988c3193e22d47a05139885e024c1b8842d1f9b3a9c1a04f4199ce465c4a7842f085a33846d984ed1c83003c9f94db38a96185252bc22d1589152e19d83290eb514f645f88c10086334c4618c9f019e2f5c0828bf706da295c30a80db01ea03cc45c860d199241f445d88b50c2e32346738ce904260ce4117822d1d4e2b142a58939232e25444a78cbd19c2191c89c8c790a7a00fc25393cb1e8211fc4ed81ab0215152e2438617008622fc66480cf17ae0db45b58bb31182334c4618c9f11ba2ae46d880b718f2191c65e933d0d12336c47e908d10ae152c72040b786da237455c8ddd1bb2381c76280b701620092674cce7020a41f46648bf7067a1d6c1b8882906520fc4631919719c240fc67488dc94af04145fb836d099a139463c863d0f0a00fc6d98daf117622e46468cc9116a295a6d9c10517ee139463c803f0f0a18f427684cd06da03d4753822f11720cf466488bb116a0dc46468a57a32e129c52b8f688feb16dc65e43f190b2215c7534329909a213c75342f398c625746704251914a227415c831283f336f452a82490a0e0bac2d588a480872304021844307e203d43718e03068a07e49b28c5883f3010c22183f101ea0cfc1b98347068a084c70186e30102033c18d88c111a60ca43b782511b6624cc49b8993105229ec6d58bcd161e2e7c5f68233199a320c3c082f703ae18d446e8ab9157e36c47b18dbd23b20bcc43b82430fea1fbc0fc8ec193e226da6d9c4430dc64d946684251888603d419f8373068e0d1437193c3126e29ec5e68251196529ee37180f526c51dbe49c89328653010c1f886e3088623049c883291272254c49a884b19a10ca602183f101ea1b8c19486170c1d0ca63b7804308860fc437180f5067e0dcc1a2808127aa212c11983291fe11dbe021844307e223043b78c4110963f7c61d476f9182010c22183f101ea0cfc1a383730dc64e4453d8fdf109621146688ccb078a22e465f876f1b663b0253dc4430dc63294425893687e3230c1f888b519391a5605b908a87e3010c22188c31182325408280cf0d2a31446d78371034a03bc0cb833d045a00dc53d83bf07e20f7c9828c99129e3f32982c84b12e624d27e6c8c3178a2f941b688d319324f4c3c0848312ea373c46e8ab91b6223fc80187db192e323c793c54f24bd29ee23f847b12e64f4c03182b5065e22ec06946959186010c22188c1192a04145f28a7b0d2a364636f8c8e94f7254c46188c1192a20a4425909d19321e043ef82f71f9a21dc1df83c5155630e454c8f2707691a5602183c3888624da082c3731f85010e06788c11186010c7018105081610ec22083c3260a2f145808c95171e2d1c6288c3927d237b41b5858310be1b4c5f28ecb25ae32741e281ad27ee116c51b8db1139637049b89171075215ac0b0899d14f61a542718c671b223da234ac85f0d2a1d743a946958dda237431a8694a7ef217c1b582eb05ee) (ReplayFast.packedGroup 6 0x2304669807317ee089c4618c9f191a0b1c22a8ac501e602ac8e593cd033e0de4631895d19c21e4c5b88e1f0019115645f8c8d1182334c4618c9f08aa33243c681ff1dc637ec276907b1162003c8cb842f1d35115645f88c119a6230c64f82271afa31e446c88d71272010c60a84a708ae036c07680f517ae02e42f38a73138a287c083832103560efc22a8c6306f23a6c242842d06223a9c67084ed0e7302fc3ad4457917e230466988d911ae010c60a93cd10460dfc1bc8bd718c602e44ae85e719c229cc3c98a1f1dc637ec1908fb30782312a163c8bf1182334c11388d7008630544618c9f002e13ac6be875b0eae31e43c68793199233844ae8c63017e18541018db8817f129c07680f507e22f5c66d80b91b2e4c6a039c8d911ae235402188bf182a230466988c3193e08e403980db01da03d40798bd7009202fc109833b067208bc11680791a662b141638cc9116e323405c873908ad1f8e4a78ce08e73125c25a85e718f229cc01f8af488af22fc24a8549195d0b1e0f884571bba378c3968e63063e0b1c64645e19166339a22bc93913b627fc1238243007e0bac63c853d191a02e408381ab08ae120c631453d93c219042cc9044817f22fc4618c9f00e603b45eb80f31182334c07a80db11b2235c46a8b6b0086305458f80bf19c20ca43ad8755227e133427684eb0f0e31e47538ac5199200fc16181d703e200ac646914d015e0cac4ff8a51048e14149bf849b1d650cae6ee8de30e5a0c7c163c8b311f2339a05fc8bf1186327c03980ed17ae230466980f511ae23540218c15129e339c4598c8d017222c46648d9d014231e466d84e507e21d6a050c7dd1cd101ce11c88bf1182334c4618c9f0086234c03980a1017e318c1cf895f068232f4117822d1cde36d456240bf917e230466988c3193e0b1c1168823085e10b400784ed017e1852163c8bf047201cc05088c119a6230c64f8ac509d6185430882c7068a08bc7378cbd12b6338419587911c3e14f2195c8bf197a254467388d3116619ba163c8c3117e327c4608cd309d62f5c46c88d500863054469842f085a080c00887530eb641bc366859f0426125c290866f18f242d401f8cc903e237dc12340a1917e230466988c3193e44b402680a106f60cfc1a08155a7b2295a050c93918c6465c4ae895f19c232f4325860f0c2204ac36686d109d607243848ac51606208c00780b1012b0b644514073847222fc4608cd31186327c00980ab00e644b4026809518c6257c65e864b26a2183c308812b03424fcc0e4822f02aa10dc8e5409586f602841a04073802608e445f88c119a6230c64f804300e602548e5819f085a4fcc9b281d984061d6a04ac8bf0086230c64f88c119a608e4009807301420cd404a8d1f029632ba067cce7016f22c46644095845e004c49c88d3034239bc0068d33197a3f742cc85a70c22256c4a88ce119ce0254581889d11661e44337409582ea05cc48c8095090102861178939067e37f40cf809316da347c69985a702aa39bc031817502e605bc65e848512a24f4c6738919012b22443a9407391a6318c1cf895f067e0d0465e819f045e39bc68f4043918222fc46180cf00862f5c64f8cd300e61ae405080b7099a13b4302860b09ca37b463c8bf70f0a00fc1b680952272318c0ec8cbd0d8a22fc65741d98c7a257c0dc8b9d1ed21a1455f8ac114aa371c282810d092e02b42f085fd191902563058ded17ee0db42728c79007e1e1431e84eb0c0a2c541a28daf045e39bc6318d33197a257c0dc81a11ed202ac04a8ac0816f22fc02188c3193e028403988c119a60cac05b8ac5239608bc2d6836b001902de02188bf1182334c4618c9f065604145fb807316d62ecc0678bd7118a121c16380db034a1ce463c863d0f0a076475386cd0b4e32f43ad82131172332445d88b5191a339c4a880b683b3334c0828bf7007e1e1431e80db06da2ecc58f82c3045e0cf43ad837110520ca41f88c6319c2336c17b895d1ed22afc5608f631b7a371c3f0887703b2042c3f189e3036626ca39cc073058e069445f88c10086334c4618c9f065604145fb87390d9a0044117833d0eb61d5c1b8882906520fc43c58c6319c2336c664895d0fba3f045568aab151a27f654c8eb7258e275624b853709291ce603988bf00860b1c0d288c119a6033c5eb832b020a2fdc1b68cbd0c761ce4008822f0eae1e2c45a8ce88e7322fc4618c9f0b5b1b5c65742c7917e23040218cd31186327c050832b020a2fdc03980cf06360d143088daf045e318c73782c70ea6169c29ec36b00210b1e5eb8cbd0372257c30b821306da1ae43ae874d11ba2afc5608dbd1b8e14f463c803f1c0e0924086810b05420274163453d8a4241bc4d5836b8db632ba195c8bf0086230c64f8073034e0cac19d88c119a608bc39c432b917e010c03980a1040623043ad8cd2858f31e45eb8f6915822a146e3861717662c7c4698cbd0cde06e45ce85db021a461c0b58a0e8407069c2d382e702bf00340088ac4814301cc45f88c10086334c4618c9f045a02846f681050c1602fe058875a814322fc460804319a608b403988c3193e234c5fb80a1017e13b430583450682069c19540bf845a3b8c3ad85a70162208c0d28ea7065241ec10187b8814322fc02188c3193e230466980a1045a01cc2728ee30eb61e2c3c888290b4e))) (q (q (ReplayFast.packedGroup 6 0x2c7c0df81c71afe184430a881518f2185c31f86b917ee1dfc7b4803f197a2ae455f8ac10b6e378c6de8a55150a440428386fd0dee12240da8567054a381c18f832316ea084c15180af068a26cc0ec81d713290a960f681f1095d071e0df8043117e30544618c9f1182334c051815517ae0d94670807316d62ecc58f80db01ea0a945628487038e084c117822700f22fdc02485830a7a1e0463c863d1bb23da401f8e07016a02bc55f81e703da26544cc8a551366292c2d984d90a0d071e07a815517ae33843ab875b07e20a9c02481c713c21904259853d208a1254743856d0d8a1552153c0f50eb60fc466d87570eba3a6c6be878d085a31e46648ddb27ee3da2152c8bf1182334c4618c9f01ea06fc0218c15014605545eb836519c201cc1168ee30eba0a941bc8d7d0f1a31e46648f6926c62ae2152c8bf1182334c3ad83f119b620a43ae80db182a0d946708bb3163e230c64f8bf7054e41ec0f18ddb04e2160c2d3860d13c2185c31f8c7911ba32f46ec8ab9157e16dc05a8a991ec6295443e87c30abe43b41528a4d136d0a9e45f8bf70eba30541b28ce1176623046698b1f03ca071c27b878b199208448f187dd05322a245498d3b1bba356450f8abf15564b1c191938d10ea161405a8559239d071e46988b70f7106fe02188bf182a230c64f88c119a6028c0aa8bd706ca338403984cd09da13ac2728ac518f208b431e877f11ba2ae455f8db114aa06fc72a834517ee036c304803f1bb2141405684970bfa22dc45986851992290467341bf885e10b46ab89aa82ab03b4715837b078d028e45f8ce100e6323405181c708a2010c45f8c151182334c4618c9f02aa03b407a8bd70c6a06fc5fb822706f23a6c6be842d19f231e46ed878d09da1ce466441bf8f0206fa0aac451117e230466988c3193e20545fb8781037e2f5c1bd834102aa43420dfc043117e30541b18bb31182334c58f88c3193e02e431a88dd15722b046c68de31b8e17942f391a31cc63c6c2b3816d054e33244db8d29148e27b41638c791bb238f40c481bf0d1222c467342c7999213dc272878b095a3b8c2438ac4838f01cc45f8b6b1766010c60a88c119a62c7c4618c9f013603cc40a8bf706c61e040e38bd7009202e431a88dd157236346f185e50bce03548d18e631e3645dc2b3816d092e32f41538cc91366265424c8c7909ca191c3c58530838f03cc40a889101560054009912d06f64f447d5804d141e04a45b681c681ab2dac5d980d4814722fc6468ce100e62dac5d98043182a230466988c3193e02b41638cbd0c5a028c04d80f3102a2fdc1b1878111ba2ae46c68de301ab17942f3832306421a240b6805d019d028e05688bf191a01cc4608cd31186327c02180d501ae03b4896837b02b231e43bf85b7014618541e3c4eb1c362b12051c8bf1186327c07693d1189603fc316845116d62ecc0218c151182334c58f86b908aa2fdc1b188dd15722b046c68de3150a17942f39177078e16c437e90f9093226cc4f68995037606240c380a288ab0dec55b432b89d61d6a163c8bf1182334c4618c9f00860b1c52b80d4858f3fd422a80d902fe32bc362867c80e722fc4608cd31186327c021893900e60cac1638ce112b6257465e8c630bc2004c0798455102a0364031817702fa224418a8481085e00349f986cd26c92246117842d2395178606a80d701da44b432581cd00ca05fc30787230d9a174a163c32b00e6235c49c88bf1182334c4618c9f00860b1c673919712a232f42f080d501ae44b41bd81cd1e2605f42428311009917867fa80ad00260054079845501b20194031817f102a178427287911a6120561bc93cc8bc3130c63c8c8d182a2fdc1048d9d19921e1c70f87451006154c3408cae88af10941db445581e6115a163c8bf0656323403980ad11b2235c0218c151182334c4618c9f058e1a140bf85e501ae036453980f3143e0c8c4588cc903e22fdc1bf93cc858f22fc1958c8d00e602b446c88d51272010c60a88c119a6230c64f82c717ee205448c83bf02fa0c8406c8a1b225a34ec63c92fd016d0b1e45f832b191a01cc49c88c119a6230c64f8043044e1e4c1638455158a283c8e5837f06f20364631817702fa257c48c8cbd0eaa080c441432b912222fc1958cbd12a2178240ac7db102a4c04664454b86820cf407a842d0a9613b475348f9844e0de43c988f8865722fc4608cd31186327c1958a5781da115e896837b1e264f34026432b918622fc64f863f00e624e44608cd30086115c195822706f2295c5078e9b0682004c0d1842d01a2003c0bb817f0d9a1c7252bc01509d60344306875700ca05dc0bf86cd0f26174c3914a0f868203cc562432b917e2f5c02188c3193e2304669893900e6115c63c8bf7007e18fc05688d911ae235460a8a0f14ae1e1c66481f1064645341958a1b01b627fc5288d3b0c222dd439684cd0e960bac3ed90db0a0d295e5fb863f015a305470f8a570eaa22cc4218ce7116e3324830930095eb474c0844a57845e08b403c8e6f1bd1283e45f8ce1129e17824f1c3f71231115e2728d7f13c203d407986cd1d4e40cc068822f085a35f43ab875b00c605dc240879125b101ce45f88c119a6230c64f807317ee089c22b88911166339c4a8894f197a338431f8793062239748798d7d009523e667c8e9a912322cc8cb4457917e) (ReplayFast.packedGroup 6 0x327c07980ed17ae03d406d80a3008630540028c6306be01cc469863d01aa037c27684eb1d4e2b1419e839f16e233843bf88dd15722afc5608ddd1bc629546e38eb502d21d541f8907b237e336c0f28f4d199105a63bf81d7099a18f41af8b6b17662c7c3a582630f1a0ba4664828705123e446258cdb0782219475b920f2419037e45f88c3193e23046698043182a01cc0028c63014602fc06a835f0eae1d7446e8ab91bba2a6445f88c119a6230c64f80bf01ea03cc3ad832919c2028c30685a71d4e0fc466d88290eae03b4002804311a60cf41cf8af104c2332483d8eb7258e275456240d581e603d41af833719f21d7446e8ab91bc603540f6860c81ab13b427580df158902fe0518043117e30540028c6306be01cc4608cd31186327c308860f09ca31e405f834503ce03546f18ab902d223747b4863717ae32f49a88cae838f0f5422e41698eba1d5206ac8c3117e327c051860f1182334c30884eb017e0d140d3840b0682139463c84ed008630540028c6306be01cc46980df27e62b1421b82d901aa312c51789cb07822a2c6ea8a370642079422e80ad0356045c5eb804b073e3da43ae8268822f0dfc026812a81bf003c21b82df189643640f140d58816003421b8c4b0782033e1908d09075102fe45f88c119a6230c64f80a30c22139463c84eb0c1e010c60a800518c60d7c03988d3045e089c1168d331cde2fdc56281a7034232f43c2809b067e02ac31b88dd073e02b455c80c51b1a378c06a8c8c8147010c45f8c15000a318c1af80731182334c4618c9f11a6185c05184eb09ca182463c80bf17ee1e1446e8ab91b62378c06f822f045a34cc5628169067e0e7c322864b022e323465e8149019e312a0b4c0b7033e312c86f80aa81bf185c60a8c6306be139463c8bf70f0a237455c8de31b6218244698341068a0e7c05b86450c96312c6468cbd019f426492b80ce817f22fc4608cd31186327c05184e518f213ac3048617008630540028c6306be01cc5d98b1f0472089c9e6834506fe102c5eb80b718960f0405f845b231e117465e81b30c7e323405c8321142a28746f18a2b134e2ae41d385e711ba0a6c16284a30efe26d205fc3c106be22fc51c8a371432272c545832107520e9c0f280ad026a09c405581e3158902de2768fb3086e10e44d540a38c2e010c45f8c15000a318c1af80731182334c4618c9f0146036c07680f50c0e2f5c05b8bf7044e35f457887570eb631e4664875d0f2620a41f888dd19c2336c55f80bf0fba3d8c64688750c7e1fd205bc61706be230c45f8c9f016e31e43c2803f11ba376456080b91b8e3234085863f037232f205bc617117e230466988c3193e27843238c8d197a3dbc7408ce713b6378c73180b68147185c02188bf182a0014631835f00e6230466988c3193e18540518cc902d231e43278d7f17ae32340e38bf720fa037a0fccd4511b9071e3cc81c682d322fc4608cd30c2e028c664816917ee230c64f8615044e0d140f6c75b03cf02c410141c7844e3b8c3ac8203068905a602188bf182a0014631835f00e61de446e8ab91bba230c64f88d3047207c40e38d6d04263234715839f0681028e46188bf193e185435c8617008630540028c6306be01cc5b58bb31182334c58f872515e22fdc051912d1c56192c63c8c8d197a1e1446e8ab9157e2b046f18f63150a2e4488385b1136626ec551816919c21e1c70f875306d607666fa875682d316c43c282f70b6e3ccc7688b890dfa1a243ff882f106206c44df40a3917e23046698af117ee230c64f86150c2e010c60a800518c60d7c03988d3014633841cf878111ba2afc6de816918f21e2c6f787570b4e45bc6fa41bf8f1a1d5a0b4cbd718c62fdc1cf82f7007e0924109834081471e1c70f87570ea6089c6fa839f22dd001603988bf1182334c4618c9f014600140b4822f037e22fc4608cd302d2089c5fb821300e6028c00288c3193e1d743c8878718f233240e386170c7a18440768bd6838f010c45f8c1503e20d8c4618c9f11ba381c55c8bd71bba03b47158d6d191906fe70f807901ea0dac30a416980e6028c00288bf1182334c4618c9f02aa05a40df815f109e1d6a0dfc8bf1182334c002884d0eb505a63ad884d109e003a0aac0f5085e0d12002c8bf16d62ecc0218c151182334c58f88c3193e13b427584e518f206d474d8bf706c61e140aa854b068a472c1bd80db01ea376c5628bd706520c240eb8e590c7a3da417487871bb22ae41448cc9015e37746f18cdb03e24574432872d000a05a20dac4ed085e10b47204155917e230466988c3193e139463c8785008630541b184eb099a2dac5d98b1f042608bc1168d330e9e1d445628fab01362f5c31e8f69007e381c55c8abf03f2079c0f681f11b6229544be8987199214142838ce7197a158480389b3116e265424c8c8c814701cc02188bf182a230466988c3193e33840518155002603cc4488d7f102a31e45fb877f036a4fcc7d5842f17ae0d1431e82131c0e07c445b8cc8836b010c45f8c1517ee0d8c67088c3193e230466980f31afe31e43bf80130bb601cc5d98b1f11a64d9471586110d722f5c30b863f1ed200fc65e8abf158216dc52a8a850a121bf437b81b50ace0a9470382132396080c45b8ed882ab010c45f8c151186327c4608cd3014605545eb83650bb633840398b6b1766)) (q (ReplayFast.packedGroup 6 0x4fa42c1885f0eb61d5427484e30eba1e345888c671926026c3f78b2f159e2b445648ad5151a37549148f63145626a439588dd03d60e9c1d4845d09f2126c16790c88013230c0678005040631ec10a8b47171e2c041138239091222cc64e84ad068200241a2834701323144205843b08862f1461c93e90b06217c0d6875b0eaa138c3ae93f4895b001406781690406230c63d88b3193a089c1528c99095a102c21d8431066e30e46288cf907821e346498b2f159e2b2450c8a2b275e4ec41d344ad800a033c0b48203118631ec4598c9d044e0a9464c82151d36314427e8ee315e2161c3ad875d1926325c41484ac89fb004c00280cf02d2080c11c8fc3013203e4041904b11863a6c6288c7b1166089c1528c99002e085446088d309de1e646fd8829213a13f44c98ebe89fb004c4618005116e324c3b984ad193a259c7e344ad8fba0f5459793a3159e09c469692288913004c04084411406208c04c80f88407089c0398203044e01cc06a844127e61d6c22093f303ce24b430a4169808645ca067c043019e23048b98c0a819f001446180cf068e0d7c1b28169044e122410c8c508913089c74e8ab3177d05a6067836506be001446088c3192a31645e6843126d1033e00288c1118605a464a80cf01b603b407a80f3179a35ac0718cd1095a32cc7b78c5908620de49f68489199912b6460800502d2230c64a80cf01da2f3431a80db1ad6038c66880b901e649f462c895307aa0c8497d8a1d1bc61f6c4d38dc7157217942f3810911ba1a1424b8727194a1d7427e8cbf0cf231bc3a2864703fe183424980368913253c05c863511821a242f290f714e6363453681e5138a2ae4567810911ba3d4c01e875d199624dc13593e31be9038e46088c3192a03b45e680b90c6a03d406d80051eaa31640718c4107820c8450e89a71b8e179474081070d0a32cc0d593c325ae259c220871f0b363a9a071c8c1000a3d5462c86351186325421d93c3272232cc3b78e811b8e2b0446e88b119d9033e46188c102d2325400280e318de18c42448015095a157c278854b0dc21694668892f27aa3d546a58939188224dc62c8ccd08160f043bf88dd1572378c4e580ce8abf4d9437180de8a9723040b48005118632540718c6f0c6212242a58cb30d12254400a85db11a613c42c186e10b4a183c9ea866f18824da41e58a17081610c45678ac915aa31645368a19145626a479b9109253e0e9c885845b058a2e822a5c0150d9e4d9430784f115de169465286790e1a24ba244c8c102d2038c6378631118632542ed800511a6122422186e30a9629e430a848f0c1e01cc19f9369049e0de412c8bcd0cde316405c93c319a2254c1ea92fb06421f6c6f18745157232fc3bc88dc8a97087c0394489918205a40718c6f0c62230c64a800509121b3c2a58a79043e00241a28c5908761104620800f13f618522aac1ff197d152e46188c102d2325400284d90a7b1104282c2230689122646188c1192a176c00288d31966122453c84d90882088c1a1837f0cde35ac30744d98022139c9a64489843e00241a2834118b2102c21d837f12be31048cf8bcc81c7230c4608169192a001424480e314f2087c03983450882003c2708ffa81c7230c4608169192a001425684d90dc6183c3238cb30886230c4608169192a00143718185013608e44629369207a2f341bc863518b2257c0dc8f6f19a24e4466680e30d0a4a5465240e3817243c45398d8d138a29fc08392ed01c6274c4d644d9801a138406f44ad8882088c8e544899186230464a800509ba3fea0b4c0051186089c0b4879906460dac256886127d2110c1a28005118605a419182270f320dac256886127d2110c4258c991182427410a80db034a03a45e280b90eae395462884a3193a3afc461896719221224257c8b1192512b611381690f321d52251c7df25cd122631a8e811ede371c64e8ac112ca364c64c4455888603bc1a2436b90be4e2a191c2271af905a600288c302d224e410a832306d624c21e3c60b06890dae11381e706890c8e11384410862110c9bc93f301be0a943ad885f00220b1e2dc895d0031085649c8215088210c4221811f27d2217c369892e842b089c10a82a51931085649c8227129e25744ad8c9d18a232447aa800912621b5438b4169844e0014461816918ce18c410a8c51058e110c1a2819d01d22f1405c8322858f05a44618c67042a31443188227047200141638345067a02645e280f9017202a4191c2a519321dfc46e8ab91bc60c841df83c11bf230e2163c8c3042a31441138005081610ec2208c3927d20f0442f863111860a943ad8755193213343ae878d11ba324c55c8abf1586129c6ee8a5513521cac280887308b50a9e22180e906850a96425929a8537153c3e842159d3a00120b4c00502d2089c0398203a6f21104430875b068a182c8d541ed89d600ea0f3c0f50e2d05a6113800500e6035422093f315e2161c06f87570eb61d743c9885f0e2e24b40088613154e298455a80190c2e4a8c6a388dc81bf4d94370800c81ab01cc1a291cb0e2e02fe1958036814718d43188bc080e7110c10a4005917e230466988c3193e028c05f80f5000a08bc69980790b5a1832002c0bf117e230466988c3193e03b405180050086234c0398c7909ca35f4306875b073e079c19e4073817e22fc4608cd31186) (q (ReplayFast.packedGroup 6 0x320c4d78cbf03e2398c03b40e38a0a0014460823f19a2038c6668157a72211040ab40e381c623042828005047e33447aa8c59059e32cc0d688c3192a037c0218c0b00122fb41b1878105ee23745608ac3150a26a45a2845b08c62f340c590e1042a193c7998c6e81c723042828005047e33447aa8c59118632546528043181600245f68363077e4ef41e08c4127aa4a640a687430b4a168430a867901c61a8c641423f9182001428282cf196606b44618c9501be32940218c0b00122fb41b1823f18b210c47188973199a1e0446e8ab91b62285c4808f5318820efc66583b725324f8c0a68742847f23040028505059e32cc0d688c3192a037c0218c0b00122fb41b183d51eca2b3c56a8a191baa26a418f88dd0f0a08fc6378b4523662f32167c005118232942828043181600245f688c3192a4d4493e8bcd18b20b3c1688cd107aa3d945678a1916b2468c65f831d916e320a168d3c30d3a4b5c87384410cf216843a142cf9fce4f0c7aa844118b2055c4ae8ccc842b23040028505035a230c64a80df0086302c0048bed06c62d5c5878cd11eaa316410a82c308824e4449b8ccd10521e0417b88dd15722afc5618de31ec626a45c88b8921161bc41e98462842b2304282800519a23d5462c81ad1186325406f8043181600245f6836302ae33343c088dd158626a410a893727aa102c85f8c40842b0d8c4608ccd0f02237455c8de317222b0c4d48abf1b7a3d8c6c682f7173e2d5c58788c3192a20a45c488770b6a1bc42db846308c231bc1e9908b13760b44551824303e20c743ff85e50f76320c2568866835b25444af8cd11eaa31620abd3911a96110c3a140df8c2e18ec8c140cf86f60d0a022c8530089002600288c11186002464a8d6b042a230c46080cf0012320c64a8043181600148718bcd06ca06b406f8c6f0c8212b430780f501e61d0c93f8a79043231644598cd1126e254c1ea88c110ba214c6658ccd20062b3c50c8d77063d037e10a88c31182002464a84f701be020c07a92ac81bf230400480cf190613dc10a800501be13c43a18223043222cc00488c1118632540678c8326ca06b400288d309f1037e0d680431182002460588c3192a033c64190e3179a0d9410a800527c6332c06f8dab0c7e4f0c079860d19a229e42d2821f1fbe24d49ea821902ae24e44b88c59277a3334801877f1ed9037e0d680050ede23040048cb3000a06b49f18ccb010a010c60588c3192a033c64190e3179a0d9410a88d3059e31049ea89331052169442880df199a29e43bf85b7043e3da410c8abf13263d8c45888750fba32fa167c009118200140d693e31996010c60588c3192a033c64190e3179a0d941678ccd0efe3da455c8db109fa31647aa8cd10a970f2c80144fd86ca1dfc7b48ab91bc63a2456189a9157e3d8c46093e31996160c0dc8a8b231e442c752840f126e2e8441487e0859f23044618c9510a24fba0d6c0431182002460588c3192a033c64190e3179a0d9411c8005081610ec2208431088631043a18c59078212b4637863d035a18fc659895f0372463c51c8a37147a28646ea8db113962a1418f8e8911ba0e9c0ed82ce835b002446088c3192a033c64190e3179a001422184410e8612b4637863d0096160c2188c5908763104205804318160d9410a8b9f16ae2c3c11c860d0c1e355c06d80f3066e0cec53c81d709fa32cc04c8cd112a606b446e875d0ef2155413544fd8c7a0f041b2895f0372463c51c8a37147a277450c8dd51b62272c5428eb5063e23741d382cf853a0b3a256c6411ba10b3e4af88c1173e2c3c3bf8779199a07dc6a589f319a226ec2b28d1a842b230406780091906230c64a8043181600141678215081610ec2208431188242549a68c590782438c306833706760d7c5e686170c7e1904659804b12be463c51c8a191baa0c7c46e81e50eba09aa10ac8c10012033c64182151166334210ac8c1001200144618c951ad6230400280091186325425680431816033c64184fd18b2152c10a8bcd06ca0b3c00a8615126e183407a8ebb0c823334637877f1ed22ae46d888ff20061fbc6658ca516a232fa2a5d27d06f2085400b83bf116633441e58c4116f248946fe83b7044603d47ee9095002211ec49b885b06160a4227ec8c10012033c64188b309f9141600288c111864b2227ec4510012230400288c3192a033c64182cf002a234c6b584f98c2a24dc499860d01ea18fc75d8992859f121c46080cf0012320c5cf8b57161e230c64a80431816001427384dd18de0a9c10a8bcd06ca22dc4598cbf19a21de42568f6909122ae46208ddd1b62378c762921f200a26cc27c893709fa31641ea920f059e0c7a27ec3791caa37f407a8df489f3139c153860b0a0a4252256c93912a23f44659448987961de41b28f69157237746d88de31d8a487c7448d6f241e3492167c1eb13290a9e22084430021085607690e306fe4254111834284070dfc15340099186001410182270432002462841698f320daa04cc6d325ad002600280cf02d2080c4618c7b1166327411382a51932002410a823911820d7c1ea82cf1f8602645e284890eae37ec84e8cff2006115403d8acf09be3754633877f1ed112261af875d0f1a1e646498c671eda2cba167c16907aa0d7c00282031186089c1528c99042a2d1c5c78b01081610ec22084431872) (ReplayFast.packedGroup 6 0x212c9958c5100122f9408f818b03f224c44b28c9d07aa25c41b188d30ef607c45ac89971436378c50c87e51a762ae45678c970e5e237448084970c2e189c81a8ceb0d0a423406285fc83f3212c1b1843b0882110c61c93e90b461b4c202875320e21e1c31381f91925062e46180d5000a01dc081884b126e110422193e9125e25cc6288d9f193a047c0048be50086300c202818b1926265c3f287db192e4074647418b9186002406a8be500ee0014081884b126e110422193e9080a010c60193d51872367c64e83cb125e25cc628840b12e2047c1b18787274e1d4c31384e911ba2ae45618db11352346c22d87db05d63ed2081c8c3000a01dc06a811f00122f940218c0306c632643c084d90206062c49b93d508161104218844318723f6462883c114720bdc9e38dd503e2237464993a70c4d062e08184d901aa230c64c80770012001402188d303161f6c2578c930fde1f7464e8c970fa61f442cf85550dca4fa42a7822f08824884144807d068a0cf42b1c0e5073d155606a88c31b220012257c18b0fb6230c06a84d91932001403b88b1193a1f7c64b87d10b3e158c1178d9100f1062e06a88c30086300c0048be519321e041b1800500ee047c0c58c9d0b5a237455c8ddd1e1212ba0c5c58b159e230c06a800500ee047c0218c03031615522d6c0d50206234c4598cea8b17040c461800901aa2f9464c8781000a01dc08f804318060d8c4698a8d1baa237467588b71e12324a2aac23b11fe30e41df8c8f20221b749f4418b91ea040c26c88c3001203545f28c990f02001403b811f0086300c1b188d3010a020411784410dca24c44c9818b11ba2ae46d8823b11fe30e41df8b791bf20d141bd814f01f1062e81a837b1405040e26c88c3001203545f28c990f02001403b811f0086300c1b18b47171e1bb427e85550da64fa4161822f088224c44b38975193a31441ea82f70ac6346c68092fb159e2b4456a8dd51ec626a446e8eff08b6118c2c581630206062c8c445638fb61f7c3f78c971926161c3e8875509264eb22aac92f126e4f5496b8975081630e464e8c51217e0f2c51b8db11396346c80183a70fb645d464b44fd88861b5449b44d99186002406a8be519321e040218c0300ee0014460882910be218484e93e90886136449984fd12ce25d464e8c510a0b1f7c68044fd81aa230c64c84d9000a01dc430885f27d20614460909d105200245f28781023e010c6018363168e2e3c5808c9109fa3d5464e87df0a0a23747d590348a0b2ae455f8db11ec6401c1ed911289fb001446180d500ee218442f93e90886326426c893311824274414800917ca047c0218c0311a631444c984af09f3478c3ee922e89b3001446180d500ee218442f831d9b224fa2168c1a1077a4044158829082af09c41de411f9272047c42f886110964fa464c844312b624cc36a8c90823f24e4498892f088210c4221811f0da64fa206fd331217d035603b8009000a010c46280df0dc2055c49589271b7e08bc1a280d50c1641e2163c00d045e472a0abc0df0dc21b8c0ab80f3001a11049ab415781be1b843718157126211044d541f983f242620abc0df0db21b8c430909526f2290a06fc2c702ae24bc42580de858f004c9b282c70882110c9f942c7a6ca24dc3a891ca82af055c49b81e7104607b430a41578882110c494937927e626ac03f84d901c70cec3ad40df81be37cc7188933125e0a9c84d840b087611042218f4903ce355c52d9379001a16e43098a5d0032471430b87811ba5037e49c8df31c6224cc49782a70882110c4259379001a0b1a03bc0051182141403b8cd101be24e44a98e3118b1037e46080df199a01dc66880e30a0a230c64a8009000a010c469815726c224dc4998cb310a621444b986890e86320c07a90e3047f0e7c19f41578a0a038c34288c1000a230c64a807719a2037c6668ca50cfa04d40218c0b02ae332c11f88fb0cf200245f68363081610ec22084310886310462c87430752167451789cb0c1a28646ea8a370c2e0c7c86b88dc847f19e433e8537026a08fc49b8933105225cc3e08c59153a0b3e5688d1a847f102c21d8c41042b0f2c11d81ada3d20ea20abc685108a24dc22084430e86348c65240df918201dc66880e30d0a14140218c0b00122fb41b188c3192a00143c0894f02ae06b462c927d1966037c34488dd194a320c55c86791fbe36c454c8537105208541df83cb11f631043e092250f9e332a10ac8ff0fde22dc65f41ad918200140218c0b00122fb41b1807719a2253c0ab886d01c614145cf8b0f11863254469845107aa0bdc0d68a39159e116c23190031a360f6c0c58167199615ac9f18d29126e24cc4f6885d13261d0c37680f5037a0cfc07f839e835b010c4608c0b00ee33441ea894f00122fb43c080e306c628646ea832116b2237465f85dd0639055e205843b088210c42218c4118b21d0c1e590bf146e36c44e590031a360e9c66587db04e2216c3e9407781c6141402188c1181600245f68363000a3d5462c8157199a1e044ae8077081610ec62083c1217e28e450c8dd5064223742ee88b3190501de4608505000a3d5462c800917da055c66682f712ba1e04071804318160d8c5cf8b0f118632549e18937196620a406f88dd15722afc5618de31ec626a45c88b890ac61bcc2db846318de0f4c4598d291162))))) (q (q (q (ReplayFast.packedGroup 6 0x23140818c250c6e0024615877f0dda30644ae80d5117e30c47dc93c111a60c7427691d70dc622c46178993157630a43ef84af03162372257cab91b62346c03b431d8c6e30ac2db877f0dda30644ae88d3063a475c371861501d606745dd93bf037223745608a850dfe126e342835f8cfa308218ec85f0dc224dc30a8efb11623e22081c005118a30640048c2b02060d7c5fc88bb183a288445a8c2e820718dc4628005001230ac3bf8c1912ba237455c8db10206129c18e8c1c880b183430784ed01d63a9a18ec31d117622cc5fc8d1b185d0c763f7858a82072314002800918561dfc60c895d0c6e237456189a915822a1455f8a551572377439285b709ee03545bd8af3117e30c47dc93c111a61cac75b85010a121f6c3f887f31852133442a85870ea607e43dc89370472102c081845d0dfe0efc3428c21255e439c2224103836e06e498640d5918a001445f8c311f724f04430810301a90a266c78460820722fc462800518624f0443080091f72102c1718433087a0b7c60c8c1702062f6c08f831d05120a964588c2e851323140028009185625741e28289146e36c49b8900305490c7646987b90ea9047e272875a82070b8c45f88c5000a30c49e088611f72040c00288c5117e30c49e08861023e24ac20582e3086610f460b8489184a101461792d71846002461582df0b6e18dc24d88c5000a0024615877327820c7454889e71c32140218ec8c5000a002461587730639126e4628005094e22cc60e4405918a00140048c2b0ee630644ae8fb92782234c47a83c513261fbc9b88acf15922a343958d7d1456306c20283a889131e343aa4405918a001409a84a7183a368c610411f918a001445f8c31086610f460b82df05c6102c9e088611f721d543ad811f18461b3c497428992ba0da4869411f918a00149e08fb909ca306c266875d1832002461585b70c6e047c1af836917f22f6c3c68c25051214045288ddd063b3adc39582a598521f6c3e94289894e101208fc8c5000a4f047dc84e5183618dc0048c2b0eba257446e8ab9157e2b0c6d88a551352047c612878d17b642fc03b411f918a00140048c2b27823ee42728c1b0b6e13344ae872520fe30744598c2f063a4dc2081cc1b018713949ed4009918a001445f8c312782002460c8973109624bc46280051f7222fc0818c30801322fc462800518623ee40818289118a00149e088bf18620a94425800904620b8c49b4009918a00147dc88bf18624f04425848905122f6c6cf8c2f0aaa0a940618009184a047c11581e1001e0c74276899717f2126c56788fd125e25c42578c22893700147dc8dd511ba185c3064489800a23141448bdb278222fc6188d9f185e15541528009184a3ee408f884b0102350c1188c1703c244fc60d831d132e4dc45fc8acf151a3a4c202431d8fb61f4c8424289918a00149e088bf1862367c6178555054a030c0048c251f72047c4258b3516f62bcc3c982210b5a350c60b83c50bba03c430a860f099a139418e861718362fe446e828915722b045dd8db1091223fc24d87db210a460424645dd83da1d4a2d6c2a5000a4f0411287931f72387c03c4555800a23140048c2527823ee445f8c3110961d743bc8def183507e637181f889b327846bf86e30dc23a9a152c8c5000a13645fc80c3001230949e08fb9117e30c408f884b227e0a943aa8c1b17b61d740f88555184618dc46e8ab91bba378c6b6831f183a0f542c5c8b3185d1556612811f0d9e25c46cf8abb185e42144cb44d9917e23140028c312782212c7dc855509b2162a2aac00527823ee445f88c51862212c0618009023e15542c5cc230d9e010a2aac005118a309446280051f724f043ad84e518361de431b88dd11762ae460e8d8d1de1136661086d91b3e30bc257c689080b22ec60e431d800a3ee446293c1117e30c42728c1b020600144628009184a1de406193c11f7222fc618811f1b3e30bc1448bbb0c7a3da455c8ddd1b1a22ec60e84a71d26178c8428abb0d1225c461142898ef200147dc88c501ce183c30b86450c96237460e8c231572129c3448a6a818722fc462800518624f04425836917b61e4c061875483f31b8403c40c3800a23141b48bdb27820884112879306be2fe422893bf11b600246128fb9117e30c408f884b227e1d4c60d93f303da1b8c6a180eb0186367c60b860f015630bc1e286450c96052c60e8e9f27c2129c7bb4009918a00149e08fb9117e30c408f800903170d7c03b411f92a6257c6178c230d9e367a004c0051f7222fc4628c310012040e36c8c20801300149e08fb90f0e387c45f88c51862212c3aa8009012603567ef8c2080130014462800900ef22e45fc4009800a3ee445f88c518624f0442591791a86305c6cf8c2f001222dc60d8c1d0c6223744978ab912e236c492b8c22801300147dc93c1117e2314618884b22f2306c3c28bdb117200245fc404392e224ba004c8c5000a22fc61893c110963ee43c38e1f16e2475c6a18c170dc6367c61783c50ea613ac3aa8221163a002450c8acf12021a149498c208013231400288bf18624f044258fb90f0e387c5b891d71a86305c3718d9f185e0f143a984eb0eaa088458e8321015a24dc078819f01550016461800500ee0354081884b0316002464987870eaa1d4c11785a306390026461804301aa300c002810300ee) (ReplayFast.packedGroup 6 0x7f445e47f58d1232c23f0c8c719c91e160f1821f1f791e063c081dd0eb51e060f1877f845a3ef23bccce7117e338a3b9cc8d117e32222eed1e317c5162e00b86dd0b16177445580170dba162c2ee88ad0dba1dbe20186788e73255c4aa8c548c4b1ce43b78bc30c4a31fa3b7c6190c3e2f2239ccc9118f618bc5e246f3992231ec64c9337192d1bc677e8c1f119a309a2c5c6790a7e162a2eec73b0bba0ebc83a45dd8bba1b7433c85a1125d1b3e9668cdf19c6256c65d4637800a338a318cd1b11fa313c3448c548c13001461688d11935178645d8e848bbb1b74215843b0106005c00989930cf214fc2ce85950806131483a86530c1a22ec2fd85230766051c38d80fd00d2073c097839b04c6098416045b3800a30446678cd7198a33746718c5f07aa20ac68745ad8a7e005c2c588df1315162e45985558e761322284c5750985140603e807b00fe0a8e002915682db21dc43a88ff11fa16cc0b682a322b513662bf87d0895f01a42a38b1a89371f4c4038b09256a3f12202c2e308990d7e0ce80a901f90d660328067080d091e0f8835b048d0c764c38f7882bf003c0af42a5930e48020ebc5750af61c8a0c5c42d0905040e83a8f8f0d0100266728005800a231400440d5908e212475340999146227416a82ad0f3e0c4a03bd14f18be2504672403d8b9e38ba004c0d51f7222fc618809900ee307400488b71849002608180d51f7222fc618809900ee30740048c2b116622ec6178bf9129e1fbc01e8b2f11fe08ec60c83bf182e10d41db814d184100f6081800918563ee406a88bf186202649e08077183a278460d877f159e2b446ea8f63007a308c9eb831d1b56101475f8bbb12ea0d647b4403d8efe00f42db84351fd621d2081cfb901aa22fc6188099278201dc60e91d709da183430a8645159617bc1af40998dc21b8c8eb407781aa3ee49e0809909da475c45f8c3100ee10d401e8c23001230ac60c895d087e305c0cf818b09ca306c318877f0c1e192c9df88dd157237746d88103184a0a9424d8dc080ef4f047dc809909ca306c0048c2b0efe22fc61881d7185e253c03b8937242e20a442a8c2318521a242db92f080ef062c7dc803d184601dc3258de1184101de01e8c23001230ac0eb8c2f129e4f047dc809909ca306c318877f01aa13b48eb88bf18622eec9df88dd157237740818c2500ee2a646c685e50d0a30847ef92e11052215429b8c290fbe1f020ebc8bf18623ee40eb93c0831703547dc93c1013213b48eb88bf1862068c0c58c2f03af4f0c92e803d1845062e06a8fb92782026427691d701d62eec07884eb0c122c540ce80db09ca306c318800918561dfc45f8c31129e126c7bd8c25031637642f28bdb14d229b41108d59159e162c244418b977601de05c807681333ee4306800918563ee445f8c312782026492e8c2f03ae3094257818b09b112be325864f184609265108c1a83173ee40048c2b117e30c49e0809924ba30bc0eb8c250fde1dcc30b894f166a2dec565849b1ef623f460d8acf0c8e375461188dd210e1e640c58c290ea620a438b81851411075e30b800918563ee445f8c312782026492e8c2f129e176c06a88d30a02075c5658509049210d42aa81bf17b6421c3c088dd157236c454c858b22f212bc49a458b9052215461487df1ea61f0434285370cf630820dfc221037d155606a93c1117e30c47dc925d185e075c2848435001230ac4a785db11a600dc1ed882910aa30a43ef9217184619bc34484b51ea612545688537153a1f02284c0f70e2e004c1edc7530eb61e3411841d7a782185c0048c2b129e22fc6188fb901aa2cd45bd8af301d6192c32787171846306c3a9875b0d121dfc3c6823103ae22e45fc834f11ba2ae46c68db10bc63cdc8a2900707b63a62280cfb9117e30c426ccd85184112be4ba866e81333ee404c84af0c2a00f46118fb90c9622fc61880f71596068c6108af7126512be3068fb8863b00147dc88bf118a30c461186cf27ae1832081c0051f7222fc4628c310d9e002461593c126363a4c61487ef10aa4b5c6174099800a3ee445f88c5186200f461186cf001230ac60c895d01aa4f0400982490c2a18348eb871701ce191c9eb809917764efc60d8c1d185e1dfc7b48ab91bba1d6c3a982310f1a494c612403d918a00147dc93c10206306c01e87991bde00147dc93c1118a040c60d84e501aa22fc618885f23ae1b8c1248829007a1e640c58c29183200246158d7d04422c749a680eb17764efc18e8c25271a2ae46ee89fc863b22fc4628005186203549e08fb909ca4d3406d800918560c743cc818b1852136460e862d096a22e424a8bf90a6e3a043e08d5913b10c763cc818b18521f743ef82a5184909260788614831721546f7403d918a00149e08fb9117e30c406a81031836136460e862d09ca00246158c1912ba2f6c3c0836905ee237455f8f630316309418e823103c200f43ed87dd13ae30a201ec8c5000a00246158bdb0f0230644ae93c11f7222fc61880d50206306c26c8c1d0c5a0da446e8abf1b7a0bdc2728f630316309418e8213049200f40fc8ab91bba3bfc43b872b0b5620a424b89370a5a102c32793eb17750c764628005001230ac3c0895d0c5a0da446e8abf1ec60bdc45f8c312782161c61487dd10ee20a43ad418ba2f220a442a887718521f7c1524103800a)) (q (ReplayFast.packedGroup 6 0x100c3404fe7880634847ecc6811a3b00440068d1d09911bce46486f29f8f33246468c7919ce33847daca2119793db63c788da9e9b1b5c7a04a9792fa228a40ac8151152100c34088150cf22a5c17182e71e993da60b98ecc9e8300147b48ce49d6b1e4458f4a97810210cc4958919116a0ffc0b98a970991205620186810cf23ad47a08f6d10293e463ca8b749edb10b417182e714af162c52b47e38fc6339449e8cdc93f7029c4fd4a578eb62dd240ac4030d0219e47a080811c56148409a82e305ce162c3ae8f4d0f2a1eb45c48b0f088e0204042840b0dd23acc45786110b1e03b440a88c714ad3da64648c9a9e9b162c7a4c75b163d3d060408e2b08821b6430487950de13bf666f8c6112c232ea75bcceb0d9e1e063c08ce29d6b020471582d905ce386c451892b0f221e9c58f49ad9d661b142f089ad127a16ca759c8d719ce337c4a48cba9d4b331c66c91c919bd3a6681f88fe9d273904744c8c719062fb465f8c6f181632cc6838bcc9c8333246468c7919ce334c8309307197938be6248c1318c242645fa4e2b898e132c00a8d1c9c3714742ba84ca9c3315d4451458b8a1e123c26340b1816222b42c54e0799ce337c4a58c609bf3315c1ea8c08973b332460a8ce118c6416c6828b2e8b172e742c590e7001e10f421b8d96973b162c873800f05be024c5ce873f03c537de4668c9c94af310452b917b1c1d376661588d119311f8e49d87e29bab32746e9c8d1185d36fe30284ee973b33a405888ad1739363e17b8c5697132e242168b74973b2e746c78b1e973b0b9c5ce850f20f12e762c58f8f002e2e742624d31a07e34c46634db5919630926d3d08319c9365e0048d93800a36464658c2c9b1f33a42c5862701623e3c33c8d778db219fe45686088163162c00b867f01621cfc6a38d77001e05340d3867b1f1e151c14684c30fa61e2c3ce886a9aef0b8c6b5c28703c5351e21e843f001d02c633f858b002e100c263850f0cf2069c058800f087a10dc83c8b749a8b24f446a4d3199b21f7466f49918d8a1a044c883af123134b61d786809a4b33746628bf319ae33b65da8c5e973f33346658bb518b1275e6738cc9191a4184745467f8b16275c2878521173e1cfc3c587a10cfe3e3c674800f034e33a400781a30c2629321a7c34f11b933a617382df0fa519fe33f8ced034e33a2684c6d90c1133b633d814119d3003c04982df03c52e7e00b84c908062e76032867e97132fdc6738cc919a6312c66d8c6319c20bdc41583c51a1d2dd6832905296a3261c4514b0f8d8a236a580c9a92369275e00b84c300ca15bc33fc67f11f7069c0cf867a8cff004c33f462788861104007458b8b16275c58086270a42143c25f88fb0a9a1f44058867891f7020c042844f002641d40a88063052622ec47d879923ed23ee47d860d11b527ee0b881508c4f1cec58746218c4e31d464d8621197126d64da8ce513f6339a58fc0050fc31f846674b0f8106162c00b8013098a01940a890749603275c36e86790a7e16742d08b010a4218344568b0f14992c7651e8608961f3b9430440578796015a580c0170e761312579cce311863272561c8cd19352afe61c88cd18812ace38c84710e352a2e3068a4c94d704bc098817701ad295e6598c4118b2302c8c78bcc949b00144ecc9d91935291e6228c5d181e32dc8cf8bd0947b10c438a4a0f8a4227f6287860c93f7254465e49d78e76275a4ecc005119a333a3fac7f51901275e2c580830806004c00b84c900ca19fe0a886808b5b1b7433f458b8e76162c00b85ad0f4e1e3c262856f1a42274e47d8678938b231c65f49bf8e5e416460681f117dd16b62c589d313ae1b5c00485ad0f2623622d6c9c513ae162c4e986d70d8e16642d387ff1166021400b85ad00ce13143c889be936b27644da8ce293b324ec4a28cba93af162c4e289d3002e19e429f84c50f22005c26284ad137d275603b923493a7005c36e8d210a7e167426285210c1a10ec30449c58b16005c4e287a70f36131a4e2c73b002e162c20184c70f2219e436b86dd137f236400449b5927e32e22d6c313131a228a2c5c5ad115a162a4d7c5e1135a236465e8c7919b6334c82d91af1f5d26b646c8ce0929f33444678c2e8b171cec2c548fb8dae236e46c85b38b66327a2f0cc9d119a33422d9c8cd19a5162e2d6858b002e125c2648403098e019403385750a42148c28787950f5a17842d948d9918e3eda2f0c6c70dae4adc34083b30bc222bc10845e1810a178246bc8d719c224fc65b4625997a323430c8c9e8bc3078c11a842506760cd492a88a90262189443e85e111aa235e68a895519792356670894118b91e163c28c9e8b5b1cec2d647818f02337243ecce7102b231c66845e18bc21bca3c2ccbd170232323c0ccd719124cdc65c45e1919a3eda2d9d2b710c616a22d6c58b002e41d440a853f0cee165426285210b661c6438d84710b5916ce2c5878520ea0ecc1d788150b3a19dc00b853f098a051c03485210c1a16842a688b30eba1e043d885e103f60b04175830b0b6521ce64d86bd197120563c29075075e051c1d9858b0cf21b5c2d185a7102a12f403487810f6207ec160825703c520563d787b904421d6a3c2c58b002e100c263850f0f091ffe2128fbc8f0b19e434086d70d8e169c1d983af0f021e1448c8991084a18223c2c7b10f0a) (q (ReplayFast.packedGroup 6 0x1b7404982a70eb61bc2202cddd1b6223f475242a382ea067c0a840b18e76406415190e71b6623ec91691d9080a02c486f85210966465c7928b2aa32f476458a50dfa3621a041d987d6a033439c6d988fb245a101421d86d90dba475c86980930b0e47da47dcdb3080a02c467d8d3f0cf200dc01d91b10a42184c59588fb1e4b232456248fb816210146d98d3f19f600ec01b85210c2600e421d85870de10a8e6d984050162100c47d93190cf23c943e8892d0b4e0044263807f05463f663d3879510d53c961738d0300f936ce6d98fd9097602c4873840519d23c945be800d20322b1481a8789232d40667ec90e7080a36cc67480b109763c945be800d0076024c36c90189e4b33a433e8679205205442a68063249e1f4c86f8ac5117e2b1c3cd8f24a1bf40a401b8039007619e42a68d852033161c91a8b2a9fb310146d98ce9016240640d38b7d00223f643d081a7206940662028db319d202c467d8fd90f4240642809029a05200327ecd181241a130a6d9d22d016210147ec90e724ba22b42f890df1b662df400650df889e437c7a04db3a45a02c42028fd921ce497493085210966444c03f8db3158949868d8868102a2018c92f525da45a02c420290e71a46024c008800d1d4e00ec6c2858724a74fa491ac8cd0e8548b667484049fb3100c47d92011fb22df433c4fd988063f62906c06724bd480617387d0880b1cec20251f7919e1d0a4e9cd3f13a619e28ecc00d0b3e4c628e9d2611655152e6238cd719c633742a58c10a39f1e1c58f51c99d66336c6738c8d18f2338466993171979471630a860d0ca22b2a8a6cc8919ae453467151b382be465e4638742a30f21a44d55183a29e32323f1c7e319ce338c4a18cdea287450c60a51818ade124426150db8c1e436c30651799d9a19ea8bbc637000a41f683e8cd70fbe33728aec3a9188d235646a8d4512ae318a8a7cc790c36327a8a6cc751972333c98b8cdca203310c3ef8c44a1b331ec4668c8295670f041d44781800a1e023b7c12b066e04ca33fc0850889101605890e70cfe040c0a789d30cf21014213842508563ef436b815f1196475a202c76f0cfe02c4081814f13a619e445990e7156643642269315080a021416c807d091e12cc7de86c50eb62644456898d11461eba86cc679087a348436c8cf723ad2ace21b843b156541fe0af8db391924fa2559c8ad1e821b5c15149d39f1e124403f467f8ede22cc3b780b10cfe41fc6d988ad13a6365a4d7c797135d274e4e990e715664362876cf0717f542366368cc117d632c432d8cc29bbf377c8804ab3885a453488949d393a62acc290908c956719e47c785951565274e21690e713a6236c86f85210c861eba4e9ceb313a63d043ca908da36219e24e9c42d21ce102c86f89e10c8646c433d8135117600146238ce313a630426d9c67f21ce43b46d9844f1fce4232876d07f0cfe439c6d9844f010a0b9c16c89911146260c6cb4db3a0fe19fc3b790e7016210b46d990ed229a3db47a0514d885a1b5c3219034a1db43b446d91138dae00440068b14a1db1e3c7a086d727e63a9c3084db3915a439c7a0842d1b662c7a86fc60f0c1a3a9c86dc0f3212b139c01d4db3a7e636ca83fc67f0ede439c058840b0896111c17382e3211a425483f86c521b322b47a050d78eb6236a869c50f210d41fe04286e920fe434c45687aea1a7143c2598d7b01e601f283fc8ad02061d6c287907ea193311c23b8c10a12b1dbc873867f0896423416c82e7010a42543628f6d0ede439c33f844b05ce0b648468085212a42d63628f40a12b264445188ad131942360428f8f0cf1421e24784eea10702a407c507f826a1ebc3dc875b091e00ec0548ded0c6e3acc81f907d800a311c10a8c10a0b71e4c58f481599b220f4668467f8ede02c420584970eba040c09a819f102a1b7436c867f0022003452d8a8f156a29843f2872b151228ac45d8e0f1d4119fe220867e8e731ce462e8959196d3e4662888cd18b1295e7c68cbe93a740fc10a49918a3a15d42e848158ede040c05886791f1e15bc2d084910b2a02142ce84c500fe0a5c2908523015205143068069117622b449788150c12067c4fd8431147a1c6c0e793df066a0dfc3ad87b0902b22643d58973041a1004160476f880620543b789d311be2054201876f0cf2274c4958a5711f602c47c88991084a25fc340814f20b6004436b8608a0b7131c59085211629264633c89d3125626447a04f91902a100c3b7867913a624ac52b88fb016225ec7c890459e9a0042819c20d05813e4620184c70a421a040a78d2d962a2c824e9cd2d12311dbe52b8815080623ec0589033208a274c3b7905b1f22004436b8fbca0eb1e5c97b4f919f22131a837c00d0031416e81990450ede100c47d84970eba109482d80110dae1b1c4578eb300ea2e7446d90a911921bcc3ca8c6720cb18ac648505b8806131c3ca87ad20a71a040a788e7006e4afa4e9c81514ae4114819840311f61e9c3c784c713a60042822d033080623ec33c8f4d206b00341515033880623ec2c5843b1a42475c7538d8519ef23449f44a57902a0b9c171843d086e295a678ccf1185a0d2462f4cf199e233da7f3c6c51f79205640a8fe69a2b345466e8945196d3fee6708cbd12b633927f3c40311f63f9c7fd8e2b1a3a19e4803c6d71e9a40163ca88da9ff7) (ReplayFast.packedGroup 6 0x407484191b1098a4ef43e8927500ca21640d093a6a8033d04986d4011fd9497e1638a8b0f721ec4290850f2106497c058930d1e82500680e823d0dbe249c2c387d305ba26aa986c2c715161ee43d885210a1e420c92f80b11fda3d0292fd01d0c1a35fc36d8ea707e21f4c3ad827f166d420e80e8e490992100c03387d7231a4ecc92f42c7951602c49a682c726192db68418b6c858f503ca00934d02064cdc16354139a0a08ea163c1a1098a1ebc032905d1e821b5c1638d96a803503ca0093bca81f4d34a0486dd0db23d2486994031499420e111833d068a0dfc841540390c208943ad530d95161ee428785210f6202c4a0794030206504c0d08f41117635fc9868ecd0152018c01b821120f641e2a09d4010f7150462909018a807132420180652805503ea0492ed1e925036430940b93fa1d6aa04c937280a19e29fec49727f9501e362860ca80b16847c754038d023b343088f4099db33146768bf2a803283c7a053ff845a365a9fec4030cf21b2436793fb99d61e029fcc9cb074947de6198417182d416e0e2912a951747dc82d8a8aa7ef0f2c1d553f5a7661f4a545d1f715163ad49f753ed8282052c9f680688ac70d1419e8563006d3ac633c8eb10d014fbe8d887b510861f429f6d10d00f547de0588a8b27da4e340588a8b23ee4fb63c8823d236241329f5c8c9192d4f8e19f833d006e08a47534eb1834227ea6edc22f06892db60068ddb00f20d12545ca8b1d6202c475a91b1098a131c03292751d9a068482d8d970f6a0d141178b6d1e814f8665c8bd30c5e322228ec5210a3a1c629edc8cb185d4f666238cc519ae31d45f98ce318be30443f28e66a7af18fc6f053d1987e104c62b53c182960032545d3bd0f22143c2908a8aa77b46c4262857b0cf14ec6624841318c14ebe0f88c12a75b0c2445153a7801a05429b1c6991c913ac60588eb126c64e36290850f26ff4bb4526536381623ac48fbd1b1098a15ec70386789d631e4442591b1098a131c4988fdf126e0194033927511321b7c36e81510026003414a8d7b85d227f6117860891f747dc4808f7d1f5120f67588c0681631cec05843af875e20cc4168cca875f333441e8cd4816302c42fa88fb26c635ec5cf848f0922005c4fe80b10af6132c70d87a70f5a1e541d7886326fe018c45486b7271a10dc5ba538d80224e2e36385a8a6ff01a40a3818125362dd21d7c017087a10ac9b083190d0605d41d983af00d20b04457820ca6f310e421b91b2a6c71cec058934d8af617d4264530f8f361e9c26249fd8e7627f2978c2df05b20b0294dc437261d27f647d89fd1af602c434284970eba4d3494d86990d461b3c8cb4d7b89221f5c6748d0307661a0c0d38d7aa53702c42bd84cb0a42386c4fe848f092223ec5cf929b25e22c7a94dd3631e824a6c3065363887a004436e885f0b514d8621e86dd00214d3605885f526994d7614287d6a69b02c42bd84cb0f2223ec4fe8491091e386c58f843d087e004436e88510b514cde3cc8b1ea62f1e7c3d584c4a61b27846bf86d71d4d2e7e0d38b9ea6031b649768d57125d254e4a98cbb19c6257c63049fd816217d44fe52f188764bb43044ab18dba216c558495392a6317c4ac8cb892a725444a98c54a5db1b6430649fd81623924727878b13fa2c7a973c7d30fae153443552e183463a9a4fec0b11c92393c3c588fb13fa4b3621d86f093fb1b644fe48fb8e7623ea964c6710fa2169c43552bd919230e28f4d20d23d13bd66238a1718210a8e00a854f054527f67278ef513f94abe95792bd196e252c62a52bd9292253462e52af997a33844b08c62a5472fdc60a91a317ad250e4a3894318b94a7634f8068a537069c36b809300220b9c3ad527f98ce324464b8c95262e3262880d27f220223f2949cb1f1c0f1b6452648d591aa381a7e9cfd3191949fe50b9261981e3d4c606525d81261d6a227c083089d493e173892ea46b078c03e461d8c6a18745e25201997233744b08c5ea137321c63f8961189d3de64ba8f789fd33fa4803d2bd19ba255c62f4fe998c2338c4ae8cde96fb2fcc66e8c110a0a317a47dc0b111f6426c0d3867124022df46818d7b8b4e00425bec8fb0162426c3389201034e2df49c08fe90d3235ec2bd84970eba131491a90070dd2407446d50078d461a640d386850dba401a91ac7a71b652df6724801716fa00427f4c2831fd2003a84dc0b10bea426a803ca8f001a488c8038a60a45b0f2c8f4ca1723d20e9a906c3cb078a2ff284dc4031c9200541515041a136410462f51f7987e370462b4d7b91f602c42bd91e523ee069c33886d72402004475384c91af613128fbc0b10af647948fb85210c1947de2bd84cb0bda183247dc0b10bea23ea8cbc005125902561738094a1bf437c65d894d18c1437e4a0893f18a940663068f40889f021422750078032255499d4f49800a3e5a792c4410c11101669884049b671e4452642a385461a0a5cfc083033e3e3c341492d998a338c99d8cdc91f702c4201858b1c920054151892d0d0622a447d81a71e4a41125c4c30f152d24b6058857b099639242c58403092e24b46d981a71712401c0084b898eba3c943d387ad0f2a2e245ba88c7085a2fb45cf8cbe9e4b0b8c1738f489b6702c42bd84030b1639242658521125a1834802860d1e8224b600a82a30d0623ee0d3892d0db2)))) (q (q (ReplayFast.packedGroup 6 0xa147a79317076a0a140a68d3f057648d40a692b32833455c460c8c10e853d3e39d8aeb04c202c43d88f4f163d4e366648cdb20b2339a575c261163e2bac39d82c7016218a40a69419271a1eac8d88d21001e214c143821d060e0ba29c6c73b04c24e343da542990a625cc9d654198e760984a0c53ef99ae338c82c8cc4a61b19e433e856f028e01a2575c2c713a643f49864261858e02c4130901d07a21cec9f78aeb051a003c9ffc14d07794fbe3c8879327dd2bae39d82c715d61e648d8930da6321402575c2610e760b1c1e887b90a42143c5758501029e4c648ec8403034a17ec0554aeb9a7e183457544cfa03a02c498688550a1e3f7c27742618e760b1c1308791277a46c48c6832d0f264c642678501098a019c10894a2899f1e448d893191a42212c36c90d328523d22130c73b058e02c4a508103029a053ca5284cf27fe1e649de8221294e35ac1308fc31b2d529e2d185a70eb54ffe08181470f7212f40348281076a0aec9ff949ea94b502436c86dd21a6140400788612855528639d82c7065a132426384030b16019c3cc9319231a19e410894a1099e528e7a68d6b9ad608ac00754a18dba14046b5874d2855527e14081e2a93b333449e8cd29e971f7c7a59002a93324cc49886dd20f6219aa4bc7890f2a131a129c25305d14ebe9d78bf4a8cf01f403f807b230d51964c39024a87b519c643540187aa400a9fdc28d07790cb645d832ca187315c3f28c5a865b0cb439d8e48865b0cb4290873b098d0cb6457832c9b1734c477e898b0e5634ec6ee8ad115563a645fa8cd119be3364630882b1f812c963448c8493173bf46988cbf198e330c5f58c5719821fd441582f7080a430a196c73b0b16131c16380b11b164c64a4c87911316140495b8b251e82183436b832c964b020c040814d10d20ef40f0875a93171cec26394990f2222d44c586cf0b1602c424b9465261a4fea4c5c73b098e52643c884c900ce0b1c45a80b11b164c64a4b9401293a262c1ef83b5164a01f41484b2587be0ed4a4b8ff103be50f46b5498b8f321e4424b898b00121474363832d14ba2ad45308019176a2c92196c00f04560a1c6b5832d07695276a2d93fca80302c46c5945b0b165002a4cd499163d416682c8d051d79526e00782291ad5526639d858b26fd525e0a686cb0cf552564669421999a320c66594212659524e4168c2a9ad735ac0075491908a12baa47c7d1283e21aa6c5c73b08050b1e16388a91b15511ea2380f8a0a30214828548d80fa01fc03d91b29b170b1c4568d8aa8f73ef4a3d948b845e0cf2a35cbf7182a51ac6314d8b8e76362c16384970eba131c3d3879529163acc2c4887d118e333465f8c8328424ceaa45c2c70e76131c3ca8d8b28a6236a2c4ceb31992339c6708c8d0b1232f2a44cc2b17b642fc60c5487927a1782a42ceb102063e3c04189fa9e7f507c9b68f3ea9070f2c8d154818f12236aa3dc8ed0706489a8bcd1790c1d362e163947b1b1651fe3c4879528fb22b4263547b91520b1a6c5c2c7115a362a02bc7ef00ad51e60f88028a8ef32fc5f68c592132302aa3acd050e5551ce4678c24a8e30c64160546f919a32626c5c0b1058e4b4424b875d0e761324263858b00ca019c29087a70f5a4bb46c5896f115e24cc49883590dbe4b6423e8481072a07426c5d2d11b163eb64578ea59d4a30fc8768c3d186e51b461c4ea59dfa3a946408c8b2676321a752cea51dfa3eb46638bf5193a304c0f8946c9f5b518c5678a6d1f5a324c99d8c989d4b3bf47528cb6a8db18647c34d8ba5a251344578d8b1902322c6418c8717c6313c600946b8fde2e626c5cefd28ce3a943448cc717ea318460981f11b164262752ccbb19622fa46038c5506b635d26a8cd311dfa5084a338d510d122fd46308cd91d4a0bdc4158ddd21872aac43b4d51997632c45f48c551aa20f1417b8d0e9dfb1ce477e5065a186319c8328c7aa8d35084641542da85a3272a33ccdf0d1232daa10d42119a14b464b692d0a8cb4bb43a58fdea8c724049068c3d17f63e946195461a5da3f7c2d284f0a86f4834a1b8bfaa8bf03a4753545d920223f47d487df188a370462e42c78e760b1aa2dc6c50cf1043e19e810f0689516661a84131899515e03c8ea7068551563ef8876a8a71b14507545183963b3433e544f815200da898d131189551366248c3d0d1230daa25cc4108263162a23c1a5288d21ce4398ce4a893067430a5447833a19eaa22d2db04c612029b6c54d26d9510e18082c0a8834ecc0f1543f806e00e46dc536b8a9a4daaa1ec6c70cf148d63e98df5246a21aaa1dc8cd187118a633e86810dba3e3a1d2c3a51456293a30ec61d1936322430f8bd28c3b187463d8629178509ee1d583a9059a09eaa1cc00d028a497aa1bc3d5186523168ab88c523ad405e0b99016a86b249c240543384520d12a18c787149925464a88a8ea15b42b45cb542f999e233c616542d99221a2463d4ec19d8207d2a12d4251839363e6c78beaa85726aca14d0791621509e0528036a84b103462754238d9242d2a10c6891965507e3e882e10fad497ea0a8068a107217484b4a8ba7ea01f2163c2c724be420c5458b1ea83b07ec0f1541b94c604bc1c881d295172a2c163925f210650669c687aea82f311450b8c0ea82b217413fc27f0fa5503e0a5807aa4eb1fbc11d50838f32) (ReplayFast.packedGroup 6 0x5bc4da894713a90bfe002878118ea32243158cb885e70b3c0b684910162463413082f30dba1b64364801105fe12ec4c993ab096e1ebc25993fc897712448c686dd00221b2436c8017002a1a0482e8063052a05bc52c8779096e4ff425987b8896f125c25a84bb096d1de612c830528690bfe17986dd02da12448c680110db2123ca188db310a60bfc3c98a4c85ff502c3da42f382da124434082cf04c204d48c680b1092e0bfc4c882f30ef24cdc00480051a491de624b87790eba1ebc3dc89ad000a365c6238c5f020a250a4d6cb9d1b4d0bce00a905d02de018c52c848f135a1ec43dc8f4128a60bca4d6d0b5131251124c8c497016205b41678491231a0984340801514b241740b782ff13b2018c2478b1f0f2642d44c689ad010a213c4c88b2a93b3251c96d83470eba2c7c3c98009000a311c6718cd7198a2fcc6c887e506e21cac9dc8c10928f261c36384810612004217fc01509221a0482e918d14b204d424791cf163e1e3417f80091172001431b8c4718be250e209907c85ff1a040b780631e82516c179c98909024b649e9875a84b30c1423d825905d10b3e0b6848f092202c4340918d028e0b3c39d88b31c36411449c891907da0f9417986dd1262004443082fe85e7251c1798ce519ba252c62f42f392860bca4a3c945128e1e4c67a494793b225164a28ce518be253465c49459f22251c4a28c549f2332f44af8c6293b31b144ec85b3128e3e42822c16d09221a040a382cf0e76463424780b1208a1b7436c8011281a0bfe02287af0f6212c403483ed05fe24644938252a08b05b424882cf11661cec1309055096241143b990b5000a335c6728cc518ea337465c93178fba4c3e4168d40a61b0a448ddc2dd05c21d6a822c16d20aa019c24882cf0e7622cc70d8261231a123c00b80b1163e46ec822884f0eb60b5c48688a2a56730040f88be299eb25ec67a51bb923222148dd875aa0ab05b42488681028e0b3c8c680b100d20fb482a83b4a51730346428c5b196a3a045e742cf82da12448c682cf22e642d44da5173a5261b74364801112a62644a1442cf82da1244130918d091e0b3c36e86d900221cec8b993fd09661ebc939d4030f7145ce0b68491059e1b648c686dd0022123c4298f4da816293225bc6210f010b3e0b6849104c21a040a3918d016212dc58f873b059e3d3425887b9117a04146cb4f4d8e763d3400880b100d209f445e92b507690b3e24b873b0ef234c4058875d09661ee40028d97198a002c082872b22e6317c69d82ce973b04145ce51d387c229e613e9442896f05b42488261231a1a0453c8b1f23a612dc1ef9272896f1e1c25b93a924e742d44c651d3963e1e4c3c88787113222140a3848f002e02c48e983b524e6019c148928785ba1d6a20bcc2d082e317a939c8bb0995474e25b8017041a01a4160905584fa411270cc22305d1094e13e825305812b7e0f88bf294f305b424882610d02051c8c6848f01622c7c3c98adf14f24ad41f383df0aea33d670c89ac86af33d41aa835717bd26b60088313135929e61da8a79065b0b541964a79802e29e41484adf963e1e4c0b684910d0246348e7814701622b7c7a68011109e41540338575275a102282acb1f02da12448c68681028e473c3c980b115be3d34008884f076201a415b82e9045e365a56fc017041a2b7c03484b7896e22f270cc84f1657228c16b875a95bf29e4181832d058129e600889ad055a0ed24d6c5990b4e228a28ec8cb18510cb613e82e11c3201a2130d18d26da507c008416d816209840b6893911520cb433c856f261e24cc759851d0e7646c2196c2c704c205b4454832d016229e487e9319231a26b496886dd0db22b7c007828720a641541da4adf95be2b345958955250e00624d6c26102da22a4a3f89ad28fa098286bc78f161d29e605882c715d605b449c826114f24b447a78931159a2b7c4228ac592aa006253cc0b1058e2bac0b6826128fa528498b931915be2b1449e801882db09840b686790e76474a0b6c261115205b232dc33d16e9133e4e28cc882db0b1c32d84cf21fa46341df8261065a02c40b68a790dba003c82990558e7651fc46f9499115a0aec26387ad0421414e4b58fa094f3098432d84cf077e51fc24b875d0e76274e9c6887d118e332c82c8cbe82db43f498c84970eba2ad4543807f15be05b436c8b2b250e006453c8e990fbe341482a416da1fa4acc0b6465b899e0984163832d016222a432d89d3273e4c3232dc49721fa4c648c6865b25a21b7436c90531d2a003a829c75d150e2b7c5668b2b250e006453c8a6126761a249454a79956a00643ef807d0eba1e243d18a7910ce297441589311a0249ca32dd0fd231a51f40b68ff1076a0a1c00785a30b4e1b5c86b416da1fa4c6424b875d156a28c451a8adf00322b1441687df20a6523482a87950f2e525c69d8ddd154e29742ed8ad11556196c0b650538f121e8c8298b74a8fb1e6c3d3947c899f52842675155a2aa1caaa50c2c7246a1cec13091d3915a100a267c2c70162133c33c856f2725133e05882c71fc6528426786d91e9e474aa50c0b1058e3f8c1309317263251fca4653178cee0eda959d3190f1e5232949c7e30d921b3a575d2b70cee4fea130caeb04c24a4a91ac68107621f5a7a7c6df029e4c4c8ec4aeb95d6098416380b10cf219f49e4856f0a9a)) (q (ReplayFast.packedGroup 6 0x3dca2d9c8a91d6516263cd87a709950cb616380a10ce619c42bd80b1092e1d7419685b30d8a1b6436b86db16562c3c290850f0f421e543088ea7291e33b4454858899db33b425a8afe99db1adc0c083b6961f2cac2d986d70db21b14163832d014219c42bd849709961e24a4788a9161d2e765f88cdf198631146078bd103e20d840144b6da7520ee22d9c2c7115216cc05882c725a20cb405086730af61a1424b875d16561adc031817b0302274c26587ad14f20edc7d649d391560b1a4d7cc931317234461245b3858e02842bd85b30d46262c4d745b3865a0b1c050857b1316274c8288b2b09961e5496485b2965722b41634b25890223b423d49d393160b1c050857b0d3226be80284ca93175204163432d858e02842bd879b0f4e274a17fc1f125090b1e19689af0db2028417f8aff058e251c4c58555091e005c2bd84970e76132c58f87992376001466b8cdd19ca33b41fb8301058222d410649af858e123c4d74a0f9a2a3fea4ecc95b18b926be0028a4d1e8218247cb8861230912d61f68d4c85ff155419682c701421a1424b875d2846262c9499197092e12d417f498b814215ec2aa898b0db226bc75a84ca935f262c36c91ce931702842bd8555286236cc26545558bea0282248d233159d0cb616380a10ce2507c4a3936b00221b7c7a042c7814202c4163857b0aaa05b63399237270102860b68491014222a419686788ef3283c46d46298706511a202c77918250cb6196816d0922098405080150162125c3ae8405135e4b4431486df0db2417452c806302de1cec4ec84b30f5a1e5453c88af1a62262c3958a93143e3a94a268d5128ee2f8c6008b99189d29e64b7848125b224c24ecc62920ba01944e9c8ad099526be202832d02da124413080a1092e1d744d788ad13b23acc5928a790f2a16262c489d3115e21f44638c410796302a4c8cd311322337a592c497096a2c3e3c491c91d6621f446390bd1966320c315942093b322b44d7849113b229e43ca8b0e94f30204715868093b31b14a4049af891622b44a385b3a902401424b80751d6616ca4a3c6d70db60042379c5a710d1122e36386cb00211016196816d092202840588681231a051c245840512723acc77e89310dba1b646fa8011128e4eac379839316f21bc23b9ccb112aa330a202c48b02da12443408147231a0cb413080a1016210143b986dd0db2004445689af0f2e2db437849af8e76125c3ae89af0f66275e46f93aa8ef331dc6458bf5198e32ec6838bd48ee71014245816d09221a040a3918d065a098405080b10ee622b439d87790f2e2dd41c08e828ef302143749255091e005424b875d0ef226be258879500d2362c13e83bf07691de6265804d00ce239447388af0c22035c2048133076a03dc16e833c8ee712448c684970eba004436b873b0ee61eb44d747738922463400886d70d02051c4569255002e00547de88e511ce22bc19f833d01ae511c11981330e7f1e540264405891605b42488681028e46341968261014202c424b84050dba1b644b78011128e4eac45686f30f5a208483285e1292a49fa379c73f002e08343d984b10ef11016245816d09221a040a3918d065a1ae413080a10162125c3ae87730de6021439f86e9080a1e5c1c9830513a60efc32dc8df08f9101639f848f002e005424b875d11ca237c47388af0c221e0406b820d077e4ea432d84b11f8e522c0268d31159604cc0d58405132236d4a3a8e98935b308c3448c1c9323336463b8c8b198e4c3c65d4943964a32d2202cc73190e50f465b862b080a3c0a379c4970eba004436b86f30f5a1e8c4d746f3802e125c7de837d067a1cec11980750f2a16ce7e390650de5122e0b684910d02051c8c6832d04c2028400a80b125a21b1c3628011128624e446a89910f2e0e4c18285b309060734825848b290e37624c8c93911aa251c456873f1c36005c24b875d041a1de42588991191a460c60a89d711ca02e439181cd17ad264646a873f127222b470d88d3002a23944738723039a412c6fe8dd9127a32744688622928f0f7c1c48780928705b4248918d0d8e004413080b101424b443628681028e0cb44a188ad09224634363801125a21b1434081472902386c472947b11b5250e24b875d130a1cfc4a1879707260c147f089d2928722b439f8e1b130a005c00a88e5115e1c8c10681cd0cb6249e8258ddb1f791e061da82d508f90bce6388bef192e30346428bcf05e600aa32dc73f092e1d743d989d309620efc32d473f8e7e12e43bcd3a90cb729e4034432d82da124419680a10f4e1e6c00a8773099612ee032905d0d010cb605088a9065912de86f8ce7197a2564631432d81421e6c3d387730996019c0b68491231a12ec3408147016212dc7b686d70022237c457832d08120ed225bc4b701421e3c3d3879b02da12441308773231a12ec70d80b113061de436b80110612239c4518df50cb51de646c8e408ee722b405044bb8dba414c00844b78162028496890d685e7186c30f8bc0859f31b46408633179502860b684910cf205b42478491002a0b3c1798681231a098452c891911661cec45a80a10dba1b644938f4d1a3902868c686811c5612dc3ae8773163e1e640028cd7198a2fcc66e8c111e82365c050912d17a512de4b28eb485e70bcc94982cf02da124400a80b10d02463482e8a5922e6) (q (ReplayFast.packedGroup 6 0x317c6718c47191225c465c879d18ea18ac3cf8bf317562d8c58c9359081644f494fc8b9182144f63448dc115aa26a45648a2b159e2864536908d228a0d6c883910b253e09d413b913ca98b53149ac84431b6553162209358a98722dc00d54c1887e38ac03d54bf8cfa1c7ca5bc19502de4e9aa58c5710d05006e58f8e0700350a6e7cb8853087a0a6c0b68f4e8037006c58f94b714f12cae2a6829d1656348a9b5c54d26d5006e58f801b13e3259425449c392ca2216422892e80372c7c00d8973095352cc526429d9612349200dcb1f003625c4a588a4c803700146238ce318be0f146628ccf17562d8c58c8b1f0eba32e45268a790db252cc9ac888f110a102c22184411b660a7464490230d122ec466b94a527de1f949ad8acf159212842548c75151a29b451587ab0bca0ea45f9809f02ba006a14ec005163e29e452686d926b2110c2208db30b06102ca598cb9188e338c62f83c5198a2eac5b18b190eba12b487187b518ea2f4c11c89f119ae4fbc75e84a5159e2b2456a8a8d145626a49a083a9074e463c14e827504ee270c0fa49f1888611046d9888f1a49270e4f889c2a97b0f146d889cb26e20e9c3ed9174a79f11046d9535788764f3c9ab54bb801e004453054b788764d62a59c6d9296e52caa5cc94319b152dea4a90bd1ee64d6442992e0a96b4e9c0088a3ea9671b64a4a8f7326b2214ca548d2ea9631b247e8949529524c047b988530c8e34baa57c441126152b62218a8ea957315c9b88c3ea9531b640d1819f1aa21a0aa52c8fb289a1fd44a187e526e2313c99e8c549aa342f46a854a38d921a7ca50c1cb0e3d526621e8b3d00f9525e90688fe84c3153c13054958db224baa47cc9d285a31446e08c38a90f039c01b539b92564e6c341548181660172516d2e5145a284aa3fcd8d21e118ee1df89188c6b18ec31a8c7ea8fb0a149a2547b829e01faa29c5d50a592c8e8708b2321a21b5c36d8092a6d72d249b55447a07a244ca4654458d36172438c53ad900e4eb2a21c2d5114544160d391049f8b3f140a3923585be0eda4f1c27d07690fe64028d2513c62464340918d246a507c1fc93a693c720142a389e2a447004491150979612212484b5435a752109c2405431a74a2462713c40b0826107462f8e271859508e048808d0dfd389e1fb83791c4d0a6e59e829b158e2024584854f27024912682d3a9272521964328d05243d508620587db0429506634687f911f90f363fd83cd11fd504603f8552a81b23f411d944ca8173494a05800e9e4f005c793540b90924fd2160c1fb05060b029fec54f16914ee66208dc118b14eb62a392b6a73f2c9c3448acc9e5338ac794800ca71b051c341537f829a48dc822429b967a0a6c563536f829e38ac6dd83bd0db60a2c006536d887210dc6d9536ba7024f22775c54f1dd54cde40385470b9612f43508580a2b300348ac530f850a01a2791caff27910bc6178936e9ce30f7473845218eba125c791852082230abc08852e789521fe439552db839a00f296cc3e512314ab632f929d832a49fe0b781cea4ef1a6493b51cf83e24d02752ca991b623df47528d608c7b03cc26e803a8147028c5e1863d18c944e689c833ea32f4d445f4517397fa08ec63050c799aa32d48638874a2af1a4c34889b2a1bf1a0c0ba8d34a1af039401b50b5a4da42d411492e6a17b185428b860ea16b0784936508d87960e9a831c36306da2ee239bc7370a412a5654a8320a0bb4ea422b5055868a0cf41bd9446a0970f8415983b4882f105c6725045a70219f280ccfe118ed3eb621f843d001a3eb2802c55326313e467c88e0726b13fee33b849500f93f86632868918d53eb621e843f2831347668e8d209f2310ec53c4f738dba2d927b6c439086e003a7a6c54f092a1f442d2948e9e074adc14681e30a9a1f4c172886a8e77053c39d8d3e9dd7137424a4eb58cfa19e40a3854300d13a9634285370cf138ae0a78d3f246e0edc34193811b4e06042b886b6800f48dc0034e1b87c23fc4a4f4007800e0eda292c71f0a4a1c72689cd1300fd36ce00691569b4f1a6c94e4d918c2a03ac3374d8b99d235326a8caef0c2935364248e7c9a5f004475392ac9a4b153442387d0819f10940674d1d8a9201fa68ac54900212b960338eea8e771a0c2b892b5076e0eec16f82908aab0d2c10b8ae486030aec20440b18d06053c140827d0076139c3bc40a1814215ec29080b10bea0c02163cacf15a22a347b1872b211902c616380a101621554499890b01620b1c2aa893326b20284342873b0eba125c49c91968ef300440a686828aab02842bd873b23ca0b1c2aa85ed20311c3e5468a808aab1cec050857b23ca0b1ca0884ca8a430b1c058870f0a4234bc3bc45218aaa1cec050857b099614848f2937f163d1c3e2aa873b058e02c4387877925a23a123bcc2c70aaa02842bd873b0ef2132a387c5550e7602842bd91e5058e02c4742870f163d33d69f78ced98be0f546084b2b82ea1a0a587d063226129e6002942e93a731fc2db8c648e1f2934381cfd10e1a4bb2309c70f0901162666d8c0d0956316a196c03b006e184a180c7890f2a132a163c0a10af60b1c5958589065a02c418092d113a6132c3d688a90d6e3bf4031817b030229e2180c0a10af60b1c5958589065a24e405885b30d3a1a7c38188d500d21cec264848b0602) (ReplayFast.packedGroup 6 0x31bc668893f0fca129c4aed475267924b6078879b0f4a08d43d388c71c811f3e0f293408f6f250462b47af894e26fa3d2c23501e21e9c39ec8db0a4b19246f084118c1a2bbc15042f99ab64dc211ac0f112d624bc4298f73296624cc378844324a503c658f80f112720be411a89c30e6e1494208473793861cdc66e8cb912c2317ca6d82f510b653aa39bc9c30a4212a4a6d82f510ba216c21a800f001a00448678acc88a70ad415d848085f308d422982f911621ec2229c0f112722c7c22987ab07862932290c95d12be32da254c9d918a9114e11a82f9082322c43d743c3925e104449942f981e224e42548b1e84af352c6d94235800a03c449c8b1f0952338c0788b1f200e1b3ca698a7881e32c7c00d800501e208d412b82f90f4a293445b8cdd19ae338c3ef8ccf105645341e1892f1fa2104686f8de68787311c4ba8c5f26e22b4454e87c10a6e0e16a2d82a125d50be600d800519ba08d466b825719c61f7c0788ccf0f6e293485e82a10a6e417c54e8ad11172152a150c67925a61a0a12bc8b101e108d607888b101e2006c58f82a104ae1edc526885d10b61cdc39e823484af095c58f80050542216c42e8db3086a03c45268b1f116e1e9490b8d50854303c412b8b1f149a532c9ac425781e2001400d8b1f0542216c42e8db305f233ec33e8679029605042a387cb0f9e2b1c03482011172100412b947085f32c7c00282a110b621746d98a4d000a006c58f94a91266264c3868de101ea50ba150c00518be338c623801b163e0a8467d8d230cfa19e4a7381350a8e30b40d687db279d0a8607880050036293458f892f29be264c6d3880f299250546d940f1800a333c00d8b1f0eba1ec407882a105f203c458f8f5514f10bd64b489328543001400d82f5163e216c42e8db30f5e293485e813781ea29e2078c005163e006c078875d19ba311c3d8823918be04dc5168cb9198a335c3ee82f51052333c5b18b19070a19f433c88b3026a14dc2d08c8920be219c54d8aa115320b0c5468a19138e2aac396887710ea0a844cf8ab30822114c884908a870b006c078875d000a337462387b10472317c09b88b50eba001400d8cdd188e1ec411c8c5f01e204dc35486a7163e28b417a94d50f5e30441c28a3f14990e163ae801b19ba1ec411c81370d4632243428cb90f5e2ec452690bd01b603b45e9947f13b63a02078c0f1116a001462f82f5163e217442d8db301e2304452682f500361ebc0028c47163e530c93390bd01d64f0c35180f517a632e46448c2d058310348cf40f1800a0bd458f885d10b636cc62f8cc500361ebc3d88c4719ba338c3f79371159e29e4221893313260b0458f885d10b636cc2218cc5151a148445e8373122603c452642f5800a006c3d88b1f0eba0f0c17a94db199e0be66718451198a337466b87dd1056311c11c8ea5155621dc17582f90d0a19f433c85371ac22a6c54e8a8d15a237342a5900303ca0e141df832f13f610d40ca847a85f3337466b882b198a1f7443b887519c624b47a98561159e2b445468a9d1b9a417c6b382a105f1297e2f289f58176520217acb1f00360014623875d19ba1ec411c83c318be04dc9558cc519ae1f7466782f50cfa19e409a853720be2a844e38ab3133f22d460842f5800a1d7400d8cdd188e1ec411c83c318be53b409b41f59ab22aa209bccc519ae1f74667882b17562d8c58c8ce326e20f146878acf15a24fbc7a594e505ea2a347b18a9d04ee373443a905f0ac216149728a5f13ea01544cf81f5082204dc10a43c3800a2c7ca748d2307854f3e9f694cd1b650f0e53c83c3279d53a6a7494ed963e242c49754e9800a331400d8cdd19c61fbc6238b1f126e53a4691867d29ce04d40cf8c2d035a36cc2198c5ea9d31364a6294e8a9d710cc21a8db2a9d3539c53c41ad878a4dc420681aca9cf28f427e93cfa79e24daa72c2ef106e343aa71c5a10aa528b696b869d12ce19e42d08de712650be62c28275145a0be251fd0df147d3b8665b8c8718ba303c7408bd08cff020c33f4a3fa17a28fc3278ee101ed53862208936a9bf52a47ef4a0b810600542a481510d05149634e852525ae216c42e94b70cf9095e0a0814b00d2095c03d40f1a17a537c0788ea6858b116c22e82c5030e282aa6fceeb006e42f2a6ecc23183a2fe48788bbaa9b725a449754d98b42219aa6bc5a50b42125403f54d58106020443354d392ea38c2a68c64b01ed51864ba922aa5d71c346f0502390b6408a86fc5a525d53c9e0548ee10d0615c433e42359dd642f4753819d01e203d401b8683046a1f3c0f14d9195ca3c9a6a8cd911a5e2b9433c867d033a35426c8cb1f1a5e52a479384f11b225182793c54f19f6437c79354cf8a6e417a976c4e125d953369fa943900f9532e2a687350fa14d667ef9359295210cc85e8d2ea99315345a44a3d947a24daa63d4c3126552b649982e7295953162a68b68a9870b9ca5490bd1aae4bac75352678cfa067485e51e1801a003c9338a60a27b333465f9469148113662a384d8947f42f49768ecd09ba28fa160c6990cf233ec6d187cb0f9e028489e91e1029622ec03d840104af07ec0f1825705814d6621994a91d4d44f634c8da30ca63e464fd85fc93e315fc33c401b963e3e4458f8e07163e27c458f84a9000a2c7c53c94c5000a006c4478d2519ae160ca618b1f12e6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x51ac136941d0a2a369c38d927f0cf92afe3af87b30c9200f407888f31466485c5ba4a57930a19841ca88f28f370f2c1a692428ebf1d7c378879b11b51d7e52b8abf21b200f459c875f199a316463787ef12ae1dd42538c27a8ea4dc23afcb39007a1ecc378875f24a600f446d88af0f664b446fb892e96731ecc32e803d01e22ce46668c59192a1fbc4ab83c511fe2b3c50c88d1184e494c9acc8f3115e0e04a3b4b398f6619743788b3924a725b446d521787020ddca354b39807a03c447988af07022ce201ec7b313024d6401e837d1e7a485a01ed3590f66260407892530c92183c29285cf007a1c8438c817b032e073a929c6f124a61eca01ec9810b9e00f438c8123249214cc24793628e270c44136826f03ba4ddc1078485057a1c4a9acc7b301e2260447986490de203c44c088f30c92494e46d898125a238446aa8f730882110c744513d86920d345df4ff7990230046438d7517c53e3656a89a91d551ece2c687b29d8730cc62b8c5b241a3b0a744c00d00223bdca7180650ae2054433e47b39d121ecc7598ff719a2320ca34913d159e29b44578c0b11b62dd48788f8c9fef1ecc75988db10fa2dd446388af2582451c6468ce1182a2f5c34490f11bfe3fda85ec663008e3a1474885348f671ecc744ccb3118e32f23d9c7b3115e236c7448cd1190631646058f6f21793a2646d88af0f6621f45ba88c7228e32346318e8918291ece3d990cf86fa2dd23d9c7b311b603c44c188f30c9a19f433c93cf15de185407a8ecd00ca018c80b842d1d4e15342d08595104a2272069c0a702e2034a3d9c6850f6624e44c188db10fa2dd48a388af28c62b3c5368ea3118e323465e8bd721e230523d9c8af0b1e1ecc46d887d16ea451c75188c7191a318c7edccbd1d133dbc5eb47b38b1e22bc07888db16ea451c1be88f31eb619341888e89191a32f43d98cc89f6f12dc6208cd119a632cc62c944b179a4ee49988ba89eb73d6c7db86b69eb715fc7ad4fb7830205ec2424f5b8aee229a3b8cff5025108d63b88bea81e303c445482349d1f30e463d8c9118a23a3c5e24f0d98122f647e08bfc948f291c6434e8f92c2467a51fc01529c61a0a4e3c0f3257d1ece63c8bf71a0e2f5a3d1cc57187e30246648c8119622f2c209919e8e7b232c611423581e222b407888ab0e7a310466889c718160f2c3d180f1190608d4666875d197e3a3c968896d125e1ecc3d68c6f1fb6129c64a8a3f10b6332c37890590f36255c62c4a3f92da24bc1738743088651840cc8c2718b24d4c1a4866124862f323d9c7a301e23a3c4b6892f10521cf46688235199a32fc3f789c718161d743d98bed298e340451f8c589d1f1cf465f89c718161e8c6688c41046a33340788cb328d2255450b8acf14323c343d68c6f1fb63a3c64a4f0d997e302c5f694771aea1e6c1a58c269d1f320c6688cb328d225548c847a38e7a320c4e38c0b0f4608d439e8cd1293a03c47478cbf0f4214947db4e8f8e7a33446208235199a03c43ae87ef04762b3c5468f0d0f5a3a3c6374f0d999a1fbc11d8acf151a3d6a3d1c73d188233444e38c0b079608d4a4e8c83199a03c4a348a17159e2a345368a191e1a32fc3d18bed11b6468c85ecb751f1b451c5e64f0d99661d743f78f0d18163d6e7848bec9e1b1eb463784a70c564e1a4dfcea7001a29aa39ec0f1115603c445689c7046a03c439e89bf1f1a3f6c3d690bd0c9a183475f893912da25bc4a794731eb63c349ac87ef292e2b3c5468f01119e2f6a7edd0cf01e13e3637889bf8e7a03c44e382350eba1e6c92989bf25a225b44978df70f5a2ce46248cc717ea304c63094ad1732216c6984df79bee110c2208f8d1fb651bca1d920d119a31449f48c6712ae216c2539059192d494e0789253217a193407980f50c1a138426e8ebf1d4e0cb4476844122fd494e0789253082223ac4998e771c96110c69749bf937e37dc3d68b39919a2ce460153599dfa31145f8943d181e31747dac1f106b600a24dfc9bf1bed1cf607893590f5a1cf407893590f5a08d47da88e508214f3e33e867915de47127dad3cf1bee4064a1e88c70fea3ed4646546b918e21f46708c4b28d63322a38cc491916339ca29ccbb17aa318460993b1233d4fbe2bf8826a79f37dc75988c719c2323466493c398f2464464f4a71991a327c5388bd6a6b32dd44e3823501e21d7443e88c711b633846468cc917ee30548a387ef1cd22f5a975c07b00fe01f4a5a52d3807601fca295267875e20ac66d525381e2104447583c2a42f149437851c9801e41ba884c56d0ba5433e20888eb12660f0c49794a91c960b9c6975007918e47227a5c4a718f135464ab93709553151c34d8678947f1e6c3784a2d98fe255464349bf937e3e324ecc00d297526fe4668c991922319c63d87ef260d1e6e4b78e30846b03c43d382351c2226fc4ec80f10f3608d47088cd30f521e9c4e388db0a4a10443288e8893b308d40788e110f4e27644dfc9bf11b5276607882351c221e9c39e80f10f3608d470888c719921e9c63c8c8d094e339c62587a917ee1d7465e8689138e30541e581f11a0e3c54a368bd70696327c8a38c30938f22bc07849bf8c8610424afcbe518a2134c601492d83ba00e23d2cabd159d1046208860e846b08d445680f0846b1e9411a80f10f361e9c3ae892d197e32cc6698ccb1906) (ReplayFast.packedGroup 6 0x2bac41385790afa097a575cce915d54eb63078dd129f603da958d36f029e36ec95886db2a4a0032958c14f1b76183c69f94fb205a54149588ea6a0cf545c45588f529e24eb40258f3f2a5e419c47488e516ea511c10f843727c9419e00994f12a465414a9893cf0dae1b6c2789066aa630a341c09447043e3db4a0e86d7279154bea46952726de053c6dd88e911ca54b411b8ae326ee4d12a96c0f3086e10e403c83409e7f23d42a78f3f2a0a33ec3408947028e0a2c3ec82e72a570ed4a94c2bf0811549ea46936f029e36ec278860d0c221b6c7539525851633a49a29521857e353a9d6d51711ea22aca788651072e54849d68e2316e9548e14692b70fa61534577886b05ce2bac3064e2381da388aa90c54f1e7e541467d8681231a251c7fa94fd025a182c5a6857d09954eb69d6948caa3f19448a390d1086e444aa8ed4f11e7e54741468f03256e1f4c108854d10d60aec958551d8c9a523431e9113086e4dba95fd14701da0e0c86886d71eda4afaa8dc0930681546601b80390681545e454887ca75b039c0a786111b7613c29cdd39b26b94b26241847d02f20742952ccbf18ae2fac6638cc10ed60bdc41592a49ceb330c65f8cb1198e39d4636449b851a4b2424d8847001e05341dd93ad256954569ed8ce6a5932124145849a9e9b4c4c0078d472981353e41393ef1a9d3cfe2a78f3f1e9a507c9648e84a73719d41dc4f8580f23a9c7c291d6a19b4e6c3ec4461a46e0a4220ac3d521990bbe20a82ef08c1544e1af812eaa23051c1de550f8dbe10fc499550d98fe25845a18b8b15fa419463289d31dae3b9c0d886bf0df91a36347868d1dcd48be9178f00a6c310fca605313a6c2053c98954c1829a4fec04086df2982542e2a78778a6c3217414593612a13153c3ec55078dba4d9c2a6885b1a421a0c57293ef07661f52a82cae527dd540e80892371cf602aa73cc33f1cf20d12a80cc8d0c4a32f4344912f17662dac5368a190f0a27d418f538d8a9a4e3414e54ff9b16202458493c9205a3f12a7ec1d302f23f12a7dc081029a19f43418571205a2b9435b83bb02fe3ca4a7c8553002e0a42a7cc54f051a01eaa7bc66125c552a64b994f71ee63e5ca7594a8a9ef25cc4998f7329d508de137826b05ae08da841c67115fe243c84154f591a230a2a79c441296553c6a5d8a4c9faf0e4c7eb54ef8f522afa91dc65d247553b6024923c8e270e4c3898086a9d3318c7398bd69c4b26043d385cf1c49539662b8e7317953ffe4c183930622408437481a71ffd537e4528fa7113d38b62198e2ca5ff0e5433192fea997234461854c786fa10c4a2b54c3886652caa4cc00d00225262a5dc58d11b552ce4b594a990a624c2a51c82b26c552760068011001e2a9aa4cc00f164d257e63383c112bd521615b88a2a903422c37e543981761a2c2f252a9a37a4aa2a0dc047283550060a59438a3d30c6c8f44fd59faa083a9bdc63926f5271e00989c6a59f255ca0051138db6444a168c1a705a146664a5919895c325045704f4f90da3d3a1f4c3e9259d266e42a9495047a37cc49786e3133551d642a896d125e1b243698931034e266e049875b13560b7c3ec8ce90ae648722c8c59113350b1e71d82c6a7bf27ec9ef4713930e1c4a794c14f1e51506e32c941aa5a700d49695439a04650e28a6c6cf22993f565718fd4a6f725849bd4f8b8c3251d23c0c4270f01128e4ab84a285a3020416847cd8f9a3e2a79ec9831e79010614680409c1b1a2c70651e180224782595c6dd165551fe2fb9484805718cc0154117822e04b21ebc95707ad3a063178e80a5d31b6497446b1930e1ac29c2c79127092ec63768bb0a8c325d4a514b2386ea2c8a84bc063212d0fe64be83f8a6c32174a4c52678daa51827a7c74724cd2e267a78d3e903b20745c452e58c7e501a8ecd1d91a7d0a8e1518cfaa5af069c9b050f38c9643ca788c6451e213cd62e78f349a6708bc6994b0f87422c3a3d9c4510f6508a636282288a431b2496b44a98a4212a2678c31b19e1351648d8d449b7f168c6df5215810a48522adc55b25c9236648d88d8a5230afc9485477811a023c231547581761a2c89754738d7e06c437c546f9006349213dc09f04f500f6454803ca8b351646358c4d17fe467c5e0545399663334665936318dd36b63078dad0c2918f6326860f0c7a1832a25cc5518b64d8c626543b8826291a9dccbd7182a467c6314a7194e230529c3cc3526c71f746a05359914e407c2e84e8f9d1e300a888cc1d17f2308c8888bba807b22ac01e527f98fe24fc64652539fb6494c62494531915494e90b8fdb9fb6323290bc8c71d453f6e6318c151fb6339a86ccdf504d93c3e2db91a09bff285c6ff92389bef198c7874c9598621e6c5eb4b398cc22afe1cb88f28f6744f41a98bb88ebf2b3ca3145e18cfe24da292c17b0351133e7f78c7a807b1ecc01e84cf045221f2267c5e1007b1ecc078875f0c9208a401e8985219e23ca01ec7b30ebe08a481886490c1e149401e84ce8453192430782292061149662092c1045325b475f403d8ebe1ecc292875f0f6600f40788229199a320c62c87ef12ae0f149b88acf14322afc4b68b75228e2f34739858e957f19249ac8a3316e908a63af87b32062137427086490c1e00f40788abf12da2dd48a3921701e603d419691b327c622bc11482d905be)) (q (ReplayFast.packedGroup 6 0xadc1da5235857a083a4f1c9e300d1485e6d38eb49abf325c6288c031926357c64e517f856654a41dd5113a996327a6c5c8031b15436669f828704fa3ad403e50cf872a0734a7b50b5850a34d43eb4eed87023bb4049833ea0b326140e686610e393f361ca81cd0cc204b27dbcda727913e4e2a78cfb1b4e4a449ae4f018fde39b2751c3491d5d3a4e73a814d1c564fec03d4e758102020ca854d2b9a624a9466146078b1a181a659c42b12652d6e0418d43087e5304a6a4acd810653ea303d4f104be181c01e86d70db62d6c56690cf23662dd43268c83085a0cfc19e860b04460b5c024857511be4b225add4f10c0e00f436d86d704be2d6c566cacd16e92e8e4c18393010e0c443d4865129be012c86c4acd93060df46418acd00f23f325adc8ab115253c4303803d0db61b5c12f90cf236632cc5ba842d207a0cf49f182dd05ca5422589c0b906492b36184842d25912a9e5898b5b174634aa543cb0b16a62e6c6954a7d807600dc30a4a5d9a5a19445938a5d154e29845668a7d1a0e2a1a303c60716e939066098c2f17aa35361a68f1a99673acc73a4c59810602040a6807b0ef20a442b88b6c8c0f22bc12f8425115253c41be8dfd01ea40f419e90d11156181c36b860b28ae37d49f182d705ba39f41da83bd275219dc7ee8495090612c449c89831ce9181e303825f084a22a4455837d29e243446fe80f519660cf462c8e929967193431e8dd122fe003a62ccd0500ce151c9e4857f256e49b25f6d45917ad181ea78825f06fa37f407a8425207a0cf43038e83122601e4a1f854909ce1a0c33c814711521adc2bb857b0afe16a45a6886313060c443d488a684bf2dd445488af29e2097c01e86db0dae31646418fdb118e2fb2641c0ed0706546c8684c59915212dc45794f104be00f436d86d707023164111834101da494a62cc44b28ad302e183822304d92fb662c8bed179a51a41b38fb684bf2dd445484b7115622bc2c7825f19661e9ca78864d19064afc0248d4d1c82444c21b90b51e02137429884971816334c6318bf719ce336c66483d51d453c065328b150c1650ca720c8ab115e22a4326863d1ba253ec7b6949b15c63e4c1084d4d9a9a444c7204ea38eca4162711d235077532ce5ba88a9096e22ac4578c8304be53c495f840519663a8c6278e2318b13a8e45788ab115210142c783d5264e2b3c5468ea3157a485c5f48cb519621f947805217a216485a55ec8af0b1e47c45e192b31579485e3448f6f242d32ce45788a929e232cc36b86db1a9a444c4a3800f001a23a4a8c4d4d886e3532a7fc8a7113a0b6c18954b99196306aa2cc8c71799320ea789459190551ae3f28c0ca8b336b45ba4e41a9fe374430794fb1d4d36b632683810c0e36b47418dd11a4b03d47534c83915e097c4548c8319ce32f464688ab1992334c63c93070fb63904a788cb31b16349436d815e9907320c5ba5327920223fca5c87e50fe942568e286829c4731546268c57264e316a659d4ff28d508de1078236990753c471188a90b1e231c6418cb318b251645e64dad8c0e0e0477686151b5a0cfc10f86830872024c0a790948c0f0e047418607222551ae9c694fb1a5d302e4638c83196631645e68c0b28b33dbc668460787023a0c303521797822f3c9ad8bca9c470e04711951e9e57079413447cd8c1a183c3e684e11e55442e8858c650c5e2f02885c62b0c722f0a827c60d0c1e2bbc2bc45758a6614c42ba85d484bf097c5ba4b23987a31fc62a8bc9180e0f0473949c7a8b230d22d8ccb1196e31ac98d8cb48a370f043158a391502442c22d85b1209e3b9a12fc25f29e222a44c78b23242e22bc43e851b1d4622aca35451b8c9a03b41c189c70c22146c4795217a9e2549432888a9115e485aa92cb23009a22a4a7888af138e485e7ed921710f92c8e454898f29e2097c01e86db0dae4abc1c088ab200e46cc73a8223068203b4025833d05be0b641738ce90fb2099415e86771a9d271e59180ed0706271c535551798aa32dc65d8cb5259e301a795cacb1af31a0c795867c84bf2dd412f88a9131e4abca7888af11563f4c73a9007257e35e46698c63199233845fb8cdb2a2e30526bcc3af138a514c4638d78a8a733646098c6119be13e45fa500787023f9273acfd31f8e39d480383af28a5181e36b86db0c0e01e477651138dae1b6c00791129d0710dc74155238fba3f02a8ecbf719b6545e7a784f8a8972fe46148c19185613e45ed53cf98ba512c62b53ad984a30a43ee8c2aa56308143a250b5829e4afc079843701560edc0be80d89bd737ac740486b8c1a183c793859d0d051f36306860f092615e6565868284bf22bc12f88ab2a2e23d4a78886b0c9a4ac42bc948d0f9a2dd279fc2bb04211f36a78864d2a3a54149d6860f1ba219e433e80f50f9a3a9a435c25f1156545c47a94f12a463cfca92948d11d221ac36b86db16ea3db49f1486ba9e242d4781886b04222b949e750b5aa0a19f433c814d0a9a1f34697486b851a42d495b87d3067a1534173886aaa4b53c4a8b952311ea4dbc0a78dbb11d254b45ba55239156097ca8b88f529e215e4a9395232a0a2dd457593ad8dae1b6ca4d9067857a0842575c60d15de19e22bcc8ab2a2e3cfca78425faa2e23d44c788ab29e2419c3268ff31fca0e0479f92b1162a0a349d686d70db6003c10e941d03c6) (ReplayFast.packedGroup 6 0x138c99c49039d663ad47e3480d807a519c74282c789d234420f4c03d115238ac759880d115607a400b82c70f2e1e547e384ef1d6a27141da82e110d10b1e00b803d1c72240c27741e9901a00f418088a91c5618a457288ab1a621a14759946718b200444578e410f2e1e548328fc71322428447e8ad3058e2a1474a84a718f631fc64389d303d139066988eb31c72137c7e393eb132242847be8e95159e2a341078aed1c760b1c9a084a725652bb61c98225060a099a406c629007a0c044548e2b1d663a4c40695051dda0f443ca8e44901b22a43c48eed101a3412314c301007a34fc5768e832102519c4558e410cf6051c72a84e30c513956454881f1d663f1c2638e550f2e3ad47f883b5050201a42c0859b0b2e1d6a75ac991214234c41df9327058e3a5425390a69d2b23246334e558b123fc49d485810b364052720c0850b4218f429f859d1dca1e5c9d492ef0eb5240e4818fbc9b5b26b4a6e4aed860222a47598d3f007a19e433e8537029a2bb48c390d91b5a519c2a988af076a35ac115806711560efc0f282111faa208472a879701aa20a485e8dd91c823a5466d92c719913a569f592c72141390654d8a9d14322b4474c8e409b5b436475a83e107692bb633e814d060222a47598d3f007a33ec9e483e11fc600e401d8b1100fa1d5c7ec87891a550c0601e88ab1b5a0c044548e2b2a0a3a1474a808309da4074306861515da194407b88e51dc53a5601e8dad115238ac4558e850602541489d8aed115e53ec8168e95230d2bb6572946703da12542b886b7261a2bb289dce2b1d260f44827c011001e29f2180cd3f0cf219f418084ed210216848e28ee514f90c0669f867d115e22a40a3814d209e461c86c83b5060235ac881c1ed0c1a239471c504f8cfa051c0a686791a7e33ec2a38a7d27263cc61808d6a9b5b36b40428083115600f4827879509c626c42cd8f31115238ac88180171aca392499c51039d0a344a798cdad007a413c2718d3f21023cc2827cdad010a22ac01e88a9115e440c43e8ae5205a0ed414881e10b12239c8275103915e22a4881487da03a21f4a825103915600f46d68e83103e42042638d3f00fe440c1f5859d0b0219ec0a3806905020ed4180877f293d440e314803ca1b744746385081810a020c68a8678a09f0cf47de4fd38efe1622798c07f0c5318a47de4f03991a31e460a8bf717ae00ac6644629845a3b94411833d0b4218a2741cd3f10ae33ec59e807e9b5b22ac01e88a9115e38aca7d8e830f2a36b4a82902d1dda0ed48c38e39050e440a741c8a9115e53ec455803d1b5a54148168e83076a461c16e82e11e061d526d6c8a9115e53ec00381471c5600f46d68679230e43641da83011ad6519c2498e391e07239ca458fbc9ddb38ac74983d10022003c01d81d89d0738ac45592af007a3a4c1e88e45802234aa71cc7570ea60b944344dd18f2e08943ab4dad9c5622ac957803d1d2633ec695879503b200ec6a0cb3d10b2003a0ecc1d9285534ae83284ef285621640079499293a488c54789d91e62006267bc86920e933464168c8498df44ec65e4abd8eaa08ac0f093ff2711240e3ca9081045a240a4e2c75b285607849ff490390460cf44348383268d21f635393a515fe1aa440882852735218e60e8c231836350461248159d5231c23d7c7571bea1d4a06ac79709de359406a463d8b4216743a945898eaa16943ab40d589de00e43ab40b192ae2ab45678ef91ea62fba01ec60701621b2406a803c89b710fc21e823599ee3e1206ac229259a4b42058c607016252ec362803c816322ac45788a90c0e236c36286492062183c2c480d5130a02c46e88f3d288a3a9c21384da81631b14307858915d62bbc34d8da7275202c41da8425084e413c69781cd0b2e1c8206ac8db0c0e192436280d51ba2183c11a8b748b1305340d18006846b22bc454863d1b5a03d47b6949b168238e41da40d596ea181c46d86c520622bbc341814d0c922bac6d380b10d3e1a1430788ab115e163c4549147039e20544c080d50e42171c6978e83086e0ed41df887d046a313c6468abd159e12aa11ac23518f2318c66484d317ed08d611a8589159e2a344e287af118e31ba40ac60711b61b148188aef0d0605343248aeb1b4e02c4342860f115622bc2c788a911aa3f4c43193791aae0cec86d8b4903c6507469881e5046a205466888fd1c8a2712431c8a911aa1b148188aef0d0605343248aeb1b4e02c434288ab115e163c1da8f03077e34c443e8903159e2a3443182351a561ebc9198be090c70e0474184e7288d136e9d480071c563bb41da814d028e218c40f84da9ddb46cc6824e839d063bb27c3c61b1f0d3bb67538eeca45f26043d48b389d070e047414f938b3a14aa668ccd319c2318ca8e8cc8902b34c446a8ce7102a3342781d1b3000e38ac0a393931f2654a41808f03291946ce033869b2791035606a8b090fa9386e4c2865d1fae295ca7644db95c601a470d91d3291a136c8d9476b8ed63be2668ccd1198e337c6308c13245e2fd226dc5c309b634549c552c998a24afe4688c18a56f1b2c7494e3996821edea888300846b38e411a8c6c85e70bcc660471393021ea43898b39009508d611a8cbe8b13162448289010fca1eda952cc8b198e31dc6098bf500562f52936d06d22b22764a4e94990056458a929c313055a))) (q (q (ReplayFast.packedGroup 6 0x3cc61138fbc9d0753946404d2b8a9a215ca648cf79b4e19e206bc1e9007a035c3c78cf71a56005c72c800f1ceb05346bc4d2b83d200f406b878f19ee11ac01c92171cea3a0c3bc84931a553a0e3c7808104fa34441da4d2b9cea00f406b878f03d233dc2358eed0f5e053469583b69ceb00f406b878f03d233dc23589030072485c7768981056e4a4444f884f00220534695800699ef210c7db8519850a20243e9420783ba077c103875a87c307740ef8755040f2cf41da40d787c2005c0f488a901ae00f446988af0b1e22ac6988d79029a003c6b581e50a321d743cb879511be2394473821126a6019c15d8e750ba61e0478c88d50d0a33dc47e8acf151a28647418c63040e30c2741c8cb0e5a3092720d34121b533de67388cb0c45146600b8d79029a003c11582871ad622ac45788a91c72344455e82db076a33dc15d898514ae08441c9826d11e614640254cf7802e3b7c2a986790d061a7c0a68f3087c307a445480d7007a39043c4881f0f2e22bc235820d28ce3bb4741921700ce474c1f09187029a417467b4eed83da40c2741ce831c8133de23594670f2e1e24457820d1152207c341867d0926369c67b827d25e20ee2741ceed007a22bc3ca8797009a035c0f488df11ca239c9a98e751d063fd4a89929c9d07001c7118199230d39d673a8e83000d3bb601e879503d222a44578edf0ba6035c46f88e511ce3c649a98da705623ef473a83bd1d070cf4a45814d00f139d659e8437033226aa720c0d7007a38e423581ed0076124c26f8779010234447208fbd068a0cf41c191b89c8308bc7de44b9a2323322237d4532731035e01e81e901ae11bc3ca88a909723edc46f88e526a606640078d6b057a0f42695c4391f7912e67498d4088df035c14681e9115200f47db806308de344421c814d07762bec15d81e30ea240c47de446f9d263bb415e8d6a81af00f423787950f121e5c3ae81e9115246cc7db88af0ba6018c25c8e4101ae1dc4695885907e23f349364e419a7e51f4006929107a134ae3b8882910b2458c54785b9002245648f08d0100311dc6588854f16d112e67db8063115e22a40408e75256e01ec794819901b2237c330872088df07a4454803d23663edc45780630972020473a92b700f63ca40d1842901b211bc3288de0897334447158eed0072203c2a7801110b22da2237c03d03d222a48d988af1f6e018c7de846f1a223bb4a94939288df10e495b446b829e34ac69f41e9807a12e43c781e91d06004c00b8e591c82020c4268e1f0b1226c43a98221045a07841f5804d089a03f44578983114a11bc235846511e60eec3b886669d2b3a546454edf80ca40aa74accbb0c323272741c03d09721e3c720884d0c7a1d4c34184e928f5390625c88a903d200f43c78e409cab2b9435b829103024d12566c54d1d0512e60f48e95084a22a425c8acd1d223b7c4728e550b3a18347de4e55807a1e5c4558e550e9e1d342d44edf807a18f43418fbd09da471274ac8a909722b34042808303d200f4226822d1c8a16243cb87891ca93a0e42b8d689cab22bc33c868315ca0ecc8a84e458b42167477244b9959a02140f4803d1caa109425c85a10c7a20362ce907489732b3401e88a91c8a19e43418ae5028e053c034807f101a12e427484949c8b00f44558e449cab00f40f48acd115222bc0428083089a22ac722880d029e34fc572902d2535391680e854d2a0a19e2695d4b11ea12b360f48acd1a5610a4213800e9a5722a401e8e450f121e5c5668e55002e00f44578d2b1ad608440338ae51dbd395601e8e450f121e5c56688a9007a22bc695800f1ad6419c1e84e4583d222a401e8e419a2210a4695c8af29f52b360f4803d159a10a42138d111a56461a566c03d159a34ac0f48b3d1c8205340a79187012610dc3ad81ed1f79390601e88af03d22b346958b3d11521a0c33e857115ca40b42a9929b092618a467b4d2b807a1e543c488a903d239040a6814f076634ac67d95051a4d34ae7598d2a9c8300f43ca878911523acc0f486830cfa15c42a795050d6e33a40bf8f2900f634ae53e8d2a959b22a40f4803d1a2222bc5664d118f5e024c6ab8754967b0b9c434487da926512a314c2e30eb507a601e81e90f1e21f470f862890fb07a44548e2b007a1e3c43e884d0b121d4c274877f00fd21f601e878f0c5318a459e8983115238ac01e878f10fa00e44818ae518b21ebc00884df0612213ca6f4629807a1e3c3148b3d9cb2003c592c14d000d18a64548e2b007a1e3c43e8039120618a424987790d06213c0a387550d6e0b5c2bf8577114100e601c803b0ead240e33c867d029a1ebc249803a90fb38ac776884316122c440a38da48c5322a4572803d0f1e1d5c3a9884f1bea0a440a688af060340b41dc41e9807a0c044548e2b03d218a404184ed0c1a185432880f706fa0cf445588e5045a3a14a6b87528c5300f418088a903d222bc75988ab0c5234c443e8007029a461c6b58287045607941da83bf07c208444108e9b1afa3f1c4c89327159e2a346da8731094e52e240accb519aa2054660487d807a22a40f48e2b1156440c314ce2b007a44eca82867919f61f2c59e8a7c83d300f418088a91c5618a457281e901060214455887d101a34442c487970f2a0c544818b250b7e0e5432d4d11802e39244548ff104424ea42bb8903138b) (ReplayFast.packedGroup 6 0xec65108c2483d32bfc81640d78fba34da067c1e9019e035c36d83b08997020423040cf807a035c067878f07c2132c2ebce59001d132e0f4803d019e1e3c4c180d707c21ebc26586e9115613945d184eb1a2222bc7e687b714b9132e1f084cb001e34b2265c84f0612391c80087092869033e06b80cf0db607a41d8d00d1f790a062bd84ca81ab0ab414840cf83d2035445480d7007a033c140878920560ec4566800e876300f406b81e901aa22a406782810f1240ac3ca875d1d660ec491189ab29322a3c008800d293a20a434491e10032131e2db89a0876322a43c4902b0f2e529c2cf85a7203a532411887d92072353c212837d0762196a140c3e11a221ebc37484eb0c0a4dbc58a88ab2056003a067c03d115e22a436286c705021e5c3c487952056013403c8ea724da033c86742818d8e34443d78d410d8e3cc469640d5915200f406a87890f2e07a406b88af0502237c47384c7294e1b5c3bf44c7a30e35ac79f8780850300f406a8789103e028469887950f2e07a406b85d71d663f1c4c884c728ce053c43e86d7230e18a42138e231122133470483bf04e24c9c5678ad114a62a7414088cb29261f0a314c629102921f67e38eb30dd2414475a94a708ae08c2263c015058e004426381ed0dd1175e01e80d50f2e1e24457820d103e1e540f480d70d8a1b1c8c3842723a6175ca3384ef102b46ec70445d79b4e07a401e80d70d8e461c06a8789103e028400a84c70e9e124c0f4803d01ae1b1c8c384270d8a41547de44c7884e46ec24a82d18cee150c5b640d5807a035c1f08d11230e20347048b210f5e07a445782d1002e35ac11583bd076a22ac33986772752207c79f839304da3a5c06a84c70d8a175c2c042d1807a035c1f08d11230e203470487af1ece07b401e880d1c12035c0f48a57124d07a606b803d03d21e3c1f082d11cb2003c36d81a7034a122e4118fbc85a300f406b81e90f1e0f8445488af05a2210c87d8519095e051c24586cb1fb1122e6888f3127110b4601e80d703d20b443c788af07c222a4688848b007200343dbc80d1c11122e3c783e11a2200540088f67109e203459089811156227c925952a87c3168c2d3875283d322a40f44281902a3212103cce119921dd463c41e983d2035c01e88af050222ac1f088e7040e1b6c8b78fbc840f00f406b81e9115e0a0445583e10f2a1e5c00b88d5001e35ac143902b1e7e081c1da84ef1eda1b1443e8fc687c30f84040814d034e4fec4348abc87c334440078d6b050e40ac3db83e0850300f445781e901ae0a043ae87970f12122c7f3902b1ff605347ea807b0a9e4634a8287d101421d2c5a64ffb801a004480a4fe7891600f4140878901ae207c05082d1007a1e543cb804d115e07a406b86e9230e3f9c30281ed0c16053c05588e729fa388c0be813101b13f9e7f3803c90fb232c28e887d1b69122e01e82810f121e5c3ae88af03d2035c7fd848b20570f4442c828b0fb219dca908e2289171b2c245800d202b16e48b189ab151e456400c882923c234027fdc0d70d961b1401e828103d2461c7fd874f1f7a239c21b833c9ff70a0401e8789103e02847f3c1e901ae46ec3148e091ff60ef2314cb3d0c513d9e37481ed0f5d0a0614081e901ae00f47b38fe70dd21ebc688936f03d93f9e7b38281007a22bc06b814d1fb3069c7ea80390a9e463481683b69fab06940d395029fa724043f78df89f9b1ba49f987ae9ecf0a040f480d7007a38e47b3808120a220346888e0903d93d9e01e81e901ae0b448c3446188c20ef2140c03d03d2035c36587af1a2234b41408f3190b20a2c3ec8e090a9e00ea696c6cb091634ae0068038850300f40f480d70d9634443629187101a3824140948b1ece376a590c2db05ae1d52406c2dd05c21d52140cfe701ad07a6454803d01ae1b5ca53877f007a22bc06b85a30b4e42dc3a9859f0d8e021404188e503d240745b495050afa47641638d2c83d31b5c36380850106207c05082c716424764572902d05224d1206bc1e9007a035c140878f130221342e3863d114a227415c8cf68fff3f34607446fa8a6331a140c0d703d23cc4695803d08de07a406b886b101a1a6c6d393a905021ffc1da4fcd990e3d466618bd117e200ac6394f19951a29b478c872a99a333446434f19894e319c91c8bc088df035c0f48f3108de34ae33c85951e3111be06b803d1e621e5c3ca875d03d222a446a886b101a22ac4578d2b11a61a146d382810efe078c0f290a91ea22354698846f11fa2b3c546872d21453cc601e81e901ae21ac7e9880c90d713b4818480d807a07a406b8d2b010a22a44358f310f12207c05082c728ce053c7158683084a16844064f31807a18f433c86830d36053c03f84e9092a1d4c2cd8d5f1156132a6afca57130a19742998fd7009121ae01e80d7115e07a469588a91e621e2440f80a1058e519c0a7803d0f2a1e243cb88a911a6239443588d5029e34fc34186850a6e42a46af8f5189723d4464f8ce119ce464463c4f519192446a6afcd3111aa11bc47e8ad11ec6357c7ea8c629abf23246af4f3183d222a446a803d01ae22bc69588d30b1218f433c86830d0a053c03f8eed09d212543a9849710523cc42c788ab08de34c447e8acf15a22a3450c8f631ea20f547e68fd599c22fdc7e08cc89f9b23248518b5917c93d4662b908f0e55)) (q (ReplayFast.packedGroup 6 0x3c3c608434f869e2ae45608db1150a440466f8cbb1e6631da574c00518ea326c66b8cb919ba338c46ecf170fbe46da44ccd31000a31d464d8cb919ba49ac6714259915a09647a44897915a3d2212cc8b704a622cc456929310c21d7436486210dba1b7c53587b91a62500c277849311760054340813502a22964031816f052a09642058433054e3a8467888971572237483e8ce2912f36c44e588971a360854619489798922acc6304259926209644c9425384a62154989830126d63fb421f89aa86031b7436f89aa84a7094c456905c858f0b1c0084253915a1b7436f825302da3e5c7c283311f7105b621e816c84a71b7c36e8a6b04a622b41808f4911663e8403e8973029e4c64711855311763b7a180c2530602212c96b8f311b6e2264447889715d219dc249928707792ba605084950d0216043a78147202601a2129c8ad04a6417232dc65b14d6088442f92f28cb7347481a4253916e1b7418088ad0f72094c86980a115d2500c7984253915a3d2418088ad0f721b74430822504a613bc3ad4253915a1b2421e93ab0cb60c043dc886120d6500c2498681028e22cc1295067980e303c7688bfe84a7207c4c9858127520c1412980688cb74e0435086a30ce609f45b6899286030c0445b906711de4ef48d8865aa0cf0c0436e86df210e1eba180c8ad060241768288608a0ab18f433c505191de0cc49ea843b10be4dfc7c24f5783823d5a7cfcd310d9e31d465c8cdd198a338c3ba84c686031b7436f86c9116e0c044258f9f271225cc4b2892b1176203459083bd076a051ca948edf20731744450503399ae33143f28ce286031b7c36e903920660cc41805039916640e421586c920d61b7c40f87791e621dfc406858127520ed281cc42b02d940ce45988ad0dba1b7c43e86c913263e7c4308f31001a4222816c00519b940ae0028cc4a02b230c9f4500da13236248f150058542154c6bc80651d991de636e86df13ad196e32d8778a00308943ac4f9f9f3e4e227fdc937033e35e434184930ea53f9e0408937033e35e43418017092641d27ecce3b11f62b447b18a9d1df2431c6b08bea8bc3217c2f04fd5869a11da761c84b1aa921de1ea8ec2816338ec0588a8d10ee2aac6d8806124c13f362208dda9eff11049d54297852e40ca786cf7f1ded21de71d90c710ea21dc7868d8f23c6469c5f44f7f9a2a3914a084f6d86b62eda7b3c0ad1d5d3cc636e86df00213c661ea8ea29d5b0f5403083491d593b0e75680609d6b1b7442d936a8d77003400880348d1b16dc53f8aab0d761bf437f8ed70d7e1a3274bc82b1f953a0e3f78c249c2b19fc22280931c2939566488df991a2308a41ecacf15aa28644d48df91079390651c8acf107a3b0c1ea89049bf30f5418f4d418dba37c2696cddd0b6e47525d1c43106fa0cfa179c78f05e52de64b786df24552c061f0863d0d052af642c92649417215ca6249d789de1eba4d7c2270702249e67c8fc28a0b30cc6228bdd188631242828bfa91db30d4622878317b91dfe31e84930f5d1c5e42c87d88bbb1a0c33c8175141508d606782350dbe10fc59244db829a10fc2654235819e00f411a878f12d6414c7b982f390964e2211ac0cf007a08d426d82f3066210ec38b85dd002a053c4938e09076e1b749ce8f8512c6280c98983770c511c5e21d8823045a1c5c5bc875511da24c22eec0cf046a0bcc21d8331007a17744d786dd1f0a280c47693aa8bbb08d41798331019e00f43bf86dd06033e144309134846b033c01e896f085649bc9d586d90dba08d2179c0cf007a177436c86dd06021e5453582f3001a10f44eb4a6b802e003c277886120f10bce06785dd0db203f401e83010f2a1e5c02687890eba1b7435c84db157a10f498993ab1272258c47588ed115e29ac6ec92a505e62c0463f8c4f17c63194640937b17852c066988ba31bf22c0469d8ad1267a545a5d1d003159e2a3450c8b011d063022580d31b1c822f840f88bfe957b00449118079293216e44ec949d22b2006401d85b712c2161c55a87b78fba4c6c8d78efe8603033c2ee86dd007a21f4180800d087a1eda43ec00f1a8e218455e43019156033c2ee86dd007a0c044b18ba3102b10f49d5430189b6033c2ee86d9160203f436e803d1746218421e931300fa1d4c49884930eaa20344578225009a0c0440a8d2d099d0c061808680902b051c7fa881524aa21f2696ce3b1a623bf46ec92a505e6163c1da8631077e2b3c5468a191d063c6498d90189747004401c4b01819e177436e86d9007a08d452ec86100fa137c3a945dd89b6033c01e88ef124e17744d7800f11be37c24d7c03d0f2a1e2426d8927007a033c47789af0022488c4d594990b722764a4e8019105221544b09363156926be067803d10be01fc1638f7f1d09249e01e80cf11de004c0a78d3f001a1a0c42f854d0a7e3dfc72a48ef887a46aa2eec8ab115e1772448c8fd1ef62b546358c4d17c22c045e045dd8efe003c01e80cf10be1d4c27680fd0b1208844d88f7f159a18f42ee8df090fb23bc0944815828e3fd40e9812a8bbb38ec698804d1272163c47088e30cf229ac34292a50ffe0bcc47e8acf151a26bc78c85dc8eff033c01e80390cb634448d580108cb7217c274875289b7033c968803d0d9225b46f8822909b518a676f902d200918167e38991119630746118c2b1836) (q (ReplayFast.packedGroup 6 0xadc9a24fcb86624f5491b885310a205347c24f9192e624ca799c97319653c4600790889e1f11a49124ef990a610f449b4ee7860640e2729c1b11dcd381e429920696573e5c4a8c95124450a1e00782871a8e0ed2560c25310fb22b4526477f915a381a254c4a9240119b645682531c0d09664678cce84a722dc129825913361dfc4b98b2b12e21b644e18fed0cda0a8c49c8855115a21f434286a527021a8458485d10fa6443467482ad14fa26ac45088bb088606643c9839b1e2241040028cc519c62fcc6239479182121f65958fed0546215433c867d217a151c0cf888f299a26aa3bfc8b704b2094c36c8fed0cda0a8c9de87710d324f5c6d1863f03463e42336c8550db223bc9b58d431355096645b825883eb07d443a425984a61b6412c884b1fbe19b404090db0f2641d2336c2530cda0964425877f0d4252544b9887d12071b6404284ed0bc24d94786487d9fbe024c36c875b09d640142f7860e8eff0964459866d04a6212c7ef86d9115a42f43c98f328cdb0964129884b0db223bc8288d43135613b430a860d0c8a2b2c83942cb829635e212cc66d0d4622b412982cb04b21a14809466d84b2218442f88290cda094c16586d9115a19f4744819d1b5222cc45d8f0f000a394c66e425984a60b2c12c877f09da1d4a3bfc6d921b634447ef466d84a60b2c12c86d9115a19b4414885f08d61dfc34286a31f951dfe33e8903029a21f2336c6d911de22b46a18f8927121a8c82a42cb8db24f5c6d192e50152067427684eb19fe00ec8028d471fbd09663ae88ad04b21a143518d31059620a426342cb8d4622b412986d908e23f7ca4a8993086a26ac27685ef0c19096645687b904a61b6433c867d2362096456082cb10be1d2ca248e8885971b6433e8fdf0cda067c21889fb135617f427686451596185212cc6d90cfa19e445688ef1a7e053468a8a7d1166003c42f8f8884a7096412986990d92368c6918cfb1fda067c27780930b0d094e45b825910aa094c1658fed125e0a8c3b88b2b09de161c3a9809305c61e4c447819f08861f4c822828304611dc63b8877990aa24bc7f688ad27021a8ca648471132610d44d547719fda2154691867d1582067c4d542cb84b2215412988ad0dba1b7c1808b17059641745b884bb0efe1de225dc8550976153c277858701260b7411e888f0fa512ee38b904d05be08f2165c6dd0dbe29ac12c8855162e0c0412988ad04b613bc45980150a9e12ec3b8425ba4e61eba12cc8b704b6096412988ad214e1a646d188b30cf204d429b90bd126646ac49b893912e225d4414885f1a623ea47448aab02960b2c71d800519ba2fcc77c8c5e85970b2c2498757044e00146718c47218f317c0d68c2ca14f429c3518685218e20a442588ad1f95431e85386a3115a096c12c8253125e431c4b990d31e65440649b85e11a21434e12c825b21b6094c86790d2a1b7020c7fd50cf926e433c2208227271216743ac50d384b224dc12d82530d06067c6fd90cf95d21112863c937081624bc49c88ad08e2264c21a93890c7a431a790cc75197233746628f2119c5431e3418135117645da853c8ad04b6096412988bb116642f449b882910963c3c8538e3aa17b19e431e90bca14f094c12c825b115a22ec4598471214e20a478790c1800a31d466e877519890b2e165807aa17b19f40cf8d10a14f19e449b866d086a18f44d5425b916e096a263c6cf000a31d465c8cdd098e338a847ccdf17ea3be4630465ba8ba375212dc25304b61e4c32d50798026100414b50758106067c2218d790d06005c24992f68cb722b44598f3284b722b412d86850d461a6432d901390523f2e0028f9e8cb722b412c825b0d461a6451e860888e321848d582f9925e10cc4c9425b915a1ee412c82530cf219f429b825b116634c4238865b127225d43368829000a335c66e8cc519c6311c62f82f9258d3ea66988db115323c9474c8fa91ac252aa792ccdf19b24b1c663466d8cfa19e449b819f088a089c97989aa88e322b4236cf252355096e12c8679236219f445687b90eba094c45d8ac11166196c4c98f0f105224dc51e843508da11c41af89fb0bfa26ac336859d0252096c3ad4f0f9a621b3c0028c75197233746718c47182216dc762c3cb1f95196e3dc8d411266067c006865a958322b443091ab11f724bc21988b31325096645b82591166212c45686c90dbe1b7435c825320264e245748ac10d0a4e0414c88fb000a31d4662877d17e52b0612c86df0dba212c809938920ba22b43648ae904a61dfc2778ac08eff013400a877f0ea61d547588681091e08bc2fe815106be22ec1cd866d02de04a247dc62105863c3c82e800516322d8c5d58c75193632e46628ce318be23ec5678ad3151a2a1476286f90dee51cc0db90c0a0bb25cc9044e2f9bc636c447d8e2f198d404e456825911661e4c1298f33917634760028d1c9e1f24e490489529a3b52a49ec4899802a124c3a7868105d20544031829484b322b436486b9116e096434286a325262262574c86124c92b064fe87589573313460d8b5517c1096612c88ad0d921b7c36e82530ef21ebc68880151e621dfc67f893116421a0445d87551166054452c8225132605bc816847b068e001466b8cc519c62fcc62393bb1821096645686b90d92096434286a325262ba21a7c34f18ea32e466e8ce3188e) (ReplayFast.packedGroup 6 0x46645986df0dba043c45693131e9a3e5c7988079001a00ec2c388c0821f010c456810f127222cc94986cf1fd21a643298da3202619e438c85c31f1e17f445d917c821f010c456818d0d321b243298da3116e22cc33c881f021e125c25e94051f1e028404180850b86167438c871b0a6625d40b781cf00d222ec02383190c7a046483c8150823333bc9ea894f000a33d2087c18d0d921a6433c88ad008622dc4598d311b46194c2fe88bb015a05c48be811913f63b340e192671d76067c38d89370b92538c26f810f000a30446718ced19e24bea087c10f067e1d3408e85308233063434c86c90cf222ec29b88ad116e22cc69881191f5e001466b8cdd19c6333c676882b11f504663648da3029a010c32986990bfa22ec8be867911de0b1c14385530b86138c38d81190a590a1e36488ef0a7e172441b89aa831b22ec45b89e3008613dc45685db15861a143518d31000a335c66e8cc51822338c623854b07962b4454e828719de333c415905f1d2e16140c64287915a00146628c1119ae337456186a313c6152c5678a8d23c62fcc5688a9d1a620a1c3a384711a2628f406e882910be1f046d9853708860a844998db91325344e4568043050e27843044b5b8b3a124c6bc4ac393c60a1c45686790cfa14dc09a88b31a62001466b8c1119c6311c83e83cb08163fac47d4ac19a262aa4034941102820042554c0650a8601ec0a84a45a1b24c824f1c8b713c5281e00892d293c70a1c02184f7115a176c0028cd719ba32e466287dd1166338c4f18cef199e20ac7528aab10ea16bc0c686850cf214dc47d83bf16b63e220c6cf5326762b4454e818d1ac1278e4568ce319ba23bc7c4882910be36cc0a6867d0d061a1429b8f531ab6358249ad3d50c1123ee3e08d5b1d3120de4778cff001e1aec2964287916e0a1a41ac7df15a22a7482f476999be303c1e58c44850f22ec4568005198a304466b8cdd1f2e1b6402182870d0a1a8c6718f7d159e2a348f18bf3149a156e430866c850f22b40028cc51822335c66e8f970db20a1c459854b159e2a348f18bf3149a21844568f970cda010a143c8ad000a335c36c8f9711660a1c168c86114990a1e4568cc519ba1f747cb843d19c6156c36c8a4d115a3e5c21e86df0dba010c498828705a2264a2adce092632053c1388537076e1f1c1df8a9d15a23af2143cac70cda0a1c79f8d6a831b0634522855a8ac3159c2b086f68cdb1e6493246459d6217f42ee862180fa50ac11585178a2e1d522eec4df092913ce7e289e2879f031432c85fc85a312cc26f875b092a0b7416842538f32099a021c6450cda0f3c42280431d96094a021c645079e2114336804284a722dc45680050c8a19b41e789c319c621148208c4704a603c466284f3010634bc45d86850d4a4e043508c111dea2c242e88acf113a228450c8973061a317c84c8bf289e722b400286450cda0f3c4e18ce3108a4104623825301e213cc34286a527021a8458485dd0a9a22ec3ea8c1104e252a49b3840b23d117767738db289e722b400286450cda0f3c4e18ce3108a4104623825301e2348c33e8db3026a22ec5608937284230421e7d0410cda191445683cf15521a644598d230ba613cc49c8fe9297e10cc42e893489e719b41e786450d32348c27988ad04a6176452644f3879e1914336904115521a6469185d3115a00144598ce31b4604d467d8c471b662174a738c2d09e653343ed8d35035a518462f44f3915a001432283cf0d32348c33688b329ce30b46718da3026a33748208c47198a1fbc49781ad12ea317a1e7c66d0c8a22b41e787370d9d0f3e45b84f3030a22b40028c7519ba32e42db8253199e1da48208c4717562d8c58c866d0c8a1eec66288fb0d0a4e04351829919c61fbc99d8f2111fa26842528ac915a620a441a883714562a142ee8d0b0c42281c69486ff23ea0f3c0ad83aa91f7094c4568005199e13cc041866d0c8a176456144f3916e00144568cdd2082311c3368645198a23ec691885b0a9a13cc351868311763f7c67181351822102c3f7821491f7094c45680051b6623ec52650518e2a10cc49b5041800a191445693131d6a22cc7d6d3611b6534be67d86790cfa151c0a08b0927d92ac67d689368bbb3f7c49784351325176667d867d09e206746c244f38cda19141298d230a9a177435084f30bb22ac247dc66d0c8a217445688fb1fbd1c56459871495d71f5415688a09583507c3e9916905aa22821ebd1bd26620f5a1bac375067d191612988ad0cda191449c88b31582525449982e715d61b3c697895295d71a6431f8aea8c8b19b412986450d3219e457792e51581404e32b91e69f5f25d46594ebba9aa067c49b4b5ba5325362322c66d04a622b40028c7519ae32e466788b319c61914a548cdd0b6e20ac3b487df1f5e2aac54c905f0a6e19e434289a08c8b2b0445680051166338c65c866d04a6317c5ad8411188e404c1e285ef115a094c208864517a619e433e8aef026a18540ce80a91d763f7c20588bb207330448ae917b205d2d6e56088ad1166094c3368b5b20724e047e58a78a073094c33c867d1a7e2bac577814d0c8a18545658ebb27a9404e4c983c29a5f3dcc21a8d2e9f9710ec7e54de79fbe22044994b5b915a264c7c48b5b126610ec6f38d572602168430a86450af128fe0a7846b147e1a0c2ca88a1055a))))) (q (q (q (ReplayFast.packedGroup 6 0x110c49b89331096222c2878102865b171429a852b008e138c0814237808619640b686a10d4a04dc06880fb115a029428b88b3046e212c4288103296a0cb40238535111624cc75f81990bf2298a11bc043026e034407d88ad014a145c4598eb921b6040c1968237033e093e5ad8682846f03ec49b416d826e0294459840101a203ec45680430a2e19e433e816d22fa17f432089c1046e14f44288e890296067c4998345067e2204446839f043e093c4e48ac08a7b03ec33e8043014a22b428b81370cf205b409a88b3126e102c0028cb919c6148e62f8ced20722f4a11bc0fb0cfa22b409b88b7026a22cc11b416d8cb217f40b680cd13f63b340cf860f126624dc445884b1ddd04de07d80a5116e3ccc45680a501f6148c9c08fcb026e0f3e1e786088a47034407d88ad116619e433e8d3f029a345429194e30b42019c76f800f118a0a44912452380860294456851701f603442918641126904de07d88ad0086029428b86590a7a04dc0a6843f0a4e1a0c4998b5b111614aa29ec46b029e05b4341413781f6029402188ad0a2e034432c852327023f2c3528685116604da293c43f126d04de32c81d3118a171429a8047026e12b41cd80ad01fa04b209bc005026d148e33c867d1a7e053468a816d001e154c01d86bb0b96411a0b6c5c51f25034645680a5116603ec04288531c6a05b4a7080d1002a35e409a88b7046d0f3e02186410f9905be0e9865902dd034645b88ad0086029428b885301a2020407d816d1dee1a940a88b5b0ea6538471a88b302060cb407b8d850c110cb632c920a82db029407d8ef8826f3044671903318be33c443b40d181f6029471a88530102021445680430a2e22cc33c867d116e24dc16c8441087a4e144fd85fd0cb20e7408180d11c2a0544293801515ce2282081c005206605b207dc8bb01f617d40814119844a011c1344103814a1b7436f8119001a214c09b80a50dba1b7c08c800d008603ec081814511660cb4054813521fa3ac445684bf10a649542f883cf021e08da28bc79100350f3e25e8069060612fc531812d2836148c288851f0736461445087db031b00140b6cc11188e331462f8ccf17322fca07dc8bb014a1b7436f8119001a063400a816d0ce61a1445688b30db21ae402185ef0bf202ac1e78dcf01f6140400d90690a5616ac0028cb91822311c8d08ce28a0308bc71443cf8232063433985f9015622b436c80e50c11063605286dd0dbe04640068853026e1b7408c86df001a0cb402183cf014a214c00a80130db222b46bb8441021e2704a1386810bfa154c0c680670b96006c83482950a5e029c024410f8882043a196c015014a22cc021814f263210f41db85530b9615cca148ede847f212c6b84237800a311c6719033218d08ae2209432843304b453180470735046645681191e9105bea0d839b025904de4b992068233029402180c70efd043e29e823e81a30c1c031924b1142149c11b821d04d9031e714879104562972053c3071c31029602188ad021e029434c86c90ca6368c4598d230cf2151c05389391fd21c740638e2d296d031e2158d04814f043c05286c90d3219e42a388ad008622dc4598da31a46194c06381451712029c0a585fd274e22ec24b885d0a0224dc3ed832d0431031e08780a50d92368c45b88b30d32348c06388ad206a067c0ce8fed1b562932063c08110ba031c0b740a5915a029445986ce814b22ec052810f115a04dc06885f50232348c9e0867c8a035004a0a904481a304dc02180a5097a12fc08788ad0db21b7436f85d5001a4c4c42e88b30be217ec5b486770156140428b80e501a21ec4a764517892e12fc4598fb9039d143e023923c8a030cb4238882705720acc6bd44f58ef62fc2238c0a1101a1f4a196c0931a2247943ad42f9998632c45e58beb1b1e2d1462b41378086029425984bf092e043c456813705f20cb4459811908e24d8400281ce88e3003c280432d9d6a0a1a0e7ccdd198a338c3f781ce85f3010c25e84b3097e043c3bc8fed10aa348c8738d1123ca50aa10cc005039f33746088c47198a338c66794131de504de45686d90086043c05284b3149a047636f86dd10aa50ac1808b110a1e395a052c10f014a04743bc86a30d424e0402181cf0bde17e409b801508e203c410c885b0baa003429590e909e9086608788ad0e2a24dca648435001904de456810f014a04743bc85ef039e1a8c350804304320a1c17c8eeb065a183c09b800e88e33ad49b0800c85f322b408780a5023a1de452642878106153477b4219821e010c75a8f4d26c2281a0e7c10f0d4622b442e817185f224da08ec8bb023905be040931302a1047602180a50cfa04748be85fd0c8222b4087877114990476021867d116619e4743810f0a8e33ec6918659079e17f496980cd1e9a3b343b8860f01e213d4295411990ba4142052c8ad014a043c7a4885d162d03461118e770432264a063c06500c62da4413854f1515029636c887d1176010c0878855060205bc08c88b30dbe1b7436c88ad116e04740b886770a8e06342fe80ad01a2031c0528069282a1f6c7e680051822311c6718c2d1faa2f4a068c0d11622018c6a793f4831b17cc31080ab01f64614117851682e33ac43ec85fd05ba20343cc8ed882df153c2ee411d8cb20f3c2fe8645019a153c2a38b1100d24ecc9fa82bd1ee9) (ReplayFast.packedGroup 6 0x3bc49018b3518461a1c34581031d51063661e8c3f17ba16dc3db416d8086025c11a803d0db2321461b816d099e060e1bb8a0282db31ec430816d0f121d541178fee82db3004627886119021f740b68c650f2a44d4267416f844a47720b6ce6717c604763cb8ae8812f1b6452686d9012e18249db8f7e820716dc2688ed11ca61bf204bc6d9149a025c36c88610206001466b8cdd1822311c62f83c1023a054666289fd203504764308151143634ec8f1811c82a321845ac811c826f2184784811c8207218404b84f700861b6467586b9087a24c44c988b1000a335c66e8cb91822326c62f8cc51912383409b9043020504de430811d8cda2fca081c7dd17562c648f181f106b60bdc5488a93134e281450f909f049639a45c8937481931e6480040a5996a32c460391e317d1025e36c94f1012e010c36c8ceb0dbe1b7435c8861014a1a1406488b1132624c47bf82e31a2212243ae834e8193001406440d193a6321a064cc7519ae337465c8c9b18be331464492510e1e4c6a052c6d9014a264c7bf8608814b025c06480a5125622c436e86d90dbe096c2778493002a1a040a88a5908922462064c6d910c20282052c8b10dba1b6436f8a6b10c2025c3dc82250eb613bc0528898818f0acc14a40a584c6280c30440978db20b4421e86d91262264c05280971499029657f86730969025e36c8097014327f43aa4097887a025c4c98930812f10f4498906b012e028405285810cee243471140c58b6231fa052d3a509e5025e21e89091261010e02180a5012e1b244b89276812f029404b8845018a24e406380d1125d031e04b80c5127222cc4568e2d12a503160528097108a010c456851702da1a949c08b09018a25cc08140c582da4e040528097108a1a94584910d27fa031c0219337018a05bc03d93ed019202ac0d18936818b05b49c080a5012e21143528b09221a4ff4342811d018e22b40218517116604dc0b7807b000a24dc205819908863bec2a58659018a08620b7c097115a010c0528517018e04740b6884527021a94584816f221a4ff46d9800d14fa40520b7c5c50a9a2baa09bc0a5108a22cc4568eb526c204da0b6c0971a4622b408e80c7014a21146978db3205233ec0078ea70076361480a4137a7122ac208ec097018e029442294e1115a010c28b8a7901fb02040428d111fd9031e4568097018e03f47a44103861e227a07ec0a512e638b2063c8bb012e029444b80c7270219c484b40c7814a22cc07e8401008622b428b8097266e21140818e7702da031c066893108160b7c75087d919e219dc0c181ab000a311c6718c5f297a28dc0e340c7814a025c4228043266e22b428b810302da39dc45980fd0802031c25984bf0dbe07541ce8137023a01f4a0587db031a3e74183821d0a3e09b20b6cb0900d20c0c44f4103814a22cc07e84010086031c25986df0dba025c99b88450bf6040c0b681d5026e060c03e867727661f620b6c0a5012e010c06385f1116603f425f88ad0dba1b6428b8845000a30446238cc519c6317c0b68471149905b63ed889326e22b3c50c909917e62af428740c7915a029404b80c7270219c484b8f48821f39dc30440c7915a3d240528043012e4cdc06381039612497a063c6df012e040c0ea80a5008622cc07e84010db222b409b80f9018e043c53c4137828a45b2081c0a5008619642fe80cd16125054a4840fd915a029404b80050535034636f86dd116622b45954097915a0294459809712a624e40688e3101fa212c53c40fd812e22cc45685dd12a503ee4a894a881a3029445988ad012e254c36e86df29520344429895081a31b7c36e80a5116622b44a98939295224c42198950812f22ec07d88ad0086029428b88b301a212fc25e80971c6a25cc07e81030cf21a0c3529381061e38cc9d38b9f1265040e4b994051f1e1714719889d061e209207ecf330149025e02180d1097a12cc25f80fb014a22cc45680fd28fe025c425940510a6214433c8683054252dc35293a7020608dc5cf92eb026e0cb410f8344826f011c531409781fa22b445980fb026e1a1404b85c9126d025e06881370bda1a9407e947f008612f425984bf01f622b40528517116624dc5cf81d302da11043b794b50a22147c02385a9020619d41b58f0d0676025a0b6c67f200a05ba09bc0d101fa22cc02188ad01f619e433e8f8f026a12b409b940908162bcc0028523197104de02180fb01a219e47c780a50b8a0214041859d01fa22cc25f88ad0a2e196429980471362040a07ec04301a212cc07d80a5115a03f4a02885310a219e4341846b270205347e58f1081fb010c06884bd115a029407d851727aa04dc35293810bee149c07e816f079d03f69ea80a51166010c0b6843d1d4e12b41af80fd22fe28fa0b6d3d51c563f7c07e413781f64f5402180d1115a029428b86791f1e18f453c40d181f60294068813702da25cc2ee88510bde1a94350922b296917be05288510cfa3e440cf8e888bbb02942eac973125d08de16594b482db08dc0b686a10d4a04dc06880fb014a010c456832d0baa24dc4258851296a29343208de88bab04dc0b68685046e22b445985c9881600142a5ccb91822311c6718c5f17a63bd4998918e8a7b089c1b5432d915a03ec1e74237916e010c32c816d0d421a9409b80d101f622b40528517116608dc871832d296a)) (q (ReplayFast.packedGroup 6 0x7562668ea883a7020404291ab10c213941718d85005e40120c6c01d087a24cc49b82e1031a2434912418d803a06264778a78830736c44e5813682a303f44478ce8826f0f14891411d9976308c65a8c5519621f940d64119810a4014115807c82071374984410186aa33ca044c5ff01122932070c8531a9102262ff801d08d900be00a875b09263bda00ec0430d721b6436e86df003a526479893e900f20034911800f006a00ec30c802f007a0bcc2c38019156a025c4ec80e1151e4e7c7a99191265a2b4ca4e8497150a1e5404440e1915200ba04bc7890f5d022686e852e805f3d2400ec6d90086025c989885d003a00f404e94b3047a25bc4b180a1023202240179065031a3a543ca880d0fa622bc3ed949715aa26a4070861918a2307c64c838b17c9038662a8101196d0226021803d013a08f442e822f11be1d52017c097003a010c01e80a1013a08f44b1896f29664c4c36c811d1f7600bc628948f183e32645f283c5011100be08e80430d721b6404b9313003a00f404e94b3047a25bc08c8fbb257e42e41e28043007a028442e82c302021a246e08acf15a62b545368a77150a26a45c090ad28e6494437b86f9092e2ae42d585af267206e43ca84cd0206180c04d88d1005e0382080cc2317d21034080838a823b025c00e8043007a027411e89630db2375208cc097003a010c01e80a1013a08f44b1896f296621749898c37190e313c6458be3023208bc0c1875518021e241ad8d7519010466021801d007a025c04e823d12de313ca598c8701422f8c9898c3712c6322c1e2885d183a50945aa8101a97a28da050c79715790276021803d10ba1b7c36e86d905c60b7c68885870fb21e547a2401d8db253c40218097003a028436c8ceb10ba4c4c16186b920ba00145b18bab1972326c6448cdd19c61a246848331230a133408c8acf15a629b453b8a850bca180c37b86f9013a062408085af01c104666238a1711fa1fbc9ca40a192d238b200ec6d9149a1b6404b885d0dbe1b7400e86090a0208bc25d8754803b025c36c801d1326043a00ec09710ba001466e801d0eba2af44068bf30fa6202c821401d8086001464486d91936337404b9313188e317c65c8bab1632217436e86b91a1239dc117875b21061d540508cc502322fcc3dc82f709ee22d46088e0d0782471c84c81f11436378c69d8dbd146e2e341258b45003a46b409b4119812e08bc42e875b099a1d542209313188e010c64486d9193632e467586dd0d72041408c8799182229445278a550cca31d427783c11bc629d454185b70a9e39cc30186fd1d622f4c06d81ab022d046655e822509121e646628ea918e90286405901b04c213ba04bc043012e028401e896f2411028636c80a11499035e23e848327524f2c15f8179080d028636c80a1000a326a050c043012e4884430905d0db233ac35c80a111862d8c5d58cd719ba32e475b8ce30fbe1a2447e8acf15a62a345368a77150a179478b85610dee1be463a85af02c6035c081809b0ab62fcc0a8802589421ddc01293408207218472b8a5c81af31d45d58b6316321d1c3ae87990f162fcc6629341094207bc01289b3013a292426a86028143010c06b40978086025c42980a1007a3d7ca5940a18db2028452640a78d12518a050c6d9012e214c05387870141029e02186d9012e1ae405388b50206145c72c8a5d023233ac0028c9b19c65294567860914ee08bc7e6823f01b61334301411990a610f40a78e09076e0b5495a85cb11424a442b993188207025c05388b50086040c81580d7000a31d45f9877d018f32e463a8ce32066129c4ae8cd6814f025c36e86d9023a145c72c8a5d002a074c0538609045e11042b140a79cb2214c18382250192075408c826904a60e7428a8441014e031c45041d590a62b8c10782e9057a24ac44f41d3802a010c21e814f008a18a4711411d8086025c081811d1a1211040228d1c82db0014623411d887a011445e41038f262ba206bc0051911025e36c8043012e00f411a88ab01ae32640e98cc3188a326462e8c0f023a2fc44689099185628647bf8acf12c6529466f40d78086025c11a88ab02061b6401e88af01ae05b466040d783aa1d7408e886101ad075661f811d0eee2f72081c0971156010c11a803d0db2040c64c8c5d188a074c6618c99181e04745f888d103e242646158a1b1efe34ec4b18d310e59074e0c190b88207025c08181d318b505b66218c5b181a05b408e8bee83a7330436c8c97008608d4621803d023a2fbc0b68c0d030653d20b6c2f7078207c41ad8d75278e336420589632755040e0b68043012e08d401e86d9115e040a0e3d1af1da1040e430810320ca1e540b79135031a071c6018c5119262f9460f83c10fba103469b41c78c3237e20c6cc3d0c3230e2081c8610d72040c3ca818d023a035e89a92c9038e10344688c0319262f941e080d6838f30945fc900d17b5063661e8bfb187e1f7408e8f070e5a34ec568933d1892258c7bf8fba820704740c689631efe040c6018c511926257c61c418d831a2ffc6368c4d186a2f8480c8fb518ed0636698818d03a634ec0e38ad122e5074e98d80c51812331c2db87f52341071e69d8ddd15a22aaca4b95171da20bdc5fa418d831a30ca081c10311a2306a081d2bf13161f7498d84a71522377474589a713ce2a14555801f11a2) (ReplayFast.packedGroup 6 0x1694984421d800a32e40178089003a095c45881ef19ae33140218c8919ba1f7412d8d850c1a0a046d9821d199e528c63a864f08d508766d98d41043a2b2c485867c8503036c1408c5f0086322421f8d43029a543c07588290d0619f46e48bd30a6e244460883b91d0209c44ed8a990f89096e66e81ef19ae010c64484bd199e096ca5184e118e912f627684eb1cea36ca196c01d21be3f7c218832d097603c40418089008613842ce84e70b2e3bdc33c868305422b947278145102e22843a2831304ba09341a044bb810613b4481853f25d112d63068d85008619bc073875b28221d4c11087b88967216ca378f88895b1e1c3a942919612349a0f4c089003a010c03f8d3f15ca0a4439d81e9268911c686f867f1fbd11ae9848acb1a7e1a0c48585a129290876276860d1b0a217c6a5808301ce193c10e87b90ea511a69b0804301d60f3c6c285d91b2213c2224c635178618b45e4440fa84a0b0a1e7c0eb25a90e760218e0b09e219bc45c8745002e4da4104439b81ea36141ba9295281246343a2849306ef24b403943758346067c1278d8483cf079c53d8d851046472c0f6436b987a310c6229387187d0d7e6148c25258e30aa1aac00d209d0c0e0a684db002e35e20e9c02f003a022423583031fbe010c15381d3029a35e433e801715ca3162181c43f1a8e004453e41d39d4e33fc6c2402f803a00bc0e98005197253c47f68855125e0d542a6901d29920c0c3ec8cdd166e1d6c26684e318ea2c742a687d904e2102c62380431912536c1a788b5121e317c7548c110b5a29441e0813527f10d56017801d29e202241578608869f23d49cc432d8a9a216c1438683028a2c6a181c54d1ac653248268b370ea90bd68de915725510ba649b925b12650b460f08230858731fc6278c01231e2f0a157cfed10aa110c4d541ef83de36cc21f92df0a4d094e198843b26ce3a4c7c241d3803a074c01741ef90b607bc49741d38112074c52641ef8a9a3484791890f050a1f520e9cfed10aa10fc49789ab0a9a2b34a6490cc805f010c044801d005e074c0028cb91912326c671868904a653c4623829b19ba182451e885f1b6607bc6088dff1f562f4a129ca4d003a074c2158089126e24cc42f82af0c1107be14d8a3d10be20a4218804306e20414129833d0cd201243a68751117215d469881ef098d0abe19882af1f090ace63b9363198d0abe218814d0512118411684688537212c2ea41d3949a0074044804319d600bc0028cb918be338c6448689054e0a6c0e98c471b822b3c53685e30c12110c6d9885f147a22e4221938502e10a6e00e802f054e102c0218ceb000a326c65c8c5f1912338c3448089053629fca398cd717562d8c58c8c111eca2b3c5648a6d145650e48a281d3188e1824221908d1b6609d413b82730b0644da153c9371266212c4c941d3803a074c42589348537338c66b804319121a246d88f65267a4e5214ac9370886433c6904289829a10fc1db41d3805e264c00e892f0112543c0e9428192d232ca131d3d508764e44433416582ca0a22130c2af0521095e4b2950f04ad096e43385271b6500be526801d005e25a44998df1000a53aa017c01d1b3e00bc816424b8886189c153906e805f1824125804319d6001464d8cd7116233144cf8c4718be010c6448cb90e8e022400e900d17e6037412d834706ba2f4c1018db310be05a40178c7526364f3454880e5006e279c0ea8ee484b7317c1e08cb91f162d8c58c822704b636cc0c28443040624dc5e988290372467c739840f1436287454e8dc7150a359c74082730c02520212dcc5f078232e45d58b631632160c42f8169255631d49b1931b15122a4c5468a2b143e164428d4259844e1222129c0e906e905a6113816884970074044860906624f5421d885f164a3e12070c00d01c108fe1108588843b24bc10e807f04421d6c11bc59d0457242c33c421d8086420414082c6843307bc66e84f5198507be82191f317e5074e42f9034831b4eb4431417198ea129c662415198fe345c65840e1a932488c008800f293a276455a9363003102260218089007a007411a80e0823b337c0d68c2a8233047461e40e1810221848d5892f088210cc46f910081130204042801d008602240028cb9193632240708ce3023210cca5491ab126624dc66e8ccf10ba37d41708cd7263e1f7c5688a9d20be14dc0a88f0f23963bda0a8c433235629e208cc0e1003a0464220800518be010c0708c891972338c344801d023210f46238dc1159228ac1e282e702e224bc20583a9026a06340a88a78831b10f417182e7010202146bc802f14f10466499893710a6264a070c01d01c210cc17a40e1800a0634623801d01c2022464d8043191232e4040808518be074ca70844110ba21846fa80f123963bdc08c8e871f1e124c6c2860d01b603b45e9866f0a5e01249ee8c11078237ac73941d38112001464d81d310ba3f7c0f7880b19d107be00e80e1000a32e40448c9b19ba074c53c8cc5008621747ef82e3191203f42c38ce90eba133427287db18ea129c7678ea883a700140c68c2d003a03840448c9b197207bc12c8081010a010c8d5886103a60b8c0178489200a35e445c839b009a183c9ef866e83df337466281ef14f1040e00a810283df335c0218c89010202148d5886103a60b8c63a802f263640145488d8513ce))) (q (q (ReplayFast.packedGroup 6 0x2d0c63f8c7b191632146278c8719023194a2e882f0eea2b445698db126763d8c542868d094a06dca8640738036010c01e8089003a24cc49b896b1052217c070800d0022003c3ca8038805f32146438c8101a231943ba81f5258d0096454801b805e007403980250112001400d80c71b66026c6c281a301ea3fb453c40c78086216c2a68dbb1a460a1c0a286b713e21f4204dc09b004a001465c8043191201cc67186890036311c0178089003a36cc06380f508860ba47018c11079603c42348bd301723abc1a3833e81e3001465c8043191201cc67186890036031c0448db3005e03d400e802508860ba47018ef5159e29b45468c111fbe211466e8bb10136333c5d58b63198a073c52f8dcc818f026c53c40a981723aba04dc025000a32e40218c8900e6338c344801b188e00bc00e8fed10aa266c27684e5081653ac63a8c5f132618ac6e083c5159e2b245368a2b074e09c43e988031de23312012c0051972010c644807319c61a2400d8c47005e022400e8cd7018e437c7ef840b0206361497485370a92009466780f101363374a548c5f08e237041e2855f01da0cdc19d8ad5158e2f4c2a589a903722ea422f836705d62fcc0fe8266813720d498f4025818e00bc00d810325d214fc6c280db003a437c7ef840b0106001466b807319c6010c6448cb90112240c14d843119ba30b498f8acf144a009439283db0eb606fc109939517e60d2c19940258086001464480731972338c66b801d005e031c00d810325d214fc04189030536337498f8ad3150a2b4454e8acf14da2a343ef90df1fbe10c42a485370c1a185c6c2840b0b061a246238bab16c62c6466284b5258e4c2432787c71062026c0548bd304ee09cc33e86b702b244dc0d786ff0df221c42da81912682257410a80251d81040e017801d0036031c86f8fdf000a335c65c8043191201cc6718689011213842ce84ed229a104463a8683199e52a430b935b24b20cb466240c7800a335c039801b0086322465c802f011200746d983751fbe20a40818c2d176203d46c2860f018e333c078886710da52a46f38c5f020e33141cd8ae5073a13742868d790e8a052c1bb4107808601cc0028cb91912338c344801b188e37045698a8515a22a741e2818517562d8c017801d26b64e8c6b08c7504ea14dc1e786790d062f4c5728141037201a437f85570b0a204a081c02f003a02240028db306ea3f7c4148cb9008632240398ce30d12006c62381031b0a4ba40758bd3020e219ca548c5f1f1a3702083c53719ae32e467182a70536337498f87df1ab9040e002801b188e00bc00e80891b660dd47ef8cb9008632240398ce30d12031c43394a918be37041e2840d159228ac1d48135049d031e017801d011200146d983751fbe20a466b8cb9008632240398ce30d12006c153829b0ea21d2c27284eb19ba31d47cf90051af24c7c3ef85b70c1e052c56889a10cde07b47b1878310f62fcc175839103fe099a039c0050036311c0218c89197200bc00e88f5018e270c66e807326ce216c2a68e4b1b76348c45a840b29b64ba409a890f1822317c26684e10faa0f049cc8c7504e20e947544073818e006c0028cb9005e022400e8db302060abc45884431fbe20a407a8d85099a333c7aa8c5f1386311c0218c89198a33bc08383cf17a622d4039833f1822084c1a383c101722a543a4410781ea36142668ccf1972010c6448bb11386337463a85d90b6e1a147c1410394f236cc4e18cdd008632247f681a321ce0d3c6c2860f0d0a1c9426684e50c2e05c463a8f811d51031e002801b188e010c6448cb9005e007406390df1fbe24bc205896918be11c40818d8501da2f4c8cf899e8207437c11b892e818f00140178089003a36cc1ba8fdf2722219c06380f514f6361441184552325031e002801d005e02246d98375126625a462f8fdf2722219c66e882919ae23d400d8cb9273230b40c2804319122d8c58c936318ea0f3c2728bd31b0a4ba431783530372036c56585370cfa4b1c3428aff15362a7c550829913ba2a144d481070dfe0bbc34a401b808600146448cb9005e022400e801b08764f544998829018e338c129868919ae040c42885a519ba264c6c2931f0fbe03b45678ad117a629b454e87c304e248941ef90f11821040e00e8089003600bc00280c704a6096a063c43b12664f540f780c70b4208aa063d3d51b66098c53d807280370014044801d043a031c00d84b31f59006e0638725000a32e40218c89043a338c344802f0112007408194a918be096c4288fdf081622e49ca8ced19e23d9456a89a908b60bac00d84ad14f1006e25e859d0b2e006c34188a1028e205a081c21d000a00bc00e80431f12040c041885f0b4216948a68683029e4c22081c01d1f1202240e98866818f0874002802f0112010c0638fad10b615346dd93672a0e35a40a3814f07660a4456340c7800a331465c8043191208746718689005e022400e8cd72066095ca54825b01060a043068617018e333c7368c7502064c2400981e8818f0074044802f000a010c644821d198a335c12b94a904b60a040418e85058e07a400993091c3e1d740634281998a12f42708ccf18ea1d8c063425b800a022400e83031b65095e0218005191208746718cb9267a2b4454e802f0112007466e8f89144220a463a8d610a6e1a0c0a6814f1b66) (ReplayFast.packedGroup 6 0x2184497401d8102006c364893912e225d44b3801d000a335c6718cdd18be1f7c0818135004a311c9b881ad15a230b454e844129c246ac1728ccf2396417c29b8ef6804b007400d8967000a338c4b88cdd19ae1f7c4ba8c5f0086322449c86c9087a23bc01280fb1fbe333c5678ad126a220a450c8f6317a64a643b583bf17e64f74083ce731821040e00d86c90cfa093c386860c81f7006c3648188813b48345fd407380361b246c294d10c19007600e8a4c805f2b3c967402580361b247a990030d0a0efc522401d80361b24236401b8086006c49c8025003a00f411e8855125e0274180401d804a006c49c801d10ba525407d401d804a006c49c801d0d9e01cc442401d804a006c39b86dd0dbe3e5c00e802f100a0fe442286710fa103ee00d8939021e009600d89390086009436c892f12660b9c1ba835521be3dcc11a842b0951009600d89390086009407d803d1a82040c08386df16f23b0c77e4107801a0044007922305e62b145474103927248249d588611dfa3d7c6aa40fb804a006c49c86cf12a6182405880891ee603ea039c01b0dba1b7c5954025803624e402180730162009401e8d411efe0bcc0068011001e488c00c8961298e16e2012c07302063d5401294f08207006c49c80b109523dcc044801c81631b7c7cc408990a652ba039c8a90c1100be36f86dd00363cc490c40258dbe1b7400d92211e6236cc006800f2446256c00c884b135500766d993e72445006e00d88ab00360074021803d005e2154497896f1fda3b0c01282350112026c92c8efb00e619f430780b111d61d52039c043003608d4044801d007a00bc7f68855125e25bc0128ec30136496403987950eaa02c433e40c79fee30da058cae52a0a2cdc3e9409b855e153480e89f1141501ce021801b003a00f40178855125e08d47f682a300e613bc46f8752805f006c455802e80e7010c11a803d1a8225bc2f0402f8086006c01e801d00e602c41ba809b03ce0094021801b007a007403980b10136212c698882923362de411a802f0086006c01e801d00e602c404d884b004a34c48cd8829023a0dd44998b79046a03941b593cf0206103409a824f0d063614306853701b603ac30b88eb1f521d5c511821306660d4c5ea8bc117963dec5e840b18036010c01e80c70f2a08d4012807316f200740588933088624bc425819f08162e7c748824f0a5e4ce402388af1bb21d0474740c780e600740588933033e031c342867c818f010c00d803d003a02c4497884b004a34c40398933088620a411a80e520ca031c5bc92c9033e1d1c34185370b1e0f04078cd3110521d0484e88fb193902c607889290162009400d896b00e62de40218235007a00747428e91031a041c342867d026a0464a1684cf0d12374a0c6c083031a40147b08d78831b1e5426f89af2671041e00d896b003a010c0128e911d0a03c40588d3100e62de40418235007a041c8028d79026a065496488af11c623847fa812d1f76375472081ad14da36b2083c8290f2a25ac26f84950a5614dc3318fa9146e4b2472a8fbb0cb62b4454e8f2506be3aac5e78d611795040e9e78107023102c60788929003625ac0398b79010600940218235007a022400e8e85031a02c4342867d231a040c0c8c49309dd02c60218025003a3a1441490651a62006c0398b79010608d401e808901ca4f3c0c881031af21a0c33e85370a863ea435b89db02f606a406d80e9016222bc77040b19f522aac69881b70eae22bc11380b108dd06de698875d0f2e3f648474103903e06740a581411b86208c200807b092a2aa40348103035f1e5c4d74191803601cc5bc88290086009411a8d3101ca4f3c01e801d0ea2093c909819d06860e0c1c08b9d016210120c6c0f11052009400d896b1a6201cc5bc8043046a00740c6802f8d0a513433e918d026a14dc08c802f020e4f3a0c6c043003625ac0128d3101e220a408e906500e62de40c28235007a1d1c00e80e5018e4f3c72a8107026a1a0c29b8fa914fe508c4688b47213a32646498c67193a1dd4504411d90c630aa083cd31023a34c40c681ad05663362072cc8b190e320406880e518c903c600d8073003a026e49b84430106010c01e8fe71ff501ce021801b046a00f4044807301e225bc494809b097626aa078c01b008608d401e8089003a37c4070c011001e03c204dc0730036010c01e80891252026c3ca89b08137010c00d8235011201cc4b78445125225ac012803d003a3a14163809b0d0a19e40838e450c4d026e012801b12d634c44b78043046a03846458c8719020344632809b01cb1dd44d040e18086006c01e8089004a007474282c712d63a448328d31046a01cc4b784451252102c06380e11dca041c07885a900fe14fc33a86b702fe22bc055833b01ca1d6452387971c5e101451b920d11220be2078c00d1af203c477b4107903e010c11a867d0cf203c403f853f028a01a408388af0802040a083c043046a00f43cb829482070c6414b40f1801a2aa42a940e18086006c11a802512d64194063803d0112007474282c71a6201cc4b784451252102c277824f0b3a0a8445780f107060e040708bcb080a324c6ff8c0881e304d4012801b008608d401e801d279a01349ef858f042a1012070d0651a620e0c1c087ff11221012063cc45187e31247bd8c34813741946988afd1716)) (q (ReplayFast.packedGroup 6 0x95e27783eb010a095a14ad131161e47da148cc3312823122144d085185d0a1e8308ce68503328c65687e5194d098e63b84a7198d096e2e694fe84af21341284253991e092e4688c20847b2c8472342378da21924307422b91923242114d2371cf60eda10ec8cb1841081e1e0910f122d07fe5dd8c19170a305a0fac00914da323427b8043043a07d465e85e30d12080a0fac20709ee0c6c0ff81f518c6334c389878f14ae3c0a103c4f7008633245468ce1040e1cac3f78202843b13dc54682291152081c10e8ce6845332343198bd70c5632f40ff81f518c6334c3c78a56843b323430b84f7008633246708aaf0fde334c87f8bf70f2e08560788cae83ff07fc1ea82039152339a0ffc4f7191a33242288a8d03fe48bc5fb81f11c7e35b20ffca1929d107d63a381ef807a32ba0f4c0b90c66179a0f3c1f10eee1fbc91441d3a21631ac3198bc8839f43841a0833f0da21b3404941bd8c7a154a0dbc1a5031906b62f38c8c832b37ec578842f1aad064e4638ca4831b1b9400d86e88313006c58f418389c617042974157800a32aa087ce9f1959041e6648c8d0086453c74540fd8b36169c39040fb86260b5416c83b4817f039c05f40f181c223cc49c8c8d007a033c4558c4b1152163c66489af19ce30c41e580f1130a2604631913119c20d241eb8b2f0fde11dc5678ac915aa06b405680b9016602ec5468a19145626a45eb8193211a245c0f582c503564c6c6fb8c7881e300f44d78fbd01c223cc01e80cf189622a42c788ab199226bc61880f1010e338467383cb191a24e465e8689142e2b3c50c842317ae294c07d80fd01d61ebc2728fc681fb44a430881d518f103ee454803d0dae34647e340f199ce0f2c6468939197a1a2450b8acf1432108c5eb8ad51352318c4c783491d46245c5b89501015a06ac70f812d01d6057a070c39707260e340708381072632bc0678c63071a30546188c8d072e2f5c62583c11ce6234464f8a1d134e00f405c86c5238231e431985e71156010a070c8a91fb502c600d8c3a813b305c11d8bf88137006c58f8073915a00f2021cc8d1e96332200ec1711911006e021801b0d92007401e896d25a222a476180251a8224bc04d8073295a06dc4ab824a80e7010c00d86c9003a00f476182291bb2006c00e809d013601cc11489572591026e04e801d00361b244b68043007a3504012823528ea026c05880e0813b007400d86c912da010c01e8d41004a51d411a8b7901c1026e00e88ab0036010c00e82350d9200f4a3a88a925a225b4012925900e6026c4978ec30e8e08a43418537115e4834078409b803a22ac021801d046a006c364896d125e00f4761882928ea310c62287df18661a0c29b88fb115e0f5404e40738036007445482291ba9007600d86c9003a01cc42d854d020e24bc0ab8a4d003a00140398107188e006c42d852119c61b24042892f127225d462f810f15aa26a449b8083088a25c466e840b013609645f990bf253d01ce002807300361b2400e8abb125e24cc42e8db3088650ba039c01b003a1b2407e80fb00e6293207ec0fd14f105a61a98bd281fb03f400d896702d225d400e86c91fda496477d860915ee378207ec005185a29e4002801b12ce05a4623897518be338c4b88cdd003a24e4021840d10ba060c51b838b17e61b2449b808101260f1464480fd091233a43ae8799198a05c43ed915482d3001400e93131f59056e4049037113d055e00d86c90709043e9b887db2045041e2a6885b00361b246b48fb70d064ff4a3d410380224722039c01b0d92040c07d807301ea0d52081c85d29c103ee7f68441055d01ce00d86c91bc23614323870d19f613c200ec073003a001407d8f7319b903ee00e80731a82020c00d86c910da03ec7e8892f07864c042d085a5031a065207dc01d00e635045264073803a001466b801b127225c44ba896719ba317c67187df020e01cc07d8c4709764dc4667818915a21c3454e94cf28b501ce0838103003625d400e80830d9211c40a7807314f1041e526800519ae006c4b38ce312e233743ef804312ea317c49c801d0b0632245d58b630d921bb442f89370816182421d8c47078a4dc45678ac915aa2a3451589a9021e2fcc17b845b08be0d9c1d483a704ea041a087c85f02d209640e74107830e056c8c4401d800a007400d86c91b66041c08783751fa1043e002801d1b66041c0588608820f00740028db319ae006c364893912e225d44b38cdd18be338c3ef810702060dd409a8ebb033a052c0a68d85188e07b40d688231859041e5268005003625d462f896719c6335c4b88cdd0fbe010c49c810f188e4dc456a89a915a22a747b18acf14320f14644801d1b6606145d58b190d921bb430494e71052041c5f982f71f8221ec0ab91c7220e39cc5c88463037a27b43e085591a51055e0029394820f110c1138203020a041c5e9410f800a335c00d896719c625c466e87df127200746d986c9029a10fc0878ad1153a24dc41481570f85073e662931b18e906fe5de842317f5038600d86c901c106de00d86c929a602c42dc418380361b240c141959b0a192c2bc418d887624ca0c4c01b0d924bb420840fb80361b2407d407389da486c21d8072823b0044006800f1569043e80183bf051103ee21d93d50b421694381945a803b006c364801d004a29349278fd0804b) (q (ReplayFast.packedGroup 6 0x466c2f0c5a709e9177e17b886d17fe1e0c83345dd92de241a27cc00509f230445fd8c05123622b406745d997fe4c6c600417ba6a601940bd8f2e8bab24cc21a800e8b9707344c384848b9302242d245c197de1f945f545178afe4a4428b418d831a24c20c5c3090315169671892670b4916e66b68c348b6b07342d8c65f0e45085e10b8bc286030c043a945ad92fe24622d2c6d3001d166e00d8ca28b23233c6104589919e32922c3c03d1959160e15a83128a171e1c0c48caa8a13142c28445798da615e20c6c5a7031915e636a800e8aeb168c0d2800e8ae715941c080088acb089c3c989268ac3211c424800e8abf06640cb8344893f266424f8d288ab7369c6554559994224fc65745578fa616843eb455190ae409a2a5c7d30fb215cc2a8453d925e24c47d081a7001d0c9e1ea83268a6310dc98e4527915e3052291c083010a112a290c8ad1919147e3268fbc820f33846648cdb0fba041a194cca90652328a226c3bb076a067c226443d9be6147c21f843d001d147e6f9893327561b8c007403392c216dc0194517876e412c0ba80688a230f941da42299fea08a2287c28d077512bea3788031b1614643e887d3001e12bca7c8d3f1e4605fc7944467930e5282219c4350866003a0fdc4671b3500460fd80112839141e27585018c1a1b3427ac61106a61832279c1970e3513c65eb882d179d1386224861d09c2185c30686c502ad112622493e089df0af410544e787c21eba270c61d09ca028e0518bd3191218cc63a44bd8ae6487425e44dd994632a41948c6889b7215c42c800e89a310a4007444f89a2113c23e8305049a13563aa858910d1113e0cc844f1a211346242847f049a4a9c3aa44cf8c2a183c272866e80ff20b466e407d8f260c44133407b80f601fc03e800e898f23f465644bd8f961d4a25dc8fd19cd12d602187848967210c0328807114215b458d44a9900e173444e44a5a75210a42404495844e1e4c5ca448983e20d2c78d8d8925f911c61ca846f8ca223ca236c65101da1844872860e88d7176c47a8cbd06aa0f2c3c28a7314da287c5678a17120a24e44da8eb303de327c1e5831b07d62f5c951879b035e30c21f5c78f0fb64bfc4559061108643ec3e8889d09260faa234c84f109a003a231c71f0e3a173c335445f9cde18521b5c36b19cd1156698903a853b36ec2a686d70cf205d442b901d16920a7440893ee888b138c8384411993e0f6e00d8c8e87af2f145f28c6718f600ac64943d38eba37ec00d83b919510f0e00d8ca88773328c3bb8be68767006c655439d92ea482218ac6e10dc61394064800e855b0ab418a439b8882110c29e800e808f011c87080ed1e16066c73f439184b200e41138af11aae068c1a0438d8dc62be21c5c3911b950e1600786d31c850cb64c288f285a7110c00742ab98a6470c5f34217894e2f020eccc7d223e323a08ed0930ae9040e614931b1849025e66980798036329201dc96f1c5a392c9268216806706e431c86fe80230ab4134400fa06a0036007800d002200649f48a4300360e6a00cc00f001a00440ec8019007601e41c68b27070a19343288649293a41b4911803323ae0b4c15580970f2e29848ac832d023a161c08142d3801e0044006838d07160e72155c00f002200341c6839c80670e143249223001e003400881d900323a9c03c803312c225242dc815f06fa00d621883428067003c008800d2a320e14328906d001e0044006838d164e3a9c03c8d7322c602e4324922303b20064326949d0b6e00d451a8a3106fa0e042dc915903720bdc01f87831c7a277c4ee8f6314aa28e45408ed12646141c5a291b50dfa159415582d307a600ca1c2c01107090e963d48da083b3085c006800f002207641c6907e873723240af438d8c862c520ecc00f0022003401d839d0f1e0762181c65d0735085e00d8f9a806b40d445680348207232c0af4035a06a185c0078011001a00d4593838d27d2187c8368103115e26fa081c00f001a004401a803b0c2e40d4593838d27d21864911861b293a0e6c00c861f20da040c1a3839507060e3c1cb85b923ae458c8ac82f706061e843ca8a610e8607c410b824313fe37746f185de860740d40078011001a2c9c1c693e90c3e41b41c18397006a00ec30b861b293a2994181839d807a3e6a1cdc7a7247d0e360088617070b00340078b148207185c0078011001a00ec01a875d070a1d0c1c68db30ec21db43b38102871b0e34a4e8617001e0044006803b006a1d7445588ad14c90e361c287430ec622ac4ec438b801e00446954385801a01e4007801100761d743ab410382062764a4e85310a6612fc2e78b270c5a488a1bbc063050a4c2a1bac80f1e3d0dae00d8cac86bf191c6eb4355991a1a2467342c5a9be0b1412840e781d6039c2eb803686a7182c0d287ae869f193419bc4e50f2a18341f087af034a1842199cc790bb61bb44e380cf18d10cb6253877d0c5e16dc6ef931a865331f46508a2119590c664ab933f21210c0e85b8301a52e1d5a17cd129227e03ac194403995e213ac113878d0b1209648e58039104646fc69242f3930a19747eb42ef803630846298ca9194e211499542e99726006c5d942c7a4521bd2162c5d100ce0c4a157cc630036314a153c2870547006c14042538036094a14dc48f25410a6600d8ca0852f0eec1da819f2629) (ReplayFast.packedGroup 6 0x499c02685a525c5113e331840f8f2a23ca199c3d515b10c361e1823e8617381418f423f800a337467088c71192232c6668c99185608fc16dc3830ca2438467e82db03db40f40f642db8ca233f427690e1034e320a150c1b5085e1d5c273833b1a3d08fe0028cdd115e0b6c0028cdd19c208fc60782a1190e232c61588c7199a06bc7a842db800a22ac66e42a1800a22b466e41ed83da182c4114293834e344211fc3c3047e3382136c3d51f4a38045ac423f800a337446388c9199a0d3c64c40cf84da033c3cb823e84db32a412ec8ab007a093c0b7829d0142003a067c31b190e1bb45e880b91152337c759943d04ba012c654803d019e1da4a0b8acf1d5e28641a68b13185609ae0f2921084bb03dc11fc03d1951083e234875883ff48d4107806726b107e63138bbb17f20d7460c416f915a030e01e879703fe05bc6fd801b019e00f43cb80c3072e078c11f800f04ba07e400d8e1f1f7909763cb83970cc22ce4363863d160219e415089fb0e2204b211fc01b04ba030a0ffc0c3007a006c0ff8469047e09767de824f8ca203ac962423f872e03a49e641ff807a06bc0f180c3072e00f43cb801b019e07e4330801b1f7a1b142838de110d640120fcc01b1152263c2378fbc83c7030c01e87970036295c16d865108e203c404381af127219c407bc5ed1bdd030e01e87971152006c45780f701860e4c4c1831116e204640df82f31ffe3d6c33e86791fba38dc241819f001d06fe04387130ccd046601e8b71035e0c444c18393010e1e5c324864d1c3e3d6c025800f29be0e9436d8751238a19f2061c0f7007a0b6c0ff81192336030c36d8468823300f445782db035e03dc3cb81bf060e07e40df804b0232097407b83070036033c186829303fe078a0dfc04b03fe22bc01e82db035e03dc3cb826d037e005c11f85d70db6093600d80cf11d2401430741bf807a06fc32486c51bc20ccc77641bf868e006c0678295115206fc7ed41ff807a22bc16d81af01ee1e5c110822503f1046601e88af05b606bc07b8797060e0464135822103f300f400d80cf115207e470f81ed00f6003c6d484f50ea6251c06d82a10c2e19244148537096e1e8ca3894a5159e2b444ee8a9d1ac24a2a08cc0f7061a006c067803d115e0b6c0d787971152083c126823f1aca47742eb888d0db623cc2c78649049e12dc7ed9471294a04d456a81191352232c0ff40f7807a006c07b82b2859723245e2414b894e18cc74640f78596052c07b88af007a0c2c32486c51bc20cce4358f26861722a4698803d0036033c33b8fdb0f4651c41a794a5159e2b445468f63018a0ccc2db877510ea33448a184f11ede445a165c0f7002622bc01e87970036033c1c9830b081e0b6c165844f04de2bb4025800f0db6466a227c393002622bc01e879726ee083c03180d921d234440e8847a881f0e4c3cb898505e6012c0d7840f04dd0b2e0a580f7007a1b5c276919b10d64d94165430b860a03dc01e8797003606bc0fc8fbc8597006c454860483f3004c0fc800f27e60f8416541f98db607e2165c63d212907e600a80830595052e07b8015002622bc01e87970036033c45489391d6623541c982f3035e23cc0258649081e09bc0a583e11b7e38e20a5c30b1b4e0bcc00a879703f219f431e814b13ad103e9bb844e83f30c2c67b40f7803600f407b82db002e1e5c0f6866d1ba21d5c11381f885b7006c01e82b3835e3ef207bc03d0f2e006c03d823f044235943aa886905b62cf404080f70566139424542b39152006c759803d0f2e08fc110875510d20b6c41488af019e3f1c025899104da09a44d783470726079420782b30cee1e8c33f894281ef00f403d82210f2e1a1c3248d7d1bc2012c07b838104d91a1e01e807b0036122e07c848a8cff20b44e39363263636245914677a55e3174670943b188916fe242847d033216fa338c8cb0ce230a2339c01b1f7919c66128c1d1856308c98b8c1a8c13232c3048c248cdb13ac3a94025926637c4012843f887e003a0e3c78305ee1f740e391e28cd707c431592688763232c60d8c2b076230ba334cce119ce31e4664862b1ef5079e59781e7159d199661b8bbd186a2f740158c3e842f442c87885e3042e2f2a32dc083038a1b449a9465983324d4a322ca37233119063208bbf1eda2ee2320c64106c20d745ef464197fa0d9c5ec46358dc22d92019ccdf18c22f5465d803318ed0b066308bd5185e304c65d8c8b05823122316c85b10ba003a314c13f07790ace20793cf0c52337c66c82b3197518a641e945c8aab2f1c6528c7d18d23014610855517cd176660785d918110cce1998c648c4f1ecc89e8bfc8c4300f463e461f844235f20fcc1f910d2020c764440f989e300484d8c3707824f1420741f983f21bca053cc61189e315425b80a68bf317e463142df85be46140c8871683d32edc25381e88c3b1abc1fb434386122a5a08ac115068518265fc8bdb183a2eec0158c1a8be317c461046018b1230822fdcc01189e31fc5f18c37178642646f28b8487af23241eb8c028bf323246284045a572011404482d28bef0e0c7de45f5977e2ff40158c4e8be7314c2098c3a815702ac03d41bf919630646118c17129a4442022c0450af24e42077cc17037e30da01bc0ef006d17c663e8c0519462f1c634848917cd17be17282d7113d17b6326879509ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c07946df86fe2ada273c6110c1a03ac27345778aee1742073c4eb09da039a2cbc597196117063f687e5150d165e3f28cb486d30da434a446d8cbe44aa1b6cc970fca324a1b4c8af08da17041b4836d1a621f6c369834b06c60a2481989830dbe1e3c7d58469113a44d43a98597001d1b7e23685c10da60d8c81986a3915a1a8a36ecc850fca320236acc710fca31b2236c36906da34c46638bf50daa304c9d7834b06c60a2481992ff1306013463b88ad0efa322c1318d6d1522269c36e8f1322660b6c2c6846c8dbb322c1a38c9d0c36178c2f380ad24f2043c464801b19cd1b564578695800a40ca216c42d085e003a1b4c36917ea1a5463043698b821b5462b836906b64e5236ac5c10fca316c34ac36906b61a52351c03d05010db6351867706da1702369d46b18111a8e5fa8bd506db0d841b686958b1e40ca33bcbcf0fca2f2a332c987279611fc23e81cb061e01a22f0c7910b8a227200ac9731096241a009c015033a004a00ad44f033a0052148c63f0521174e67c833c865b192c196449f908610ce5ca815b166d0cce49786d308650cb61bd85a484d737bc27285e11a31097e2728694837f173c4c3823d08d226c20bdc2271d360de467c40b18dc21b7c0588795037e09aa058c8ab0162312c61a8089188a22b461b817b187e129c3ba88a91d8e3122077c37d065902264558089115e2fea044c25f0dc202245de80ef093e30fc61988a9189205ec19986dd17b909ae07b8c3881df1b8460b82db0ced022612f8c3301de22a462486e10f1e05ec2e988af13022fec479826b182e02241c08c4b21da1e94255426b915a30dc12f8c33115e2fec05c88a9189205ec24f8f1884bf03bc370878f115a30dc0bd88af1306021c5fd88f311562f74876839506fa30fc5de8c171a9a122450e8c35134e0d3c91c8c3881df03bc326825e81df03bc328825f987223440df40ef915231244568c3702f61b845de804b0d4622bc3248bfb187248e45398a1f115619943898c33286e097c13580ee8d472ef461a88a9189230f436a893f0d451b562e98c330dca2b3c4568c370dc21e3c4578bfb0172260c61e88a9189250343ed86d514de34ec4558c3f267a310c42192cb25fa2f7236ac8ad186e05ec36a46e5915a30dc4578bfb017205ec53686d59eba22ac61f45d3987a22a462488ad186e22bc7b78bfa8b73124447e417b82f622b461b40f9834603e2282c1dd041105ee2ed817b0dda22a4a26417b915e30f42ed86850dc22fec282878f0f121e5c3ca8c45187e2f74026817b0cca1b54237c661130a41640e6839508de04c439185b9034a1664375417b8dc214143ca8789187e1e3c6228797187a1a1432486e5130a30ec362886b0e3205ec2e9856d22f11b965ee8bfb0dab30cc0f386e48a0b30f434286e10dd21b5461c8649146622a42838c4b18761b146f0886b0de6415c37080f301ea08b42eb89af0eaa23b441483f10a091bce3628649130a514438e46e98dc2197461d801b18964af4373c4e5280d19de0df8c38870b0e1433b46e591523122370cc3b1882006c96046df91961a8a36ec005188e1c9461d801b02de312c24a90568db307341bd84828ce3186c735440f844e0d12148c4ed0c1905b61168036811305b460b80890af224cc148892e837f02c40df42918886214452d41bf915a163c455816d182e06fc3428c3b007a06bc14886dd18660df44c285b90cca197420745b9930a22b401e866120b2113c0e686c7009a04cc39191091d610a4660b88ad187600f40d7868502da26043c782910706198447942918f1e26042c788ad1156012433283030cba173c91d84e30e3208f40cd8a5a837f312c2ff88ad186e22a4624858f115622bc0b68c1705222ef491c8a6d159e12ac3388c3306fa017c0df8664852322a46248c4b115a30dc4558c3f0b1e22bc0b68c170706198436c8c3305223d945678a8d0dba260491788f321da1d743d385b88dbb22a462488ab187e163c62292c103ce31040d78bdc8db3312c61f89850db23114960893d232231042278c348db3295c3ae8c3f25fe48bc61a90ed094e3e1a338cc4b188a3b7449e88fc82db305c0b68005188e22b461b88ab187e163c61e86d5187202c462586cf118e2ef46208671035e29cc4bc8bdc8dab232435146cf915a0e0c16d865101da434401e861121c2168c0d386e68d931b0c9a546bb894e491a023c37f0c9e011a352c579126505b662488a902d9127e619849f0d4702c4625449f88a20a44454923083d71cb439581eb093d1a5632385008d1b192c870451b92c2146a0b2c96102c9132e3dd88fa8693256493842078692081a14dc01705350c9e4548e2684bf0d7419340f1803603c20a9c1490995050e00d825e80f7050c03d413d827a01ea0a4c14900f503ce079807a8183030403d414f829e01ea00ac01502a5004e009815281f3004c07c4687995232b449e8cae83a7442c0e98c7e886b28b4645400d92de38b4497893310b610d4006467f9f923b5a1c2ce7708860e1233bc96d126624c442e857886ab0d5465e46718d1243c2313cc4b191a2f5c5fb8c1506c23b6a302c58f182105160a2807a8bdb191c71041cf81da0e540e745a581da073a245c39512de10c419e893312623eac2d38df486670d4419943c38786338223dcd9521fd11be330839514ae07343ca87972412) (ReplayFast.packedGroup 6 0x6c37a8789097233643cb809718e234c43ae86ed0e5a22b44a1472d99aa1c6c5108c8511fa2b3c5468bef11763c2460647158e2a329a38dc955127a32d40128cda8e2b32b404b8c690e2a1bd43c4830d004a32846518a210e2f22b463e4715a1aa32ba388cbe70e07314c38185751946071c6024703998e31dc0e38c128cff19fc7a946f5875e1bd4387801b0e051c3e7a78cd28e07329437cc82b194d1bd61d783c2812f1e541d783c30f2a0ebc04b82a7854e336a04bc795075e20ac04b41078eba33847a78cd30f2e1e243ca804d0dea22b4457858f11ca0c647818f1323fe02b408346f599c23d3c66987890f2a22b47e346f1803633847a78cd30f2a1d744568057803605bc5fb88a9046a010c05888af00ad1ba61e584228dc322ac7e346dd959e29b42f28c7c8d7b10b4a45800e818f19243218e9f115e193432885fb046a02c47f086bd018e31fc5e48be9180e22ac1b083cb1e2a1fd2303c7970142210c70f82a31a5e003a2fdc8f51d3e0d5430381af0bf51af647a83550bf7232c4d640c78c92190c74f86070c9a19440d788af11ea0d547f088ab0d122f8c5e18c0106c223d4087823501620f2c49f86070fea031c959877d0bf61e3c16389830fb61b74351c49f0cb3210c3e945f9905a4b1a2cdc43106f6073436c847f056e4f4c19e458d84f63fa2157c6bd055d09ee47a88d5004a1ce2000c0bd000209ea2bdc31b123617e44658c19035e2f7c16d834f115a1b82296c8ad0469128e40690c5114104be097817724a90c666738c6319920c6467043db8b2e0e164658e8280af339c6648c31182a015c670431983ce2fda03ccb75004b22ac012859b07b625b42c6884b10c2217c3518579001e020c32c40259466006c647859b004a15e4430807881fb0efc1e583b5016100962cd802512da0f6c7eb801b115a22a449992671ca20b9c00785c301fa1c647bc81cb00921ad42bd852c804b0c64012858c8633163c45488ad0b361bd41738a3307b625b405883850b1a1d1c425885f0f2a34c400788f308860d1c6ec8741213a314460f8c7b193a128c18c80b90dd10e16519896d070a51d437846f592da24ca379c2e725c10c665f28c9905ee0c62375c7ef1aa11ba67f98bc48b37006c2cd8ca50dd2006c2c846e992da1b4e49794af0af1166e2cd86d28dc317d462646d392da006c49785791efe30822cdc59b12da006c498892f21d61e5c5f3459b804a02c4a3a859b12da1b8446886e90b1e22a4519892f1ebe1b4a374c34b0b1d1b864b689308da7327464c93bb192d037e4ab80df259d0f6e36986e112da0f6c22084430af237c400743db8daa0f6a03cc8cd00f11b861ed801b0d463e5236ac01b04951a8e4b686a28da7006c65288cd07b51a965e380b918f91a8e9d586a487b719241ed402592da009440a85788d2b165c058891b00ea428485587ef04762324567928d17c916763cb8dfa8b2f246c11f443f90a210fc499457598da2f84626899717fd0e063688de886db4c9448042c580ca17342bd9226850f0bcc389408991ea1c0c14388c701110a9e00d8ca68513261c18881d78b9e26f2044c0890e210066a618635249a0062044c8f501120a2438186f4811323d404487148287168c2ce867881130224153903f11ea050c69983450aea1b820a1c2a7011203d41a2874f044e0cfc04084ed06da075c27b903f07020df411b88e3058902260a182a7036a23d42768695001e110c21c836d03ae13dc81f86a3044e1b4c2cb82c501122632369c0f50dd51a8e1b687548d2b0db41178755028740fc47a8574811322bc04481430da519de36686d1001d1456772866d01e61452153d03f06da23d4153937d20650a9e47a88bf054d15d63c7869486db23d481f884b050e0db445f903286db40fc234857506da03d416d88af0cee1b4c11b8597028602c421c833f068a0df43a890c30c223dbc32186dc8aeb23d4351903e8a2b1d64117845e83af40fc0eb884d088a1b520ebc6d50a2a0db481f879111ea075c26f86e883af1b540eb88f5207e15d434a89810706113a2bac575207e1e442cb8381115e0e0c369833f0286344421c80b0870323d434a41d78daa23d40eb86950b2e22bc36988ad028602c447a86f283af0e04024903f0fb623d42e786f9000a40cc712865d130222b400792490336075c26446f9a07e0e0402488f50d2a173c32e8981115a1c6a2bac51511ea0e0481f87910fb61be427184df0e1e01244e0800520661c5c712865d0b9e260445685750e37492472487188e2f23d40db8d7905011c3e07485d721ad1be628a836d11ea40fc3c886e98ea61a8e42586f88a2b40fc3c884e51dc6145407a86e88a2b23d427286110c9a1a521c0c8f50fb640fc1b483810d290da6113938f0f223f0c9e681a3001e11a416c8c0b01921454450417f82fe1ada151c6db0dae003a0a1d03f11ea050c3c786a2828723d4151870f0286430c38b867711ea0da41e58287127e22b436e80a98d1202a238bd03f130623d4238871586da1c0c37c414391ea0a0447a801b050e2324465836d051222b40a14711997e1f94665414388a21bb436e81431ede0b6c33b470f91ea05bc140470391ea0a8a37cc8c9050d1bd646582868dcb261c23493430dc91bce11a82808dd723d411b86948dd311a433680f28dcb11a40078309113d1b8627584ed01ea)) (q (ReplayFast.packedGroup 6 0x9ee4568c63018a22a46738355115e30541ea827b159e240213dc09d182906fe29088ab0bb603144548ce7037e09ec49c84b711ae11c43c781ee84f7176c06288a906aa339c63c8caf046a22bc0588c15142e07d60fa8ace840702c40e7c3cb1d5d06fe45681be818b22b45fb80c519c226040e781ef0b1e22ac664878f11e60d1c14b88af191a22a46738c791e06295c9448c62839f0a5c33081bf915e06b64558f02820f1f6c48240c5818a080c14b88af020e22b43928f02820f2fdc436810704f606b44578c1503e219243f7829718f21e0c02688ad072a073c64692791862447405689a4835b21b4083827b0fde1c9414b8c7917ee1e0c02681bf115a0e54021918324f202b445781ad08f630520dfc2970e4a22bc4568f02820f21b439288f5052e31e43f781bf115a041c6468c9f23221a14657803d052e0134457858f1e0611bc18c4107816222bc2c78107159e08ea153c0eb046d0a6e0e284a4852f025c45581bb0cba1e544548527038e03bc18c41c7869e3ef20dfc52d195d06ee3ca865d00f2173c97f88ab1abe01240df84df0a6a4d3482d418194ae0e540e6848308fe0d6415b8069030205f439192790a5201320b6ccad18a62f9c3f78d0082c70ed414b844d05c61d52097c3b5087210dc00741238cba14d4299848f025d01e63d389810b9e01e409180670afa53fa091c079115a058c32e87a7130223cc2e7816d24761c6409181c30392424c181800f091e389440b84c882db01e432e87a7130223cc0b18383004a22ac9a6829b16e901e645681630cba1e9c4c088f30b9e22a479a924902461c8c39085a3115605b403c823d04a2003c42186cb0d6a018c92594fe80f31e9c4c0865d11e6058c1c1807882db019c2bf94fe82c7173c4c087a70cba01241818535091e0b14097c8ab115a132208ec65d0f5a0852083ccaf0c92305401e86e7013903164558cc8812f01cc65740338c660e3a017c02f020e00cc0128c9f11a200cc01284b9020e025c61880c506fa295c4568985115e23cc455865d02f63c0a062c033020e047425c858f004a30c447a81af038d027663c88ab03e900ce01781070822027425c8033035e04ba04ec09709720314019801b04960e6c8c54033823a058c04e803282c723d44558d30813b025c08383c3097200bc062811d054e20a418a809d19b60ebc62d409d92aa23d44148831105e22b404e8b6b1766318c1aa84bb191a18945678ad3265a29b453b8a85092e1794157823506921afc4dc89ef02da16ac37f8163037603fc457862682db0df499c89c509be10b4a45833d067e05b4007434986fa1bdc2d59339138a133421690b10c05027600d809c862b00bc33982a70972041c04b82af90520276657809d18a50a9e15386d5025d0a9e228811d11ea041c153801b08190a9e0838caf018a12e404b882900ae44d44d888e3088645bc49b4225915232b208ec107023904be0178fbc823b22a41b540c5805e047400d8c8f023a1b5445484b9005e031445681af20ca047400d83c31dfa043c0978cbb196a31fc99688ab02a104be087812f18b631446268c61055e2372097cc69194e043c5f382f70f0632b43ef867e823b22b408380e191521b82062c8ad0972041c04b8829115222ac7e3809d92de015e49890eb125d00ce14c8c6e805f22b425c802f00660e541be834f11560e4c71d8389020e015c2f84033805e12e404b88291bde00cc4c2864911e500ce04b84b9115a00bc45488ab105219b40838fc712de23cc3a98dbf1ca100be45584b9115a0f0c0838829233a22a42c7803319b6318c63c8ce703ea00ba019c033012e027425c88af10521d4c276919d0eaa22b400d8025014a1b8c1c683531a66089402685f1025e04c2052c75309da183c49b81a31a21027625c8829233a025c3a988ad0cda041c3248dbf115223844978fc6806722ac45780e1004a22a400d88ad021e3bf404e82a709720f0c4148d31087a029408e85d90066031410b831480673bf46c68a6d14fe2b3c47e8032862b074c6458bc3189e274c0dc8348823b0c548cd40a5813a22a4070801b004a3bf445688af1a6210f415384b90786025c414804907320f4c052871109ca193408e919a887b043c69d8ad1098d0386456810711520384206c8ab0632163a1c7c0b925010276454838f072e041c04e8c15038f22ac18c409d905212e48ce8397071e0a9c1e1801b004a3bf404e8c6118aa31345ef87df0f0622ac381409d804a20a425c919d072e0e3c15383c311a6027465d8c7718262fd40e39398813b00941c78397078602746038be903ce037e4558cb0813b0a9c1e187df004a3bf400d838f072e20a425c919d05b60d1c20680b1286e02745f387df05ee037c22d8f710bbd103625c88e308790276058840d17b6027460d82f715a21e0c24e42a7820e0a9a25cc3c3020e1c3c00d8ca50786041c387801b0df10f0e08383c2875f25bc9944107923608fc41693eb105a041c1d782db0a39041e45788ad19a220b448d84f11152336438d91430172329c11a80b1115634c40b7847706c22fba04bc8a90dea1e2438a801b012e041c3784097812e20b418640978dea1e2438a801b097234c404b87970eba336c3968cb5115a334439b8bcf27d6006c66d93510a391cde63884a70036336c5f7803f0c66232464b86c5206213347d1472d8e2a) (ReplayFast.packedGroup 6 0x487c5f98c75133a26ec1b0877d13a228346b6800086670b340a1823e859b0b346d88119028623d443687e304761fbc00282f5916e3312166cdb1079604640a188f510da1f8c48086852006081c4e58de3000a2c646728cab1912021c17a8cb913ee3d046c986c526a219f45e9813516260f2c1d493f7059a47d2165c97510aa057a06bc47d06b2035a155cb63163234320afc3331261050e00d8157023322b4039c07300e232bc03988ab139636c41e588f5004a043c4828a170fb6022449c8119108a24c42059175211904663b987ef195101ce45580711bc636c41e5801b00b601cc3cb88ad01e2323408c8c8d00b633241e58ce10fde08ec48288d7018e197433081af193e010c64a41198036016c0b780a10f2e04642b9884321f630c40a1842302be2f5c8c68d2f0cc6153c6df41e387c20a4a0dbc9311746216c0db40a7995225546504071915a36c405382cb00e2037c043c689127e285a038c0a700e2246c6d8841103c6260c6d8891b014e104404381e391ea50f47598a16810f0aac01e82cb1b6210441c78725014e01c447a83db127e10cc5f480870726078c188884321f63d6c44f88a50286144c7d344338e4a378c6c68ddd07962d840f891a3068e2f2447992ff0c2e31ac0a88ef10efa23dc39943db879623d41d0823b264e1f6c35142cb814e01c4155803d123636c41e588f5074249fc11d87db23e21c942089327190e210c4c1878f08661f4a053c0a723e2029c03882ab007a378c6d8831b0e4a1044643878f14ae0a1c157cbc3087a0d845f140a780e22614155803d1bc636c405382af08220e3c52b88f30c920b2c6f180a7130a0f2c1c788f30cba185c4558d8d063602e437491a307b626bc3898c2a87b744945f0438f8f1e0c32157c071055600f46f180a7115636c41e582af0f1e1e5c6618beb127a468c11d90a117964d441ed42af930a22ac1e58a5711e62f2c32e86e91626468c0258c2503ca48445f540a787960d1c1c98395064210f405c88ab179501c6155803d00e2246c6f18db11b1a0f2c47a831b0742029c62782af082231743c78981088623cc1a3832116c202e45ef838f177d110e32e86490cc2313462886bb177d0abe4558c56855701c4629891b1b620aac0c9891b055d10f61e583211ade0c6c5b090ef2565104649e9274855f378c6d888f5055e295c455878f194632a43439274855f31f41e58bc70dd2468c61081af17cd0aae47a810f0ab2285a038c9cb1b62354c20987db211a09c403882af0e4a02241558659115a1882155c4511bc636c41e585db24ae39cc155865900790aae6f182ab194248bc5e342af80e221b46d884ab1396104c70781611aa615ac4a09171040e378c1578d8113762a8c3fe87bb11560222157c07123e211446f18db10796495c157841111565392208d22f01bd0abe1ad88ab17d501c66d884ab1396104c70781611aa615ac846894122e2114448d82071bc60f2c18d82af003e027c4dd89b7136628344e789e5115a0c345978071063e0d6c1ae80bd24ae23242088be71e0a19048cb8be48823104445590a2882322ac5e5825d194501c625581610b2e4b3c8fa807102750abe190832506b600840ed830d13762cbc1574207840e2e2c00288ad175510364638ba087a7255449e83c3976600945cb43af918e2eca1cdc7932595081e6d8839b142e081c5d5893b05d1081e5c98db10736285c2ed8de3007a0ba4255893f127a2e0c5cb8ba7040e1e3c05c8a5716dd0e6e2ed8de30d122e5c5c98005175600f410380ad01722dbc8f786611bc636c418d838f16e62d8484c834706962e0c5bd92790e7e03ba1c7c797167248bc52b8939061a1fbca4b42078bb600f4037806d00d6014c046804f00a20f2c1908325071e2dbc4558a8703e22dcc3cb81af1672295c5bd8939040e2e0a1c7c5db007a0d843748b73035e2dea1c4c01b16950c562b485671209082e19788b904150466456801b023233841c48c3100b60c546648c8d007a08d43cb8c4b01e20e3c5eb839b1152339c1d78cbd1442147c63c43af991a016c1798649115e010c64f879b18290e6e1c7801b00b600f43cb80f1046a312c646811919c20e2418a8cc90d0a0a541cd869d0cba192467388d527850e6e6468cbd255e22bc9dc438f8036016c1c4825d1f79046600d83891862016c18a868511521ea467388ad191a22bc11a80f1182a312c08c86610cc6194425a804308d629b425b875e8233006c60a88a919ce08d462583cb00b61ea40788c8d17ae02e41a6820314e2046432484b6871322b400d805b06d706bc01e4349a90e378218cc3d1001d0c5600d88ab00110c0e3c3818885c751bc6c5800f0852404474942c58f260622157c9f303ed06fe0768345045e06fc007427ba916517c19f41bf8c960e020d6c7f91da64b9a062c03d0325016e4558bf7199222bc60a80c5197a016c63188a919ce22b41aa826c80b706b45fb8cc9115e3054062805b25fe22a44568ce119ce3acc1aa87770fde16e202dcbf7199222bc60a81f1018a32f45eb8361115222b4673805b191906b62c781bf063622b40d641bf837e03145fb88ad04f60b141718983055d0b8e6468cbd11520d544558668858b09ec0df88ad018a2fdc49c85b3055f22a44558ce7199238fc02184b514de34ec0f788af07d643fc60a427b818a09ec14bc8a9096d))) (q (q (ReplayFast.packedGroup 6 0x1d74047808b0122163c3c78795115222b40f88ba7170e2ebc5c587ef094e43fc5488a931bba279c5028aab0a06091443c84cd1c39045e07a83f081e32ecc1658b9681c31ca42f340d78f1202760028baa812f0e1c2e5405b850a0eea004c0090087010c02d88ad023a0272021c8ab00b6025c4568043191a02744548ce701c2338491788af01ae15cc5eb8c150e261924618834d18c6327c1ea924281c322bc60a88ad191a31e46738cc90fde03840a58bd681c3016c04b8797115a31e404e8b3914ae22bc49c8c63182a07d468d409d915a027402d8caf007a1e5c07840d780b61ea410a409d915a027432681ef00b606bc889409d9156035c3288c9f00b602741c980e11152260c1888ce706aa12d44668a6d19a62b3c1f580bd120a049472f40d79152012c04e8c8d1156339c63c8cbd00b6332405e8a2119c102f61c9898306221ea41d288af04de07740ff409d8a4e0a5c631809d159e22a467383551ec9027e32386e6800304640a18009000a035c08c82cd19ba36c40a1809f00ee08ec00088f51b2e2c7c23481171972021c64480bd17e6096424a9032822f04640a18d971e8236c41e5809f00ee24044e58c5f0826383c0b0823b0ad600041548021040e378c3768cab22b64d447398bd281af00046d881190286027c03b823b079624042b589cb18be104c15482070042383c0b0899d13d6378c0c280d717a60d74907813a81af00046d881190286035c65c80871912232c05e8c2d17e63d0436f8b1e81af020c08c814301ae3d046cb81bf163d035e6d883cb0232050c04f80771202272c62f84131c1e0584000823b03860204166908d03b6337447a83a11f62111c0d180d70e4a07c41c7903281af00046d8823b05520f2c480856b040e00844dd89f3028604646f181f706b60c847a08b1f015a192c1af8116813f0464166800519ba027c000814301ae07c46628f411b2e2c7c3c381078542457a06bc00102320b3466e81e50286035a04fc2cd028608fc0028db10232027c00081e5028632e40438c89017a035e5f9807d9b2e2c7c1bc822700f902f60f882f4813f000408c8de3079600145e9809f03e2468c1b48cc4813f046400280bd013e23d418d83a117e6035c4c3837902b9035e08c8d92817b001400081190179027e0008119013e001405eccab06060b1456f8cc4813f00142e389870002079408c8de3079623d418d83a117a6027c64480b923461ba41908bf3185a0d1c188826f04ce229c025822701ae0cec2f694f0813f04645e985c7130e00040f289cb1bc636c41e5809f185a3efc1a68135031e02f46628b6117e60c4471b88a70fb62414342867b1955027e0f2809f17e607c4662818f017b171c4c38107203e1d1418784c10d5a119c034409f930e0c441bc826f2042012c93b8caa8003050c08c8de3079623d418d83a1063e0c941a38333000224e403b89b5000a027c05e8bd3069a02e41b08c2d19122fcc188879f02ba407c81085c7020f206440b86ad08cd02f604f814302320f2c6f1831f064a02b41998001000a23d44da807712720d1c0e6827317e60c541a58c2d21e6062c074800f0512142c2e38db1017a0c3c083818f0ab64092083c5c725b616d42d38685020e2272144c5c70cae47fc18e804d0b4612fc3ce852a84e723d40a18119000226d403b81cd013e0f2c6f1831f066600146728939068e0c443cf838b017a10b46c9409f828604640028ce51b2604640a183cb1bc60c7c19280ad066600040028cc511ea26d403b8939068e36c46ee809f17e60d845e981cd03160c54074800f0b8e0a24139875d0d0a4d044828cd70fb615848fc855a862b04a4096865f00990a2608c81431bc60f2c47a8001136a01dc18f8333000a331404f8bf306c22f4c49c83470b8e02f4187855b04e7073438f818f8d8e32aa05ec1cd031e172a04fc14302320f2c6f1831f064a0ccc000800511ea26d437680771272007c1a38207139636c46ee831b07420c4404f8bd3017202d405e815d0b8e407c45287db01ae211c48287310816335c18a908d04e6456a0aec311085a120c06b81c50512003c0258c0a817b0b14655409f8232050c000807706660c4411c83310796378c18f8325000a114447a89b512720d1c4e58ddd01fe0f840e685cb06de102c2168a271c1e063c4e6815d013e1d743d580bd1ada31d20c7c5c7203e22948109291110500060028143023233946c981190796378c1928001031e0d945e980b906d322dc644418f828604646728b63040e0b346d883cb120208ec2b58de3064a007c000872502d6063c83b89b30fb60ccc18f83471396104c1ad908d1c1e231c5f98277013e333c06e879f132a0da41c8848721750d960a181190796378c0008333063e0d1c62f8f41163e1e1c70f842d21a1063e6f183cb1b6224040a18119139645c40c78689162600146728cab19722f4c20e8c2d26a23d020c7cde307960c944e58db104760a7c1d5809f22e2063c480816b063e0f6c1b289e887c30c444c386d887b7378c1e589cb1b6245c4205831f068e050c08c8ce5083a30b41ed8bd321a23d021edc3331b6208ec08c87ed19ae272c8b8814319ca10746168de307960c7c1b0838f97e6125458f40019b6208ec04487bb1bc60f2c192890102d615ac199801f063e050c08c8207139637740028f411b2e2c7c66284952586) (ReplayFast.packedGroup 6 0x22b45a1411990da04342288389131d0436012898112ee26145b58b5f16ce2cec08c810d1659046606c8b5701cb06bc072410d91562d4c0f388af166103c64658b6a81cb232c59a40d9918e033a06bc6cd0d19033e1c48b6a8143148c22582e705bd02761468285029204fc2a28068811702844be88050116210c3e8809d123215c4036901d15fe1a742e891f8814322a40c4806c8117210c045409d87ee01b435383f8811725f43c88805259604ea036c8a91955014e02881af1f7a004600883931152014445681af115e22ac02180a10f2e03dc029847114ae194449c898300d6139c12e84eb09da043c00780eb0382183c098812d0526033c056810f10521d54110825501823d5c57d83bf0562101c41093db12022b3c36e8a6d0bd205443158c6880a71e5c07b8011035e22b445788a91156014402180a10096014c27584ed001e029404586db013a035c03688290eaa0884a0786830cfa02ac2a3817e80db22a49ed806b11523acc45688ab0bf601b439e88cb049236d206bc051115622bc008879701ee012c052805309da02840078043035e022c36d809d00d622a475984eb15963cec33e82210d0a477441480cf80da0ec439e409d838a0272052c7130179022e04581c50da20276324898526a5022e45488ad11561372036c8ad115222ac64591f10fde0392029c79700a206bc02180a11aca1d4c42b800f00a60872035c8ad0b1e033c65b40539b521b6c5658da51e7500464548051115a22bc2c788ab01421e5c02990fb0ea608fc42b800f00da03dc27a86490ca201ac00886db1d0a2d32036c1af00a23ef2029c051035e3ef402980a10f2e13ac27680f7001e012c03680110da2192411b8f3b032e08849a988e327c900460d78051115222bc456823f11aa1e5c07b804b03f2163c45580a100d608d404582c1286e088400885fb06160c5c795406b83a623540878cad00d61a9436e408b9e7607e411a940f058250dc05585fb1ecd01b6050800f035e22b445480510f2e210c5ca82211e7608dc03682350db6181ca07844709b2149435b406d91523cec11b84b7108603dc45781f9115a163c021810f195a01b430788e1011604f458d8b091c25022ea6f82eb0156036403281770ba206a444e840b0fb618c456a89a92622314a036c8ad115e163c45490eb034202ac05682290405014e0d7805101421e5c1cb806d0eaa08840298fbd0cda4fcc328824f01d6183c0d0819b015604c40608255163612cc90e406f915a163c6d88119095602c42968e9e80a73ef402993f280db210c42b800f00a63ef2035cfd311f9014e454865101d623cc11b898e80a31e5c42a859d0142094c42a838d13362384052404f85d201ac036805100de013c029840d05d200145d5808b16e606bc0ae40918d560a9203dc07b00d1022e035806d00a201bc027805301162e8407883ae811f02e43198e3c811b114c104408b813a022c4548bae8117035c0a58b7700a201bc029806d009e01ac553808b011a05840c78b8303ba04740ed8b9703c2023c3c7898308e222b41a78b6f1716074c05c8689021a4ed447e408f81ae063c5c181dd011e02445d3802f10f62aac103814283c32e3c46482e883b70144037805300da013c03580d7154e058408e818f1706077411c808f0122076c5d3802f10f62ab454691e323dd04760c78b8303ba0d2c1b08b7b16de0b6c5c781e1172e295c08e91ee83c307844568b8a83c3186434491b72845077611c893907a62e9c3c781dd068e0d2c1b088f316f62dbc330934f172e24fc5d941dd87a62e9c0ed8b97127e0ba20edc78f0116023452b81bb115a2dbc5c38b8b017218cc08689db040e2dfc11a8b92831f0f541ad818f12b225041e1418fa66651da0b0c06f00da01ac029804f115617020a5c8af0139035e06b809c828707745bf40f192360ba206bc8af02962ebc047806f00da01ac029804f0122014406b8ba702c22a1c3f78777028621fc49e895501e216320a1c14b175e2ddc06b8ba700a2014c035806d00de013c0b08a870eee1fbc0c740d783b6052c06b82391086050c0fa81ef1736200c3a288b7219643ec40687d11a0607842b78509243a228425182e3061e0a3a0f7c1f502862ddc421814b175e035c11c8b95101a084c0f0823103de07fc5c183d503ed07fe0a58baf01ae2e5410981ef13fe081c5bf842508ae00145d5852d06fa260c6fe8013a02e004a0fbcdbd1476023c046835b28ee116449c8941081624c45d941f582860ac406b8b95166e00145d581dd8a5a2e4a0a1c84316ee052c5d780d700de01b40358053009e01440c28a8703ba07d40a181ee83eb0efc047808d13fe36f41038a3b16fe2c3457d840b07c62e0c1ad845883bb0144029806b00da01bc0278185150e210c5bb814b175e077410981ef13fe081c5bf83bb0fa62c240a38b9283df07c4047808b048209141ad836306c21df45c18bab16de4bfc5c341dd81ae2e520edcb77047201bc036806b00a6013c0288b4102c22a1c106821103ba0af40ed8659174d076e0a58baf01ae023c04887ef0eee1d544148879031f48cc5564185900619620b0c00511562eaa0aec8cb16f5052e454809c8287084c5ca413b908620143e987d1113e22740ad82d50b2a15b4189800f07ee01a448c81751a7a127a06bc05100a601ac036806f009e035c543809d023b)) (q (ReplayFast.packedGroup 6 0x11e9d488070852109c232856101f5004e009804681f72d442e385cd0536003a009c0611942092c0928981005a2f9c4558ca3115e30140018273195a010c0098c531282265c3ed80fb087210dc2b0800f0b8e146408c40fb93023f8c1da83b7050a0a2c07d827904660d140ce85611b8a003a13cc78f1086227a125c8af180a09cc6568061194200b45f388ab194632a40f38c53130a011c009c37d1bfa1094009845683c31fbc99a40038b1e09cc4558281194e32b40308ca1008600b45f38ca3000632a409291cf1a762b440f08d5318a507864558ca304e632b40168be700c232840018ca9024a473c5498a1f0086064c0ecc02d17ce22ac65181f1115a1e3c63e8a5723be2f1a092c02d17ce22ac651877d0eca31a40dd8ca4800722ac6518273195a0e84021802d17ce2c141dc893d105a478c4328a891a7637746ac8ad11556359c2fc8f53200651548f5855d07ba0bb42c2813d13ee398413c80030a7102f649f941880d720e40a840618e2e01460218051043901764c1802d11560d3c3c784710be10146021802d17ce22ac651825d00a22f1c2c78d0718d2193419b819280a3010c16d8192805b22a40164047843a010a016c051194a22b4016810f004a011a028c8ad005a043c012826e805b00b438b40478512010a016c02d006322bc602402d9156328c02e8bc700623fcc63484a700d632843158273195a0e5c18d8047008600b46298051014e1ea4a7780bd062204942f18483090a29b421583bf06b22b3c48287db26b1014602380431156328c02e8bc700623fcc63484a700d632843158273195a018464785e314da2b3c7be8051194d01860168c531156328c02e8bc700623fcc63484a704e632b4328847129de1d7499d8ca8805b01ac650805d178e00c47f98c690c5609cc65688ab1946018432894ef005a0a1a030c273195a01ac6508959008e010c4558ca300ba2f1c0188ff318d2129c3158c8f0bc629b45678061050201460288f94808f22ac02e8bc700623fcc634806b04e6176c19494ef0ca24292018c05d178e011c654896b03b232940f08c6900620aca0f0c273195a011c654898318a625ac02188af180a12ac5678a6d00d632844559383194507660238ca912d609ba023c93904e632b40358ca100ba2f1c4558ca30bb61fbc1258ca5118e4c1c0218c6912de314c2c782fb159e2a345368dcd1de6078475681d9008e3082125c273195a01ac650805d178e22ac651824b191e00c45108c68849706bc1254289835e087202ec05d0b1d0a1e6548f011949017602e862f194201ae0128043119630840d7819280bb0c6c07f88ab194622a46568289050e0efc1e580b100ba2b3c035802505e61c4c6548687148101ae1c9806b12de10ac23f8fdd076d01ae1c98cad1156328c2ac88fd041a1f6c3f78ca90f520c444c192cb08fa10a42b0405d915232b414383dd05120e4c05c88ab19462a345369239228a17ac7ae8c8f00ba31a43d680f71fca0bcc652896f130637340354287915232b414480b9063622ac651828f069a30840d78ca5050e2b3c53692391eba323c634900712de09ba143c45111560a1c651428f817244ba143c901120a1f943f78ca905de0a1c2ac42898172314c4d18acf0956010c0128fa5194109ce469806c84df231c021425d991e0956464804284a702c4829843f125d093e21d89310b4e53cc9ab81a5034239e20dbc03b004a10c40db42498f061f7469691e2848f0fdc2d64245a27e27846bf8791109a0d4a120c81b123108fe42b87d8846f0ce4055423188820b4a110ce1f08d244d400742158c1a13b49a9407f805e01fa108d2b51c45083604488fc80ff01fc66b420999c63af4662420792e63d62101c3b310e505760ae813c83ff2fc449e8bf4809f013c15541eb809e41da008c04f002207aa0fcc04f0022452a0fbc011009e498a0b2c01102c907d6008804f0a3507be0278ff883c3013c00889f483bb013c34b41db8022013c97a41d3809e0044504405d8022013c02e419b809e43e20c7c04f002244820c4c04f0022107a0bfc04f22b505de0088ba482c30044845415d802226520a8c011009e342a0a5c04f1339050e02789ba80ab013c02a413f809e34a209ec04f136504ee91792ff00f104b60e189810cc204c44798887034a1c8208ed341198e322c131872e8233228c04a831281f30d0407c833c81b325cc31a80d8821b0b5415640f1839a11b2072d1050e41036671a800e819f0de41c8406f88d2385a008c011000a2d8a018c79909ca193c273401180222d1c46480ce802303645ab88ab0022014c0b78b4a80232cb406c8b57069e2cfc4558b530efa004459488af16620d84018401181b22d5c008834f167e22ac5a982db0ca222bc59a8b31005a2cb41a5877d0063476c0f889ff115a37746b68b42805b1e5c55f4011915204345a788ab16a6004432186510c9a2ca459f8b67168628845af8983115e2cec7b78b3080232d9c06c8b5700222d7c4b58b6b005a0394596402d91562d4c06c8b570f1e00b43be826b167d00b64b58b6b13062cec4558b53115e2cc40868031005a091c03789fe802322ac06c8b5701e22cb45a5801102dd03c64558b5301b22d5c3bb8119167625bc5b58337023a2ca406c8b5705b62cd44b780f0823b2cfc5b388ab16a61fbc0868b4f0c7242bc5288db12606) (q (ReplayFast.packedGroup 6 0x29b450c91a3021d01ce2c788ab0bb62f2c5f580731432003411a9483016101ce4558beb0b1e2f2c1b0802d18da00fc2ed82cf00520094021812300e61822091c5db005200942c78acf1ce228e451788ab1616010c62b84ab1aa600343488089046a1eec05893d1233245c40f540738b1e02e445585db06fa328c01e8235016201cc23b89db0fb60224084901d01b610b419f40f7894e1df439540df804a010c47a8079824a1a52036c843172a43ec0ad8b371e8e358a016c8ab0052176c036802d00f20316006805f807a014c061402d8f4e173c09d82f31e7a017c02486cd0da200b488a406d8052176c062806d0019031647a85db00520094457812501ee010c6a280df0566031207bc8f500520094457812500860bcc06f893d0619037e34a804280bf1e9c2e7805f1e7a357c2d18e1a805b048c007857d1c4900a6014802c80a324cc8b7818c805b176c016805880631df4335402d8b1e22ac0288031005a010c34485db010e2b3c53690f1119204b43c780df042e03dc5e240df806200b4344858f0086021c5678a6d21e2176c028812d035e232445586cf21462f94136857b13064bfc06f90651de104b602188c711b21b3c5e64051824a00b40188051159e29b42c788ab008624fc34485db11ea43c409686cf17da0d3c10b412d915622bc02188db035e1a52092c5db00c1037e02188c90d9e0e0c46d844f18cd014602185db0b1e021c02c40319156003445785db007a0144018802d11ea037c029816e81bf176c01e804307623ef4304878f130611c2028c0310086037c0288db481bf52e40214051805a1a24021893f00a2037c5678a6d2705037e2ed8901046a22bca1b405980c202c2018c5db001a071c01e402d9156176c03a800d00620d3c01688f500363acc02185db00b21cf2016c031005a19343d385db04d601d2018c00d01be176c018801b008600f416d873c81bf037c4578c0681bf0a645e48c6b008604744658c23035e2fa401580de823b176c03a410f83d22f8204fc8a90005018611a800c80bf0bcc0dd4003800622b402f834f0b0d016611a836b115e1a52001c0290006018463b8029115a322c4558cc719ce00f44578c1306d62fd49d7877d013e336408e8a93143e016416d91df17a9027e4558cc718ee00a4456806106d62fd43be88af275e08d40588c13007a322c1318ce7013e31849d883c121324a1450d8a2f147234ec1d3919921fe09c466f87db0cb1027e04f810f00c20df4456803d1156239409286c507020a74306842d1a660cf2092c8ad007a027c087878f130a01841be88ab06d601344578235254a07342378fab030204c434d83f1298a10b2087c8ab115a01841b588af14ae4a9204fc8ad007a00a4455806106d622bc673809f080903ee0ed813c814f0154533409f85b6016203ac029007a000a036c09f00790186014951480bf00a403a405d85ba0b4202bd1ed08fd011e05980bb02b900ee296800c8063006c1158042805b324412a80298036003200cc4e30b8a14ca00ac157001b08940188003004a23d4456810f18fa0064014803b191e00540538ca9194200b45f388ab19460034058928f1bfe0d2c5e3848b1841003600c8003005200344b785dd10aa32940db8590805300b45f388ab1946314c00a8ca903ce163a00cc58f002a00bc6538ca91156328c0018025014e23d4023802d17ce0c6c8f1816d151234ec6ac8ad11ace11548018271085603f200ac04700060094650802d17ce22ac65188a9195a22bc602801518a6256400c8281132d00660168be7115e301400a8c531156328c4548cad000625ac0128ca1108a3844498801901623e8429e843b0b323084128878f0b1100661ad895903e200a44569160802b000c43684510032323c00a88d105dd00564578c05005a2f9c02b8bc706c222ac65181f1115232b4001896b008e473c5498a1f1ade02c41298015049e180200cc00312d6006202bc00312d600644558ca325fe31a400188ad18fa129c01288a9021e00b45f388af180a07c40238ca128da323a023c8ab005a0ee4654800317ce328c4b5875d0eca32944258056800700b445580611942000c1dc81251951000e00180b100c23284021802d17ce22ac65188d3008e32a40368981195a017402f8c530be60f144578c0503e2265c1ad93c70fb6022417580fa80bf00c402388ad18fa32a40308ca1005a2f9c4558ca304de32940ec81bb143631a469d92fc80bb22b445788d300da32b4021894118a632a40308ca104ba19241378ca50f1e03bc02e4047915e301411280030162010c0168be71156328c1dc80138fde1244208400380c23284021802d17ce22ac6518273195a000c4578c050026011c629821d1282079c6548981024a265c3ed805f087210dc2b0800f0b8e521408c405f84e632b4021804718a62504001802d17ce22ac6518061194222bc60281e71952260409289970fb6004c10e805f01f709e40c9405f856e494c20481730a61011e00983bf005a2f9c4558ca3115e30140f88273195a011c654868707721fbc163404780264ea40308ca1130a22bc60280030086011c07d847300be12a43c7819280bf00b402f804d18d22f9c4558ca30ac204b44568bc7005631f207dc8070b9a04944c2802d17ce22ac6518c0503e22d4413c88a70ac21e9c0e28f4309060e5447880910aa9) (ReplayFast.packedGroup 6 0x1f4c03d87d0800722bc00d88ad0006027c0068c8718020094021802900ea00ec05888cb23e202fc3ba8013035e2f8a001c01b115a00a403a84f7007602c4454858f000600040068aab190e034421a91f10fde1dd411d8875159e00bc54680531e122f8a00dc015115a006c455805e803722b44548003001a01c4014878f0036295c01d80b11802260c03a84f717c601740368c8523e24acc157877d1b124d0202ec01b00521e3c0388983115a01d427b803b0c9204b43628de111e6141c02e90048037006c02188ad1152000c00680290f1e01c44c180c311e60294328825518f5029645688a90006003401480711306300402180c3115632043c788f324fe00ec05883cb00ea13dc0258bc3014a199c06392b317c60d8418540c3818601c20c8c59703b1015e02b848281ff064c0c840c386fa070a03ac8ad00ea030c632405180a224cc07f833d05ca0e3203ac10f115a22a4001800d21520d3c03a40ff925e52bc1c64071821e01c414b8043005222a4001800d115e00ec05888cb017e22b46008c4f2152000420982db146e0b0a038c071004a010c01488cb035e02fa038c03b01620094021809f001a22b46278be3115e30040148071146e466464389810f1e03fc5e1866111e60e0c0e140ff813e0034456803b0162313c5f188af180200940218071146e4664643802901fe42a43c789810c9223cc1cc83810441076e0ef826083b3043c0db41c98ce600520e3d2450029053e0a780148387232c05f41b18362106c22e41bb8162311a0dbc04319c9052609f85ba8243347c1a240b781da438430a84eb016e43441a28823024208dc0a48d32832748841c6419192d248846f885d4831b089c2a88181885a3a6a06cc97301b2381c1c640d992e648ac06c417f89da083a0b7c371067900d62188969006a069403b416d81ea18520b3c89f0e0e22820aec37b04f5055e4c3900f048d02764c3809d07ee1abc2e6881b0e3e11e4451409d930e02740ab8b03112a3ff20abc5cd130e1ac4123889b0c2502764c3802d1232119c581407b85160a1404e800f0a82485403d413b884e1342098c7f9027d04964ba839d24ce057c42f800e8247059c0bf411d809a3c4a074d1a901d1043e00d8014820711a486540fd90862282077c1a509e503a60b086fc8187003404f40bf915a234c60e800d0c4501de0c68e3080e70ecc4a2406191fe0ecc03b40598c8e13943c88ee30a0e03cc30840298052027a01ec3710b9a171c2168664805b20745834029915a1884006c5db00ea00340148025008601cc4a088ab007a22bc5fe8c5700c200b4626808917be03dc54889a708862a4c50f8d451272176c3c788f3068e2d8402c403d8052009402180731282003445580610bb6030c629400d80c222ac0148025008601cc49e802d0bb6003406188af0e2632a2006c00d017e22bc0148661115600b42ed802507ae010a006c00d00520094021802d00e624f445588af061a176c01e878f14ae03bc2ed8608817f01840148025008601cc49e89390bb61924006803d0d8a04b4186860d0f1e13ac12688f280c322ac4578029004a010c039893d0bb60c3403a80bf00e624e401680290bb6210c3c78b950ea623cc0ad864901d2358c0308b3681d318f40c840bf817e00a4012804300e624f401688f501fa0e541be80e9181e2f446398cc3185612240ff40e981fa02fc0398939005a00a42ed800d00bb210c3c7837d172a01743e98b090396202411a8da700da23a407440fd817e00a4012804300e6250449c802d0bb635146268c5717be03f41c185f481fb1e3c421875309522e541cc866102b601a40e4805d0fa6358c25e84931b4e095c074c6c522d502fe029811c80e722bc039407980ce096a039c029004a01cc3308079130202fc08e878f0bee23ca06fc7d3218a228a062c1c301d204c205fc5db00ea00a403982a700f2260401680c5009a19842c785db11ea1e3c70f846914ae23cc2808d11001e1d541a380e7047a17bc30787090fb604ac056822908ee02c203cc0c5005201cc330858f115600b40128043061a047403c80df054e04b400780bf072a239c2838d11101a03f41c281250206395c1a4854a817f00a403980df054e0474096800f0cc2048c16e82e1021e02fc6f0800c821f00a403980df054e0474096800f02460b740628b4111ea176c016810f115635aca2094370112040a096c6cd10d5048e2c7812301fa23d42ed8029005a01cc062811d01be043c03c830d115600940218125025a1f6c3e98088825b00a4012804311ea176c01688ab0b1e01cc062830d023a01e406f810f024a048c47f8ad51352040c73e80b1052a232ca4441038052009447f8acf151a22ac01680c51c7615d403c830d0206010a092ce3b10b2022474c8575159e2a34081412391ea176c014802d00e6031408e80df021e01e40128061088d043e0268661130a073432d9279042a04c47fa86cd0c16003c8dd810f0de64972087c9850cc20ef40c040df818a00a445580de80f301cc06280290cc222ac012804311ea0e0c2d28078818b22ac2ed80c48207232c08140739156176c062800d00e6163c0168123159e2a340878bc125fa2eda087c0730246043c56741238bb608d4058803d0b1e22ac01480250086104411d85970fb602244c0878f0d45043e2c785db046a02c41e58073005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b413680db1d01007e3928329025a09bc0db831b04a61fa43f38185003e1ae410186c30d8222d430282290296013c5468a6d1432086c11a404f8c0a04b40b48a2f1536013c1d38149079203ea027c6050742176c0c2812d02d209d413b8151033604fc0ac80bb0792085409a813905de09cc02782d3090e01a42a994e30b2a13b440e825d046644ba0a5c41d029603420a4c3ad0f9204d429b8272803f04b43928253063609bc1948333003e018645a8604806304146f68793044e148c07a86f30bae0cac079401f846a06dc00f8061043a20a43f487e70fba06143ed814b00620d0c4be8337032607c40a48a8921ea44fc052414994560e9c73183bf00da246434281e48063210441f882902d2285450e8a2b150a0e9c1d6891d077e0f041e48137027e25f419b81511232064c0c386850df600c40a44061803e08d40db87db043a052c0db80610d0a07445448a69142a086e1a1821b00fa1b7c896819321ea029210dc7250bb601b412b80b90bce398c0b88323032507466c38a2b124a0e9c49c863a80c31d1c0c281e500da43c45348a731b0e35645158a1f124a1f241a18e63127214dc0c980dd062201820a5c413026e102c2ed818503a2064c8af806d1a0e02943c8822105a202ae07a826c803f06dc00f8413026e0e8c205827704ea08d410e807d22be104c09b83310e8e176c3f487dd030a05a4036825701722c4c50d8a1d067236f44d3819b0bce07444fc8a110e4e064c10d82fd06c2090a00fc2770f7a08d43f487e7030a1f6c10e801f077e0f0409b897d00fa2464342833903ca01b47318f1b03260d1c18885be804744b4052401f843a0cc41d08169003e04d410a8a2f151a28641a1845100fa452418f8b13064a052c03680b3145244b4011836f014a1df4397401f843a06dc19d834300fa0c7c5898325068e01b4056801f01da121c1a0822d01550d0e0c28073026e467c84c806d0dbe064a19dc185142a361c492893900e60ce4342891907ee0054177859f0ada0b442348343001d0ce650e89a721e201b40f2c6df225a064c01880a480fb07940f8807d03250cde4be839a866709bc114432786c201b20e8c379062225f42058327090601949b4833f01ea0742030c379075a0e9c09a83bf002a01842df43298e4a094c190c8b300e10c76464809e8467181411981df1b06064a18dc12d03221f7402e431792ca36da181c12d0fbe0642081c851040d040608080d106a2064a049c09302050c063c885d285f708b42e9417f8f26089c0bf42f58cee1a32153c94b054d0a46366829080c7018c85a40158d020052179c67900290bbe33e801485db503c00a4145828a0052174c54900290b8e350801485bf1aa400a42dd8cea00520a0c1410029051e0a38014829b053400a42db8a860052169c6a700290b4636d8014859f1b2c00a42cd8d8e0052165c6c500290b1634f801485871a7400a42c18d36005215ec69900290ace2a6801485631b5c00a42af8a7e0052156c54f00290aae2a38014802f005c275830083c3255c0f042a98efa49ea008d12700210a9e41684f880271ddc0094077886201da0fcc959082906c63f2895c808f25340d8401f803e011a0fbc9750b35008601081f88047008c0fb415d885a057200cc791003105ee3cc817a854b0dc489c42a3909a178214ec84d08890a6e4b985c88533192c2d241958f1a065214bc955263d0a5602c870080f70a3403d415f92ea057a149c00502d101164b28044851f123c28441fb833207ea144c00503250a1e2348d82850319ec00a409b8136005213cc2a3002909ce341801484471a3433b822300c303b41bf83408007000c0304073800601ca10cc0030431080e001820284df000c1d942098006082203ec00300f909b600184ce809f000c02742638006118a130c003218109760018d3884b7000c27040a38006028a12bc0030891095600190c8803b000c00e4171800605c2129c00320650946001936c849f000c53c424d8006105a125c00319d9091e0018fe8847b000c4a2423b8006519211bc0031b2508d60018d968467000c678422b80061f8a114c003163d089600187e0843b000c7a04217800626d210ac00322b9083e0018a0e83ff000c2b140dd800603720f4c00313a9077e00191c68387000c82441af80060e7a0c9c00317e506160018cb882d3000c58c41378006317a096c00319ad03460018c2c818f000c4c440c38006263205fc003117902c60018ce2814b000c63a409f8006326a04cc00319d501d6001866e80e3000c644406d80062f4a02fc003199d01760018cc480a7000c3dc404380061ed2006c003163e376c6cb40078006043c65c8c890076001c3158c7525862c7a003c003007632e46718c89021e11444c689b50086000c08781b7002a1ae43448b1f1b2e248c42192c318ea014c5348a6d14562b3c09b8fa511fa06ec60887db271a126c006936d000d014e001810f163e210c7788cc5030a1e1c257849e8087000c644868908a2043c58f8843258631d40218901159e2b4c5368a851de21bdc66285ab100602640c240438006043c6cb8b1f092a2fcc9618c7510861a2422883d5078a06ec9ca84a70efa3bc45378d8d1a7629fc39586f70fb616ac1e880de8077000c0878f40805f00fc8e8402980064efc616816918bd009600186368037000c5be8cd6801b) (ReplayFast.packedGroup 6 0x2c401688b9049618143c3874502a604dc00f80831f1e055427e84ad046606dc0f4828f023622840dd82eb0826000451b845a82ab1f6c02282530f0e1d140418f8f1172181407780b102a600ec01681371052212c0f481550ea2055c0dd8439076e06741a24157836e104c0008adb124a1ae41794155808a212c12987870102054c00f87571dc6087407a845e823703bc01d901105e503be02282530f0e00ec0168153003e1f6c45b811b11721d142008edf0256020421c815501de3b8c0a6846081df123c147875109860d1428680ee82ab1e1c6c184ad24a60a3c450412b8f0e11a42569135136247f208dc04504a6054c15d811b08d2049e6c190cb1172141208dc153005a011412982bb0102076c45c8083080210241288628822b1e1c2348d83095a44d44d8908709d2046a022c0450641015600784692309011601d87db003e25ec48c83bf02a601143a3802d0662015415d83fb056e22c4302805d0206064c06e81d70f26099c134837f0095040e0ef8f15014a0a5410e40558fb600ec00f897b005a24640428153008a06dc1df88f5026e040c2e785cd014a01a49d283fd02b205cc0bc817d03761814209811500aa064c0ef812a80ab181443680551f861bcc6c14055814a176c0b4834700a904563028045036e04dc20985cd00d205642e780a50bb623d44368169022a049c1a0834702aa01561bf806d014602e4739912f142a28742b58a2b134e0e9c2f3829f094e01520aac3470c0a02940c9812b9e2a4e62093c6050e8e03741138335062a22c4036802b00b904561a2833f045e089c0d7800f009a04ac38281a882071f6c01d801f12f6054c08188a3114e11a43a6855f0e3e069c32a41038fb6007c016897b00762464042815302060c1c0078115034e069420741158e3e065c0cc840e82071f6c00f802d12f600ec48c8153025a064ca7f83130f0e1e444448081012a08bc02e80a50fce1fa40818115078e461208ac8f50dda05a404f861b116a18141548d9d02d60772081c71f0e32366c0938114810b02142e3884d1146227415b8793062500ee00f8103059600ea081c1d9063a007c08182c304a5040e0a98103003e1f6c04e815501ea0e0430a870d0e16191c04d878709d6229c72782b50e890556087808d0451040e15e801e811b1e1c110402d805a01c44598253005a22dc038402d842a007c4c381530bb6023401681030e3e17342e3842d090211fc187830906f601a4007826301ea05040d44103811a1f6c00f8987005a246412981c5037a026a016c01f0586023400f898702a61f6c12981ed005a1e1c372842d038a1204187809d85820b14034408d8bb6007c0a98103011a06ac00f861d04a608540a987db00b200b421680390f0e39347278745044222e415d850502a902360a981030bb6085400f89870fb602740ab81ed00b2088421781c501ea00e438f8daf104639342e6808d240907b600f815303570a6c1144157813a1c9408183bf042a007c4c381530f0e1e7c3ce8193009a0294789806d272a468c50e8dc7011e06ac38f8887040e08a204ec1530206085400f89870fb6094c1fa83f702ae17340e281cd03f611d423c8719013a229c32384690086012c489937704ca07b46fa4103842a090c0a98103043900b600f85c7130e1f6c426802d113a1e1c129424382a610b410a821d260a53c210ac01f02a6085412980450596087210ac01f042a1e1c1214277859e0976166800e842b1f6c00f82150487017c46682cb013d085616786e483db168417941bd8f0e1b920c3c5c7059a1c7a0a9c10f046902ce249919480e708d406c81c880430614315813700e6092c0ef8fa5225e0c2c56780bb016629b48b38020803f076400f9395003e097400f805d1236061c0dd81ed0f0e085470f82350442094407a80811046054a0cac27305de15c40de4151801e175c4068150802f005c72682d10441061e00f805d1236090c00f818700e206140ca86892731065600f805d03da06543c3825c832b06540c3801f03da04b412e891b043a017411a8277032601c40c2816910da088407d80f505a2183c30a826d0c9e13347d580a5026e077c20983c1225e02ec05982a300aa3e94185922d15a600843df849909190a8e3f5939884ef1fb49cb4195803e065412ec3032731068611384d4832b007c02e891b03da065412e415382a61184275819d034218520cac78d043a08d40ca8227044203d46dc425d83da007c0c3891b04ba017445c860500e2246c426823504df01cc09b891b030a09bc0dd825100720872137c413233e232403686df013d09766c18234848722c410b421b828e01a210ac91b043907b648d822883cb232c06841d1846a08741bd8f2d21c606d40f64187803e22dc02e4151829e0ef202ac055154a200209cc53705e5035621283b527421e0423e8ff101a9007e137822904de08743928253116a007a070c0b701da376c13c401f8e4a0c6c19480fb04a6007c0dd826f0fb6181409c8137046a0034036814904f2013c4ed8d8d1bc603820a4cb71086e08bc0d7833c801b08d405b80ed04f210dc00641398c0a03ec4be83e502921a140a880a502720aa40c94151a27e0a8c234813b029705341db40e181720d740708f1a829325f496c413992fa0f9419b91a5123221342bb40fb8bb6061412b862b05f20292027c5db030a)) (q (ReplayFast.packedGroup 6 0x1b7c00680a50326399c0dd404f8c0a061409b806d009e2e1413c81490375018602e80711bba36346f1805500da02e473185e703260c8c00e405585f21b7c05280f703250116169811a801308a4458806115ba294c50c89dd000a22d4302805d116601c40c88043030a04dc022821d0012015442c84db04f2019c02740098c0a04dc00481bb08260d0c11a406781d60f3c30a81d501490186002804500ce064409b8043001208f44598061124a3994205824d0376087402a885910ae09e400780e10155018645a8045000a01740218137001208f445980b30086001400482030d7204dc02288b3049a104c03081ba8167061410186b900e208dc059806180c20152059c6050376467c03686df225a08c40524067800a01740c88009106622d4033860500be04dc0a981df06ba02160c9807980da1b7c10e406780120014302891f008a00140c880091066017c41c8829026e019c205841303760ddc0bc83ef03f5019e00280091196034410e88b3000a01c40c88043030a04dc0b48045047a01540dd919f068601b450c912d03ea0292030c0b710b2215c692826c80ab0ddc0bc82df07de051c1778e2304f1011611488b1000a06444598071025a010c11e8185001201fc02e9363014a04dc4648235013e01140dd8413225a01b48cf8060808b001402181850322002409688c9013e08f403f8235116601c402e9363014a0e8419188b50435010e064897b046a00140db8045100a015402194f10586019c10382cb1232191c57782ef1ed2185202ac8b1026e0a6c0dd8413053d01161148043000a06ec06482c312f622d41208005019222c402e8137116a18141e088b300e208d419880850206064a021c00501920b0c11a805500be22c44bd804504ba01e413389190b9a010c466809f0596044c6cd871e80ab0324458805480cf0b0c16580671231015602a823480f30b0c4bd825d2861010e0218078808b0b0c4bd825d12324e942e68267051e0b34022800e810b0b0c3c982271b061d5c23480b3032d015645a897b11660b0c13384691b06097448c83ed274a021479f85cd00f2526c02a81190e9e162c0ff82db0b01097613382c3160624540a38e2304ba0bba14fc05d116a181440288b300e204dc4bd884305361f4c0dd8271093e0f041d3875d0f221e4c517817105fe064a120c3ff04810a6e421880512f60f4428c8b0712324e942e684a9052b1e4c06f428f8e321c7c95682ee84cf0b0c132c14d059e0bba064c8b10191094e32384e5047d044e9b4843705e9032608980c9043a08d410a8228847f0b2c3064215842a08fc42c8676847f085408b835e842b13948c2823e8193044c10a821d000a04dc09681b7032201740dd80c90c0a40340c98243846e0c8c11440c98226085410e800500ba06dc09b81bb00fe06440168237045203240c98ad70d724702064c1050192148c59e40c989ca032411fc677238108560048113043a22d411483a1042a086a111c0050059086e1868005026e04b402e82a70325085627286472382187c3cc86d10cee141c30880c9289e03cc17093150779044e4588005036e04dc10a821d0226102c209821b0375044e114821d000a01744598071036e04dc08981bb116a088c3024231837618141e084d30325088e1e082c305960bbc09a8ab3145e286484c8e73032601b411181e48227085410e82cb0225086e8058b070596081c17782ab0435044e161823106ee044a118c85910ae0886007814d05dd02860828ded034602820bcc81102f1044e161811305560ab49d28069012a051c287421f800a04b20d0c78d04b200e417381a0842b22c400281b7116601c40c8812d005a0874130817100ba1cac5448d590bf214dc103c2cb022507f618394de83f7051c1db41ed89fe13ec39541dd855600540d3c1a7029a15820edce45047d049e1748126837f07f410f8913068209940d182d9089504060808357026d02460e68657012103e611680f881af035c12881be83af0acc17941bd805a029402e8071003a19c407b41ab87be05ac1e8813b0296003a0d3c147033a2d740a7419d855a1f420ccc28526ba04ec16e8b6c832f0b3c179406b907601aa0b5c85702d505e60bc87d082fb1f4428c8179855601a20b9cf77260505ae15987d082b301a40a382ee82af02740aac2b3024f0b34179411b85560bca08ac10f041d00b6016831b06064e5a089c2c305e503be46381b68077522c01d40818c2a0d1411786768077349419f402d82a6007c01682cb007625c4040402d805a53c204ac14f05dd020649986d310a208c2033c68d0702366c38e404592f6173c04a806703ae228c172804480cf25ec2e78095060e0b5c022c5cf12f622d41a2833d035e044c2d8403b845200b6016804504a604540938787056a019c3ed801f02a6046c04081db01de00ec0ab80b305e602043c380b1026e15e40aa816682af1f6c00f8153005a01141298787022a046c256884b026e02c4077808103b60552093c7db003e054c016804504a61e1c08a811b026e02c4077808103b6049c425815583d2212c0db882901061e1c3929395025e06ec209800115b6249410e86b901ea18543a884eb068a067c0ca412b859e098a08dc4691b0644d400785c70b06228208ac04504a61e1c01681530fb61d1445b811b011a04ac03381148237011412987db116e) (q (ReplayFast.packedGroup 6 0x18fc15e82cb04a608fc06880508023043c004c005030a181402e80b102d206dc0898009026e092c0088191044a1fbc59781e7159e2b445698ad5032628647b18a851352011c11a821d25f60c7c36f81f300da06e481780b51242248c20c816101d247ac30b81c30eba09aa008c00901860014058824b026e044c0db81850c0a01740228011046a0874114802f005a346c5678ad5143226a45ac81930dbe01b45d681bb048a037a017c7470eba2e5405980dd03c9004610e886d0012030c00280b1049604dc08981b7030a181402e8229005e28dc11a805f0472125436f802d025a01b468d92fb10ca06e40578acf016a0b2454680111421017e09b805d0162064c0448996805f01740588db1000204c40dd812d026e02c4961802f0fb6265c0c9849503c900be42183d10fa2039c6cc8294801308740028009044a00bc10c8261064608d2017c0050162017400481910fde031c1128113036e0614302802f0376017c0c981f1058e0efc0f2806b884a4d5422b83b51fba0434240405f80ba06140898225005e06ec0058234805f02c40c887ef036e00049478aab032608d40c6832300fe3b540524009800a01740228009005e02cc0c9402f800a03bc02f88f9046900260898005036e0614302805d016205a402280ef00be0024016812d10ca01ac11a807d26820b1c5498d3b07ba281456880bd0286284c12280a510da114400288f926aa064c017806c80d7044c002860500ba02c40dd83cb00d5002602280e5000a0174077805f2586044c30280b103760f2c004806b80fa0b1a004c005016218140dd800113fe0294022805d01de017c4368451022606143fd8009032607c40e8806d01fa01aa004c3110f260322003c009000d04c60048208824b0024a8241198012091a08bc0090455044e0048216804b00240124107801207a2081c0092495031e00480c68187002406140b1801202c2078c009104d0396078807702760ac407240fd801202c430281bb079605a407e80ff11fe09541638acf015e07cc546801081ff1fec09840fd87961a3c05a8eae81e303c403b93a9076d03c6171880703b903961598272817f0af42fe406b807e01aa00cc6530f22173c00c80bf0d5a0afc15c88a508d2071407240eb82d60c62073c89d1b321f4206fc793044e037c234817f03fa003a06fc14d01ea0b4421c855f035102263ed808910861f4c3e880e70f223664a2180de81cf1f4c0ad889f05aa0c4a06cc2ad0fb1034638c90130e3a13ac2e681cb098a47ec2fe40c98fb6022407e8843096642cc3a940bf930e1e4400c85cf22a61ab200cc7910ca603c482d804908d200647e78309001d02ee17681a8815708d4191821c81171a440d6407b87ba1a4c05d8eae80ef051c58481a680e7192c076805080af039c028c2cb0c1d011600480be80670bcc15680948057261c188837901320a1a011c3110f263972004c8b51162026c002802b00da01440198009004625a409280ff244207241bd843100ee070402b4023800a00ac036805d0c0a01440c88033032608d410e81b700e606141078045025a01fc124802280e708d4002802b00da087419680088057001419080050c0a00cc0c9805d00a208640158e69014a00b4045807b00e608a2045c051021e011410e407380f608d410a821c80a322d40288229015653c2028c00900e6022c1bd80c9043a03b48af8fab00a10326004807308620c5a045c8f5000a01b49cc80050642001430280330326002404580730056043c0528229006a0872059c7650efa017c12280a480d728448e84051868210b41588d1e806b0a743c884e50f5e005c77182d105da0652019c0090066072410e94f1024a00d2019c0330452093c0598050806701ac019800901fe08d40c681a080d700241888073015608a43c98323010100ce01980c9116a01aa064c00900a203fc1274033800a017400480b301fe08d40c6832311661b7c45a802d04c20294038806d00661812059c009045249f412740ab81b2002204cc1c5085e120a040c3790dbe012c72d406b808a00140db806b046e0684114406b800a06dc022807f025a083c0c2819100ba22cc038936304860292022c8b1010200143028235116608a4002819300ba08642ff80090e8e01148968053020d0116002807103e21eec10781b7030a06440b4806d04ae39a405c83611a0e3c6c87b87f10fe6011450d8a15143a287c345819b027a06ec69d8f631b0e269c5428a4b1cc21cbc25084d70a7601ac36186c10dde10840c7406b80d624940c485af0b2501ae4378ee900d502060048235031a08a2028c00912d20de42188050806b00241bc8f5501fe089c01a407b8012057c933862c80cf10b401d406383320acc031404f809e0186216827a809f04442ab81db09dd011600484251666402c288828b00f605340a3800f102201a43e885a70089007e13c801e80870ab4139401f83ae0882006c515022e0202004c10f1162003400488b3000a04dc038805d046a22d4302804f003e06ec1e082290086087496180a4809f077c0c984950451010e24a8f150325007e40281a7003e0b4c0ee401f8a624e941db83bb08720a14007806905660b7c0e3400d916208a4459800500e20024021800d01f60262006c00500ba002402188b3003e01c40db8137046e087445a860500c2276c51b804f225a) (ReplayFast.packedGroup 6 0xd046d78615085e34ca030c00106e200f411d82cf059a1af201dc0010596261c1b8803d0e3e0714234805f00761994157916480bf06d49af405980020dc417d82a11b5e00ec07988570cd9015e050800080a30674028806904fe0a0c176800e80a306740a093f5028901160008371008605ac030404380020dc40b5842d054a05bca45803b138208b40078037034a010a01cc001044e0dcc18040358f2211a43728fcf02060c241878069001e15f40c1402f930e0714095402180021e441b882fb21f60a7403784df006e0a9200dd2c30069005e04182cd0d660a02008c001130e0dc403281cb058a19940c3842c801b22e40004009856616a2001c8bb0003043c0028605001200040ef819302a6026c09b835d00f1000600281d91236087411b8005002e0024006875d032204dc30280b10136004401081930f06000405281bb225a000c0368a3703f2097c0c240118136005c10c832304c1003611b8017000a06440588009026e181400880210326006c17b80010376000c51b931108160032000c017000a064400481370c0a02c400086448043026c00b80091236001409b86050162089c36f82590f1a00e40d08021064601b426d840b03c606ec025819f000228dc5d49311030a0bac1348205013a0bba006c0090136000c51b80050326005c0c881370c0a02c4009806d035e07e401d818509da05ac39a800c803700140588009002e01fc00d40038012001409b86050162005c08c8db1116e3d9403880030d120612008c017000a06440588009049604dc3028119008a004402e863f0fde2cbc97d8acf015a2a343958497017d008612c8af11f6600e2009c0b701c210dc13c40038162002412581370c0a005c08c80031eca0c0c34282cb00260ab417940138596013400f809506ea080483d4009802e001400481530042026c0098e9d032607dc0174013843a026c010800902a6001402b8051019e004a02bc00902a6026c0108347008a0a440334021821e087400281b70042026c0c28017022a00240a981910c0a02c422880cf032600bc1b0912d26aa015c05281bb00e216dc31587830002021c3448a7f15562b3c8d086ff084229b436186c1287205da010c10f043a00140db80b1002e064402e87ef008a026c0c281150012054c3028021014a09842db8057005e064c005818d037601fc762405783a2026a010c00902a60014191912d002700bc0c94009821e001430280b1002e06dc08b8009043a08d41148013019e01440c9806d00ae22dc03880b900420c0c096807f25f60efc212806d0162094c16580a5014601f422b803f13b6053408480db0241015e00282290012087411a801300a201b406781930dda005c08b81910c0a05a40588451037600044ed805700e201ec05c81cf04aa1a443fb8253027e029405189ed007e2bd40474057916e004e1148235043a002400b8117000a06dc0c886050162011402e81d10c7e0a443f78381085a003c00981bb0016064c10c81f11e120b1c54483bf1ab20ed4138828b25f204b2009c22f00ba064405880130822064c567818d02f60de41829373151a04b413087ce809b0b2c04e811b02b1002600b8117000a064430280b1030a00240638229043a08d4067804d03764d5403688b700e202a41df806a809b087411a80cf030a02c400083cb14fe22dc03886890152073c03680ad06f603b489680a5009a16dc315900902510146067912d023900ae08781168043054c2128021013a0b0428b806280430b2c1778147003e046c0aa805e803309940aa800e802f005c0a9809b004200640028605026e08cc1ae884b109e01b417a821c8033008404d801702a600ac1448019005f418c19386048033005c0a9809b004200ac4c3834701260734022818b0032195c048804d026603140668469001e01a42e3830f23f21c8c94885ca8043026c00b81530042001409b82330c0a0d6c1ae884b010900860878059000a005c04d815311f20a24302836100da07440224017821e00bc0108005043a08d411480b10c0a06dc04680f50112041c09b824b0f0e05a4058872510da005c02880570376185c31f806d0002104c03880b9146e01ec23b9241005a15a49a487bb03d50226010821d045200bc0448234812700ac4c381cd06f6062c049808302b9024e3c38469001e1d5425685c7045a13a444e90d7102e030418a40178f0e0b2c70f80af002e024c0a68265032a0b14421880302f9024e3c3809302a102be3c388b71c3e0b2c1298b71001e05341328273058a02748c088172561015e325805681131e1c70f82cb005602342168017038a03d441180ba80af015c280407d9b622a6447e87c10d0a04e202fd3a900d209f40974021846a0874114802f011a03d40418005030a06dc30280b102260b4430a860f09ca185c0528059026e22dc038868904de3d940c98acf004229b479b4059846a08a410e808d01ea0b4430a84e50c1e3eac45b8074805f043c002805d0c0a05a405880110dda01142ed821d046a06dc1148059014a00bc09b824b020e017c0dd8001082628dc988845d05d601f40c981f11cce0bc418587f9024501f6022863f070211a4148800f045e0cac02c87930dbe3dac02580f304d2183c91a8166805f0044114802f0439017e31f829101ae0e04128803b001e2dc40d74047884a0ed2017c987008a)))) (q (q (ReplayFast.packedGroup 5 0x1c40d18a2109b6061400a806500ad005604d803503010046055809a801f0c34003c00d021e08740878235000a00941498003000e026c129801d014a0b2c008825b00da1bb4087800f020e04dc0db805d00e221b400a802d002e064c1b3803f0efa03dc0458a911a76371c4f38ad1228216f457080a6802f001404d808d0112009c07a817f04a1005600280250dda043c0db809b092a00540c981bb0efa0f142098079004a0a4c3be83670136210c03582ab056621b43ed87f90fa6014417786851202016c56780ff14a64732008c10f043a0014003810f036e01cc0f24007804a0014087800f020e04dc02e800300e2026c0c280070d1200b41068acf15a62a344ee8a85043a004407d806d03723c7437f86b904da036c00b80a501ee07b40c9810b068e15940144017804a00140c2809b0006043c0078137020e001c0388689041a2b4c542821d01f6004403681b90dfe16ac78e86b90f22139400b80491c9a14bc2018e4905e5005e04d8039046900460128005001e04dc0018007021e041c03881850d1208345678a8d005a017404d80550469003e0878235000a000c04d80830036261c029801100be00f4037809f11f203e400781930092026400b8021037a1a1401d401b800a009408781b700ba000c038809b030a044c344801b014a0074315802f0096008c0c9877d036204b402187db02e500be01280050006006c00e80a5021e044c0c2808300ba01c404d88f903261df40d8812d008a2c24027807d010201ea00dc10f043a026c017801a80b700941ec805a80f3309c012405b83660db2029c01500d2261c04180d4809b021c1db83b5028e4c3a018c253009a014c03c8285006204bc0b14015802a01e402d4077811e000400c8517013a00c409d405b80ee016c00a408f884e0a2c04740018356000201ec03d0001023e96e8000811b37b40004089820a0002043d2b5000102161f4800081070dc4000408187e6000203ec0cb000101ee197800080f30f9c000406987be000200ac09d000201dc00a80190556084201bc0670d9a094c029805900c60bec10680f30d0a049a01ac1570063215c1598b48804f00c400040218002008401a8083085e0a9433280370962137c013405f8002019c42684ed0d9a3b94031805f01e64fc4332402f8f260c8c1888080802f158458488a2801f00040378011130e0c241878277013a01a4131802f08f2003c1578281002e034c105406f800200f44c381cd031609dc38f82c1013a4f2c187809680d709cc17981751635016602c818d00a501960008373044e37b436f832b009606fc079406189ca0b440b6403b80760182031c00106e2) (ReplayFast.packedGroup 4 0x944080801903c20efc0134009800a003c0128001014a01740c28a21000601c2000c005001e009400a805d0022064c0018001026e007c011840b001204040f083bf004e09dc2268285051a027401940278136216404d800707a20a2c71180d90fb2053c155804101e10026002809b086e094413b84e310ae170c0044023800e001404d800f004a00440c982f704320174011882909b6343c1df814a804701341608b0d0516006200fc007004a026c0028293001e00440c98003000204dc17b8071002a06dc02e87ef043200ac0c29303159e2b4456a8a011ec626a47e08eff043a20a441d811f0426007c12681012506059200fc09b000e1394030918501d6049400f40018136001c00a8077011e0004092801f043900560028003002a06dc10e800f004a0014038805d014a28840c280110376064c011813708260f140f0834702020d9c14c806c8047001c04d805902a500863428f7a802b0054007809b000a00940dd81b700ba00440c9813708260f140f0810106ce01b4896821c802b001400181b7043a026c002825303ca026c0038083008a019c09282b103ad0046087800d001e0014012805d0022029400a800300e228840c28017046a006e04d800504a2022200bc0350135005611a800f004a001404d8011014a0174001808d0112)) (q (ReplayFast.packedGroup 3 0x6dc03f811700ba000c10e8015026e104c37583c51592132c6c38a2b0a6e0ea473281350d7209ca00ac001000a0024003809b004a003c008829301061144038805d036e01fc08b8067056213b4031860d01da0054052826100ea007498d808b26762a2469d8ddd0d2635645688aab0f8600dc1e6945504ea08e40f740158002026c0028007001e0044012808300ce0ac403180ed00da13b4306861700ba06dc03f811704a60c8c0c2821903a60a5c3448f390d910046000821e8013088c000c00d021e001c04d8005001e009400080a5002a017400881930056002403b81370062008c04f840b000601c48c88685002e) (q (ReplayFast.packedGroup 2 0x234044801b056213b407185a106460bcc01080a48003001c000809b001e0094008800500ba06dc03f81172a462ed455581711b62094c14b81848017026c0008007010600249d0822d084a0214034800b0006011c22b80d5021a04440a780c7265e4aec03d4009801a00040048025000e004400780050376) (ReplayFast.packedGroup 1 0x43c11a800d043a001c04d8005001e0094004800300e2002c09b805d022e004c12d80010326))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h45 h58 h59 h122
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2779,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z3510,Z878,Z878⟩,⟨Z1529,Z4052,Z1529,Z1529⟩,(R u59 Z2189 59)⟩,⟨⟨(R u71 Z311 71),Z2887,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3760,Z1035,Z1035⟩,⟨Z1637,Z4116,Z1637,Z1637⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z528,(R (R Z3181 u58 58) u61 61),Z528,Z528⟩,⟨Z1191,Z3919,Z1191,Z1191⟩,Z1820,Z2464⟩,⟨⟨(R u70 Z679 70),Z3307,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1410,Z3988,Z1410,Z1410⟩,Z1952,Z2665⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2801,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3572,Z928,Z928⟩,⟨Z1550,(R Z4068 u45 45),Z1550,Z1550⟩,Z2228⟩,⟨⟨(R u1 Z379 1),Z2908,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3809,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1701,(R Z4132 u45 45),Z1701,Z1701⟩,Z2360⟩,⟨⟨Z569,(R u59 Z3229 59),Z569,Z569⟩,⟨(R (R Z1292 u25 25) u58 58),Z3938,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1839,Z2486⟩,⟨⟨(R u71 Z727 71),Z3331,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1428,Z4004,Z1428,Z1428⟩,(R u71 Z2000 71),Z2687⟩⟩,⟨⟨⟨Z162,Z2821,Z162,Z162⟩,⟨Z972,Z3620,Z972,Z972⟩,⟨Z1578,Z4084,Z1578,Z1578⟩,Z2251⟩,⟨⟨Z448,(R u59 (R u57 Z3001 57) 59),Z448,Z448⟩,⟨Z1105,Z3863,Z1105,Z1105⟩,⟨Z1736,Z4148,Z1736,Z1736⟩,Z2390⟩,⟨⟨Z610,Z3268,Z610,Z610⟩,⟨(R (R Z1372 u89 89) u123 123),Z3956,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1881,(R u122 Z2584 122)⟩,⟨⟨Z771,Z3384,Z771,Z771⟩,⟨Z1482,Z4020,Z1482,Z1482⟩,Z2038,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2850,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z3688,Z992,Z992⟩,⟨Z1612,Z4100,Z1612,Z1612⟩,Z2268⟩,⟨⟨Z495,(R u122 Z3090 122),Z495,Z495⟩,⟨(R u71 Z1152 71),Z3897,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1777,Z4164,Z1777,Z1777⟩,Z2425⟩,⟨⟨(R u6 Z642 6),Z3284,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z3972,Z1389,Z1389⟩,(R u6 Z1918 6),Z2649⟩,⟨⟨(R u65 Z830 65),Z3437,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1509,Z4036,Z1509,Z1509⟩,Z2135,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3519,Z892,Z892⟩,⟨Z1533,Z4056,Z1533,Z1533⟩,Z2205⟩,⟨⟨Z315,Z2892,Z315,Z315⟩,⟨Z1043,Z3775,Z1043,Z1043⟩,⟨(R u1 Z1644 1),Z4120,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2341⟩,⟨⟨Z551,(R u122 Z3195 122),Z551,Z551⟩,⟨Z1198,Z3924,Z1198,Z1198⟩,Z1825,Z2470⟩,⟨⟨(R u7 Z691 7),Z3311,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1414,Z3992,Z1414,Z1414⟩,(R u7 Z1967 7),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z3585,Z935,Z935⟩,⟨Z1563,Z4072,Z1563,Z1563⟩,Z2233⟩,⟨⟨(R u65 Z405 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3826,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1710,(R Z4136 u45 45),Z1710,Z1710⟩,Z2365⟩,⟨⟨Z574,Z3246,Z574,Z574⟩,⟨(R u122 Z1308 122),Z3943,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1844,Z2560⟩,⟨⟨Z735,Z3339,Z735,Z735⟩,⟨(R (R Z1451 u25 25) u61 61),Z4008,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2005,Z2691⟩⟩,⟨⟨⟨Z188,Z2836,Z188,Z188⟩,⟨Z976,Z3642,Z976,Z976⟩,⟨Z1583,Z4088,Z1583,Z1583⟩,Z2255⟩,⟨⟨Z457,(R u59 (R u57 Z3011 57) 59),Z457,Z457⟩,⟨(R u7 Z1118 7),Z3873,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1744,Z4152,Z1744,Z1744⟩,Z2411⟩,⟨⟨Z618,Z3272,Z618,Z618⟩,⟨Z1376,Z3960,Z1376,Z1376⟩,Z1889,(R Z2617 u49 49)⟩,⟨⟨Z778,Z3390,Z778,Z778⟩,⟨Z1487,Z4024,Z1487,Z1487⟩,Z2048,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2856,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z3707,Z1000,Z1000⟩,⟨Z1617,(R Z4104 u45 45),Z1617,Z1617⟩,Z2272⟩,⟨⟨Z506,(R u122 Z3094 122),Z506,Z506⟩,⟨Z1158,Z3902,Z1158,Z1158⟩,Z1784,Z2433⟩,⟨⟨(R u6 Z650 6),Z3294,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1393,Z3976,Z1393,Z1393⟩,(R u6 Z1924 6),Z2653⟩,⟨⟨Z849,Z3445,Z849,Z849⟩,⟨Z1513,Z4040,Z1513,Z1513⟩,(R (R Z2142 u41 41) u58 58),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z3546,Z897,Z897⟩,⟨Z1537,Z4060,Z1537,Z1537⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2898,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3782,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u65 Z1673 65),Z4124,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2346⟩,⟨⟨Z557,Z3200,Z557,Z557⟩,⟨Z1207,Z3928,Z1207,Z1207⟩,Z1829,Z2477⟩,⟨⟨(R u7 Z701 7),Z3315,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1418,Z3996,Z1418,Z1418⟩,(R u7 Z1978 7),Z2679⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2810,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z3596,Z945,Z945⟩,⟨Z1567,Z4076,Z1567,Z1567⟩,Z2237⟩,⟨⟨Z425,(R u122 (R u121 Z2977 121) 122),Z425,Z425⟩,⟨(R u70 Z1091 70),Z3830,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1720,Z4140,Z1720,Z1720⟩,Z2371⟩,⟨⟨Z578,(R (R Z3259 u123 123) u125 125),Z578,Z578⟩,⟨Z1322,Z3947,Z1322,Z1322⟩,Z1849,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z749,Z3353,Z749,Z749⟩,⟨Z1462,Z4012,Z1462,Z1462⟩,Z2022,Z2695⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2840,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z3653,Z980,Z980⟩,⟨Z1587,Z4092,Z1587,Z1587⟩,Z2259⟩,⟨⟨Z468,(R u59 (R u57 Z3015 57) 59),Z468,Z468⟩,⟨(R u7 Z1127 7),Z3877,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1751,Z4156,Z1751,Z1751⟩,Z2415⟩,⟨⟨(R Z627 u69 69),Z3276,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1380,Z3964,Z1380,Z1380⟩,(R Z1900 u69 69),Z2639⟩,⟨⟨Z787,Z3417,Z787,Z787⟩,⟨Z1492,Z4028,Z1492,Z1492⟩,Z2059,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2865,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3713,Z1004,Z1004⟩,⟨Z1623,Z4108,Z1623,Z1623⟩,Z2304⟩,⟨⟨Z513,Z3098,Z513,Z513⟩,⟨Z1174,Z3908,Z1174,Z1174⟩,Z1795,Z2444⟩,⟨⟨(R u70 Z664 70),Z3298,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1402,Z3980,Z1402,Z1402⟩,(R u70 Z1940 70),Z2657⟩,⟨⟨Z860,Z3491,Z860,Z860⟩,⟨Z1518,Z4044,Z1518,Z1518⟩,(R u122 Z2157 122),Z2765⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2792,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z923,Z3566,Z923,Z923⟩,⟨Z1543,Z4064,Z1543,Z1543⟩,Z2224⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2903,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3803,Z1057,Z1057⟩,⟨Z1695,Z4128,Z1695,Z1695⟩,Z2356⟩,⟨⟨Z564,(R Z3208 u125 125),Z564,Z564⟩,⟨Z1214,Z3933,Z1214,Z1214⟩,Z1834,Z2482⟩,⟨⟨(R u71 Z720 71),Z3319,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1422,Z4000,Z1422,Z1422⟩,(R u71 Z1993 71),Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2814,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3616,Z951,Z951⟩,⟨Z1572,Z4080,Z1572,Z1572⟩,Z2241⟩,⟨⟨Z437,(R u122 (R u121 Z2981 121) 122),Z437,Z437⟩,⟨(R u70 Z1099 70),Z3859,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1725,Z4144,Z1725,Z1725⟩,Z2382⟩,⟨⟨Z586,Z3264,Z586,Z586⟩,⟨Z1356,Z3952,Z1356,Z1356⟩,(R (R Z1874 u5 5) u45 45),Z2580⟩,⟨⟨Z758,Z3376,Z758,Z758⟩,⟨(R Z1478 u125 125),Z4016,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2033,Z2699⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2845,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3661,Z986,Z986⟩,⟨Z1608,Z4096,Z1608,Z1608⟩,Z2264⟩,⟨⟨Z473,(R u59 Z3059 59),Z473,Z473⟩,⟨(R u71 Z1144 71),Z3881,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1772,Z4160,Z1772,Z1772⟩,Z2420⟩,⟨⟨Z633,Z3280,Z633,Z633⟩,⟨Z1385,Z3968,Z1385,Z1385⟩,(R u6 Z1909 6),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z795 1),Z3432,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1497,Z4032,Z1497,Z1497⟩,Z2063,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2882,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z3722,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1627,Z4112,Z1627,Z1627⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z522,Z3173,Z522,Z522⟩,⟨Z1184,Z3914,Z1184,Z1184⟩,Z1810,Z2458⟩,⟨⟨(R u70 Z673 70),Z3303,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1406,Z3984,Z1406,Z1406⟩,(R u70 Z1947 70),Z2661⟩,⟨⟨Z870,Z3500,Z870,Z870⟩,⟨Z1523,Z4048,Z1523,Z1523⟩,(R u122 Z2162 122),Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3512,Z880,Z880⟩,⟨Z1530,Z4053,Z1530,Z1530⟩,(R Z2192 u41 41)⟩,⟨⟨(R u71 Z312 71),Z2888,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3761,Z1037,Z1037⟩,⟨Z1638,Z4117,Z1638,Z1638⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z540,(R Z3182 u61 61),Z540,Z540⟩,⟨Z1193,Z3920,Z1193,Z1193⟩,Z1822,Z2465⟩,⟨⟨Z682,Z3308,Z682,Z682⟩,⟨Z1411,Z3989,Z1411,Z1411⟩,Z1958,Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2802,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3574,Z929,Z929⟩,⟨Z1560,Z4069,Z1560,Z1560⟩,Z2229⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2909,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1071 6),Z3816,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1704,(R Z4133 u45 45),Z1704,Z1704⟩,Z2361⟩,⟨⟨Z570,(R u59 Z3230 59),Z570,Z570⟩,⟨(R (R Z1293 u25 25) u58 58),Z3940,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1841,Z2487⟩,⟨⟨(R u71 Z729 71),Z3333,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1430,Z4005,Z1430,Z1430⟩,(R u71 Z2002 71),Z2688⟩⟩,⟨⟨⟨Z163,Z2833,Z163,Z163⟩,⟨Z973,Z3629,Z973,Z973⟩,⟨Z1579,Z4085,Z1579,Z1579⟩,Z2252⟩,⟨⟨Z450,(R u59 (R u57 Z3002 57) 59),Z450,Z450⟩,⟨Z1110,Z3864,Z1110,Z1110⟩,⟨Z1741,Z4149,Z1741,Z1741⟩,Z2392⟩,⟨⟨Z612,Z3269,Z612,Z612⟩,⟨(R Z1373 u123 123),Z3957,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1883,(R u122 Z2587 122)⟩,⟨⟨Z772,Z3385,Z772,Z772⟩,⟨Z1484,Z4021,Z1484,Z1484⟩,Z2042,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2853,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z3689,Z995,Z995⟩,⟨Z1613,Z4101,Z1613,Z1613⟩,Z2269⟩,⟨⟨Z500,(R u122 Z3091 122),Z500,Z500⟩,⟨(R u71 Z1153 71),Z3898,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1778,Z4165,Z1778,Z1778⟩,Z2427⟩,⟨⟨(R u6 Z644 6),Z3291,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z3973,Z1390,Z1390⟩,(R u6 Z1920 6),Z2650⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3439,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1510,Z4037,Z1510,Z1510⟩,(R (R Z2138 u41 41) u58 58),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3522,Z894,Z894⟩,⟨Z1534,Z4057,Z1534,Z1534⟩,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2893,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3776,Z1045,Z1045⟩,⟨(R u1 Z1647 1),Z4121,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2342⟩,⟨⟨Z552,(R u122 Z3196 122),Z552,Z552⟩,⟨Z1200,Z3925,Z1200,Z1200⟩,Z1826,Z2472⟩,⟨⟨(R u7 Z694 7),Z3312,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1415,Z3993,Z1415,Z1415⟩,(R u7 Z1968 7),Z2676⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2807,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3589,Z937,Z937⟩,⟨Z1564,Z4073,Z1564,Z1564⟩,Z2234⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 (R u121 Z2974 121) 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z3827,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1715,(R Z4137 u45 45),Z1715,Z1715⟩,Z2366⟩,⟨⟨Z575,Z3247,Z575,Z575⟩,⟨(R u122 Z1310 122),Z3944,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1846,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z739,Z3341,Z739,Z739⟩,⟨(R (R Z1453 u25 25) u61 61),Z4009,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2011,Z2692⟩⟩,⟨⟨⟨Z189,Z2837,Z189,Z189⟩,⟨Z977,Z3644,Z977,Z977⟩,⟨Z1584,Z4089,Z1584,Z1584⟩,Z2256⟩,⟨⟨Z459,(R u59 (R u57 Z3012 57) 59),Z459,Z459⟩,⟨(R u7 Z1120 7),Z3874,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1745,Z4153,Z1745,Z1745⟩,Z2412⟩,⟨⟨Z619,Z3273,Z619,Z619⟩,⟨Z1377,(R Z3961 u45 45),Z1377,Z1377⟩,Z1890,Z2626⟩,⟨⟨Z781,Z3403,Z781,Z781⟩,⟨Z1488,Z4025,Z1488,Z1488⟩,Z2049,Z2729⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2857,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3708,Z1001,Z1001⟩,⟨Z1618,Z4105,Z1618,Z1618⟩,Z2273⟩,⟨⟨Z507,Z3095,Z507,Z507⟩,⟨Z1163,Z3904,Z1163,Z1163⟩,Z1786,Z2434⟩,⟨⟨(R u6 Z651 6),Z3295,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1394,Z3977,Z1394,Z1394⟩,(R u6 Z1925 6),Z2654⟩,⟨⟨Z854,Z3446,Z854,Z854⟩,⟨Z1514,Z4041,Z1514,Z1514⟩,(R Z2143 u58 58),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2788,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3550,Z898,Z898⟩,⟨Z1538,Z4061,Z1538,Z1538⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2899,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z3783,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R u65 Z1679 65),Z4125,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2348⟩,⟨⟨Z559,(R u122 Z3201 122),Z559,Z559⟩,⟨Z1210,Z3929,Z1210,Z1210⟩,Z1830,Z2479⟩,⟨⟨(R u7 Z706 7),Z3316,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1419,(R Z3997 u45 45),Z1419,Z1419⟩,Z1979,Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2811,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z3609,Z947,Z947⟩,⟨Z1569,Z4077,Z1569,Z1569⟩,Z2238⟩,⟨⟨Z431,(R u122 (R u121 Z2978 121) 122),Z431,Z431⟩,⟨(R u70 Z1093 70),Z3832,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1721,Z4141,Z1721,Z1721⟩,Z2377⟩,⟨⟨Z579,(R (R Z3260 u123 123) u125 125),Z579,Z579⟩,⟨(R Z1343 u25 25),Z3948,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1850,(R Z2567 u58 58)⟩,⟨⟨Z751,Z3372,Z751,Z751⟩,⟨Z1468,Z4013,Z1468,Z1468⟩,Z2023,Z2696⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2841,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3654,Z981,Z981⟩,⟨Z1592,(R Z4093 u45 45),Z1592,Z1592⟩,Z2260⟩,⟨⟨Z469,Z3052,Z469,Z469⟩,⟨(R u7 Z1130 7),Z3878,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1754,Z4157,Z1754,Z1754⟩,Z2416⟩,⟨⟨(R Z628 u69 69),Z3277,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1381,Z3965,Z1381,Z1381⟩,(R Z1901 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z789,Z3422,Z789,Z789⟩,⟨Z1493,Z4029,Z1493,Z1493⟩,Z2060,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2875,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3715,Z1013,Z1013⟩,⟨Z1624,Z4109,Z1624,Z1624⟩,Z2306⟩,⟨⟨Z516,(R Z3103 u123 123),Z516,Z516⟩,⟨Z1176,Z3909,Z1176,Z1176⟩,Z1796,Z2450⟩,⟨⟨(R u70 Z667 70),Z3299,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1403,Z3981,Z1403,Z1403⟩,(R u70 Z1941 70),Z2658⟩,⟨⟨Z863,Z3495,Z863,Z863⟩,⟨Z1519,Z4045,Z1519,Z1519⟩,(R u122 Z2159 122),Z2766⟩⟩⟩,⟨⟨⟨⟨Z35,Z2793,Z35,Z35⟩,⟨Z924,Z3568,Z924,Z924⟩,⟨Z1544,Z4065,Z1544,Z1544⟩,Z2225⟩,⟨⟨Z368,Z2904,Z368,Z368⟩,⟨(R u6 Z1060 6),Z3805,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1696,Z4129,Z1696,Z1696⟩,Z2357⟩,⟨⟨Z566,Z3211,Z566,Z566⟩,⟨Z1269,Z3934,Z1269,Z1269⟩,Z1835,Z2483⟩,⟨⟨(R u71 Z721 71),Z3320,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1423,Z4001,Z1423,Z1423⟩,(R u71 Z1994 71),Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2815,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3617,Z952,Z952⟩,⟨Z1573,(R Z4081 u45 45),Z1573,Z1573⟩,Z2242⟩,⟨⟨Z440,(R u122 (R u121 Z2982 121) 122),Z440,Z440⟩,⟨(R u70 Z1100 70),Z3860,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1727,Z4145,Z1727,Z1727⟩,Z2387⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3265,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1365,Z3953,Z1365,Z1365⟩,(R (R Z1877 u5 5) u45 45),(R u122 Z2581 122)⟩,⟨⟨Z760,Z3378,Z760,Z760⟩,⟨(R (R Z1479 u89 89) u125 125),Z4017,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2034,Z2700⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2846,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z987,Z3663,Z987,Z987⟩,⟨Z1609,Z4097,Z1609,Z1609⟩,Z2265⟩,⟨⟨Z474,(R u59 Z3062 59),Z474,Z474⟩,⟨(R u71 Z1146 71),Z3882,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1773,Z4161,Z1773,Z1773⟩,Z2421⟩,⟨⟨(R u6 Z635 6),Z3281,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z3969,Z1386,Z1386⟩,(R u6 Z1912 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3433,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1499,Z4033,Z1499,Z1499⟩,Z2117,Z2753⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2883,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3746,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1634,Z4113,Z1634,Z1634⟩,(R Z2324 u105 105)⟩,⟨⟨Z525,Z3178,Z525,Z525⟩,⟨Z1186,Z3916,Z1186,Z1186⟩,Z1812,Z2459⟩,⟨⟨(R u70 Z674 70),Z3304,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1407,Z3985,Z1407,Z1407⟩,(R u70 Z1949 70),Z2662⟩,⟨⟨Z872,Z3501,Z872,Z872⟩,⟨Z1525,Z4049,Z1525,Z1525⟩,(R u122 Z2163 122),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2781,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3515,Z884,Z884⟩,⟨Z1531,(R Z4054 u45 45),Z1531,Z1531⟩,Z2201⟩,⟨⟨(R u71 Z313 71),Z2890,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3762,Z1039,Z1039⟩,⟨Z1639,Z4118,Z1639,Z1639⟩,Z2329⟩,⟨⟨Z545,(R (R Z3183 u58 58) u61 61),Z545,Z545⟩,⟨Z1194,(R Z3921 u45 45),Z1194,Z1194⟩,Z1823,Z2466⟩,⟨⟨Z686,Z3309,Z686,Z686⟩,⟨Z1412,Z3990,Z1412,Z1412⟩,(R u7 Z1962 7),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2804,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3575,Z931,Z931⟩,⟨Z1561,Z4070,Z1561,Z1561⟩,Z2230⟩,⟨⟨(R u65 Z396 65),Z2910,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3817,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1705,(R Z4134 u45 45),Z1705,Z1705⟩,Z2362⟩,⟨⟨Z571,(R Z3235 u61 61),Z571,Z571⟩,⟨(R (R Z1294 u25 25) u58 58),Z3941,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1842,Z2541⟩,⟨⟨(R u71 Z730 71),Z3335,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1449 u25 25),Z4006,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R u71 Z2003 71),Z2689⟩⟩,⟨⟨⟨Z164,Z2834,Z164,Z164⟩,⟨Z974,Z3632,Z974,Z974⟩,⟨Z1581,Z4086,Z1581,Z1581⟩,Z2253⟩,⟨⟨Z451,(R u59 (R u57 Z3003 57) 59),Z451,Z451⟩,⟨(R u7 Z1113 7),Z3866,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1742,Z4150,Z1742,Z1742⟩,Z2409⟩,⟨⟨Z613,Z3270,Z613,Z613⟩,⟨(R (R Z1374 u89 89) u123 123),Z3958,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1884,(R Z2590 u113 113)⟩,⟨⟨Z775,Z3386,Z775,Z775⟩,⟨Z1485,Z4022,Z1485,Z1485⟩,Z2043,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2854,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3690,Z998,Z998⟩,⟨Z1615,Z4102,Z1615,Z1615⟩,Z2270⟩,⟨⟨Z503,(R u122 Z3092 122),Z503,Z503⟩,⟨(R u71 Z1155 71),Z3900,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1780,Z4166,Z1780,Z1780⟩,Z2430⟩,⟨⟨(R u6 Z647 6),Z3292,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,Z3974,Z1391,Z1391⟩,(R u6 Z1921 6),Z2651⟩,⟨⟨Z845,Z3441,Z845,Z845⟩,⟨Z1511,Z4038,Z1511,Z1511⟩,(R (R Z2140 u41 41) u58 58),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2785,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3524,Z895,Z895⟩,⟨Z1535,Z4058,Z1535,Z1535⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2894,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3778,Z1048,Z1048⟩,⟨(R (R Z1661 u41 41) u49 49),Z4122,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,Z2343⟩,⟨⟨Z553,(R u122 Z3197 122),Z553,Z553⟩,⟨Z1202,Z3926,Z1202,Z1202⟩,Z1827,Z2473⟩,⟨⟨(R u7 Z697 7),Z3313,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1416,Z3994,Z1416,Z1416⟩,(R u7 Z1974 7),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2808,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z3591,Z939,Z939⟩,⟨Z1565,Z4074,Z1565,Z1565⟩,Z2235⟩,⟨⟨Z421,(R u122 (R u121 Z2975 121) 122),Z421,Z421⟩,⟨(R u70 Z1086 70),Z3828,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1716,(R Z4138 u45 45),Z1716,Z1716⟩,Z2368⟩,⟨⟨Z576,Z3257,Z576,Z576⟩,⟨(R u122 Z1313 122),Z3945,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1847,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z745,Z3351,Z745,Z745⟩,⟨(R (R Z1454 u25 25) u61 61),Z4010,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2016,Z2693⟩⟩,⟨⟨⟨Z190,Z2838,Z190,Z190⟩,⟨Z978,Z3645,Z978,Z978⟩,⟨Z1585,Z4090,Z1585,Z1585⟩,Z2257⟩,⟨⟨Z460,(R u59 (R u57 Z3013 57) 59),Z460,Z460⟩,⟨(R u7 Z1124 7),Z3875,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1746,Z4154,Z1746,Z1746⟩,Z2413⟩,⟨⟨Z622,Z3274,Z622,Z622⟩,⟨Z1378,(R Z3962 u45 45),Z1378,Z1378⟩,Z1892,Z2627⟩,⟨⟨Z784,Z3413,Z784,Z784⟩,⟨Z1490,Z4026,Z1490,Z1490⟩,Z2051,Z2736⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2859,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3710,Z1002,Z1002⟩,⟨Z1620,Z4106,Z1620,Z1620⟩,Z2274⟩,⟨⟨Z510,Z3096,Z510,Z510⟩,⟨Z1170,Z3906,Z1170,Z1170⟩,Z1789,Z2435⟩,⟨⟨(R u6 Z653 6),Z3296,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z3978,Z1395,Z1395⟩,(R u70 Z1935 70),Z2655⟩,⟨⟨Z856,Z3470,Z856,Z856⟩,⟨Z1516,Z4042,Z1516,Z1516⟩,Z2154,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2790,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3563,Z902,Z902⟩,⟨Z1539,Z4062,Z1539,Z1539⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2901,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z3784,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4126,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,(R Z2351 u45 45)⟩,⟨⟨Z560,(R u122 Z3202 122),Z560,Z560⟩,⟨Z1212,Z3930,Z1212,Z1212⟩,Z1832,Z2480⟩,⟨⟨(R u71 Z714 71),Z3317,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1420,(R Z3998 u45 45),Z1420,Z1420⟩,(R u71 Z1988 71),Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2812,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,Z3613,Z949,Z949⟩,⟨Z1570,Z4078,Z1570,Z1570⟩,Z2239⟩,⟨⟨Z433,(R u122 (R u121 Z2979 121) 122),Z433,Z433⟩,⟨(R u70 Z1095 70),Z3854,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1722,Z4142,Z1722,Z1722⟩,Z2380⟩,⟨⟨Z580,(R Z3262 u123 123),Z580,Z580⟩,⟨Z1353,Z3949,Z1353,Z1353⟩,Z1851,(R u122 Z2578 122)⟩,⟨⟨Z752,Z3373,Z752,Z752⟩,⟨(R (R Z1476 u89 89) u125 125),Z4014,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2025,Z2697⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2843,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,Z3656,Z983,Z983⟩,⟨Z1603,Z4094,Z1603,Z1603⟩,Z2261⟩,⟨⟨Z471,(R u59 Z3057 59),Z471,Z471⟩,⟨(R u71 Z1139 71),Z3879,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1769,Z4158,Z1769,Z1769⟩,Z2418⟩,⟨⟨(R Z630 u69 69),Z3278,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1382,Z3966,Z1382,Z1382⟩,(R Z1902 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z790,Z3424,Z790,Z790⟩,⟨Z1494,Z4030,Z1494,Z1494⟩,Z2061,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2880,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z3716,Z1019,Z1019⟩,⟨Z1625,Z4110,Z1625,Z1625⟩,Z2311⟩,⟨⟨Z519,Z3158,Z519,Z519⟩,⟨Z1178,Z3910,Z1178,Z1178⟩,Z1798,Z2455⟩,⟨⟨(R u70 Z668 70),Z3300,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1404,Z3982,Z1404,Z1404⟩,(R u70 Z1944 70),Z2659⟩,⟨⟨Z866,Z3496,Z866,Z866⟩,⟨Z1520,Z4046,Z1520,Z1520⟩,(R u122 Z2160 122),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2794,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3569,Z925,Z925⟩,⟨Z1547,Z4066,Z1547,Z1547⟩,Z2226⟩,⟨⟨(R u1 Z370 1),Z2906,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3806,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1698,Z4130,Z1698,Z1698⟩,Z2358⟩,⟨⟨Z567,(R u59 Z3216 59),Z567,Z567⟩,⟨Z1286,Z3936,Z1286,Z1286⟩,Z1837,Z2484⟩,⟨⟨(R u71 Z723 71),Z3321,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1424,Z4002,Z1424,Z1424⟩,(R u71 Z1997 71),Z2685⟩⟩,⟨⟨⟨Z141,Z2817,Z141,Z141⟩,⟨Z963,Z3618,Z963,Z963⟩,⟨Z1575,Z4082,Z1575,Z1575⟩,Z2243⟩,⟨⟨Z443,(R u122 Z2998 122),Z443,Z443⟩,⟨(R u70 Z1102 70),Z3861,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1730,Z4146,Z1730,Z1730⟩,Z2388⟩,⟨⟨Z607,Z3266,Z607,Z607⟩,⟨(R (R Z1370 u89 89) u123 123),Z3954,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1879,(R u122 Z2582 122)⟩,⟨⟨Z761,Z3380,Z761,Z761⟩,⟨(R (R Z1480 u89 89) u125 125),Z4018,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2035,Z2704⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2847,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z988,Z3668,Z988,Z988⟩,⟨Z1610,Z4098,Z1610,Z1610⟩,Z2266⟩,⟨⟨Z477,(R Z3078 u58 58),Z477,Z477⟩,⟨(R u71 Z1148 71),Z3883,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1774,Z4162,Z1774,Z1774⟩,Z2422⟩,⟨⟨(R u6 Z638 6),Z3282,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z3970,Z1387,Z1387⟩,(R u6 Z1914 6),Z2647⟩,⟨⟨(R u65 Z821 65),Z3434,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1500,Z4034,Z1500,Z1500⟩,Z2130,Z2754⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2884,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3756,Z1032,Z1032⟩,⟨Z1635,(R Z4114 u45 45),Z1635,Z1635⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z526,(R (R Z3179 u58 58) u61 61),Z526,Z526⟩,⟨Z1187,Z3917,Z1187,Z1187⟩,Z1815,Z2460⟩,⟨⟨(R u70 Z676 70),Z3305,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1408,Z3986,Z1408,Z1408⟩,(R u70 Z1950 70),Z2663⟩,⟨⟨Z873,Z3505,Z873,Z873⟩,⟨Z1526,Z4050,Z1526,Z1526⟩,(R Z2165 u105 105),Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z3517,Z886,Z886⟩,⟨Z1532,Z4055,Z1532,Z1532⟩,Z2203⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2891,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3763,Z1041,Z1041⟩,⟨Z1640,Z4119,Z1640,Z1640⟩,Z2340⟩,⟨⟨Z550,(R Z3184 u58 58),Z550,Z550⟩,⟨Z1196,(R Z3922 u45 45),Z1196,Z1196⟩,Z1824,Z2469⟩,⟨⟨(R u7 Z688 7),Z3310,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1413,Z3991,Z1413,Z1413⟩,(R u7 Z1965 7),Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3582,Z933,Z933⟩,⟨Z1562,Z4071,Z1562,Z1562⟩,Z2231⟩,⟨⟨(R u65 Z399 65),Z2911,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3823,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1707,(R Z4135 u45 45),Z1707,Z1707⟩,Z2363⟩,⟨⟨Z572,Z3245,Z572,Z572⟩,⟨(R Z1295 u58 58),Z3942,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1843,Z2553⟩,⟨⟨(R u71 Z732 71),Z3337,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4007,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u71 Z2004 71),Z2690⟩⟩,⟨⟨⟨Z187,Z2835,Z187,Z187⟩,⟨Z975,Z3635,Z975,Z975⟩,⟨Z1582,Z4087,Z1582,Z1582⟩,Z2254⟩,⟨⟨Z454,(R u59 (R u57 Z3010 57) 59),Z454,Z454⟩,⟨(R u7 Z1116 7),Z3868,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1743,Z4151,Z1743,Z1743⟩,Z2410⟩,⟨⟨Z616,Z3271,Z616,Z616⟩,⟨Z1375,Z3959,Z1375,Z1375⟩,Z1886,Z2594⟩,⟨⟨Z777,Z3388,Z777,Z777⟩,⟨Z1486,(R Z4023 u45 45),Z1486,Z1486⟩,Z2045,(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2855,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3696,Z999,Z999⟩,⟨Z1616,Z4103,Z1616,Z1616⟩,Z2271⟩,⟨⟨Z504,(R u122 Z3093 122),Z504,Z504⟩,⟨(R u71 Z1156 71),Z3901,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1783,Z4167,Z1783,Z1783⟩,Z2432⟩,⟨⟨(R u6 Z648 6),Z3293,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1392,Z3975,Z1392,Z1392⟩,(R u6 Z1923 6),Z2652⟩,⟨⟨Z847,Z3443,Z847,Z847⟩,⟨Z1512,(R Z4039 u45 45),Z1512,Z1512⟩,(R (R Z2141 u41 41) u58 58),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3545,Z896,Z896⟩,⟨Z1536,Z4059,Z1536,Z1536⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2896,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3780,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u65 Z1670 65),(R Z4123 u45 45),(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2345⟩,⟨⟨Z556,Z3198,Z556,Z556⟩,⟨Z1204,Z3927,Z1204,Z1204⟩,Z1828,Z2476⟩,⟨⟨(R u7 Z700 7),Z3314,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1417,Z3995,Z1417,Z1417⟩,(R u7 Z1976 7),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2809,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z3593,Z942,Z942⟩,⟨Z1566,Z4075,Z1566,Z1566⟩,Z2236⟩,⟨⟨Z424,(R u122 (R u121 Z2976 121) 122),Z424,Z424⟩,⟨(R u70 Z1089 70),Z3829,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1718,(R Z4139 u45 45),Z1718,Z1718⟩,Z2369⟩,⟨⟨Z577,(R (R Z3258 u123 123) u125 125),Z577,Z577⟩,⟨(R Z1316 u89 89),Z3946,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1848,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z746,Z3352,Z746,Z746⟩,⟨Z1457,Z4011,Z1457,Z1457⟩,Z2019,Z2694⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2839,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z3652,Z979,Z979⟩,⟨Z1586,Z4091,Z1586,Z1586⟩,Z2258⟩,⟨⟨Z463,(R u59 (R u57 Z3014 57) 59),Z463,Z463⟩,⟨(R u7 Z1126 7),Z3876,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1749,Z4155,Z1749,Z1749⟩,Z2414⟩,⟨⟨Z625,Z3275,Z625,Z625⟩,⟨Z1379,Z3963,Z1379,Z1379⟩,Z1895,Z2630⟩,⟨⟨Z786,Z3415,Z786,Z786⟩,⟨Z1491,Z4027,Z1491,Z1491⟩,Z2054,Z2742⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2862,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3712,Z1003,Z1003⟩,⟨Z1621,Z4107,Z1621,Z1621⟩,Z2275⟩,⟨⟨Z512,Z3097,Z512,Z512⟩,⟨Z1172,Z3907,Z1172,Z1172⟩,Z1794,Z2437⟩,⟨⟨(R u70 Z661 70),Z3297,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1400,Z3979,Z1400,Z1400⟩,(R u70 Z1938 70),Z2656⟩,⟨⟨Z858,Z3472,Z858,Z858⟩,⟨Z1517,Z4043,Z1517,Z1517⟩,(R u122 Z2155 122),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2791,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z3564,Z907,Z907⟩,⟨Z1541,Z4063,Z1541,Z1541⟩,Z2223⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2902,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z3801,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1693,Z4127,Z1693,Z1693⟩,(R Z2353 u45 45)⟩,⟨⟨Z563,(R u122 Z3203 122),Z563,Z563⟩,⟨Z1213,Z3932,Z1213,Z1213⟩,Z1833,Z2481⟩,⟨⟨(R u71 Z717 71),Z3318,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1421,Z3999,Z1421,Z1421⟩,(R u71 Z1991 71),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2813,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z3615,Z950,Z950⟩,⟨Z1571,Z4079,Z1571,Z1571⟩,Z2240⟩,⟨⟨Z434,(R u122 (R u121 Z2980 121) 122),Z434,Z434⟩,⟨(R u70 Z1097 70),Z3858,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1724,Z4143,Z1724,Z1724⟩,Z2381⟩,⟨⟨Z583,(R (R Z3263 u123 123) u125 125),Z583,Z583⟩,⟨Z1354,Z3950,Z1354,Z1354⟩,Z1852,Z2579⟩,⟨⟨Z755,Z3375,Z755,Z755⟩,⟨(R (R Z1477 u89 89) u125 125),Z4015,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2028,Z2698⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2844,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z3658,Z984,Z984⟩,⟨Z1607,Z4095,Z1607,Z1607⟩,Z2262⟩,⟨⟨Z472,(R u59 Z3058 59),Z472,Z472⟩,⟨(R u71 Z1142 71),Z3880,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1770,Z4159,Z1770,Z1770⟩,Z2419⟩,⟨⟨(R Z632 u69 69),Z3279,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1384,Z3967,Z1384,Z1384⟩,Z1905,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z792,Z3427,Z792,Z792⟩,⟨Z1496,Z4031,Z1496,Z1496⟩,Z2062,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2881,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z3719,Z1022,Z1022⟩,⟨Z1626,Z4111,Z1626,Z1626⟩,Z2317⟩,⟨⟨Z521,Z3172,Z521,Z521⟩,⟨Z1181,Z3912,Z1181,Z1181⟩,Z1799,Z2456⟩,⟨⟨(R u70 Z670 70),Z3302,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1405,Z3983,Z1405,Z1405⟩,(R u70 Z1946 70),Z2660⟩,⟨⟨Z868,Z3498,Z868,Z868⟩,⟨Z1522,Z4047,Z1522,Z1522⟩,Z2161,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2800,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z3570,Z926,Z926⟩,⟨Z1549,Z4067,Z1549,Z1549⟩,Z2227⟩,⟨⟨(R u1 Z373 1),Z2907,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3808,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1699,Z4131,Z1699,Z1699⟩,Z2359⟩,⟨⟨Z568,(R u59 Z3228 59),Z568,Z568⟩,⟨(R (R Z1291 u25 25) u58 58),Z3937,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1838,Z2485⟩,⟨⟨(R u71 Z726 71),Z3328,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1427,Z4003,Z1427,Z1427⟩,(R u71 Z1999 71),Z2686⟩⟩,⟨⟨⟨Z161,Z2820,Z161,Z161⟩,⟨Z964,Z3619,Z964,Z964⟩,⟨Z1576,Z4083,Z1576,Z1576⟩,Z2250⟩,⟨⟨Z446,(R u59 (R u57 Z3000 57) 59),Z446,Z446⟩,⟨(R u70 Z1103 70),Z3862,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1733,Z4147,Z1733,Z1733⟩,Z2389⟩,⟨⟨Z609,Z3267,Z609,Z609⟩,⟨(R (R Z1371 u89 89) u123 123),Z3955,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1880,Z2583⟩,⟨⟨Z763,Z3382,Z763,Z763⟩,⟨Z1481,Z4019,Z1481,Z1481⟩,Z2037,Z2710⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2849,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z991,Z3670,Z991,Z991⟩,⟨Z1611,Z4099,Z1611,Z1611⟩,Z2267⟩,⟨⟨Z478,(R u122 Z3089 122),Z478,Z478⟩,⟨(R u71 Z1150 71),Z3896,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1775,Z4163,Z1775,Z1775⟩,Z2424⟩,⟨⟨(R u6 Z641 6),Z3283,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1388,Z3971,Z1388,Z1388⟩,(R u6 Z1915 6),Z2648⟩,⟨⟨(R u65 Z824 65),Z3436,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1508,Z4035,Z1508,Z1508⟩,Z2132,Z2755⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2885,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3759,Z1034,Z1034⟩,⟨Z1636,Z4115,Z1636,Z1636⟩,(R Z2326 u125 125)⟩,⟨⟨Z527,(R (R Z3180 u58 58) u61 61),Z527,Z527⟩,⟨Z1190,Z3918,Z1190,Z1190⟩,Z1818,Z2461⟩,⟨⟨(R u70 Z677 70),Z3306,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1409,Z3987,Z1409,Z1409⟩,(R u70 Z1951 70),Z2664⟩,⟨⟨Z875,Z3509,Z875,Z875⟩,⟨Z1528,Z4051,Z1528,Z1528⟩,Z2170,Z2778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
